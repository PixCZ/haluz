use std::borrow::Cow;
use std::path::Path;
use std::sync::Arc;

use crate::ir::{
    ArgExpr, CallSite, Decl, FieldDef, FileFacts, Import, LangId, LocalBinding, MOD_MODULE_MEMBER,
    MOD_PRIVATE, ParamDef, PrimitiveType, REF_WRITE, ReceiverExpr, Span, SymbolDef, SymbolKind,
    TypeDef, TypeKind, TypeRef, TypeSource, normalize_type_name,
};
use crate::lang::{ELEMENT_LAMBDA_METHODS, LanguageLayer, receiver_link};
use crate::text::is_ident;

pub struct VisualBasicLayer;

impl LanguageLayer for VisualBasicLayer {
    fn id(&self) -> LangId {
        LangId::VisualBasic
    }

    fn extensions(&self) -> &'static [&'static str] {
        &["vb"]
    }

    fn extract_source(&self, path: &Path, source: &[u8]) -> FileFacts {
        let mut facts = FileFacts::empty(path, LangId::VisualBasic);
        let text = std::str::from_utf8(source).unwrap_or("");
        // Blanked, not cut: spans index the text as read.
        let text = match text.strip_prefix('\u{feff}') {
            Some(rest) => Cow::Owned(format!("   {rest}")),
            None => Cow::Borrowed(text),
        };
        let line_starts = compute_line_starts(&text);
        let stmts = collect_logical_statements(&text);
        extract_statements(&line_starts, &stmts, &mut facts);
        facts
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TokKind {
    Ident,
    Punct,
    String,
    Number,
}

#[derive(Debug, Clone)]
struct Tok {
    kind: TokKind,
    text: String,
    byte: usize,
}

struct LogicalStmt {
    tokens: Vec<Tok>,
    start_byte: usize,
    end_byte: usize,
    raw: String,
    in_lambda: bool,
}

struct TypeFrame {
    type_idx: usize,
    kind_kw: &'static str,
    name: String,
}

struct SymFrame {
    sym_idx: usize,
    kind_kw: &'static str,
}

fn compute_line_starts(text: &str) -> Vec<usize> {
    let mut starts = vec![0usize];
    for (idx, b) in text.bytes().enumerate() {
        if b == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

fn byte_to_line(line_starts: &[usize], byte: usize) -> usize {
    match line_starts.binary_search(&byte) {
        Ok(i) => i + 1,
        Err(i) => i.max(1),
    }
}

/// Splits the text into logical statements: joins continued lines (` _`, an open bracket, a
/// trailing comma), strips comments and `#preprocessor` lines, splits on `:`. The lines of a
/// multi-line lambda are statements of their own, and what follows its `End Sub` is put back to
/// the statement the lambda stands in.
fn collect_logical_statements(text: &str) -> Vec<LogicalStmt> {
    let mut stmts = Vec::new();
    // Source text from `acc_start` on, what is not code blanked, so every token keeps its byte.
    let mut acc = String::new();
    let mut acc_start = 0usize;
    let mut depth = 0i32;
    let mut continuing = false;
    // Statements whose multi-line lambda is still open.
    let mut lambdas: Vec<usize> = Vec::new();
    // Where in `acc` the last line that may hold a lambda's header begins.
    let mut header: Option<usize> = None;
    let mut offset = 0usize;

    for raw_line in text.split_inclusive('\n') {
        let line_start = offset;
        offset += raw_line.len();
        let line = raw_line.trim_end_matches(['\r', '\n']);
        // An open bracket that is none (XML literal text) must not take the rest of the file.
        if continuing && depth > 0 && starts_statement(line) {
            push_colon_split_statements(&acc, acc_start, &mut lambdas, &mut stmts);
            continuing = false;
        }
        if !continuing {
            if line.trim_start().starts_with('#') {
                continue;
            }
            acc.clear();
            acc_start = line_start;
            depth = 0;
            header = None;
        }

        let code = line[..find_comment_start(line)].trim_end();
        let explicit = is_line_continuation(code);
        let piece = &code[..code.len() - usize::from(explicit)];
        let (change, closed) = bracket_change(piece);
        depth = (depth + change).max(0);
        if names_lambda(piece) {
            header = Some(acc.len());
        }
        acc.push_str(piece);
        continuing = explicit || (closed && (piece.ends_with(',') || depth > 0));
        // Only from the header's line on, and once: a statement may be thousands of lines long.
        if continuing
            && !explicit
            && piece.ends_with(|c: char| !matches!(c, ',' | '(' | '{'))
            && let Some(from) = header
        {
            match ends_with_lambda_header(&tokenize_stmt(&acc[from..], 0)) {
                Some(true) => continuing = false,
                Some(false) => header = None,
                None => {}
            }
        }
        if continuing {
            acc.extend(std::iter::repeat_n(' ', raw_line.len() - piece.len()));
        } else {
            push_colon_split_statements(&acc, acc_start, &mut lambdas, &mut stmts);
        }
    }
    if continuing {
        push_colon_split_statements(&acc, acc_start, &mut lambdas, &mut stmts);
    }
    stmts
}

/// Whether the line opens with a keyword that no bracketed expression can continue with.
fn starts_statement(line: &str) -> bool {
    let line = line.trim_start();
    let word = &line[..line.find(|c: char| !is_ident(c)).unwrap_or(line.len())];
    [
        "End",
        "Dim",
        "Return",
        "Public",
        "Private",
        "Protected",
        "Friend",
    ]
    .iter()
    .any(|k| k.eq_ignore_ascii_case(word))
}

/// Opened minus closed brackets of a line, and whether its last string literal is closed.
// shortcut: a string over several lines (VB 14) ends the statement at its first line, as a stray
// quote in XML literal text would otherwise turn every later string inside out.
fn bracket_change(code: &str) -> (i32, bool) {
    let bytes = code.as_bytes();
    let (mut i, mut depth) = (0usize, 0i32);
    while i < bytes.len() {
        if is_string_start(bytes, i) {
            let end = string_end(bytes, i, &mut Vec::new());
            // Escaped, nested and closing quotes come in pairs.
            if code[i..end].matches('"').count() % 2 == 1 {
                return (depth, false);
            }
            i = end;
            continue;
        }
        match bytes[i] {
            b'(' | b'{' => depth += 1,
            b')' | b'}' => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    (depth, true)
}

/// Whether the line holds the word `Sub` or `Function`.
fn names_lambda(line: &str) -> bool {
    (line.split(|c: char| !is_ident(c)))
        .any(|w| w.eq_ignore_ascii_case("Sub") || w.eq_ignore_ascii_case("Function"))
}

/// Whether the tokens end with the header of a multi-line lambda: `Sub(..)`, or
/// `Function(..) [As T]`; None while its parameters are still open. (A declared `Sub` has a name
/// before its `(`.)
fn ends_with_lambda_header(toks: &[Tok]) -> Option<bool> {
    let Some(kw) = (0..toks.len().saturating_sub(1)).rev().find(|&i| {
        (is_kw(&toks[i], "Sub") || is_kw(&toks[i], "Function")) && is_punct(&toks[i + 1], "(")
    }) else {
        return Some(false);
    };
    let after = find_matching_paren(toks, kw + 1)? + 1;
    Some(
        after == toks.len()
            || is_kw(&toks[after], "As")
                && read_vb_type(toks, after + 1).is_some_and(|(_, end)| end == toks.len()),
    )
}

fn is_line_continuation(trimmed_end: &str) -> bool {
    if !trimmed_end.ends_with('_') {
        return false;
    }
    let before = &trimmed_end[..trimmed_end.len() - 1];
    before.is_empty() || before.ends_with(char::is_whitespace)
}

pub(crate) fn find_comment_start(line: &str) -> usize {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if is_string_start(bytes, i) {
            i = string_end(bytes, i, &mut Vec::new());
            continue;
        }
        if b == b'\'' {
            return i;
        }
        // Standalone `REM` comment keyword at statement boundary.
        if (b == b'r' || b == b'R')
            && i + 3 <= bytes.len()
            && bytes[i..i + 3].eq_ignore_ascii_case(b"REM")
        {
            let prev_ok = i == 0 || bytes[i - 1].is_ascii_whitespace() || bytes[i - 1] == b':';
            let next_ok = i + 3 == bytes.len() || bytes[i + 3].is_ascii_whitespace();
            if prev_ok && next_ok {
                return i;
            }
        }
        i += 1;
    }
    line.len()
}

fn push_colon_split_statements(
    code: &str,
    base_byte: usize,
    lambdas: &mut Vec<usize>,
    out: &mut Vec<LogicalStmt>,
) {
    let bytes = code.as_bytes();
    let mut i = 0usize;
    let mut start = 0usize;
    let mut paren_depth = 0i32;

    while i <= bytes.len() {
        if is_string_start(bytes, i) {
            i = string_end(bytes, i, &mut Vec::new());
            continue;
        }
        match bytes.get(i) {
            Some(b'(') => paren_depth += 1,
            Some(b')') => paren_depth = (paren_depth - 1).max(0),
            Some(b':') if paren_depth > 0 => {}
            Some(b':') | None => {
                push_statement(&code[start..i], base_byte + start, lambdas, out);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
}

fn push_statement(
    code: &str,
    base_byte: usize,
    lambdas: &mut Vec<usize>,
    out: &mut Vec<LogicalStmt>,
) {
    let mut tokens = tokenize_stmt(code, base_byte);
    let (Some(start_byte), end_byte) = (
        tokens.first().map(|t| t.byte),
        base_byte + code.trim_end().len(),
    ) else {
        return;
    };
    // `End Sub, 2)`: closes the lambda, and the rest belongs to the call the lambda is given to.
    if is_kw(&tokens[0], "End")
        && tokens
            .get(1)
            .is_some_and(|t| is_kw(t, "Sub") || is_kw(t, "Function"))
        && let Some(open) = lambdas.pop()
        && let Some(stmt) = out.get_mut(open)
    {
        let rest = tokens.split_off(2);
        // `End Sub, Sub()`: the rest opens the next one.
        if ends_with_lambda_header(&rest) == Some(true) {
            lambdas.push(open);
        }
        stmt.tokens.extend(rest);
        stmt.end_byte = end_byte;
        return;
    }
    let in_lambda = !lambdas.is_empty();
    if ends_with_lambda_header(&tokens) == Some(true) {
        lambdas.push(out.len());
    }
    out.push(LogicalStmt {
        tokens,
        start_byte,
        end_byte,
        raw: code.trim().to_string(),
        in_lambda,
    });
}

fn is_string_start(bytes: &[u8], i: usize) -> bool {
    match bytes.get(i) {
        Some(b'"') => true,
        Some(b'$') => bytes.get(i + 1) == Some(&b'"'),
        _ => false,
    }
}

/// Index just past the string literal at `i` (`"..."` or `$"..."`); pushes top-level
/// interpolation hole spans into `holes`. `""` and `{{` are escapes; holes may nest strings.
fn string_end(bytes: &[u8], i: usize, holes: &mut Vec<(usize, usize)>) -> usize {
    let interp = bytes.get(i) == Some(&b'$');
    let mut j = i + 1 + usize::from(interp);
    let (mut depth, mut hole_start) = (0usize, 0usize);
    while let Some(&b) = bytes.get(j) {
        if depth > 0 {
            if is_string_start(bytes, j) {
                j = string_end(bytes, j, &mut Vec::new());
                continue;
            }
            if b == b'{' {
                depth += 1;
            } else if b == b'}' {
                depth -= 1;
                if depth == 0 {
                    holes.push((hole_start, j));
                }
            }
        } else if b == b'"' {
            if bytes.get(j + 1) != Some(&b'"') {
                return j + 1;
            }
            j += 1;
        } else if interp && b == b'{' {
            if bytes.get(j + 1) == Some(&b'{') {
                j += 1;
            } else {
                depth = 1;
                hole_start = j + 1;
            }
        }
        j += 1;
    }
    bytes.len()
}

fn tokenize_stmt(seg: &str, base_byte: usize) -> Vec<Tok> {
    let mut toks = Vec::new();
    let bytes = seg.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // String literal (or interpolated `$"..."`)
        if is_string_start(bytes, i) {
            let start = i;
            i = string_end(bytes, i, &mut Vec::new());
            toks.push(Tok {
                kind: TokKind::String,
                text: seg[start..i].to_string(),
                byte: base_byte + start,
            });
            continue;
        }
        // Bracketed identifier `[Keyword]`
        if b == b'[' {
            let start = i;
            i += 1;
            let inner_start = i;
            while i < bytes.len() && bytes[i] != b']' {
                i += 1;
            }
            let ident = &seg[inner_start..i];
            if i < bytes.len() {
                i += 1;
            }
            if !ident.is_empty() {
                toks.push(Tok {
                    kind: TokKind::Ident,
                    text: ident.to_string(),
                    byte: base_byte + start,
                });
            }
            continue;
        }
        // Number literal
        if b.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'.' || bytes[i] == b'_')
            {
                i += 1;
            }
            toks.push(Tok {
                kind: TokKind::Number,
                text: seg[start..i].to_string(),
                byte: base_byte + start,
            });
            continue;
        }
        // Identifier; VB names may hold any letter (`Uložit`, `Číslo`).
        if let Some(rest) = seg.get(i..)
            && rest.starts_with(|c: char| c.is_alphabetic() || c == '_')
        {
            let start = i;
            i += rest.find(|c: char| !is_ident(c)).unwrap_or(rest.len());
            let mut end = i;
            // Optional VB type suffix (`$`, `%`, `&`, `@`, `#`, `!`)
            if i < bytes.len() && matches!(bytes[i], b'$' | b'%' | b'&' | b'@' | b'#' | b'!') {
                i += 1;
                end = i;
            }
            toks.push(Tok {
                kind: TokKind::Ident,
                text: seg[start..end].to_string(),
                byte: base_byte + start,
            });
            continue;
        }
        // Any other non-ASCII char (`“`, NBSP): one token, never a split byte.
        if !b.is_ascii() {
            let start = i;
            if let Some(ch) = seg[start..].chars().next() {
                i += ch.len_utf8();
                toks.push(Tok {
                    kind: TokKind::Ident,
                    text: ch.to_string(),
                    byte: base_byte + start,
                });
                continue;
            }
        }
        // `o?.Save` reads the member `o.Save` does.
        if b == b'?' && bytes.get(i + 1) == Some(&b'.') {
            i += 1;
            continue;
        }
        // Punctuation
        toks.push(Tok {
            kind: TokKind::Punct,
            text: seg[i..i + 1].to_string(),
            byte: base_byte + i,
        });
        i += 1;
    }
    toks
}

fn is_kw(tok: &Tok, kw: &str) -> bool {
    tok.kind == TokKind::Ident && tok.text.eq_ignore_ascii_case(kw)
}

fn is_punct(tok: &Tok, p: &str) -> bool {
    tok.kind == TokKind::Punct && tok.text == p
}

fn skip_leading_attributes(toks: &[Tok]) -> usize {
    let mut i = 0usize;
    while i < toks.len() && is_punct(&toks[i], "<") {
        let mut depth = 1i32;
        i += 1;
        while i < toks.len() && depth > 0 {
            if is_punct(&toks[i], "<") {
                depth += 1;
            } else if is_punct(&toks[i], ">") {
                depth -= 1;
            }
            i += 1;
        }
    }
    i
}

fn is_modifier(s: &str) -> bool {
    matches!(
        s.to_ascii_lowercase().as_str(),
        "public"
            | "private"
            | "friend"
            | "protected"
            | "partial"
            | "mustinherit"
            | "notinheritable"
            | "shared"
            | "shadows"
            | "overridable"
            | "overrides"
            | "mustoverride"
            | "notoverridable"
            | "overloads"
            | "readonly"
            | "writeonly"
            | "default"
            | "withevents"
            | "async"
            | "iterator"
            | "widening"
            | "narrowing"
            | "custom"
            | "static"
            | "dim"
            | "const"
    )
}

fn extract_statements(line_starts: &[usize], stmts: &[LogicalStmt], facts: &mut FileFacts) {
    let mut type_stack: Vec<TypeFrame> = Vec::new();
    // `<Extension()>` on its own line applies to the next member.
    let mut pending_extension = false;
    let mut sym_stack: Vec<SymFrame> = Vec::new();
    let mut with_stack: Vec<ReceiverExpr> = Vec::new();
    // The `Custom Event` whose accessors are being read: its index among the type's fields.
    let mut open_event: Option<usize> = None;
    let mut namespaces: Vec<String> = Vec::new();

    for (n, stmt) in stmts.iter().enumerate() {
        let toks = &stmt.tokens;
        if toks.is_empty() {
            continue;
        }
        let start_line = byte_to_line(line_starts, stmt.start_byte);
        let end_line = byte_to_line(line_starts, stmt.end_byte.max(stmt.start_byte));

        // 1. Handle `End <Block>`
        if is_kw(&toks[0], "End") && toks.len() >= 2 {
            let second = toks[1].text.to_ascii_lowercase();
            match second.as_str() {
                "sub" | "function" | "property" | "operator" => {
                    close_matching_sym(&mut sym_stack, &second, end_line, stmt.end_byte, facts);
                    continue;
                }
                "class" | "interface" | "structure" | "module" | "enum" => {
                    close_matching_type(&mut type_stack, &second, end_line, stmt.end_byte, facts);
                    continue;
                }
                "namespace" => {
                    namespaces.pop();
                    continue;
                }
                "event" => {
                    if let Some(tf) = type_stack.last()
                        && let Some(at) = open_event.take()
                        && let Some(f) = facts.types[tf.type_idx].fields.get_mut(at)
                    {
                        f.span.end_line = end_line;
                        f.span.end_byte = stmt.end_byte;
                    }
                    continue;
                }
                "with" => {
                    let _ = with_stack.pop();
                    continue;
                }
                _ => continue,
            }
        }

        // 2. Skip leading attributes `<Attr(...)>` and collect modifiers
        let mut idx = skip_leading_attributes(toks);
        let has_ext = toks
            .get(..idx)
            .is_some_and(|a| a.iter().any(|t| t.text.eq_ignore_ascii_case("Extension")));
        if idx >= toks.len() {
            pending_extension |= has_ext;
            continue;
        }
        let is_extension = std::mem::take(&mut pending_extension) || has_ext;

        // `Imports ...`
        if is_kw(&toks[idx], "Imports") {
            extract_imports(&toks[idx + 1..], facts);
            continue;
        }

        // `Inherits ...` / `Implements ...` (type-level supertypes, when not inside a method body)
        if is_kw(&toks[idx], "Inherits") || is_kw(&toks[idx], "Implements") {
            if let Some(tf) = type_stack.last()
                && sym_stack.is_empty()
            {
                let sups = parse_type_list(&toks[idx + 1..]);
                for sup in sups {
                    if !sup.is_empty() && !facts.types[tf.type_idx].supertypes.contains(&sup) {
                        facts.types[tf.type_idx].supertypes.push(sup);
                    }
                }
            }
            continue;
        }

        if is_kw(&toks[idx], "Namespace") {
            namespaces.push(join_dotted_idents(&toks[idx + 1..]));
            continue;
        }
        if is_kw(&toks[idx], "Option") {
            continue;
        }

        // Every line of an `Enum` is a member: `Alpha`, `Beta = 2`.
        if let Some(tf) = type_stack.last().filter(|t| t.kind_kw == "enum") {
            let td = &mut facts.types[tf.type_idx];
            extract_field_decls(&toks[idx..], start_line, end_line, stmt, td);
            if let Some(member) = td.fields.last_mut() {
                member.type_ref = Some(TypeRef::from_raw(&tf.name));
            }
            continue;
        }

        let mod_start = idx;
        let mut has_must_override = false;
        let mut has_dim_or_const = false;
        while idx < toks.len() && toks[idx].kind == TokKind::Ident && is_modifier(&toks[idx].text) {
            if toks[idx].text.eq_ignore_ascii_case("MustOverride") {
                has_must_override = true;
            }
            if toks[idx].text.eq_ignore_ascii_case("Dim")
                || toks[idx].text.eq_ignore_ascii_case("Const")
            {
                has_dim_or_const = true;
            }
            idx += 1;
        }
        if idx >= toks.len() {
            continue;
        }

        let is_declare = is_kw(&toks[idx], "Declare");
        if is_declare && idx + 1 < toks.len() {
            idx += 1;
        }

        let kw_lower = toks[idx].text.to_ascii_lowercase();

        // `Event Fired(ok As Boolean)`, `Event Fired As Handler`: a member, as in C#.
        if kw_lower == "event" {
            if let Some(tf) = type_stack.last() {
                let td = &mut facts.types[tf.type_idx];
                let custom = toks[mod_start..idx].iter().any(|t| is_kw(t, "Custom"));
                open_event = custom.then_some(td.fields.len());
                extract_field_decls(&toks[idx + 1..], start_line, end_line, stmt, td);
            }
            continue;
        }
        // `Delegate Function Pick(o As Order) As Boolean`.
        if kw_lower == "delegate" {
            if let Some(name_tok) = toks.get(idx + 2)
                && name_tok.kind == TokKind::Ident
            {
                facts.types.push(TypeDef {
                    name: name_tok.text.clone(),
                    kind: TypeKind::TypeAlias,
                    supertypes: Vec::new(),
                    fields: Vec::new(),
                    span: Span {
                        start_line,
                        end_line,
                        start_byte: stmt.start_byte,
                        end_byte: stmt.end_byte,
                    },
                    schema: (!namespaces.is_empty()).then(|| namespaces.join(".")),
                });
            }
            continue;
        }

        // 3. Type declarations (`Class`, `Interface`, `Structure`, `Module`, `Enum`)
        if toks[idx].kind == TokKind::Ident
            && matches!(
                kw_lower.as_str(),
                "class" | "interface" | "structure" | "module" | "enum"
            )
            && !is_end_or_exit(toks, mod_start)
            && let Some(name_tok) = toks.get(idx + 1)
            && name_tok.kind == TokKind::Ident
        {
            let type_kind = match kw_lower.as_str() {
                "interface" => TypeKind::Interface,
                "structure" => TypeKind::Struct,
                "enum" => TypeKind::Enum,
                _ => TypeKind::Class,
            };
            let kind_kw = match kw_lower.as_str() {
                "interface" => "interface",
                "structure" => "structure",
                "module" => "module",
                "enum" => "enum",
                _ => "class",
            };
            let type_name = name_tok.text.clone();
            let type_idx = facts.types.len();
            facts.types.push(TypeDef {
                name: type_name.clone(),
                kind: type_kind,
                supertypes: Vec::new(),
                fields: Vec::new(),
                span: Span {
                    start_line,
                    end_line,
                    start_byte: stmt.start_byte,
                    end_byte: stmt.end_byte,
                },
                schema: (!namespaces.is_empty()).then(|| namespaces.join(".")),
            });
            type_stack.push(TypeFrame {
                type_idx,
                kind_kw,
                name: type_name,
            });
            continue;
        }

        // 4. Method / Function / Property / Operator declarations
        if toks[idx].kind == TokKind::Ident
            && matches!(
                kw_lower.as_str(),
                "sub" | "function" | "property" | "operator"
            )
            && !is_kw_following_exit_or_delegate(toks, idx)
            && let Some(name_tok) = toks.get(idx + 1)
            && name_tok.kind == TokKind::Ident
        {
            let kind_kw = match kw_lower.as_str() {
                "function" => "function",
                "property" => "property",
                "operator" => "operator",
                _ => "sub",
            };
            let is_ctor = kind_kw == "sub" && name_tok.text.eq_ignore_ascii_case("New");
            let in_interface = type_stack.last().is_some_and(|t| t.kind_kw == "interface");
            // An auto-property has no body: no `Get` or `Set` comes next.
            let is_auto = kind_kw == "property"
                && !(stmts[n + 1..].iter())
                    .map(|next| &next.tokens[skip_leading_attributes(&next.tokens)..])
                    .find(|toks| !toks.is_empty())
                    .and_then(|toks| toks.iter().find(|t| !is_modifier(&t.text)))
                    .is_some_and(is_accessor);
            let cur_type = type_stack.last().map(|t| t.name.clone());
            let (params, after_params) = parse_member_params(toks, idx + 2);
            let return_type = parse_as_type_after(toks, after_params).map(|(tr, _)| tr);

            if kind_kw == "property"
                && let Some(tf) = type_stack.last()
            {
                facts.types[tf.type_idx].fields.push(FieldDef {
                    init: None,
                    name: name_tok.text.clone(),
                    type_ref: return_type.clone(),
                    span: Span {
                        start_line,
                        end_line,
                        start_byte: stmt.start_byte,
                        end_byte: stmt.end_byte,
                    },
                });
            }

            // Read and written like a field; one with parameters is called: `Item(0)`.
            let is_member = kind_kw == "property" && params.is_empty();

            let sym_kind = if is_ctor {
                SymbolKind::Constructor
            } else if is_member {
                SymbolKind::Variable
            } else if cur_type.is_some() {
                SymbolKind::Method
            } else {
                SymbolKind::Function
            };

            // A module `<Extension()>` method extends its first parameter's type, like C# `this`.
            let (owner_type, trait_name) = match (
                is_extension && type_stack.last().is_some_and(|t| t.kind_kw == "module"),
                params.first().and_then(|p| p.type_ref.as_ref()),
            ) {
                (true, Some(t)) => (Some(t.base.clone()), cur_type),
                _ => (cur_type, None),
            };
            let sym_idx = facts.symbols.len();
            facts.symbols.push(SymbolDef {
                name: name_tok.text.clone(),
                owner_type,
                trait_name,
                kind: sym_kind,
                params,
                return_type,
                signature: compact_raw(&stmt.raw),
                span: Span {
                    start_line,
                    end_line,
                    start_byte: stmt.start_byte,
                    end_byte: stmt.end_byte,
                },
                locals: Vec::new(),
                decl: module_member(&type_stack, &toks[mod_start..idx], false),
            });

            if !in_interface && !has_must_override && !is_declare && !is_auto {
                sym_stack.push(SymFrame { sym_idx, kind_kw });
            }
            continue;
        }

        // The accessor headers of a `Property`.
        if let Some(top) = sym_stack.last().filter(|top| top.kind_kw == "property")
            && is_accessor(&toks[idx])
        {
            if is_kw(&toks[idx], "Set") {
                let sym = &mut facts.symbols[top.sym_idx];
                let ty = sym.return_type.clone();
                let written = parse_member_params(toks, idx + 1).0;
                let name = written.into_iter().next().map(|p| p.name);
                sym.locals.push(LocalBinding {
                    name: name.unwrap_or_else(|| "Value".to_string()),
                    decl_byte: toks[idx].byte,
                    scope_span: sym.span,
                    source: ty.map_or(TypeSource::Opaque, TypeSource::Explicit),
                });
            }
            continue;
        }

        let cur_sym = sym_stack.last().map(|s| s.sym_idx);
        let cur_type = type_stack.last().map(|t| t.name.as_str());

        // 5. Class/Structure/Module fields (when outside methods)
        if cur_sym.is_none()
            && let Some(tf) = type_stack.last()
            && idx > mod_start
            && !stmt.in_lambda
            && open_event.is_none()
            && toks[idx].kind == TokKind::Ident
            && !is_control_or_block_kw(&toks[idx].text)
        {
            extract_field_decls(
                &toks[idx..],
                start_line,
                end_line,
                stmt,
                &mut facts.types[tf.type_idx],
            );
            // Read by its bare name anywhere, so a symbol too, as other languages' globals.
            if tf.kind_kw == "module"
                && let Some(f) = facts.types[tf.type_idx].fields.last()
            {
                facts.symbols.push(SymbolDef {
                    name: f.name.clone(),
                    owner_type: Some(tf.name.clone()),
                    trait_name: None,
                    kind: SymbolKind::Variable,
                    params: Vec::new(),
                    return_type: f.type_ref.clone(),
                    signature: compact_raw(&stmt.raw),
                    span: f.span,
                    locals: Vec::new(),
                    decl: module_member(&type_stack, &toks[mod_start..idx], true),
                });
            }
            continue;
        }

        // 6. Local variable bindings inside methods (`Dim`, `Const`, `Static`, `Using`, `For Each`, `Catch`)
        if let Some(sym_idx) = cur_sym {
            if has_dim_or_const || is_kw(&toks[idx], "Using") {
                if is_kw(&toks[idx], "Using") {
                    idx += 1;
                }
                extract_local_decls(&toks[idx.min(toks.len())..], sym_idx, facts);
            } else if is_kw(&toks[idx], "For") || is_kw(&toks[idx], "Catch") {
                let each = toks.get(idx + 1).is_some_and(|t| is_kw(t, "Each"));
                let var = idx + 1 + usize::from(each);
                if let Some(var_tok) = toks.get(var)
                    && var_tok.kind == TokKind::Ident
                {
                    let source = if let Some((tr, _)) = parse_as_type_after(toks, var + 1) {
                        TypeSource::Explicit(tr)
                    } else if each
                        && toks.get(var + 1).is_some_and(|t| is_kw(t, "In"))
                        && let Some(recv) = parse_expr_receiver(&toks[var + 2..], None)
                    {
                        // Untyped `For Each x In items`: `x` is an element of `items`.
                        TypeSource::ElementOf(recv)
                    } else {
                        TypeSource::Opaque
                    };
                    // `For i = 0 To 9` may run a variable declared before.
                    let sym = &mut facts.symbols[sym_idx];
                    if !matches!(source, TypeSource::Opaque) || !is_local(sym, &var_tok.text) {
                        sym.locals.push(LocalBinding {
                            name: var_tok.text.clone(),
                            decl_byte: var_tok.byte,
                            scope_span: sym.span,
                            source,
                        });
                    }
                }
            }
        }

        // `Sub(z As Order) ...` / `Function(z As Order) ...` lambdas bind typed parameters.
        if let Some(sym_idx) = cur_sym {
            for (i, t) in toks.iter().enumerate() {
                if (is_kw(t, "Function") || is_kw(t, "Sub"))
                    && toks.get(i + 1).is_some_and(|n| is_punct(n, "("))
                {
                    let scope_span = facts.symbols[sym_idx].span;
                    // `items.Select(Function(x) x.Touch())`: an untyped parameter is an element
                    // of the receiver; only a plain dotted receiver (`items`, `Me.items`).
                    let element_of = i
                        .checked_sub(4)
                        .filter(|_| {
                            is_punct(&toks[i - 1], "(")
                                && toks[i - 2].kind == TokKind::Ident
                                && is_punct(&toks[i - 3], ".")
                        })
                        .and_then(|end| {
                            let mut start = end;
                            while start >= 2
                                && is_punct(&toks[start - 1], ".")
                                && toks[start - 2].kind == TokKind::Ident
                            {
                                start -= 2;
                            }
                            let method = toks[i - 2].text.as_str();
                            ELEMENT_LAMBDA_METHODS
                                .iter()
                                .any(|m| m.eq_ignore_ascii_case(method))
                                .then(|| parse_expr_receiver(&toks[start..=end], None))?
                        });
                    for p in parse_member_params(toks, i + 1).0 {
                        if p.type_ref.is_none()
                            && let Some(recv) = &element_of
                        {
                            facts.symbols[sym_idx].locals.push(LocalBinding {
                                name: p.name,
                                decl_byte: t.byte,
                                scope_span,
                                source: TypeSource::ElementOf(recv.clone()),
                            });
                            continue;
                        }
                        facts.symbols[sym_idx].locals.push(LocalBinding {
                            name: p.name,
                            decl_byte: t.byte,
                            scope_span,
                            source: (p.type_ref).map_or(TypeSource::Opaque, TypeSource::Explicit),
                        });
                    }
                }
                // `From x In xs`, `Join y As Order In ys`, `Let z = ..`: the query's names.
                let name = if is_kw(t, "Let") {
                    toks.get(i + 1)
                } else if is_kw(t, "In") {
                    let typed = i >= 3 && is_kw(&toks[i - 2], "As");
                    let at = i.checked_sub(if typed { 3 } else { 1 });
                    // `For Each x In xs` is bound above, with its type.
                    at.filter(|&at| at > 0 && !is_kw(&toks[at - 1], "Each"))
                        .map(|at| &toks[at])
                } else {
                    None
                };
                if let Some(name) = name.filter(|t| t.kind == TokKind::Ident) {
                    let sym = &mut facts.symbols[sym_idx];
                    sym.locals.push(LocalBinding {
                        name: name.text.clone(),
                        decl_byte: name.byte,
                        scope_span: sym.span,
                        source: TypeSource::Opaque,
                    });
                }
            }
        }

        // 7. `With <expr>` blocks
        if is_kw(&toks[idx], "With") {
            let expr_toks = &toks[idx + 1..];
            if let Some(recv) = parse_expr_receiver(expr_toks, with_stack.last()) {
                with_stack.push(recv);
            } else {
                with_stack.push(ReceiverExpr::Unknown);
            }
            extract_calls_from_tokens(
                expr_toks,
                line_starts,
                cur_type,
                cur_sym,
                with_stack.get(with_stack.len().saturating_sub(2)),
                facts,
            );
            continue;
        }

        // 8. Extract call sites from executable statements (including RHS of Dim/Return/If/etc.)
        if cur_sym.is_some() || stmt.in_lambda || open_event.is_some() || !has_dim_or_const {
            // `Dim x = F()`, `Dim x As New T(F()) With {.A = 1}`: the value, from the first of both.
            let value = |t: &Tok| is_punct(t, "=") || is_kw(t, "New");
            let scan_slice = if has_dim_or_const {
                let from = toks[idx..].iter().position(value);
                from.map_or(&[][..], |at| &toks[idx + at..])
            } else {
                toks
            };
            extract_calls_from_tokens(
                scan_slice,
                line_starts,
                cur_type,
                cur_sym,
                with_stack.last(),
                facts,
            );
        }
    }
}

/// Marks a member of a `Module`, which code anywhere names without the module, unless it is
/// private: a field with no access modifier is.
fn module_member(types: &[TypeFrame], written: &[Tok], field: bool) -> Decl {
    let has = |k: &str| written.iter().any(|t| is_kw(t, k));
    let open = ["Public", "Friend", "Protected"].into_iter().any(has);
    let modifiers = match types.last().is_some_and(|t| t.kind_kw == "module") {
        true if has("Private") || field && !open => MOD_MODULE_MEMBER | MOD_PRIVATE,
        true => MOD_MODULE_MEMBER,
        false => 0,
    };
    Decl {
        modifiers,
        ..Decl::default()
    }
}

fn is_accessor(tok: &Tok) -> bool {
    is_kw(tok, "Get") || is_kw(tok, "Set")
}

fn is_end_or_exit(toks: &[Tok], idx: usize) -> bool {
    idx > 0 && (is_kw(&toks[idx - 1], "End") || is_kw(&toks[idx - 1], "Exit"))
}

fn is_kw_following_exit_or_delegate(toks: &[Tok], idx: usize) -> bool {
    idx > 0
        && (is_kw(&toks[idx - 1], "Exit")
            || is_kw(&toks[idx - 1], "Delegate")
            || is_kw(&toks[idx - 1], "AddressOf"))
}

fn is_control_or_block_kw(s: &str) -> bool {
    matches!(
        s.to_ascii_lowercase().as_str(),
        "if" | "else"
            | "elseif"
            | "select"
            | "case"
            | "for"
            | "next"
            | "do"
            | "loop"
            | "while"
            | "try"
            | "catch"
            | "finally"
            | "with"
            | "using"
            | "return"
            | "throw"
            | "synclock"
            | "raiseevent"
            | "addhandler"
            | "removehandler"
    )
}

fn close_matching_sym(
    stack: &mut Vec<SymFrame>,
    kind_kw: &str,
    end_line: usize,
    end_byte: usize,
    facts: &mut FileFacts,
) {
    let Some(pos) = stack.iter().rposition(|f| f.kind_kw == kind_kw) else {
        return;
    };
    while stack.len() > pos {
        if let Some(frame) = stack.pop() {
            finalize_sym(frame.sym_idx, end_line, end_byte, facts);
        }
    }
}

fn finalize_sym(sym_idx: usize, end_line: usize, end_byte: usize, facts: &mut FileFacts) {
    if let Some(sym) = facts.symbols.get_mut(sym_idx) {
        sym.span.end_line = end_line.max(sym.span.start_line);
        sym.span.end_byte = end_byte.max(sym.span.start_byte);
        let full_span = sym.span;
        for loc in &mut sym.locals {
            loc.scope_span = full_span;
        }
    }
}

fn close_matching_type(
    stack: &mut Vec<TypeFrame>,
    kind_kw: &str,
    end_line: usize,
    end_byte: usize,
    facts: &mut FileFacts,
) {
    let Some(pos) = stack.iter().rposition(|f| f.kind_kw == kind_kw) else {
        return;
    };
    while stack.len() > pos {
        if let Some(frame) = stack.pop()
            && let Some(td) = facts.types.get_mut(frame.type_idx)
        {
            td.span.end_line = end_line.max(td.span.start_line);
            td.span.end_byte = end_byte.max(td.span.start_byte);
        }
    }
}

fn compact_raw(raw: &str) -> String {
    let collapsed: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed.len() > 140 {
        let mut s: String = collapsed.chars().take(137).collect();
        s.push_str("...");
        s
    } else {
        collapsed
    }
}

fn extract_imports(toks: &[Tok], facts: &mut FileFacts) {
    // Split on top-level `,` (outside `(...)`)
    let mut start = 0usize;
    let mut depth = 0i32;
    for i in 0..=toks.len() {
        let at_split = i == toks.len() || (depth == 0 && is_punct(&toks[i], ","));
        if i < toks.len() {
            if is_punct(&toks[i], "(") {
                depth += 1;
            } else if is_punct(&toks[i], ")") {
                depth = (depth - 1).max(0);
            }
        }
        if at_split {
            let slice = &toks[start..i];
            if slice.len() >= 3 && slice[0].kind == TokKind::Ident && is_punct(&slice[1], "=") {
                let alias = slice[0].text.clone();
                let path = join_dotted_idents(&slice[2..]);
                let orig = normalize_type_name(&path);
                if !orig.is_empty() {
                    facts.imports.push(Import {
                        local_name: alias,
                        original_name: orig,
                        module_path: path,
                    });
                }
            } else if !slice.is_empty() {
                let path = join_dotted_idents(slice);
                let orig = normalize_type_name(&path);
                if !orig.is_empty() {
                    facts.imports.push(Import {
                        local_name: orig.clone(),
                        original_name: orig,
                        module_path: path,
                    });
                }
            }
            start = i + 1;
        }
    }
}

fn join_dotted_idents(toks: &[Tok]) -> String {
    let mut out = String::new();
    for t in toks {
        if t.kind == TokKind::Ident || is_punct(t, ".") {
            out.push_str(&t.text);
        } else {
            break;
        }
    }
    out
}

fn parse_type_list(toks: &[Tok]) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < toks.len() {
        if let Some((tr, next)) = read_vb_type(toks, i) {
            let norm = normalize_type_name(&tr.raw);
            if !norm.is_empty() {
                out.push(norm);
            }
            i = next;
            if i < toks.len() && is_punct(&toks[i], ",") {
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    out
}

fn parse_member_params(toks: &[Tok], mut idx: usize) -> (Vec<ParamDef>, usize) {
    // Skip optional generic parameter list `(Of T, U)` before `(...)`
    if idx < toks.len()
        && is_punct(&toks[idx], "(")
        && toks.get(idx + 1).is_some_and(|t| is_kw(t, "Of"))
    {
        idx = find_matching_paren(toks, idx).map_or(idx + 1, |c| c + 1);
    }

    if idx >= toks.len() || !is_punct(&toks[idx], "(") {
        return (Vec::new(), idx);
    }
    let Some(close) = find_matching_paren(toks, idx) else {
        return (Vec::new(), idx);
    };
    let inner = &toks[idx + 1..close];
    let mut params = Vec::new();
    let mut p_start = 0usize;
    let mut depth = 0i32;
    // `<A("F"), B("x, y")> dir As String`: a comma between attributes parts no parameters.
    let mut attrs_end = skip_leading_attributes(inner);

    for i in 0..=inner.len() {
        let at_split =
            i == inner.len() || (depth == 0 && i >= attrs_end && is_punct(&inner[i], ","));
        if i < inner.len() {
            if is_punct(&inner[i], "(") {
                depth += 1;
            } else if is_punct(&inner[i], ")") {
                depth = (depth - 1).max(0);
            }
        }
        if at_split {
            let seg = &inner[p_start..i];
            if !seg.is_empty()
                && let Some(param) = parse_single_param(seg)
            {
                params.push(param);
            }
            p_start = i + 1;
            attrs_end = p_start + inner.get(p_start..).map_or(0, skip_leading_attributes);
        }
    }

    (params, close + 1)
}

fn parse_single_param(seg: &[Tok]) -> Option<ParamDef> {
    let mut i = skip_leading_attributes(seg);
    let (mut is_variadic, mut is_optional) = (false, false);
    while i < seg.len() && seg[i].kind == TokKind::Ident {
        let lower = seg[i].text.to_ascii_lowercase();
        if lower == "paramarray" {
            is_variadic = true;
            i += 1;
        } else if matches!(lower.as_str(), "byval" | "byref" | "optional") {
            is_optional |= lower == "optional";
            i += 1;
        } else {
            break;
        }
    }
    let name_tok = seg.get(i)?;
    if name_tok.kind != TokKind::Ident {
        return None;
    }
    let name = name_tok.text.clone();
    let mut j = i + 1;
    // Skip optional array suffix `()` on parameter name
    if seg.get(j).is_some_and(|t| is_punct(t, "("))
        && let Some(close) = find_matching_paren(seg, j)
    {
        j = close + 1;
    }
    let type_ref = parse_as_type_after(seg, j).map(|(tr, _)| tr);
    Some(ParamDef {
        mode: "",
        name,
        type_ref,
        is_variadic,
        is_optional,
    })
}

fn parse_as_type_after(toks: &[Tok], mut idx: usize) -> Option<(TypeRef, usize)> {
    while idx < toks.len() {
        if is_kw(&toks[idx], "As") {
            let mut t_idx = idx + 1;
            if toks.get(t_idx).is_some_and(|t| is_kw(t, "New")) {
                t_idx += 1;
            }
            return read_vb_type(toks, t_idx);
        }
        if is_punct(&toks[idx], "=")
            || is_kw(&toks[idx], "Implements")
            || is_kw(&toks[idx], "Handles")
        {
            break;
        }
        idx += 1;
    }
    None
}

fn read_vb_type(toks: &[Tok], start: usize) -> Option<(TypeRef, usize)> {
    let mut i = start;
    if i >= toks.len() || toks[i].kind != TokKind::Ident {
        return None;
    }
    let mut raw = String::new();
    while i < toks.len() {
        if toks[i].kind == TokKind::Ident {
            raw.push_str(&toks[i].text);
            i += 1;
            if i < toks.len() && is_punct(&toks[i], ".") {
                raw.push('.');
                i += 1;
                continue;
            }
            // Generic arguments `(Of ...)`
            if i < toks.len()
                && is_punct(&toks[i], "(")
                && toks.get(i + 1).is_some_and(|t| is_kw(t, "Of"))
                && let Some(close) = find_matching_paren(toks, i)
            {
                let mut inner_str = String::new();
                for t in &toks[i + 2..close] {
                    if !inner_str.is_empty() && !is_punct(t, ".") && !is_punct(t, ",") {
                        inner_str.push(' ');
                    }
                    inner_str.push_str(&t.text);
                }
                let converted = convert_of_generics(&inner_str);
                raw.push('<');
                raw.push_str(converted.trim());
                raw.push('>');
                i = close + 1;
            }
            // Nullable `?` or array `()`
            if i < toks.len() && is_punct(&toks[i], "?") {
                raw.push('?');
                i += 1;
            }
            if i + 1 < toks.len() && is_punct(&toks[i], "(") && is_punct(&toks[i + 1], ")") {
                raw.push_str("[]");
                i += 2;
            }
            break;
        } else {
            break;
        }
    }
    if raw.is_empty() {
        None
    } else {
        Some((TypeRef::from_raw(&raw), i))
    }
}

fn convert_of_generics(s: &str) -> String {
    s.replace("(Of ", "<")
        .replace("(of ", "<")
        .replace("(OF ", "<")
        .replace(')', ">")
}

fn find_matching_paren(toks: &[Tok], open_idx: usize) -> Option<usize> {
    if !is_punct(toks.get(open_idx)?, "(") {
        return None;
    }
    let mut depth = 0i32;
    for (idx, t) in toks.iter().enumerate().skip(open_idx) {
        if is_punct(t, "(") {
            depth += 1;
        } else if is_punct(t, ")") {
            depth -= 1;
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn extract_field_decls(
    toks: &[Tok],
    start_line: usize,
    end_line: usize,
    stmt: &LogicalStmt,
    td: &mut TypeDef,
) {
    // Handle `FieldName As [New] Type` or `FieldName = New Type(...)`
    let Some(name_tok) = toks.first() else {
        return;
    };
    if name_tok.kind != TokKind::Ident {
        return;
    }
    let mut j = 1usize;
    if toks.get(j).is_some_and(|t| is_punct(t, "("))
        && let Some(close) = find_matching_paren(toks, j)
    {
        j = close + 1;
    }
    let type_ref = if let Some((tr, _)) = parse_as_type_after(toks, j) {
        Some(tr)
    } else if let Some(eq_pos) = toks[j..].iter().position(|t| is_punct(t, "=")) {
        match infer_rhs_source(&toks[j + eq_pos + 1..]) {
            Some(TypeSource::Constructed(t)) => Some(TypeRef::from_raw(&t)),
            Some(TypeSource::Explicit(tr)) => Some(tr),
            _ => None,
        }
    } else {
        None
    };
    td.fields.push(FieldDef {
        init: None,
        name: name_tok.text.clone(),
        type_ref,
        span: Span {
            start_line,
            end_line,
            start_byte: stmt.start_byte,
            end_byte: stmt.end_byte,
        },
    });
}

/// `Dim a, b As Order, c = New Cart`: each name with its type, `Opaque` where none is known.
fn extract_local_decls(toks: &[Tok], sym_idx: usize, facts: &mut FileFacts) {
    let decls = split_commas(toks);
    for (n, decl) in decls.iter().enumerate() {
        let Some(name_tok) = decl.first().filter(|t| t.kind == TokKind::Ident) else {
            continue;
        };
        let mut j = 1usize;
        if decl.get(j).is_some_and(|t| is_punct(t, "("))
            && let Some(close) = find_matching_paren(decl, j)
        {
            j = close + 1;
        }
        // `a` of `a, b As Order` has the type of the next name that writes one.
        let typed = (decls[n..].iter())
            .find(|d| d.iter().any(|t| is_kw(t, "As") || is_punct(t, "=")))
            .and_then(|d| parse_as_type_after(d, 1));
        let source = if let Some((tr, _)) = typed {
            TypeSource::Explicit(tr)
        } else {
            (decl[j..].iter().position(|t| is_punct(t, "=")))
                .and_then(|eq| infer_rhs_source(&decl[j + eq + 1..]))
                .unwrap_or(TypeSource::Opaque)
        };
        let sym = &mut facts.symbols[sym_idx];
        sym.locals.push(LocalBinding {
            name: name_tok.text.clone(),
            decl_byte: name_tok.byte,
            scope_span: sym.span,
            source,
        });
    }
}

fn split_commas(toks: &[Tok]) -> Vec<&[Tok]> {
    let mut depth = 0i32;
    toks.split(|t| {
        depth += i32::from(is_punct(t, "(") || is_punct(t, "{"));
        depth -= i32::from(is_punct(t, ")") || is_punct(t, "}"));
        depth == 0 && is_punct(t, ",")
    })
    .collect()
}

/// Whether the method declares `name` as a local or parameter, or is the function `name`, whose
/// bare name is its result inside it.
fn is_local(sym: &SymbolDef, name: &str) -> bool {
    (sym.locals.iter().map(|l| &l.name))
        .chain(sym.params.iter().map(|p| &p.name))
        .any(|n| n.eq_ignore_ascii_case(name))
        || sym.return_type.is_some() && sym.name.eq_ignore_ascii_case(name)
}

fn infer_rhs_source(rhs: &[Tok]) -> Option<TypeSource> {
    if rhs.is_empty() {
        return None;
    }
    let mut i = 0usize;
    if is_kw(&rhs[i], "Await") {
        i += 1;
    }
    let slice = &rhs[i..];
    let first = slice.first()?;
    if is_kw(first, "New")
        && let Some((tr, _)) = read_vb_type(slice, 1)
    {
        return Some(TypeSource::Constructed(tr.effective_type().to_string()));
    }
    if slice.len() == 1 {
        return match first.kind {
            TokKind::String => Some(TypeSource::Literal(PrimitiveType::String)),
            TokKind::Number => {
                if first.text.contains('.') {
                    Some(TypeSource::Literal(PrimitiveType::Float))
                } else {
                    Some(TypeSource::Literal(PrimitiveType::Int))
                }
            }
            TokKind::Ident => {
                if first.text.eq_ignore_ascii_case("True")
                    || first.text.eq_ignore_ascii_case("False")
                {
                    Some(TypeSource::Literal(PrimitiveType::Bool))
                } else if first.text.eq_ignore_ascii_case("Nothing") {
                    Some(TypeSource::Literal(PrimitiveType::Null))
                } else {
                    Some(TypeSource::Alias(first.text.clone()))
                }
            }
            _ => None,
        };
    }
    // `DirectCast(o, Order)` / `CType(o, Order)` / `TryCast(o, Order)`: the second argument.
    if ["DirectCast", "CType", "TryCast"]
        .iter()
        .any(|k| is_kw(first, k))
        && slice.get(1).is_some_and(|t| is_punct(t, "("))
        && let Some(close) = find_matching_paren(slice, 1)
        && close + 1 == slice.len()
    {
        let mut depth = 0i32;
        let mut comma = None;
        for (i, t) in slice.iter().enumerate().take(close).skip(2) {
            if is_punct(t, "(") {
                depth += 1;
            } else if is_punct(t, ")") {
                depth -= 1;
            } else if depth == 0 && is_punct(t, ",") {
                comma = Some(i);
            }
        }
        if let Some(c) = comma
            && let Some((tr, _)) = read_vb_type(slice, c + 1)
        {
            return Some(TypeSource::Explicit(tr));
        }
    }
    // Check if `rhs` ends with a call `expr.Method(...)` or `Func(...)`
    if let Some(last_open) = find_trailing_call_open(slice)
        && last_open >= 1
    {
        let callee_tok = &slice[last_open - 1];
        if callee_tok.kind == TokKind::Ident {
            let arg_count = count_call_args(slice, last_open);
            let recv = if last_open >= 2 && is_punct(&slice[last_open - 2], ".") {
                parse_expr_receiver(&slice[..last_open - 2], None)
            } else {
                None
            };
            return Some(TypeSource::CallReturn {
                receiver: recv,
                method: callee_tok.text.clone(),
                arg_count,
            });
        }
    }
    None
}

fn find_trailing_call_open(toks: &[Tok]) -> Option<usize> {
    if !toks.last().is_some_and(|t| is_punct(t, ")")) {
        return None;
    }
    let mut depth = 0i32;
    for (idx, t) in toks.iter().enumerate().rev() {
        if is_punct(t, ")") {
            depth += 1;
        } else if is_punct(t, "(") {
            depth -= 1;
            if depth == 0 {
                return Some(idx);
            }
        }
    }
    None
}

fn count_call_args(toks: &[Tok], open_idx: usize) -> usize {
    let Some(close_idx) = find_matching_paren(toks, open_idx) else {
        return 0;
    };
    let inner = &toks[open_idx + 1..close_idx];
    if inner.is_empty() {
        return 0;
    }
    let mut count = 1usize;
    let mut depth = 0i32;
    for t in inner {
        if is_punct(t, "(") {
            depth += 1;
        } else if is_punct(t, ")") {
            depth = (depth - 1).max(0);
        } else if depth == 0 && is_punct(t, ",") {
            count += 1;
        }
    }
    count
}

fn parse_expr_receiver(toks: &[Tok], with_recv: Option<&ReceiverExpr>) -> Option<ReceiverExpr> {
    let Some(link) = receiver_link() else {
        return Some(ReceiverExpr::Unknown);
    };
    // Held until the receiver is built, so each peeled link counts toward the cap.
    let mut held = vec![link];
    if toks.is_empty() {
        return with_recv.cloned();
    }
    // Single ident
    if toks.len() == 1 && toks[0].kind == TokKind::Ident {
        let name = &toks[0].text;
        if name.eq_ignore_ascii_case("Me") {
            return Some(ReceiverExpr::This);
        }
        // `MyBase.M()`: resolved to the base class declaring `M`.
        return Some(ReceiverExpr::Ident(name.clone()));
    }
    // `New Type(...)`
    if is_kw(&toks[0], "New")
        && let Some((tr, _)) = read_vb_type(toks, 1)
    {
        return Some(ReceiverExpr::Constructed(tr.effective_type().to_string()));
    }
    // Chained call ending with `)`: its links peeled off the end in a loop, not by recursion, as
    // a fluent chain may run to thousands of links.
    let mut links = Vec::new();
    let mut rest = Some(toks);
    while let Some(part) = rest
        && let Some(open) = find_trailing_call_open(part)
        && open >= 1
        && part[open - 1].kind == TokKind::Ident
    {
        if !links.is_empty() && receiver_link().map(|l| held.push(l)).is_none() {
            return Some(ReceiverExpr::Unknown);
        }
        links.push((part[open - 1].text.clone(), count_call_args(part, open)));
        rest = (open >= 2 && is_punct(&part[open - 2], ".")).then(|| &part[..open - 2]);
    }
    if !links.is_empty() {
        let base = rest.and_then(|r| parse_expr_receiver(r, with_recv));
        return links
            .into_iter()
            .rev()
            .fold(base, |receiver, (method, arg_count)| {
                Some(ReceiverExpr::CallChain {
                    receiver: receiver.map(Arc::new),
                    method,
                    arg_count,
                })
            });
    }
    // Dotted chain `a.b.c` or `.field` inside With
    let mut parts = Vec::new();
    let mut i = 0usize;
    if is_punct(&toks[0], ".") {
        if let Some(ReceiverExpr::This) = with_recv {
            parts.push("this".to_string());
        } else if let Some(ReceiverExpr::Ident(id)) = with_recv {
            parts.push(id.clone());
        } else if let Some(ReceiverExpr::FieldChain(fc)) = with_recv {
            parts.extend(fc.iter().cloned());
        } else {
            return Some(ReceiverExpr::Unknown);
        }
        i = 1;
    }
    while i < toks.len() {
        if toks[i].kind == TokKind::Ident {
            let txt = &toks[i].text;
            if parts.is_empty()
                && (txt.eq_ignore_ascii_case("Me") || txt.eq_ignore_ascii_case("MyBase"))
            {
                parts.push("this".to_string());
            } else {
                parts.push(txt.clone());
            }
            i += 1;
            if i < toks.len() && is_punct(&toks[i], ".") {
                i += 1;
                continue;
            }
        }
        break;
    }
    if i == toks.len() && !parts.is_empty() {
        if parts.len() == 1 {
            if parts[0] == "this" {
                Some(ReceiverExpr::This)
            } else {
                Some(ReceiverExpr::Ident(parts.remove(0)))
            }
        } else {
            Some(ReceiverExpr::FieldChain(parts))
        }
    } else {
        None
    }
}

fn is_call_skip_kw(s: &str) -> bool {
    matches!(
        s.to_ascii_lowercase().as_str(),
        "if" | "elseif"
            | "while"
            | "for"
            | "return"
            | "throw"
            | "ctype"
            | "directcast"
            | "trycast"
            | "typeof"
            | "gettype"
            | "nameof"
            | "addressof"
            | "new"
            | "of"
            | "as"
            | "select"
            | "case"
            | "catch"
            | "using"
            | "with"
            | "synclock"
            | "dim"
            | "redim"
            | "and"
            | "or"
            | "andalso"
            | "orelse"
            | "not"
            | "xor"
            | "mod"
            | "is"
            | "isnot"
            | "like"
            | "in"
            | "to"
            | "step"
            | "get"
            | "set"
            | "addhandler"
            | "removehandler"
            | "raiseevent"
            | "call"
            | "await"
            | "function"
            | "sub"
    )
}

/// Whether the token at `i` is a keyword no expression ends with, so that a `.` after it starts a
/// member of the enclosing `With`. After a `.`, any word is a name.
fn is_keyword(toks: &[Tok], i: usize) -> bool {
    let s = &toks[i].text;
    toks[i].kind == TokKind::Ident
        && !(i > 0 && is_punct(&toks[i - 1], "."))
        && (is_call_skip_kw(s) || is_control_or_block_kw(s) || is_word_kw(s))
}

/// Other reserved words: neither modifiers nor those that open a block or an expression.
fn is_word_kw(s: &str) -> bool {
    [
        "Then",
        "Until",
        "End",
        "Exit",
        "Continue",
        "Error",
        "Resume",
        "On",
        "GoTo",
        "Stop",
        "Erase",
        "When",
        "Each",
        "Let",
        "Wend",
        "ByVal",
        "ByRef",
        "Handles",
        "Implements",
    ]
    .iter()
    .any(|k| k.eq_ignore_ascii_case(s))
}

/// Words that are operators only inside a query (`From x In xs Where .. Skip 2`).
fn is_query_kw(s: &str) -> bool {
    [
        "From",
        "Aggregate",
        "Where",
        "Order",
        "By",
        "Ascending",
        "Descending",
        "Group",
        "Join",
        "Into",
        "Equals",
        "Skip",
        "Take",
        "Distinct",
    ]
    .iter()
    .any(|k| k.eq_ignore_ascii_case(s))
}

fn extract_calls_from_tokens(
    toks: &[Tok],
    line_starts: &[usize],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    with_recv: Option<&ReceiverExpr>,
    facts: &mut FileFacts,
) {
    let mut i = 0usize;
    while i < toks.len() {
        // Interpolation holes in `$"..{expr}.."` are code.
        if toks[i].kind == TokKind::String && toks[i].text.starts_with('$') {
            let text = &toks[i].text;
            let mut holes = Vec::new();
            string_end(text.as_bytes(), 0, &mut holes);
            for (s, e) in holes {
                if let Some(hole) = text.get(s..e) {
                    let sub = tokenize_stmt(hole, toks[i].byte + s);
                    extract_calls_from_tokens(
                        &sub,
                        line_starts,
                        cur_type,
                        cur_sym,
                        with_recv,
                        facts,
                    );
                }
            }
            i += 1;
            continue;
        }
        // Handle `New TypeName(...)` for type-usage tracking (`ReceiverExpr::Constructed`)
        if is_kw(&toks[i], "New")
            && !(i > 0 && is_kw(&toks[i - 1], "As"))
            && let Some((tr, next)) = read_vb_type(toks, i + 1)
        {
            let tname = tr.effective_type().to_string();
            if !tname.is_empty() {
                let args = if toks.get(next).is_some_and(|t| is_punct(t, "("))
                    && let Some(close) = find_matching_paren(toks, next)
                {
                    parse_vb_args(&toks[next + 1..close])
                } else {
                    Vec::new()
                };
                facts.calls.push(CallSite {
                    type_args: Vec::new(),
                    ref_args: 0,
                    callee_name: "New".to_string(),
                    receiver: Some(ReceiverExpr::Constructed(tname)),
                    args,
                    enclosing_symbol: cur_sym,
                    enclosing_type: cur_type.map(str::to_string),
                    line: byte_to_line(line_starts, toks[i].byte),
                    byte_offset: toks[i].byte,
                });
            }
            i += 1;
            continue;
        }

        // Look for `<Ident> (` or `<Ident> (Of ...)(`
        if toks[i].kind == TokKind::Ident && !is_call_skip_kw(&toks[i].text) {
            let mut open_idx = i + 1;
            if open_idx < toks.len()
                && is_punct(&toks[open_idx], "(")
                && toks.get(open_idx + 1).is_some_and(|t| is_kw(t, "Of"))
                && let Some(gen_close) = find_matching_paren(toks, open_idx)
            {
                open_idx = gen_close + 1;
            }
            if open_idx < toks.len()
                && is_punct(&toks[open_idx], "(")
                && let Some(close_idx) = find_matching_paren(toks, open_idx)
            {
                let preceded_by_type_kw = i > 0
                    && (is_kw(&toks[i - 1], "New")
                        || is_kw(&toks[i - 1], "As")
                        || is_kw(&toks[i - 1], "Of"));
                if !preceded_by_type_kw {
                    let receiver = resolve_call_receiver(toks, i, cur_type, with_recv);
                    let args = parse_vb_args(&toks[open_idx + 1..close_idx]);
                    facts.calls.push(CallSite {
                        type_args: Vec::new(),
                        ref_args: 0,
                        callee_name: toks[i].text.clone(),
                        receiver,
                        args,
                        enclosing_symbol: cur_sym,
                        enclosing_type: cur_type.map(str::to_string),
                        line: byte_to_line(line_starts, toks[i].byte),
                        byte_offset: toks[i].byte,
                    });
                }
            } else {
                facts.method_refs.extend(bare_ref(
                    toks,
                    i,
                    line_starts,
                    cur_type,
                    cur_sym,
                    with_recv,
                    facts,
                ));
            }
        }
        i += 1;
    }
}

/// A name read without `(`: `svc.Save`, `AddressOf svc.Save` and a property's `svc.Title` look
/// alike; the resolver keeps those whose receiver has a method of the name.
fn bare_ref(
    toks: &[Tok],
    at: usize,
    line_starts: &[usize],
    cur_type: Option<&str>,
    cur_sym: Option<usize>,
    with_recv: Option<&ReceiverExpr>,
    facts: &FileFacts,
) -> Option<CallSite> {
    let name = &toks[at].text;
    let punct = |i: usize, p: &str| toks.get(i).is_some_and(|t| is_punct(t, p));
    let mut start = at;
    while start >= 2
        && punct(start - 1, ".")
        && toks[start - 2].kind == TokKind::Ident
        && !is_keyword(toks, start - 2)
    {
        start -= 2;
    }
    let before = start.checked_sub(1).map(|i| &toks[i]);
    let after_kw = |kws: &[&str]| before.is_some_and(|t| kws.iter().any(|k| is_kw(t, k)));
    // A named argument (`name:=1`) or a type.
    let declared = toks.get(at + 1).is_some_and(|t| is_kw(t, "As"));
    if punct(at + 1, ":") || declared || after_kw(&["As", "Of", "New"]) {
        return None;
    }
    let in_block = before.is_some_and(|t| is_punct(t, "."));
    // `x.Title = 1`, `n += 1`: no method is assigned to.
    let operator = ["+", "-", "*", "/", "\\", "^", "&"]
        .iter()
        .any(|p| punct(at + 1, p));
    let assigned = punct(at + 1 + usize::from(operator), "=");
    let write = assigned && (start == 0 || after_kw(&["Then", "Else"]));
    let bare = start == at && !in_block;
    if write && !bare || assigned && bare && names_query_result(toks, at) {
        return None;
    }
    if bare {
        let local = cur_sym.is_some_and(|i| is_local(&facts.symbols[i], name));
        // A query's later lines start with its operators: `Where x.Done`, `Skip 2`.
        let operand = (toks.get(at + 1)).is_some_and(|t| t.kind != TokKind::Punct);
        let operator =
            is_query_kw(name) && (operand || at > 0 && toks.iter().any(|t| is_kw(t, "In")));
        if local || operator || is_keyword(toks, at) {
            return None;
        }
    }
    let receiver = match in_block
        .then(|| initialized_type(toks, start - 1))
        .flatten()
    {
        Some(ty) => Some(ReceiverExpr::Constructed(ty)),
        None => resolve_call_receiver(toks, at, cur_type, with_recv),
    };
    Some(CallSite {
        type_args: Vec::new(),
        ref_args: if write { REF_WRITE } else { 0 },
        callee_name: name.clone(),
        receiver,
        args: Vec::new(),
        enclosing_symbol: cur_sym,
        enclosing_type: cur_type.map(str::to_string),
        line: byte_to_line(line_starts, toks[at].byte),
        byte_offset: toks[at].byte,
    })
}

/// Whether the name before the `=` is one a query gives: `Let a = ..`, `Select x.B, a = ..`.
fn names_query_result(toks: &[Tok], at: usize) -> bool {
    let mut depth = 0i32;
    if !(at > 0 && (toks[at - 1].kind == TokKind::Ident || is_punct(&toks[at - 1], ","))) {
        return false;
    }
    let listed = is_punct(&toks[at - 1], ",");
    for t in toks[..at].iter().rev() {
        depth += i32::from(is_punct(t, ")")) - i32::from(is_punct(t, "("));
        if depth < 0 {
            return false;
        }
        if depth == 0 && t.kind == TokKind::Ident {
            if ["Let", "Select", "Into", "By"].iter().any(|k| is_kw(t, k)) {
                return true;
            }
            if !listed || is_kw(t, "Where") {
                return false;
            }
        }
    }
    false
}

/// The type `T` whose member the `.` at `dot` starts in `New T(..) With {.A = 1, .B = 2}`.
fn initialized_type(toks: &[Tok], dot: usize) -> Option<String> {
    // Index of the bracket that opens the group `end` closes or stands in.
    let open_before = |end: usize| {
        let mut depth = 0i32;
        (0..end).rev().find(|&i| {
            depth += i32::from(is_punct(&toks[i], ")") || is_punct(&toks[i], "}"));
            depth -= i32::from(is_punct(&toks[i], "(") || is_punct(&toks[i], "{"));
            depth < 0
        })
    };
    if !(dot > 0 && (is_punct(&toks[dot - 1], "{") || is_punct(&toks[dot - 1], ","))) {
        return None;
    }
    let mut i = open_before(dot)?.checked_sub(1)?;
    if !is_kw(&toks[i], "With") {
        return None;
    }
    while i > 0 {
        i -= 1;
        if is_punct(&toks[i], ")") {
            i = open_before(i)?;
        } else if is_kw(&toks[i], "New") {
            return Some(read_vb_type(toks, i + 1)?.0.effective_type().to_string());
        } else if toks[i].kind != TokKind::Ident && !is_punct(&toks[i], ".") {
            return None;
        }
    }
    None
}

fn resolve_call_receiver(
    toks: &[Tok],
    callee_idx: usize,
    cur_type: Option<&str>,
    with_recv: Option<&ReceiverExpr>,
) -> Option<ReceiverExpr> {
    if callee_idx == 0 || !is_punct(&toks[callee_idx - 1], ".") {
        return cur_type.map(|_| ReceiverExpr::This);
    }
    let dot_idx = callee_idx - 1;
    // Check if `.Method(...)` is a bare leading dot (e.g. inside `With obj`)
    if dot_idx == 0 {
        return with_recv.cloned();
    }
    let before_dot = &toks[dot_idx - 1];
    let is_expr_end = before_dot.kind == TokKind::Ident && !is_keyword(toks, dot_idx - 1)
        || is_punct(before_dot, ")")
        || is_punct(before_dot, "]");
    if !is_expr_end {
        return with_recv.cloned();
    }
    // Walk backwards across the receiver chain `a.b.c().d`
    let mut start = dot_idx;
    while start > 0 {
        let prev = &toks[start - 1];
        if is_punct(prev, ")") {
            let mut depth = 0i32;
            let mut k = start - 1;
            let mut matched = false;
            loop {
                if is_punct(&toks[k], ")") {
                    depth += 1;
                } else if is_punct(&toks[k], "(") {
                    depth -= 1;
                    if depth == 0 {
                        matched = true;
                        break;
                    }
                }
                if k == 0 {
                    break;
                }
                k -= 1;
            }
            if matched && k > 0 && toks[k - 1].kind == TokKind::Ident {
                start = k - 1;
                if start > 0 && is_punct(&toks[start - 1], ".") {
                    start -= 1;
                    continue;
                }
            }
            break;
        } else if prev.kind == TokKind::Ident {
            start -= 1;
            if start > 0 && is_punct(&toks[start - 1], ".") {
                start -= 1;
                continue;
            }
            if start > 0 && is_kw(&toks[start - 1], "New") {
                start -= 1;
            }
            break;
        } else {
            break;
        }
    }
    parse_expr_receiver(&toks[start..dot_idx], with_recv)
}

fn parse_vb_args(inner: &[Tok]) -> Vec<ArgExpr> {
    if inner.is_empty() {
        return Vec::new();
    }
    let mut args = Vec::new();
    let mut start = 0usize;
    let mut depth = 0i32;
    for i in 0..=inner.len() {
        let at_split = i == inner.len() || (depth == 0 && is_punct(&inner[i], ","));
        if i < inner.len() {
            if is_punct(&inner[i], "(") {
                depth += 1;
            } else if is_punct(&inner[i], ")") {
                depth = (depth - 1).max(0);
            }
        }
        if at_split {
            let seg = &inner[start..i];
            args.push(parse_single_vb_arg(seg));
            start = i + 1;
        }
    }
    args
}

fn parse_single_vb_arg(seg: &[Tok]) -> ArgExpr {
    if seg.is_empty() {
        return ArgExpr::Unknown;
    }
    if is_kw(&seg[0], "New")
        && let Some((tr, _)) = read_vb_type(seg, 1)
    {
        return ArgExpr::Constructed(tr.effective_type().to_string());
    }
    if seg.len() == 1 {
        return match seg[0].kind {
            TokKind::Ident => {
                if seg[0].text.eq_ignore_ascii_case("True")
                    || seg[0].text.eq_ignore_ascii_case("False")
                {
                    ArgExpr::Literal(PrimitiveType::Bool)
                } else if seg[0].text.eq_ignore_ascii_case("Nothing") {
                    ArgExpr::Literal(PrimitiveType::Null)
                } else {
                    ArgExpr::Ident(seg[0].text.clone())
                }
            }
            TokKind::String => ArgExpr::Literal(PrimitiveType::String),
            TokKind::Number => {
                if seg[0].text.contains('.') {
                    ArgExpr::Literal(PrimitiveType::Float)
                } else {
                    ArgExpr::Literal(PrimitiveType::Int)
                }
            }
            TokKind::Punct => ArgExpr::Unknown,
        };
    }
    ArgExpr::Unknown
}
