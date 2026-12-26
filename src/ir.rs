use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::Arc;

use crate::text::is_ident_dollar;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LangId {
    Java,
    TypeScript,
    JavaScript,
    CSharp,
    Rust,
    Go,
    C,
    Cpp,
    Python,
    Php,
    Kotlin,
    Scala,
    Pascal,
    VisualBasic,
    Ruby,
    Swift,
    Dart,
    Lua,
    Elixir,
    Zig,
    Bash,
    Markdown,
    Proto,
    Html,
    Css,
    Sql,
    Yaml,
    Json,
    Xml,
    Toml,
    Properties,
}

/// See [`LangId::rules_mode`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RulesMode {
    Off,
    /// The rules decide every call of the name in the language's family, label and reason;
    /// the hand-written matcher is not consulted.
    Only,
}

impl LangId {
    pub fn as_str(self) -> &'static str {
        match self {
            LangId::Java => "java",
            LangId::TypeScript => "typescript",
            LangId::JavaScript => "javascript",
            LangId::CSharp => "csharp",
            LangId::Rust => "rust",
            LangId::Go => "go",
            LangId::C => "c",
            LangId::Cpp => "cpp",
            LangId::Python => "python",
            LangId::Php => "php",
            LangId::Kotlin => "kotlin",
            LangId::Scala => "scala",
            LangId::Pascal => "pascal",
            LangId::VisualBasic => "vb",
            LangId::Ruby => "ruby",
            LangId::Swift => "swift",
            LangId::Dart => "dart",
            LangId::Lua => "lua",
            LangId::Elixir => "elixir",
            LangId::Zig => "zig",
            LangId::Bash => "bash",
            LangId::Markdown => "markdown",
            LangId::Proto => "proto",
            LangId::Html => "html",
            LangId::Css => "css",
            LangId::Sql => "sql",
            LangId::Yaml => "yaml",
            LangId::Json => "json",
            LangId::Xml => "xml",
            LangId::Toml => "toml",
            LangId::Properties => "properties",
        }
    }

    /// Configuration formats: their keys are looked up on demand, not scanned with the code.
    pub fn is_config(self) -> bool {
        matches!(
            self,
            LangId::Yaml | LangId::Json | LangId::Xml | LangId::Toml | LangId::Properties
        )
    }

    /// Whether a member of the enclosing class is reached only through `this.` / `self.` / `$this->`
    /// (or Go's receiver): a bare name there is a local, parameter or module binding, never a field.
    pub fn fields_need_receiver(self) -> bool {
        matches!(
            self,
            LangId::TypeScript
                | LangId::JavaScript
                | LangId::Python
                | LangId::Php
                | LangId::Rust
                | LangId::Go
                | LangId::Ruby
                | LangId::Lua
                | LangId::Zig
        )
    }

    pub fn is_case_insensitive(self) -> bool {
        matches!(self, LangId::VisualBasic | LangId::Pascal | LangId::Sql)
    }

    pub fn is_ts_js(self) -> bool {
        matches!(self, LangId::TypeScript | LangId::JavaScript)
    }

    pub fn is_c_cpp(self) -> bool {
        matches!(self, LangId::C | LangId::Cpp)
    }

    pub fn is_rust_go(self) -> bool {
        matches!(self, LangId::Rust | LangId::Go)
    }

    pub fn is_cs_vb(self) -> bool {
        matches!(self, LangId::CSharp | LangId::VisualBasic)
    }

    /// Languages whose overloads are separate methods told apart by their arguments (TypeScript's
    /// overload signatures share one body; Scala's implicit parameter lists hide arguments). C is
    /// in: a `.h` header parses as C and may hold C++ classes, and a C file's one definition per
    /// name has no sibling to tell apart.
    pub fn overloaded(self) -> bool {
        matches!(
            self,
            LangId::Java
                | LangId::CSharp
                | LangId::Kotlin
                | LangId::Cpp
                | LangId::C
                | LangId::VisualBasic
        )
    }

    /// Whether `name` is a constructor named apart from its type, called as the type
    /// (`new Cart(..)`, `Cart(..)`).
    pub fn ctor_named_apart(self, name: &str) -> bool {
        match self {
            LangId::Python => name == "__init__",
            LangId::TypeScript | LangId::JavaScript => name == "constructor",
            LangId::Php => name.eq_ignore_ascii_case("__construct"),
            LangId::Ruby => name == "initialize",
            LangId::VisualBasic => name.eq_ignore_ascii_case("new"),
            _ => false,
        }
    }

    /// Whether the receiver rules (`resolve/rules.rs`) decide this language's call sites alone,
    /// chosen by measurement against the hand-written matcher on SCIP-indexed repositories
    /// (Rust, C++, Go, Java, C#, TypeScript) or, with no index to measure against, on
    /// compiler-confirmed cases (Dart); the others stay off.
    pub fn rules_mode(self) -> RulesMode {
        match self {
            LangId::Rust
            | LangId::Cpp
            | LangId::Go
            | LangId::Dart
            | LangId::Java
            | LangId::CSharp
            | LangId::TypeScript
            | LangId::JavaScript => RulesMode::Only,
            _ => RulesMode::Off,
        }
    }

    /// Whether every question for a type (a callee's receiver, an argument) goes to the rules
    /// too, not only the callers'.
    pub fn typed_by_rules(self) -> bool {
        matches!(
            self,
            LangId::Java
                | LangId::CSharp
                | LangId::TypeScript
                | LangId::JavaScript
                | LangId::Rust
                | LangId::Go
                | LangId::Cpp
                | LangId::Dart
        )
    }

    /// Languages where a file's own free function shadows same-named ones elsewhere. Not C/C++
    /// (headers declare what sources define), nor Kotlin, C#, Swift... (overloads across files).
    pub fn own_function_shadows(self) -> bool {
        matches!(
            self,
            LangId::Rust | LangId::Python | LangId::JavaScript | LangId::TypeScript | LangId::Go
        )
    }

    /// Whether code in `self` (caller) can directly call or reference a symbol defined in `target`.
    pub fn can_call(self, target: LangId) -> bool {
        if self == target {
            return true;
        }
        if matches!(target, LangId::Sql | LangId::Proto) || target.is_config() {
            return true;
        }
        matches!(
            (self, target),
            (
                LangId::TypeScript | LangId::JavaScript | LangId::Html,
                LangId::TypeScript | LangId::JavaScript
            ) | (LangId::C | LangId::Cpp, LangId::C | LangId::Cpp)
                | (
                    LangId::Java | LangId::Kotlin | LangId::Scala,
                    LangId::Java | LangId::Kotlin | LangId::Scala
                )
                | (
                    LangId::CSharp | LangId::VisualBasic,
                    LangId::CSharp | LangId::VisualBasic
                )
                | (
                    LangId::Html | LangId::TypeScript | LangId::JavaScript,
                    LangId::Css
                )
                | (LangId::Xml, LangId::Java | LangId::Kotlin)
                // FFI
                | (LangId::Rust | LangId::Swift | LangId::Zig | LangId::Go, LangId::C)
        )
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Span {
    pub start_line: usize,
    pub end_line: usize,
    pub start_byte: usize,
    pub end_byte: usize,
}

/// Joins the classes of a Python union in `TypeRef::base`; the other languages' names have none.
pub const UNION: &str = " | ";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeRef {
    pub raw: String,
    pub base: String,
    pub unwrapped: Option<String>,
}

const WRAPPER_TYPES: &[&str] = &[
    "Option",
    "Result",
    "Box",
    "Arc",
    "Rc",
    "Ref",
    "RefMut",
    "MutexGuard",
    "RwLockReadGuard",
    "RwLockWriteGuard",
    "Task",
    "ValueTask",
    "Promise",
    "Optional",
    "CompletableFuture",
    "Future",
    "List",
    "list",
    "set",
    "frozenset",
    "Vec",
    "Set",
    "HashSet",
    "Nullable",
    "Readonly",
    "Partial",
    // TS `InstanceType<typeof App>` is an `App`.
    "InstanceType",
    // Collections and streams: their effective type is the element, so `all.forEach(s -> ...)`
    // and `items[0]` reach `Storage` through `List<Storage>` / `IEnumerable<Storage>`.
    "Collection",
    "Iterable",
    "Iterator",
    "Stream",
    "ArrayList",
    "LinkedList",
    "Queue",
    "Deque",
    "ArrayDeque",
    "BlockingQueue",
    "BlockingDeque",
    "DelayQueue",
    "PriorityQueue",
    "LinkedBlockingQueue",
    "ArrayBlockingQueue",
    "PriorityBlockingQueue",
    "ConcurrentLinkedQueue",
    "CopyOnWriteArrayList",
    "SortedSet",
    "TreeSet",
    "LinkedHashSet",
    "IEnumerable",
    "IAsyncEnumerable",
    "IQueryable",
    "IList",
    "ICollection",
    "IReadOnlyList",
    "IReadOnlyCollection",
    "ISet",
    "ObservableCollection",
    "ImmutableList",
    "ImmutableArray",
    "DbSet",
    "EntityTypeBuilder",
    "EntityEntry",
    "Array",
    "ReadonlyArray",
    "Observable",
    "Subject",
    "BehaviorSubject",
    "ReplaySubject",
    "Signal",
    "WritableSignal",
    "Mono",
    "Flux",
    // Spring: `ResponseEntity<User>.getBody()`, `Page<User>.getContent()`.
    "ResponseEntity",
    "HttpEntity",
    "Page",
    "Slice",
];

impl TypeRef {
    pub fn from_raw(raw: &str) -> Self {
        let trimmed = raw.trim().to_string();
        let unwrapped = extract_unwrapped(&trimmed);
        let base = normalize_type_name(&trimmed);
        Self {
            raw: trimmed,
            base,
            unwrapped,
        }
    }

    /// Returns the most specific type name for method/field lookup (unwraps `Option<T>`, `Promise<T>`, etc.).
    pub fn effective_type(&self) -> &str {
        self.unwrapped.as_deref().unwrap_or(&self.base)
    }

    /// Normalizes common primitive spellings across supported languages for overload matching.
    pub fn canonical_primitive(&self) -> Option<&'static str> {
        canonical_primitive_name(&self.base)
    }
}

/// Names equal ignoring case, as VB, Pascal and SQL compare them: `Uložit` and `ULOŽIT` too.
/// A key equal for exactly the names `eq_ignore_case` calls equal: sets of names compare in any
/// case without comparing each pair.
pub fn fold_case(s: &str) -> String {
    s.chars().flat_map(char::to_lowercase).collect()
}

pub fn eq_ignore_case(a: &str, b: &str) -> bool {
    a.eq_ignore_ascii_case(b)
        || (!(a.is_ascii() && b.is_ascii())
            && a.chars()
                .flat_map(char::to_lowercase)
                .eq(b.chars().flat_map(char::to_lowercase)))
}

pub fn canonical_primitive_name(name: &str) -> Option<&'static str> {
    match name.to_ascii_lowercase().as_str() {
        "int" | "integer" | "long" | "short" | "byte" | "sbyte" | "ushort" | "ulong" | "i8"
        | "i16" | "i32" | "i64" | "i128" | "isize" | "u8" | "u16" | "u32" | "u64" | "u128"
        | "usize" | "int8" | "int16" | "int32" | "int64" | "uint" | "uint8" | "uint16"
        | "uint32" | "uint64" | "uintptr" | "size_t" | "ssize_t" | "int32_t" | "int64_t"
        | "uint32_t" | "uint64_t" | "number" | "bigint" | "cardinal" | "word" => Some("int"),
        "float" | "double" | "decimal" | "f32" | "f64" | "float32" | "float64" | "single"
        | "real" | "extended" => Some("float"),
        "string" | "str" | "string_view" | "ansistring" | "widestring" => Some("string"),
        "bool" | "boolean" => Some("bool"),
        "char" | "character" | "rune" | "ansichar" | "widechar" => Some("char"),
        _ => None,
    }
}

/// Normalizes a type expression down to its simple type identifier (`pkg.Foo<Bar>` -> `Foo`).
pub fn normalize_type_name(raw: &str) -> String {
    let mut s = raw.trim();

    // Python forward references: `-> "Storage"`.
    if s.len() >= 2
        && ((s.starts_with('"') && s.ends_with('"')) || (s.starts_with('\'') && s.ends_with('\'')))
    {
        s = &s[1..s.len() - 1];
    }

    // Handle Go tuple returns like `(UserService, error)` -> take first non-error component.
    if s.starts_with('(') && s.ends_with(')') {
        let inner = &s[1..s.len() - 1];
        if let Some(first) = split_top_level(inner, ',').into_iter().next() {
            s = first.trim();
        }
    }

    // Strip leading Rust/Go/TS modifiers and pointers.
    loop {
        let prev = s;
        s = s.trim();
        for prefix in [
            "&mut ",
            "&",
            "*",
            "mut ",
            "readonly ",
            "const ",
            "dyn ",
            "impl ",
            "struct ",
            "class ",
            "enum ",
            "union ",
            // TS `typeof App`: the class itself, whose members are its static ones.
            "typeof ",
        ] {
            if let Some(rest) = s.strip_prefix(prefix) {
                s = rest;
            }
        }
        // Strip Go slice prefix `[]T`
        if let Some(rest) = s.strip_prefix("[]") {
            s = rest;
        }
        // Go `map[K]V` -> `V`. shortcut: keys with brackets (`map[[2]int]V`) are not handled.
        if let Some(rest) = s.strip_prefix("map[")
            && let Some(end) = rest.find(']')
        {
            s = &rest[end + 1..];
        }
        // Strip lifetime `'a ` in `&'a Foo`
        if s.starts_with('\'')
            && let Some(idx) = s.find(char::is_whitespace)
        {
            s = &s[idx..];
        }
        if s == prev {
            break;
        }
    }

    // Strip trailing nullable `?`, pointer `*`, ref `&`, array `[]`, or union `| null` / `| undefined`
    let mut s = s.trim();
    if let Some((head, _)) = split_top_level_pair(s, '|') {
        s = head.trim();
    }
    while let Some(rest) = s
        .strip_suffix('?')
        .or_else(|| s.strip_suffix("[]"))
        .or_else(|| s.strip_suffix('&'))
        .or_else(|| s.strip_suffix('*'))
    {
        s = rest.trim();
    }

    // `Depot<Wheel>.Slot` is the nested type `Slot`, not `Depot`.
    let dotted = split_top_level(s, '.');
    if dotted.len() > 1
        && let Some(last) = dotted.last()
        && dotted[..dotted.len() - 1].iter().any(|p| p.contains('<'))
    {
        s = last.trim();
    }

    // Strip generic arguments `<...>` or `[...]`
    if let Some(idx) = s.find(['<', '[']) {
        s = s[..idx].trim();
    }

    // Strip package / namespace / module prefixes (`com.foo.Bar`, `crate::foo::Bar`, `\App\Bar`).
    if let Some(idx) = s.rfind("::") {
        s = &s[idx + 2..];
    }
    if let Some(idx) = s.rfind('.') {
        s = &s[idx + 1..];
    }
    if let Some(idx) = s.rfind('\\') {
        s = &s[idx + 1..];
    }

    s.trim().to_string()
}

fn extract_unwrapped(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    // Handle Go multi-value `(UserService, error)`
    if trimmed.starts_with('(') && trimmed.ends_with(')') {
        let inner = &trimmed[1..trimmed.len() - 1];
        let parts = split_top_level(inner, ',');
        if let Some(first) = parts.first() {
            let norm = normalize_type_name(first);
            if !norm.is_empty() {
                return Some(norm);
            }
        }
    }

    // Rust `&[Item]`, `&mut [Item]`, `[Item; 4]`: a slice or array of its element. A bare
    // `[Item]` is left alone: Swift extends `[String]` as a type of its own.
    let unref = trimmed.trim_start_matches('&').trim_start();
    let unref = unref.strip_prefix("mut ").unwrap_or(unref).trim_start();
    if let Some(inner) = unref.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
        && !inner.contains(':')
        && (trimmed.starts_with('&') || inner.contains(';'))
    {
        let elem = normalize_type_name(inner.split(';').next().unwrap_or(inner));
        return (!elem.is_empty()).then_some(elem);
    }
    // `dict[key].Save()` reaches the value; `foreach` over one yields a `KeyValuePair` instead.
    if let Some((_, v)) = dictionary_args(trimmed) {
        let v = normalize_type_name(v);
        return (!v.is_empty()).then_some(v);
    }
    let base = normalize_type_name(trimmed);
    if !WRAPPER_TYPES.contains(&base.as_str()) {
        return None;
    }
    // `List<Foo>` or Python's `list[Foo]`: whichever bracket opens first.
    let (start, end) = match (trimmed.find('<'), trimmed.find('[')) {
        (Some(a), b) if b.is_none_or(|b| a < b) => (a, trimmed.rfind('>')?),
        (_, Some(b)) => (b, trimmed.rfind(']')?),
        _ => return None,
    };
    if end <= start + 1 {
        return None;
    }
    let inner = &trimmed[start + 1..end];
    let first = split_top_level(inner, ',').into_iter().next()?;
    let inner_norm = normalize_type_name(first);
    if inner_norm.is_empty() {
        None
    } else {
        Some(inner_norm)
    }
}

const DICTIONARY_TYPES: &[&str] = &[
    "Dictionary",
    "IDictionary",
    "IReadOnlyDictionary",
    "ConcurrentDictionary",
    "SortedDictionary",
    "ImmutableDictionary",
    "FrozenDictionary",
];

/// Key and value types of a .NET dictionary: `Dictionary<string, Storage>` -> `(string, Storage)`.
pub fn dictionary_args(raw: &str) -> Option<(&str, &str)> {
    let raw = raw.trim().trim_end_matches('?');
    let start = raw.find('<')?;
    if !raw.ends_with('>')
        || !DICTIONARY_TYPES.contains(&normalize_type_name(raw.get(..start)?).as_str())
    {
        return None;
    }
    match split_top_level(raw.get(start + 1..raw.len() - 1)?, ',').as_slice() {
        [k, v] => Some((k.trim(), v.trim())),
        _ => None,
    }
}

pub fn split_top_level(s: &str, sep: char) -> Vec<&str> {
    split_top_level_by(s, |c| c == sep)
}

/// Like `split_top_level`, at every char `is_sep` accepts outside `()`, `<>` and `[]`.
pub fn split_top_level_by(s: &str, is_sep: impl Fn(char) -> bool) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0i32;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth = (depth - 1).max(0),
            c if depth == 0 && is_sep(c) => {
                parts.push(&s[start..idx]);
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    parts.push(&s[start..]);
    parts
}

/// The parts of a TS union type text that can own members; `null`, `undefined`, primitives
/// and literal types are dropped. Fewer than 2 parts left means it is no union for a caller.
// shortcut: object-type literals (`{`) are not split; upgrade when unions of literal types matter.
pub fn ts_union_members(raw: &str) -> Vec<String> {
    let mut text = raw.trim();
    // `(A) | (B)` splits in two at top level, so only a pair wrapping everything is stripped.
    while let Some(inner) = text.strip_prefix('(').and_then(|t| t.strip_suffix(')'))
        && split_top_level(text, '|').len() == 1
    {
        text = inner.trim();
    }
    if text.contains('{') {
        return vec![raw.to_string()];
    }
    const DROPPED: [&str; 12] = [
        "null",
        "undefined",
        "void",
        "never",
        "string",
        "number",
        "boolean",
        "bigint",
        "symbol",
        "object",
        "true",
        "false",
    ];
    split_top_level(text, '|')
        .into_iter()
        .map(|p| {
            let p = p.trim();
            p.strip_prefix('(')
                .and_then(|t| t.strip_suffix(')'))
                .map_or(p, str::trim)
        })
        .filter(|p| {
            !p.is_empty()
                && !DROPPED.contains(p)
                && !p.starts_with(['"', '\'', '`', '-'])
                && !p.starts_with(|c: char| c.is_ascii_digit())
        })
        .map(str::to_string)
        .collect()
}

/// Type of parameter `idx` of a callback type: TS `(s: Storage, i: number) => void` or C#
/// `Action<Storage, int>`, `Func<Storage, bool>`, `Expression<Func<Storage, bool>>` -> `Storage`.
/// shortcut: Rust `impl Fn(&T)` needs one branch here once its extractor emits
/// `TypeSource::CallbackParam`.
pub fn callback_param_type(raw: &str, idx: usize) -> Option<TypeRef> {
    let s = raw.trim();
    // Rust `impl Fn(&Order)`, `&dyn FnMut(Order)`, `Box<dyn Fn(&Order) -> bool>`.
    let rust = s
        .trim_start_matches('&')
        .trim_start_matches("Box<")
        .trim_start_matches("mut ")
        .trim_start_matches("impl ")
        .trim_start_matches("dyn ");
    if let Some(rest) = ["FnOnce(", "FnMut(", "Fn("]
        .iter()
        .find_map(|p| rust.strip_prefix(p))
    {
        let close = rest.find(')')?;
        let arg = split_top_level(rest.get(..close)?, ',')
            .into_iter()
            .nth(idx)?;
        let tr = TypeRef::from_raw(
            arg.trim()
                .trim_start_matches('&')
                .trim_start_matches("mut "),
        );
        return (!tr.base.is_empty()).then_some(tr);
    }
    // Dart `void Function(Order o)`, `bool Function(Order)`.
    if let Some(rest) = s.split_once("Function(").map(|(_, r)| r) {
        let close = rest.rfind(')')?;
        let arg = split_top_level(rest.get(..close)?, ',')
            .into_iter()
            .nth(idx)?;
        let arg = arg.trim();
        // `Order o` names its parameter; `Order` alone does not.
        let ty = match arg.rsplit_once(' ') {
            Some((t, n)) if !t.trim_end().ends_with(',') && n.chars().all(is_ident_dollar) => t,
            _ => arg,
        };
        let tr = TypeRef::from_raw(ty.trim());
        return (!tr.base.is_empty() && !arg.starts_with(['{', '['])).then_some(tr);
    }
    if !s.starts_with('(') {
        let s = s.trim_end_matches('?');
        let start = s.find('<')?;
        let args = split_top_level(s.strip_suffix('>')?.get(start + 1..)?, ',');
        let (inputs, idx) = match normalize_type_name(s.get(..start)?).as_str() {
            "Expression" => return callback_param_type(args.first()?, idx),
            // Java's `java.util.function` interfaces
            "Action" | "Consumer" | "BiConsumer" | "Predicate" | "BiPredicate"
            | "ToIntFunction" | "ToLongFunction" | "ToDoubleFunction" => (&args[..], idx),
            "Func" | "Function" | "BiFunction" => (args.split_last()?.1, idx),
            // `(a, b) -> ..` of a `BinaryOperator<T>`: both are `T`.
            "UnaryOperator" | "BinaryOperator" if idx < 2 => (&args[..], 0),
            _ => return None,
        };
        let tr = TypeRef::from_raw(
            inputs
                .get(idx)?
                .trim()
                .trim_start_matches("? super ")
                .trim_start_matches("? extends "),
        );
        return (!tr.base.is_empty()).then_some(tr);
    }
    let mut depth = 0i32;
    let close = s.char_indices().find_map(|(i, c)| {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        None
    })?;
    if !s.get(close + 1..)?.trim_start().starts_with("=>") {
        return None;
    }
    let (name, ty) = split_top_level(s.get(1..close)?, ',')
        .into_iter()
        .nth(idx)?
        .split_once(':')?;
    let tr = TypeRef::from_raw(ty);
    // `{ a, b }: Opts` splits badly on `,`; any non-identifier result is dropped.
    let ok =
        !name.contains(['{', '[']) && !tr.base.is_empty() && tr.base.chars().all(is_ident_dollar);
    ok.then_some(tr)
}

/// C# `Action<A, B>` -> (`A`, `B`; no result), `Func<A, R>` -> (`A`; `R`), `Predicate<A>` ->
/// (`A`; `bool`), `Expression<..>` of one: a delegate type's parameter types and its result,
/// read from its name. `None`: any other type.
pub fn cs_delegate_sig(raw: &str) -> Option<(Vec<&str>, Option<&str>)> {
    let s = raw.trim().trim_end_matches('?');
    let (head, args) = match s.split_once('<') {
        Some((h, rest)) => (h, split_top_level(rest.strip_suffix('>')?, ',')),
        None => (s, Vec::new()),
    };
    let args: Vec<&str> = args.into_iter().map(str::trim).collect();
    match head.trim().rsplit('.').next()? {
        "Expression" => cs_delegate_sig(args.first()?),
        "Action" => Some((args, None)),
        "Predicate" => Some((args, Some("bool"))),
        "Func" => {
            let (ret, params) = args.split_last()?;
            Some((params.to_vec(), Some(*ret)))
        }
        _ => None,
    }
}

fn split_top_level_pair(s: &str, sep: char) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (idx, ch) in s.char_indices() {
        match ch {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth = (depth - 1).max(0),
            c if c == sep && depth == 0 => {
                return Some((&s[..idx], &s[idx + ch.len_utf8()..]));
            }
            _ => {}
        }
    }
    None
}

#[derive(Debug, Clone)]
pub struct Import {
    pub local_name: String,
    pub original_name: String,
    #[allow(dead_code)]
    pub module_path: String,
}

#[derive(Debug, Clone, Default)]
pub struct FieldDef {
    pub name: String,
    pub type_ref: Option<TypeRef>,
    /// Java: the type as written (`M`) where `type_ref` holds that type parameter's bound.
    pub written: Option<String>,
    pub span: Span,
    /// An untyped field's initializer (`svc = inject(UserService)`, `x = makeX()`), resolved in
    /// the declaring class when the field's type is asked for.
    pub init: Option<TypeSource>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum TypeKind {
    #[default]
    Class,
    Interface,
    Struct,
    Trait,
    Enum,
    TypeAlias,
}

impl TypeKind {
    pub fn as_str(self) -> &'static str {
        match self {
            TypeKind::Class => "class",
            TypeKind::Interface => "interface",
            TypeKind::Struct => "struct",
            TypeKind::Trait => "trait",
            TypeKind::Enum => "enum",
            TypeKind::TypeAlias => "type_alias",
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct TypeDef {
    pub name: String,
    pub kind: TypeKind,
    pub supertypes: Vec<String>,
    pub fields: Vec<FieldDef>,
    pub span: Span,
    /// SQL: the schema a table or view is created in (`dbo` of `CREATE TABLE dbo.Orders`).
    /// VB: the namespace written around the type.
    pub schema: Option<String>,
    /// Scala: the types of `self: Issues with Other =>`, whose members `this` has as well.
    pub self_types: Vec<String>,
    /// Scala: the name `self: Issues =>` or `self =>` gives `this`.
    pub self_name: Option<String>,
    /// Swift: an `extension` of a type declared elsewhere, in the repo or a library.
    pub is_extension: bool,
}

#[derive(Debug, Clone, Default)]
pub struct ParamDef {
    pub name: String,
    pub type_ref: Option<TypeRef>,
    pub is_variadic: bool,
    /// Has a default value (C# `int b = 2`): callers may leave it out.
    pub is_optional: bool,
    /// C#: how an argument reaches it, as declared: `ref`, `out`, or `in` for a parameter that
    /// takes a plain or a by-reference argument (`in`, `ref readonly`, `this ref`). Empty: by
    /// value, and every other language.
    pub mode: &'static str,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum SymbolKind {
    Method,
    #[default]
    Function,
    Constructor,
    /// A function in test-only code (`#[test]`, `#[cfg(test)] mod`); its calls list as tests.
    Test,
    /// A module-level constant or variable (`const MaxItems = 10`, `static NAME: &str`).
    Variable,
}

impl SymbolKind {
    /// Of a function: a method when a type has it.
    pub fn function(owned: bool) -> Self {
        match owned {
            true => SymbolKind::Method,
            false => SymbolKind::Function,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            SymbolKind::Method => "method",
            SymbolKind::Function => "function",
            SymbolKind::Constructor => "constructor",
            SymbolKind::Test => "test",
            SymbolKind::Variable => "variable",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrimitiveType {
    Int,
    /// Java `5L`; elsewhere an integer of any width is an `Int`.
    Long,
    Float,
    /// Java `1.0`; elsewhere a real number of any width is a `Float`.
    Double,
    String,
    Bool,
    Char,
    Null,
}

impl PrimitiveType {
    pub fn canonical_name(self) -> &'static str {
        match self {
            PrimitiveType::Int => "int",
            PrimitiveType::Long => "long",
            PrimitiveType::Float => "float",
            PrimitiveType::Double => "double",
            PrimitiveType::String => "string",
            PrimitiveType::Bool => "bool",
            PrimitiveType::Char => "char",
            PrimitiveType::Null => "null",
        }
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub enum ReceiverExpr {
    This,
    Ident(String),
    FieldChain(Vec<String>),
    Constructed(String),
    CallChain {
        receiver: Option<Arc<ReceiverExpr>>,
        method: String,
        arg_count: usize,
    },
    /// Rust: a call in a receiver chain with its argument values (`None`: not readable);
    /// `call` is the `CallChain`.
    RustCall {
        call: Arc<ReceiverExpr>,
        args: Vec<Option<ReceiverExpr>>,
        /// `f::<A>()`: the written type arguments.
        type_args: Vec<String>,
    },
    /// `((Storage) o).save()`, `(o as Storage).Save()`: the cast's target type.
    Cast(String),
    /// Rust: `*x`: the operand and the `unary_expression`'s byte, looked up in
    /// `Generics::rust_star`.
    Star(Arc<ReceiverExpr>, usize),
    /// C# `m["k"].Save()`, `arr[0].Save()`: a dictionary's value or a collection's element.
    Element(Arc<ReceiverExpr>),
    /// C# `arr[0].Child`, `Get().Child`: a field of a receiver that is not a plain name.
    Field(Arc<ReceiverExpr>, String),
    /// C# `c ? x : y`, `x ?? y`: one of two expressions; its type is the operand type the other
    /// one converts to (§12.20, §12.17).
    Either(Arc<ReceiverExpr>, Arc<ReceiverExpr>),
    /// Swift `.basicAuth()`: an implicit member; its type comes from the call context.
    Implicit,
    /// `inject(UserService)`, `moduleRef.get(UserService)`, `inject<Store>(TOKEN)`: a dependency
    /// looked up by class. That class, unless the repo defines the callee itself.
    Lookup {
        receiver: Option<Arc<ReceiverExpr>>,
        method: String,
        arg_count: usize,
        class: String,
    },
    /// An expression the extractor did not follow: a chain past its link limit.
    Unknown,
}

#[derive(Debug, Clone)]
pub enum ArgExpr {
    Literal(PrimitiveType),
    Constructed(String),
    Ident(String),
    Call {
        receiver: Option<Arc<ReceiverExpr>>,
        method: String,
        arg_count: usize,
    },
    /// `M(b: x)` in C#: the value binds to the parameter named `b`, not by position.
    Named {
        name: String,
        value: Box<ArgExpr>,
    },
    /// C# `x => x.Id`, `() => { }`: an anonymous function. `params`: how many parameters it
    /// writes. `value`: whether its body gives a value (`() => 1` yes, `() => { }` no); `None`
    /// where the syntax does not say (`() => F()`: `F` may be `void`). `at`: the byte it starts
    /// at, the `decl_byte` of its parameters' bindings. `body`: an expression body that the
    /// receiver form holds as the expression itself, with the byte it starts at (C#
    /// `lambda_body`).
    Lambda {
        params: usize,
        value: Option<bool>,
        at: usize,
        body: Option<(usize, Arc<ReceiverExpr>)>,
    },
    /// C# `Inf.Conv`, `this.Handler` as an argument: a member read as a value; a method group
    /// where the parameter is a delegate.
    Member {
        receiver: Arc<ReceiverExpr>,
        name: String,
    },
    Unknown,
}

#[derive(Debug, Clone)]
pub enum TypeSource {
    Explicit(TypeRef),
    /// The created type, possibly with type arguments (`List<Foo>`): resolution normalizes it,
    /// element lookups (`foreach`, lambdas) read the arguments.
    Constructed(String),
    CallReturn {
        receiver: Option<ReceiverExpr>,
        method: String,
        arg_count: usize,
    },
    FieldAccess {
        receiver: ReceiverExpr,
        field: String,
    },
    Alias(String),
    Literal(PrimitiveType),
    /// An element of a collection: a lambda parameter in `all.forEach(s -> ...)`, or the
    /// variable of `foreach (var s in all)` / `for (const s of all)`.
    ElementOf(ReceiverExpr),
    /// Go's first range variable (`for k := range x`): a map's key, a channel's element, an
    /// iterator's first value; a slice's, array's or string's index has no receiver type.
    KeyOf(ReceiverExpr),
    /// The type of a receiver expression, for `var x = m["k"]`.
    Receiver(ReceiverExpr),
    /// A name that is bound here with a type we do not know (`a, o = load()`, `const { o } = x`):
    /// it only hides a same-named module-level variable.
    Opaque,
    /// An untyped parameter of a callback: `streamSSE(c, s => ...)` with the callee declaring
    /// `cb: (s: SSEStreamingApi) => ...` (`arg_index` 1, `param_index` 0). With no `param_index`,
    /// the callee's parameter itself: C# `Make(out var f)`.
    CallbackParam {
        receiver: Option<ReceiverExpr>,
        method: String,
        arg_count: usize,
        arg_index: usize,
        param_index: Option<usize>,
    },
    /// Java, C#: `Handler h = c -> ..`: parameter `index` of the function type the variable is
    /// declared with.
    FnParam {
        fn_type: String,
        index: usize,
    },
    /// What the steps of `path` lead to from the type `of`: a member's name, `()` a call's result,
    /// `(0)` its first parameter, `[]` an element. An untyped parameter of a function is typed by
    /// what surrounds the function: `return (c) => ..` in one that returns `Handler`,
    /// `use({ onError: (c) => .. })`, `const f: Handler = ({ req }) => ..`.
    Within {
        of: Box<TypeSource>,
        path: Vec<String>,
    },
    /// Values that may each be the one (`c ? new A() : b`, every `return` of a function, a
    /// field assigned in several methods): a type only when all of them agree. `Opaque` among
    /// them is a value of unknown type; a `null` one is no value and is skipped.
    OneOf(Vec<TypeSource>),
    /// An assignment that may not run (`if (c) x = new B()`), with the binding's scope the
    /// block it surely ran in: past that block it is one more value the variable may hold.
    Branch(Box<TypeSource>),
    /// Dart's `if (y is T)` of a typed `y`: `T` in the branch when it is a subtype of the type
    /// `y` has before the test, else that type.
    Promoted(TypeRef),
}

impl TypeSource {
    /// `null`, `None`, `nil`, `undefined`: says nothing about the variable's type.
    pub fn is_null(&self) -> bool {
        matches!(self, TypeSource::Literal(PrimitiveType::Null))
    }

    /// `a` and `b` as one value of either: `OneOf` flattened, duplicates and nulls dropped.
    pub fn either(a: TypeSource, b: TypeSource) -> TypeSource {
        let mut all = Vec::new();
        for s in [a, b] {
            match s {
                TypeSource::OneOf(v) => all.extend(v),
                s => all.push(s),
            }
        }
        let mut out: Vec<TypeSource> = Vec::new();
        for s in all {
            let key = format!("{s:?}");
            if !s.is_null() && !out.iter().any(|o| format!("{o:?}") == key) {
                out.push(s);
            }
        }
        match out.len() {
            0 => TypeSource::Literal(PrimitiveType::Null),
            1 => out.pop().unwrap_or(TypeSource::Opaque),
            _ => TypeSource::OneOf(out),
        }
    }
}

/// The top-level binding of what a module as a whole is: `export = X`, `module.exports = X`.
pub const MODULE_VALUE: &str = "=";

/// The local an extractor records an unannotated function's returned expression under: a
/// keyword, so no variable can shadow or be shadowed by it.
pub const RETURN_LOCAL: &str = "return";

#[derive(Debug, Clone)]
pub struct LocalBinding {
    pub name: String,
    pub decl_byte: usize,
    pub scope_span: Span,
    pub source: TypeSource,
}

#[derive(Debug, Clone, Default)]
pub struct SymbolDef {
    pub name: String,
    pub owner_type: Option<String>,
    pub trait_name: Option<String>,
    pub kind: SymbolKind,
    pub params: Vec<ParamDef>,
    pub return_type: Option<TypeRef>,
    pub signature: String,
    pub span: Span,
    pub locals: Vec<LocalBinding>,
    pub decl: Decl,
}

/// What a declaration writes that `signature` (cut at 140 characters) may lose: read off the
/// tree by the extractor. C#, Java, TypeScript and Go fill it; other languages keep the default.
#[derive(Debug, Clone, Default)]
pub struct Decl {
    /// `MOD_*` bits, as written (an access modifier left out sets none).
    pub modifiers: u16,
    /// The method's own type parameters in written order, each with its bound as written
    /// without spaces (Java `T extends A`, TS `T extends {..}`: the text after `extends`).
    /// Go: a function's `[K, V any]` bounds, or a method's receiver arguments with `None`.
    /// C# keeps its `where` constraints in `Generics::cs_constraints`: `None` there.
    pub type_params: Vec<(String, Option<String>)>,
    /// Each parameter's type as written without spaces, one per `SymbolDef::params` (a
    /// constrained `T` stays `T`; `ParamDef::type_ref` holds its bound). Empty: not read.
    pub written_params: Vec<String>,
    /// C#, Java: the result type as written (`T` where `return_type` holds its bound).
    pub written_return: Option<String>,
    /// Dart: an extension member's `on` type as written (`p.T`; `owner_type` drops the prefix).
    pub written_on: Option<String>,
    /// Kotlin: a member property, which its type's `fields` hold too.
    pub on_field: bool,
}

pub const MOD_PUBLIC: u16 = 1;
pub const MOD_PROTECTED: u16 = 1 << 1;
pub const MOD_INTERNAL: u16 = 1 << 2;
pub const MOD_PRIVATE: u16 = 1 << 3;
pub const MOD_STATIC: u16 = 1 << 4;
pub const MOD_OVERRIDE: u16 = 1 << 5;
/// Java: an interface `default` method.
pub const MOD_DEFAULT: u16 = 1 << 6;
/// C#: `virtual` or `abstract` (a bit no C# declaration needs for [`MOD_DEFAULT`]).
pub const MOD_VIRTUAL: u16 = MOD_DEFAULT;
/// Java, TypeScript: declared without a body (`abstract`, an interface method, `native`, an
/// overload).
pub const MOD_NO_BODY: u16 = 1 << 7;
/// C#: an explicit interface member (`void I.M()`).
pub const MOD_EXPLICIT: u16 = 1 << 8;
/// C#: the first parameter is the receiver (`this T x`, or an instance member of an
/// `extension(T x)` block).
pub const MOD_RECEIVER: u16 = 1 << 9;
/// TypeScript: the selector or pipe name an Angular decorator gives its class (a bit no TypeScript
/// declaration needs for [`MOD_RECEIVER`]).
pub const MOD_SELECTOR: u16 = MOD_RECEIVER;
/// TypeScript, JavaScript: a local its function returns by name (`return { total }`), so used
/// outside of it (a bit only Rust uses otherwise).
pub const MOD_RETURNED: u16 = MOD_CFG;
/// C#: returns by reference (`ref int M()`; a bit only Rust uses otherwise).
pub const MOD_REF_RESULT: u16 = MOD_SELF;
/// TypeScript: a `namespace`/`module` block (a symbol, not a type).
pub const MOD_NAMESPACE: u16 = 1 << 10;
/// VB: a member of a `Module`, which code names without the module's name.
pub const MOD_MODULE_MEMBER: u16 = MOD_NAMESPACE;
/// Rust: the item carries a `#[cfg(..)]` attribute.
pub const MOD_CFG: u16 = 1 << 11;
/// Rust: takes `self` (by value, `&self` or `&mut self`).
pub const MOD_SELF: u16 = 1 << 12;
/// Rust: `&self` or `&mut self`.
pub const MOD_SELF_REF: u16 = 1 << 13;
/// Rust: `&mut self`.
pub const MOD_SELF_MUT: u16 = 1 << 14;
/// Rust: a method of an impl whose self type is the impl's own type parameter (`impl<S> T for &S`).
pub const MOD_BLANKET: u16 = 1 << 15;
/// Python: a pytest fixture (a bit only Rust uses otherwise).
pub const MOD_FIXTURE: u16 = MOD_BLANKET;

impl Decl {
    pub fn has(&self, m: u16) -> bool {
        self.modifiers & m != 0
    }
}

#[derive(Debug, Clone, Default)]
pub struct CallSite {
    pub callee_name: String,
    pub receiver: Option<ReceiverExpr>,
    pub args: Vec<ArgExpr>,
    pub enclosing_symbol: Option<usize>,
    pub enclosing_type: Option<String>,
    pub line: usize,
    pub byte_offset: usize,
    /// Type arguments written at the call, each without spaces (C# `G<int, string>()`, Java
    /// `o.<T>m()`, TS `f<T>()`); empty when none are.
    pub type_args: Vec<String>,
    /// Bit `i`: argument `i` is written `ref x` or `out x` (C#). VB: [`REF_WRITE`].
    pub ref_args: u32,
}

/// VB, in `CallSite::ref_args` of `FileFacts::method_refs`: a bare name assigned to (`Title = 1`),
/// a field or a property but never a method.
pub const REF_WRITE: u32 = 1;

/// See `FileFacts::generics`.
#[derive(Debug, Clone, Default)]
pub struct Generics {
    /// `class BaseService<T, ID>`: type name and its type parameters.
    pub params: Vec<(String, Vec<String>)>,
    /// `class UserService extends BaseService<User, Long>`: type, supertype, type arguments
    /// (empty for a non-generic supertype, so plain inheritance is recorded too).
    pub supers: Vec<(String, String, Vec<String>)>,
    /// Java: a type, its type parameter and the parameter's bound (`SN<T extends Svc>`).
    pub param_bounds: Vec<(String, String, String)>,
    /// Rust: symbol index, a type parameter in scope there (its own or its `impl`'s), its first
    /// non-callable bound (read by the receiver rules, `resolve/rules.rs`).
    pub sym_bounds: Vec<(usize, String, String)>,
    /// Rust: enum variant and tuple-struct fields (`(owner, field_key, type_raw)`), where
    /// `field_key` is `"Variant.field"`, `"Variant.0"`, or `"0"` (read by `resolve/rules/`).
    pub variant_fields: Vec<(String, String, String)>,
    /// C/C++: each `using A = T;` / `typedef T A;`, class members included, for the rules.
    /// Kotlin, Scala, Swift: each alias of a named type.
    pub aliases: Vec<TypeAlias>,
    /// Scala, Swift: each type parameter and its bound (empty without one), the bytes of the
    /// declaration it belongs to as its scope.
    pub type_params: Vec<TypeAlias>,
    /// C#: symbol index; a type parameter the method or a type around it declares, or a parameter
    /// typed by one with two or more constraints (CS0412: the names never collide); its chased
    /// constraints, written order (of a type's parameter, the first).
    pub cs_constraints: Vec<(usize, String, Vec<String>)>,
    /// C#: `interface IProd<out T>`: type name and each type parameter's `out`, `in` or empty.
    pub variance: Vec<(String, Vec<&'static str>)>,
    /// C#: symbol index of an explicit interface member (`void I.M()`) and the interface as
    /// written, without spaces.
    pub cs_explicit: Vec<(usize, String)>,
    /// C#: the byte of a local (`LocalBinding::decl_byte`) that holds the `new X(..)` of its
    /// declaration as long as it lives, and the class `X` (a simple name that is no alias or
    /// type parameter of the file).
    pub cs_only_new: Vec<(usize, String)>,
    /// C#: each `namespace` of the file, outer first: its start and end byte and its name as
    /// written (`A.B`).
    pub cs_spaces: Vec<(usize, usize, String)>,
    /// C#: the namespaces its `using X;` open.
    pub cs_usings: Vec<String>,
    /// TS: a name the module exports and the local declaration it names (`export { a as b }`:
    /// (b, a); `export default X`, `export default class X`: (default, X)).
    pub ts_exports: Vec<(String, String)>,
    /// TS/JS: the imported names whose `Import` repeats the local name, with what they bind:
    /// `default`, or `*` for the module itself (`x = require('./m')`, JS `import * as x`).
    pub ts_whole: Vec<(String, &'static str)>,
    /// TS: a `const` declarator's byte (`LocalBinding::decl_byte`) and the class `X` of its
    /// `new X(..)` initializer.
    pub ts_const_new: Vec<(usize, String)>,
    /// TS/JS: the byte of a call `obj[key]()` (`CallSite::byte_offset`) and the member that the
    /// constant `key` names, its callee.
    pub ts_computed: Vec<(usize, String)>,
    /// Vue: a name a `v-for` or slot props declare, the byte its declaration starts at (a
    /// `v-for`'s is that of its symbol) and the element it is in sight in.
    pub ts_template: Vec<(String, usize, Span)>,
    /// TS: `declare module "./m" { .. }`: the specifier and the block's start and end byte;
    /// `declare global { .. }`: the specifier is `global`.
    pub ts_augments: Vec<(String, usize, usize)>,
    /// TS/JS: the byte a type's declaration starts at and one type or expression of its `extends`
    /// / `implements` clauses as written (`Store<T, string>`, `ns.I2`, `Timestamped(Base)`).
    pub ts_heritage: Vec<(usize, String)>,
    /// TS: the byte a type's declaration starts at, a type parameter, its bound and its default.
    pub ts_params: Vec<(usize, String, Option<String>, Option<String>)>,
    /// Rust: the byte span of each inline `mod m { .. }` item of the file.
    pub rust_mods: Vec<(usize, usize)>,
    /// Rust: each import's index in `FileFacts::imports`, the byte its `use` starts at and the
    /// span of the block it is written in, outside which it names nothing (all bytes: no block).
    pub rust_use_at: Vec<(usize, usize, (usize, usize))>,
    /// Rust: the byte of a call written through a module path and that path, from the file's own
    /// module (`io` of `io::stdout()`).
    pub rust_path: Vec<(usize, String)>,
    /// Rust: the modules the file declares, and whether inline (`mod m { .. }`, not `mod m;`).
    pub rust_mod_names: Vec<(String, bool)>,
    /// Rust: the byte of each field name a struct literal or pattern writes (`Config { limit, .. }`)
    /// and the struct's type.
    pub rust_struct_fields: Vec<(usize, String)>,
    /// Rust: `impl Tr for X { type N = T; }`: X, Tr, N, T.
    pub rust_assoc: Vec<(String, String, String, String)>,
    /// Rust: `type Res<T, ..> = Result<T, ..>`: an alias whose first type parameter is the first
    /// argument of the type it names, and that type's name.
    pub rust_wraps: Vec<(String, String)>,
    /// Rust: the other aliases of a type with arguments (`type Conns = Vec<Conn>`,
    /// `type Shared<T> = Arc<Mutex<T>>`): name, type parameters, the type as written, its byte.
    pub rust_aliases: Vec<(String, Vec<String>, String, usize)>,
    /// C++: names declared as pointers or arrays, whose types are written without `*` and `[]`:
    /// the symbol index of a parameter or local, none for a field, and how many times.
    pub cxx_ptrs: Vec<(Option<usize>, String, usize)>,
    /// Rust: the calls the source does not write (see [`RustImplied`]).
    pub rust_implied: Vec<RustImplied>,
    /// Rust: the byte of a `*x` whose operand is no reference; `true`: an owned value.
    pub rust_star: Vec<(usize, bool)>,
    /// Rust: `decl_byte` of each `let` whose value is an `Rc` / `Arc` (typed as what it points
    /// to): `x.clone()` is the pointer's own.
    pub rust_rc: Vec<usize>,
    /// Rust: symbol indices of the methods of an `impl<T> Tr for T` (not of `&T`, which only
    /// forwards): any type may have them; `true`: `T` has no bound, so every type has them.
    pub rust_for_all: Vec<(usize, bool)>,
    /// Rust: a fn (symbol index; methods: only the return text is dropped) returning `P::N` or `<P as Tr>::N` of its type parameter
    /// `P`, alone or in one `Option<..>` / `Result<.., _>`: the first parameter written `P`,
    /// `&P` or `&mut P`, and `N`.
    pub rust_proj: Vec<(usize, Option<usize>, String)>,
    /// Rust: symbol indices of the methods of an inherent `impl X<A>` whose self type has a
    /// written argument (`impl Wrap<u8>`).
    pub rust_spec: Vec<usize>,
    /// Ruby: the byte `class Admin::X` starts at and the `Admin` written before its name, dotted.
    pub ruby_outer: Vec<(usize, String)>,
    /// Ruby: the byte a class starts at and its superclass or an included module, as written
    /// (`Admin::Y`).
    pub ruby_super: Vec<(usize, String)>,
    /// Ruby: a class and a supertype that gives its methods to the class itself, not to its
    /// instances (`extend M`, a concern's `ClassMethods`).
    pub ruby_extends: Vec<(String, String)>,
    /// Ruby: the byte of each call site that is a symbol naming the method (`before_action :m`).
    pub ruby_named: Vec<usize>,
    /// Ruby: the blocks given to a class (`Foo.configure { m }`), which may run them on another
    /// object.
    pub ruby_blocks: Vec<Span>,
}

/// Rust: the call `ReceiverExpr` has for `xs.collect()` into a `Vec<_>`: a list of what `xs` gives.
pub const COLLECT_ELEMS: &str = "collect<_>";
/// C++: the call of `f[i]` where some field `f` is a pointer or an array: `operator[]` may not be
/// what it runs.
pub const INDEX_POINTER: &str = "operator[]*";

/// Rust: a call the source does not write: the entry of `FileFacts::method_refs` with this byte
/// offset and callee; `via` the trait it goes through (`Iterator`, `Add`; empty: any method),
/// `weak` a guess (listed `probable`).
#[derive(Debug, Clone, Default)]
pub struct RustImplied {
    pub at: usize,
    pub callee: String,
    pub via: String,
    pub weak: bool,
    /// `deref` sites: the member the use reaches (`x.m()`, `x.f`) or the function a `&x`
    /// argument is passed to; empty: `*x`.
    pub member: String,
    /// The member is called.
    pub call: bool,
    /// `f(&x)`: the argument's index (coercion sites).
    pub arg: Option<usize>,
}

/// Name, aliased type, the declaration's byte, and in a block or a class body the bytes where
/// it is meant.
pub type TypeAlias = (String, String, usize, Option<(usize, usize)>);

/// A type named where no field, parameter, local or call records it (Java `o instanceof T`,
/// `T.class`, `permits T`; C# `AddScoped<T>()`, `typeof(T)`, `T.Max`): a usage of that type for
/// `collect_type_usages`.
#[derive(Debug, Clone)]
pub struct TypeUse {
    /// The type as written (`A`, `p.A`, `A[]`).
    pub raw: String,
    pub line: usize,
    /// What the row names as its place: the enclosing symbol's `qualified_name`, else the type.
    pub enclosing: String,
    /// The row's reason: `instanceof`, `cast`, `type argument`, `static`, `pattern`, ..
    pub reason: &'static str,
}

/// How a host-language string names a table, view or routine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SqlForm {
    /// In a statement: shaped as prose is not, and parsed without error.
    Statement,
    /// Written as SQL writes it (`EXEC close`, `"[dbo].[Order_Close]"`): a use only of what the
    /// repository's SQL defines.
    Named,
    /// The same, but prose may read so too (`delete from orders`).
    Weak,
    /// The whole string, which may be a key of the host's own (`"close_order"`): a use only of
    /// what is defined in the same case.
    Key,
}

/// A table, view or routine named in a host-language string.
#[derive(Debug, Clone)]
pub struct SqlUse {
    /// The name's place; no receiver.
    pub site: CallSite,
    /// The schema written before the name; `?` where the code computes it.
    pub schema: Option<String>,
    pub form: SqlForm,
    /// Run as a routine: `EXEC x`.
    pub routine: bool,
}

impl Generics {
    /// C#: the namespace of byte `at`, dotted; `None` outside any.
    pub fn cs_space(&self, at: usize) -> Option<String> {
        // A definition a diff removed has no place: the file's last namespace.
        let last = self.cs_spaces.last().filter(|_| at >= usize::MAX / 2);
        let at = last.map_or(at, |s| s.0);
        let around = (self.cs_spaces.iter()).filter(|(from, to, _)| (*from..*to).contains(&at));
        let names: Vec<&str> = around.map(|s| s.2.as_str()).collect();
        (!names.is_empty()).then(|| names.join("."))
    }
}

/// An occurrence of a name in a file, no call of it.
#[derive(Debug, Clone, Copy)]
pub struct Spot {
    pub at: usize,
    /// Not in a comment or a string.
    pub code: bool,
    /// After a dot it can be a member read off a value.
    pub member: bool,
}

#[derive(Debug, Clone)]
pub struct FileFacts {
    pub path: PathBuf,
    pub lang: LangId,
    pub imports: Vec<Import>,
    pub types: Vec<TypeDef>,
    pub symbols: Vec<SymbolDef>,
    /// Scala: the body of a `new T { .. }` and its `T`.
    pub anonymous: Vec<(Span, String)>,
    pub calls: Vec<CallSite>,
    /// Methods used as values, not called (`r.Get(path, h.List)`, `this::save`,
    /// `arr.map(this.onClick)`). Kept apart from `calls` because `foo(x.length)` looks the
    /// same; the resolver lists one only when its receiver type defines the method. Python: the
    /// pytest fixtures a test asks for by name, their receiver `Implicit`.
    pub method_refs: Vec<CallSite>,
    /// Locals of module-level code (Python scripts, `const o = new Order()` in a script), which
    /// belongs to no symbol: looked up when a call has no enclosing symbol.
    pub top_locals: Vec<LocalBinding>,
    /// `type Handler = (c: Context) => void`: alias name and function-type text, so a callback
    /// parameter typed by the alias still gives its closure parameters a type. C#: a non-generic
    /// `delegate` declaration, as the `Func<..>`/`Action<..>` of its shape.
    pub fn_aliases: Vec<(String, String)>,
    /// Type parameters and generic supertypes of this file's types (Java and C# so far); lets a
    /// return type `T` of an inherited method become `User` for `extends BaseService<User, Long>`.
    pub generics: Generics,
    /// Written type uses not recorded by a field, param, local or call (Java and C#; Rust: literals
    /// and patterns of a struct).
    pub type_uses: Vec<TypeUse>,
    /// C#: the first byte of the span of each property (a positional record's: its parameter
    /// list) and `event`, and where its text starts behind the attributes.
    pub declared_from: HashMap<usize, usize>,
    /// Kept apart from `calls`: no host-language rule applies to them.
    pub sql_uses: Vec<SqlUse>,
    /// Where the name the file was parsed for stands, read while the tree was there.
    pub spots: Option<(String, Vec<Spot>)>,
}

impl Import {
    pub fn new(
        local_name: impl Into<String>,
        original_name: impl Into<String>,
        module_path: impl Into<String>,
    ) -> Self {
        Self {
            local_name: local_name.into(),
            original_name: original_name.into(),
            module_path: module_path.into(),
        }
    }
}

impl LocalBinding {
    pub fn new(
        name: impl Into<String>,
        decl_byte: usize,
        scope_span: Span,
        source: TypeSource,
    ) -> Self {
        Self {
            name: name.into(),
            decl_byte,
            scope_span,
            source,
        }
    }
}

impl FieldDef {
    /// A field without a value the type could be read from.
    pub fn new(name: impl Into<String>, type_ref: Option<TypeRef>, span: Span) -> Self {
        Self {
            name: name.into(),
            type_ref,
            written: None,
            span,
            init: None,
        }
    }
}

impl CallSite {
    /// A bare call of `name` without arguments, in the type and the symbol it stands in.
    pub fn new(
        name: impl Into<String>,
        enclosing_type: Option<&str>,
        enclosing_symbol: Option<usize>,
        line: usize,
        byte_offset: usize,
    ) -> Self {
        Self {
            callee_name: name.into(),
            enclosing_symbol,
            enclosing_type: enclosing_type.map(str::to_string),
            line,
            byte_offset,
            ..Default::default()
        }
    }
}

impl ReceiverExpr {
    /// What a variable holds that is given this call's or creation's value.
    pub fn value(self) -> Option<TypeSource> {
        match self {
            ReceiverExpr::Constructed(t) => Some(TypeSource::Constructed(t)),
            ReceiverExpr::CallChain {
                receiver,
                method,
                arg_count,
            } => {
                let receiver = receiver.map(Arc::unwrap_or_clone);
                Some(TypeSource::call(receiver, method, arg_count))
            }
            r @ ReceiverExpr::Lookup { .. } => Some(TypeSource::Receiver(r)),
            _ => None,
        }
    }

    pub fn call(
        receiver: Option<Arc<ReceiverExpr>>,
        method: impl Into<String>,
        arg_count: usize,
    ) -> Self {
        let method = method.into();
        Self::CallChain {
            receiver,
            method,
            arg_count,
        }
    }
}

impl ArgExpr {
    pub fn call(
        receiver: Option<Arc<ReceiverExpr>>,
        method: impl Into<String>,
        arg_count: usize,
    ) -> Self {
        let method = method.into();
        Self::Call {
            receiver,
            method,
            arg_count,
        }
    }
}

impl TypeSource {
    pub fn call(
        receiver: Option<ReceiverExpr>,
        method: impl Into<String>,
        arg_count: usize,
    ) -> Self {
        let method = method.into();
        Self::CallReturn {
            receiver,
            method,
            arg_count,
        }
    }

    pub fn field(receiver: ReceiverExpr, field: impl Into<String>) -> Self {
        let field = field.into();
        Self::FieldAccess { receiver, field }
    }
}

impl SymbolDef {
    /// `Owner.name`, or the bare name of a free symbol.
    pub fn qualified_name(&self) -> String {
        match &self.owner_type {
            Some(owner) => format!("{owner}.{}", self.name),
            None => self.name.clone(),
        }
    }
}

/// Serde's `skip_serializing_if` for counts left out at zero.
pub fn is_zero(n: &usize) -> bool {
    *n == 0
}

impl FileFacts {
    /// Drops `Opaque` module-level bindings that hide nothing: only a typed binding of the same
    /// name makes one matter, and closures can add thousands of them. Dart keeps them: a
    /// top-level variable hides an inherited member from a bare call.
    pub fn prune_opaque_top_locals(&mut self) {
        let dart = self.lang == LangId::Dart;
        let typed: std::collections::HashSet<String> = self
            .top_locals
            .iter()
            .filter(|b| !matches!(b.source, TypeSource::Opaque))
            .map(|b| b.name.clone())
            .collect();
        self.top_locals
            .retain(|b| dart || !matches!(b.source, TypeSource::Opaque) || typed.contains(&b.name));
        // Sorted by name so lookups bisect: a script can hold tens of thousands of callbacks.
        self.top_locals
            .sort_by(|a, b| a.name.cmp(&b.name).then(a.decl_byte.cmp(&b.decl_byte)));
    }

    /// The `top_locals` of one name, by declaration (needs the sorted order).
    pub fn top_named(&self, name: &str) -> &[LocalBinding] {
        let lo = self.top_locals.partition_point(|b| b.name.as_str() < name);
        let hi = self.top_locals.partition_point(|b| b.name.as_str() <= name);
        &self.top_locals[lo..hi]
    }

    /// The module-level binding of `name` visible at `byte_offset` (needs the sorted order).
    pub fn top_local(&self, name: &str, byte_offset: usize, ci: bool) -> Option<&LocalBinding> {
        let visible =
            |b: &&LocalBinding| b.decl_byte < byte_offset && byte_offset <= b.scope_span.end_byte;
        if ci {
            return self
                .top_locals
                .iter()
                .filter(|b| eq_ignore_case(&b.name, name))
                .filter(visible)
                .max_by_key(|b| b.decl_byte);
        }
        let bucket = self.top_named(name);
        // Sorted by declaration: walking back from the last one before the use, the first whose
        // scope still covers it is the latest visible binding.
        let before = bucket.partition_point(|b| b.decl_byte < byte_offset);
        bucket[..before].iter().rev().find(|b| visible(b))
    }

    pub fn empty(path: &std::path::Path, lang: LangId) -> Self {
        Self {
            path: path.to_path_buf(),
            lang,
            imports: Vec::new(),
            types: Vec::new(),
            symbols: Vec::new(),
            anonymous: Vec::new(),
            calls: Vec::new(),
            method_refs: Vec::new(),
            top_locals: Vec::new(),
            fn_aliases: Vec::new(),
            generics: Generics::default(),
            type_uses: Vec::new(),
            declared_from: HashMap::new(),
            sql_uses: Vec::new(),
            spots: None,
        }
    }
}
