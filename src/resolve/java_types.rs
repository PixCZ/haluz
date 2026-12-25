//! Which type a Java name means (JLS 6.4.1, 6.5.5, 7.5, 8.5): the member types of the classes
//! around it, inherited ones included, its file's types, imports, package and `.*` imports. For
//! the names several types of the repository share; `decide_home` in `twins.rs` asks here.

use super::twins::{GLOBAL, LIBRARY, family, written_parts};
use super::*;
use crate::ir::fold_case;
use crate::lang::csharp::STATIC_USING;

/// What a type name turned out to mean.
enum JavaType<'a> {
    /// Type `.1` of the file.
    Type(&'a FileFacts, usize),
    /// Declared in this file, which is not loaded.
    Unread(PathBuf),
    /// An import names it, and the repository has no such type.
    Outside,
    /// Nothing the name is looked up in declares it.
    Nowhere,
    /// An unread type above may declare it.
    Open,
}

/// The supertypes of a type that are the repository's, and whether one is still to be read.
#[derive(Clone, Default)]
pub(super) struct Above(Vec<(PathBuf, usize)>, bool);

/// A file's local classes, each with the span of the method it is declared in.
type Locals = Arc<Vec<(usize, Span)>>;

/// The types a session's files declare above each of their types, and the files to load to see
/// the rest.
#[derive(Default)]
pub(super) struct JavaSupers {
    above: RefCell<HashMap<(PathBuf, usize), Above>>,
    unread: RefCell<Vec<PathBuf>>,
    locals: RefCell<HashMap<PathBuf, Locals>>,
}

impl JavaSupers {
    pub(super) fn forget(&mut self) {
        self.above.get_mut().clear();
        self.locals.get_mut().clear();
    }
}

/// The text of `t`'s declaration before its name: annotations, modifiers and the keyword.
fn modifiers<'s>(src: &'s str, t: &TypeDef) -> &'s str {
    let text = src.get(t.span.start_byte..t.span.end_byte).unwrap_or("");
    let keyword = ["class ", "interface ", "enum ", "record "].iter();
    keyword
        .filter_map(|k| text.find(&format!("{k}{}", t.name)))
        .min()
        .map_or("", |i| &text[..i])
}

impl QuerySession {
    /// The home of the type `name` (qualified by `qual`) that `facts`' file writes at byte `at`:
    /// `LIBRARY` when it is none of the loaded ones, `None` when nothing tells.
    pub(super) fn java_home(
        &self,
        facts: &FileFacts,
        qual: Option<&str>,
        name: &str,
        at: Option<usize>,
    ) -> Option<String> {
        let found = match qual {
            Some(q) => self.java_path(facts, &format!("{q}.{name}"), at),
            None => self.java_name(facts, name, at),
        };
        match found {
            JavaType::Type(f, i) => self.type_home(&f.path, i),
            JavaType::Outside => Some(LIBRARY.to_string()),
            // None of the loaded ones; a chain may go on through it.
            JavaType::Unread(_) => {
                self.java_read(found);
                Some(LIBRARY.to_string())
            }
            JavaType::Open => None,
            // `Map.Entry` where the repository has no `Map`.
            JavaType::Nowhere => {
                let head = qual?.split('.').next()?;
                (head.starts_with(char::is_uppercase)
                    && !self.named_types.contains_key(&fold_case(head)))
                .then(|| LIBRARY.to_string())
            }
        }
    }

    /// Whether `raw` writes a type `name` that is none of the loaded ones, though one of them
    /// has its name: `java.lang.Thread` (JLS 6.5.5.2) beside a member type `Main.Thread`, or the
    /// `beta.Order` an import names where only `alpha.Order` is read yet.
    pub(super) fn java_elsewhere(
        &self,
        f: &FileFacts,
        raw: &str,
        name: &str,
        at: Option<usize>,
    ) -> bool {
        let Some(e) = self.named_types.get(&fold_case(name)) else {
            return false;
        };
        let homes = || (e.entries().iter()).filter_map(|(p, i, ..)| self.type_home(p, *i));
        let found = match written_parts(f, raw, name).0 {
            Some(q) => {
                let within = |h: String| q == h || q.starts_with(&format!("{h}."));
                if !q.starts_with(|c: char| c.is_ascii_lowercase()) || homes().any(within) {
                    return false;
                }
                self.java_path(f, &format!("{q}.{name}"), at)
            }
            None if e.entries().iter().any(|e| e.0 == f.path) => return false,
            None => match java_import(f, name) {
                Some(i) => self.java_full_path(f, &i.module_path),
                None => {
                    let package = self.home_at(&f.path, LangId::Java, 0);
                    match self.java_top(f, &package, name) {
                        JavaType::Nowhere => return false,
                        found => found,
                    }
                }
            },
        };
        match self.java_read(found) {
            JavaType::Type(..) => false,
            // Read next, which tells.
            _ => true,
        }
    }

    /// The files that must be loaded to see all the types above those asked for, each once.
    pub(super) fn take_java_unread(&mut self) -> Vec<PathBuf> {
        let mut files = std::mem::take(self.java_supers.unread.get_mut());
        files.sort();
        files.dedup();
        files
    }

    fn java_locals(&self, f: &FileFacts) -> Locals {
        let memo = &self.java_supers.locals;
        if let Some(hit) = (memo.try_borrow().ok()).and_then(|m| m.get(&f.path).cloned()) {
            return hit;
        }
        let out = Arc::new(local_classes(f));
        if let Ok(mut m) = memo.try_borrow_mut() {
            m.insert(f.path.clone(), out.clone());
        }
        out
    }

    /// JLS 6.3: the local class `name` seen at `at`: after its declaration, in its method.
    // shortcut: its block is taken to be the whole method.
    pub(super) fn java_local(&self, f: &FileFacts, name: &str, at: usize) -> Option<(usize, Span)> {
        (self.java_locals(f).iter().rev())
            .filter(|(_, m)| m.start_byte <= at && at < m.end_byte)
            .find(|(i, _)| f.types[*i].name == name && f.types[*i].span.start_byte <= at)
            .copied()
    }

    /// A simple name, looked up from the innermost class around `at` outward.
    fn java_name<'a>(&'a self, f: &'a FileFacts, name: &str, at: Option<usize>) -> JavaType<'a> {
        // A definition a diff removed has no place.
        let at = at.filter(|a| *a < usize::MAX / 2);
        let own = |i: &usize| f.types[*i].name == name;
        if let Some(a) = at {
            let local = self.java_local(f, name, a);
            // A type's header, pinned at its start, is outside it.
            let mut around: Vec<usize> = (0..f.types.len())
                .filter(|i| f.types[*i].span.start_byte < a && a < f.types[*i].span.end_byte)
                .collect();
            around.sort_by_key(|i| std::cmp::Reverse(f.types[*i].span.start_byte));
            for i in around {
                // A method's local class is nearer than the members of the class around both.
                if let Some((l, _)) = local.filter(|(_, m)| within(m, &f.types[i].span)) {
                    return JavaType::Type(f, l);
                }
                if own(&i) {
                    return JavaType::Type(f, i);
                }
                match self.java_member(f, i, name) {
                    JavaType::Nowhere => {}
                    found => return found,
                }
            }
        }
        let package = self.home_at(&f.path, LangId::Java, 0);
        let declared: Vec<usize> = (0..f.types.len()).filter(own).collect();
        match declared.as_slice() {
            // Text read from elsewhere, whose place is not known.
            [i] if at.is_none() => return JavaType::Type(f, *i),
            [_, _, ..] if at.is_none() => return JavaType::Open,
            _ => {}
        }
        if let Some(i) = declared.into_iter().find(|i| is_top(f, *i)) {
            return JavaType::Type(f, i);
        }
        if let Some(i) = java_import(f, name) {
            return match self.java_full_path(f, &i.module_path) {
                JavaType::Nowhere => JavaType::Outside,
                found => found,
            };
        }
        match self.java_top(f, &package, name) {
            JavaType::Nowhere => {}
            found => return found,
        }
        let src = self.sources.get(&f.path).map_or("", String::as_str);
        let mut opened = JavaType::Nowhere;
        for w in wildcard_imports(src) {
            let found = match self.java_top(f, w, name) {
                JavaType::Nowhere => match self.java_full_path(f, w) {
                    JavaType::Type(g, i) => self.java_member(g, i, name),
                    _ => continue,
                },
                found => found,
            };
            match (&opened, &found) {
                (_, JavaType::Nowhere) => {}
                (JavaType::Type(a, i), JavaType::Type(b, j)) if a.path == b.path && i == j => {}
                (JavaType::Nowhere, _) => opened = found,
                _ => return JavaType::Open,
            }
        }
        opened
    }

    /// `T`, `Outer.T` or `a.b.Outer.T`.
    fn java_path<'a>(&'a self, f: &'a FileFacts, path: &str, at: Option<usize>) -> JavaType<'a> {
        let Some((head, rest)) = path.split_once('.') else {
            return self.java_name(f, path, at);
        };
        match self.java_name(f, head, at) {
            JavaType::Nowhere => self.java_full_path(f, path),
            found => self.java_below(found, rest),
        }
    }

    /// The type `path` names from its package down, as an import writes it.
    fn java_full_path<'a>(&'a self, f: &'a FileFacts, path: &str) -> JavaType<'a> {
        for (dot, _) in path.match_indices('.') {
            let (name, rest) = match path[dot + 1..].split_once('.') {
                Some((name, rest)) => (name, rest),
                None => (&path[dot + 1..], ""),
            };
            match self.java_top(f, &path[..dot], name) {
                JavaType::Nowhere => {}
                found if rest.is_empty() => return found,
                found => return self.java_below(found, rest),
            }
        }
        JavaType::Nowhere
    }

    /// The member type `path` (`Middle.Inner`) of `owner`.
    fn java_below<'a>(&'a self, mut owner: JavaType<'a>, path: &str) -> JavaType<'a> {
        for name in path.split('.') {
            owner = match owner {
                JavaType::Type(f, i) => self.java_member(f, i, name),
                other => return self.java_read(other),
            };
        }
        owner
    }

    /// `ty`, whose members are asked for: its file is noted when it is not loaded.
    fn java_read<'a>(&self, ty: JavaType<'a>) -> JavaType<'a> {
        let JavaType::Unread(file) = ty else {
            return ty;
        };
        if let Ok(mut unread) = self.java_supers.unread.try_borrow_mut() {
            unread.push(file);
        }
        JavaType::Open
    }

    /// The top-level type `name` of `package`; of several (a multi-release jar's sources), one
    /// beside `f`.
    fn java_top<'a>(&'a self, f: &FileFacts, package: &str, name: &str) -> JavaType<'a> {
        let entries = (self.named_types.get(&fold_case(name))).map_or(&[][..], |e| e.entries());
        let found = (entries.iter())
            .filter(|e| e.3 == family(LangId::Java))
            .filter_map(|(p, i, home, _)| Some((self.files.get(p)?, *i, home)))
            .filter(|(g, i, home)| {
                g.types.get(*i).is_some_and(|t| t.name == name)
                    && match home {
                        Some(h) => h == package,
                        None => self.type_home(&g.path, *i).is_some_and(|h| h == package),
                    }
                    // Kotlin's and Scala's nested types have their package's home.
                    && (g.lang == LangId::Java || is_top(g, *i))
            })
            .min_by_key(|(g, ..)| g.path.parent() != f.path.parent());
        if let Some((g, i, _)) = found {
            return JavaType::Type(g, i);
        }
        // shortcut: a type in a file of another name is not found until something loads it.
        let dir: PathBuf = package.split('.').collect();
        let last = package.rsplit('.').next().unwrap_or(package);
        let beside = |p: &&PathBuf| {
            p.parent().is_some_and(|d| match package {
                GLOBAL => f.path.parent() == Some(d),
                // Kotlin may leave out the start of the package: `com.acme.a` in `src/a`.
                _ => {
                    d.ends_with(&dir)
                        || p.extension().is_some_and(|x| x == "kt") && d.ends_with(last)
                }
            })
        };
        (self
            .files_by_name
            .get(&flat_name(name))
            .into_iter()
            .flatten())
        .filter(|p| {
            p.file_stem().is_some_and(|s| s == name)
                && p.extension()
                    .is_some_and(|x| x == "java" || x == "kt" || x == "scala")
        })
        .filter(beside)
        .filter(|p| !self.files.contains_key(*p))
        .min_by_key(|p| !p.parent().is_some_and(|d| d.ends_with(&dir)))
        .map_or(JavaType::Nowhere, |p| JavaType::Unread(p.clone()))
    }

    /// The member type `name` of type `i` of `f`: its own, else one it inherits (JLS 8.5).
    fn java_member<'a>(&'a self, f: &'a FileFacts, i: usize, name: &str) -> JavaType<'a> {
        let own = |g: &FileFacts, i: usize| {
            (0..g.types.len()).find(|j| {
                g.types[*j].name == name
                    && within(&g.types[*j].span, &g.types[i].span)
                    && outer_type(g, *j) == Some(i)
                    && !(self.java_locals(g).iter()).any(|(l, _)| l == j)
            })
        };
        if let Some(j) = own(f, i) {
            return JavaType::Type(f, j);
        }
        // Nothing above declares a name the repository does not.
        let known = self.named_types.contains_key(&fold_case(name));
        let mut open = false;
        let mut seen = HashSet::from([(&f.path, i)]);
        let mut todo = std::collections::VecDeque::from([(f, i)]);
        let package = |g: &FileFacts| self.home_at(&g.path, LangId::Java, 0);
        while let Some((g, i)) = todo.pop_front() {
            let Above(above, unread) = self.java_above(g, i);
            open |= unread;
            for (p, k) in above {
                let Some((path, g)) = self.files.get_key_value(&p) else {
                    continue;
                };
                if !seen.insert((path, k)) {
                    continue;
                }
                if known && let Some(j) = own(g, k) {
                    let src = self.sources.get(path).map_or("", String::as_str);
                    let words = modifiers(src, &g.types[j]);
                    let says = |w: &str| has_word(words, w);
                    let inherited = !says("private")
                        && (says("public")
                            || says("protected")
                            || g.lang != LangId::Java
                            || g.types[k].kind == TypeKind::Interface
                            || package(g) == package(f));
                    if inherited {
                        return JavaType::Type(g, j);
                    }
                }
                todo.push_back((g, k));
            }
        }
        match open {
            true => JavaType::Open,
            false => JavaType::Nowhere,
        }
    }

    /// The types the header of type `i` of `f` names.
    fn java_above(&self, f: &FileFacts, i: usize) -> Above {
        let key = (f.path.clone(), i);
        if let Some(hit) =
            (self.java_supers.above.try_borrow().ok()).and_then(|m| m.get(&key).cloned())
        {
            return hit;
        }
        let keep = |a: &Above| {
            if let Ok(mut m) = self.java_supers.above.try_borrow_mut() {
                m.insert(key.clone(), a.clone());
            }
        };
        // A header that needs itself (`class A extends B.X`, `class B extends A.Y`) ends here.
        keep(&Above(Vec::new(), true));
        let t = &f.types[i];
        let src = self.sources.get(&f.path).map_or("", String::as_str);
        let text = rules::type_source(src, t);
        let mut out = Above::default();
        for sup in &t.supertypes {
            let raw = rules::written_super(text, &t.name, sup).unwrap_or(sup);
            match self.java_read(self.java_path(f, raw, Some(t.span.start_byte))) {
                JavaType::Type(g, j) => out.0.push((g.path.clone(), j)),
                JavaType::Open => out.1 = true,
                _ => {}
            }
        }
        keep(&out);
        out
    }
}

/// The import that names the type `name` itself; `import static a.T.*` names `T`'s members.
fn java_import<'a>(f: &'a FileFacts, name: &str) -> Option<&'a Import> {
    (f.imports.iter()).find(|i| i.local_name == name && !i.module_path.starts_with(STATIC_USING))
}

fn within(s: &Span, o: &Span) -> bool {
    o.start_byte <= s.start_byte && s.end_byte <= o.end_byte
}

/// Whether no type is around type `i` of `f`.
fn is_top(f: &FileFacts, i: usize) -> bool {
    let s = &f.types[i].span;
    !(f.types.iter().enumerate()).any(|(j, o)| j != i && within(s, &o.span))
}

/// The local classes of `f`, each with the span of the method it is declared in.
fn local_classes(f: &FileFacts) -> Vec<(usize, Span)> {
    let types = f.types.iter().enumerate().map(|(i, t)| (&t.span, Some(i)));
    let methods = (f.symbols.iter())
        .filter(|s| s.kind != SymbolKind::Variable)
        .map(|s| (&s.span, None));
    let mut all: Vec<(&Span, Option<usize>)> = types.chain(methods).collect();
    all.sort_by_key(|(s, i)| (s.start_byte, std::cmp::Reverse(s.end_byte), i.is_none()));
    let (mut around, mut out) = (Vec::<(&Span, Option<usize>)>::new(), Vec::new());
    for (span, i) in all {
        while around.last().is_some_and(|(o, _)| !within(span, o)) {
            around.pop();
        }
        match (i, around.last()) {
            (Some(i), Some((method, None))) => out.push((i, **method)),
            // A record's implicit constructor has the record's own span.
            (None, Some((o, _))) if o.start_byte == span.start_byte => continue,
            _ => {}
        }
        around.push((span, i));
    }
    out
}

/// The innermost type around type `i` of `f`.
fn outer_type(f: &FileFacts, i: usize) -> Option<usize> {
    let s = &f.types[i].span;
    (0..f.types.len())
        .filter(|j| *j != i && within(s, &f.types[*j].span))
        .min_by_key(|j| f.types[*j].span.end_byte - f.types[*j].span.start_byte)
}
