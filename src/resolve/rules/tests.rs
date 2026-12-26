use std::collections::HashSet;
use std::path::PathBuf;

use super::cxx::{cxx_scopes, ns_in};
use super::go::go_embedded;
use super::types::tuple_elem;
use super::{Confidence, FileCtx, Only, callers, family};
use crate::ir::{FileFacts, LangId};
use crate::resolve::twins::GLOBAL;

use super::*;

/// Calls of `owner.name` the rules find among the Rust `files` (path under `/x/src/`, source),
/// as `(file, line, label, reason)`; with `only`, in the rules-only mode with the queried
/// owner declared in `def_file` and `external` taken from another crate by every file.
fn run(
    files: &[(&str, &str)],
    owner: &str,
    name: &str,
    only: Option<(&str, &[&str])>,
) -> Vec<(String, usize, Confidence, String)> {
    run_q(files, owner, name, only, None, None).0
}

/// [`run`] for a bare name (its definitions' owners, whether one is a free function) or a
/// free function's named file `home`; also gives the count of calls left out untyped.
fn run_q(
    files: &[(&str, &str)],
    owner: &str,
    name: &str,
    only: Option<(&str, &[&str])>,
    bare: Option<(&[String], bool)>,
    home: Option<&str>,
) -> (Vec<(String, usize, Confidence, String)>, usize) {
    let facts: Vec<FileFacts> = (files.iter())
        .filter_map(|(p, src)| {
            crate::lang::parse_file(&PathBuf::from(format!("/x/src/{p}")), src.as_bytes())
        })
        .collect();
    let pairs: Vec<(&FileFacts, &str)> =
        facts.iter().zip(files).map(|(f, (_, s))| (f, *s)).collect();
    let ctx: Vec<FileCtx> = (files.iter())
        .map(|(p, _)| FileCtx {
            key: p.trim_end_matches(".rs").replace('/', "."),
            external: only.map_or_else(HashSet::new, |(_, e)| {
                e.iter().map(|s| (*s).to_string()).collect()
            }),
            crates: Vec::new(),
            pkgs: Vec::new(),
            lib: String::new(),
            dart: Vec::new(),
        })
        .collect();
    // The definition: the first symbol of the name in the named file.
    let def_files: Vec<(PathBuf, usize)> = only
        .map(|(d, _)| {
            let p = PathBuf::from(format!("/x/src/{d}"));
            let at = (facts.iter().find(|f| f.path == p))
                .and_then(|f| f.symbols.iter().find(|s| s.name == name))
                .map_or(0, |s| s.span.start_byte);
            vec![(p, at)]
        })
        .unwrap_or_default();
    let home = home.map(|h| PathBuf::from(format!("/x/src/{h}")));
    let o = only.map(|_| Only {
        ctx: &ctx,
        def_files: &def_files,
        bare,
        home: home.as_deref(),
        langs: &[LangId::Rust, LangId::Cpp],
        headers: true,
        judged: None,
        meant: None,
        named: None,
        pin: None,
        fits: None,
        owners: &[],
        signed: false,
        any_count: false,
        explicit_too: false,
        asks: None,
    });
    // The first file's language family: Rust, or C++ for `.cpp`/`.hpp` fixtures.
    let lang = facts.first().map_or(LangId::Rust, |f| f.lang);
    let (_, flags) = family(lang);
    let found = callers(&pairs, owner, name, flags, o.as_ref());
    let (hits, unresolved) = (found.hits, found.unresolved);
    let mut out: Vec<_> = (hits.into_iter())
        .filter_map(|(fi, ci, l, r)| {
            let line = facts.get(fi)?.calls.get(ci)?.line;
            Some((files.get(fi)?.0.to_string(), line, l, r))
        })
        .collect();
    out.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
    (out, unresolved.len())
}

#[test]
fn tuple_elem_reads_top_level_elements() {
    assert_eq!(tuple_elem("&((Order, _), Invoice)", 1), Some("Invoice"));
    assert_eq!(tuple_elem("(Order, _)", 1), None);
    assert_eq!(tuple_elem("Vec<A>", 0), None);
}

#[test]
fn assoc_arg_and_self_proj_read_associated_types() {
    use super::types::{assoc_arg, self_proj};
    assert_eq!(assoc_arg("Output = Order"), Some(("Output", "Order")));
    assert_eq!(assoc_arg("Order"), None);
    assert_eq!(self_proj("Self::Item"), Some("Item"));
    assert_eq!(self_proj("&<Self as Tr>::Out"), Some("Out"));
    assert_eq!(self_proj("Option<Self::Item>"), None);
    assert_eq!(self_proj("fmt::Result"), None);
}

const REPO: &str = "pub struct Repo;\nimpl Repo { pub fn save(&self) {} }\n";

#[test]
fn field_and_return_type_the_receiver() {
    let svc = "use crate::repo::Repo;\npub struct Svc { repo: Repo }\nimpl Svc {\n\
               fn get(&self) -> Repo { Repo }\n\
               fn go(&self) {\n self.repo.save();\n self.get().save();\n }\n}\n";
    let got = run(
        &[("repo.rs", REPO), ("svc.rs", svc)],
        "Repo",
        "save",
        Some(("repo.rs", &[])),
    );
    let want = [
        ("svc.rs", 6, Confidence::Exact, "Repo (field .repo)"),
        ("svc.rs", 7, Confidence::Exact, "Repo (inferred via get())"),
    ];
    assert_eq!(got.len(), 2, "{got:?}");
    for ((f, l, c, r), w) in got.iter().zip(want) {
        assert_eq!((f.as_str(), *l, *c, r.as_str()), w);
    }
}

#[test]
fn reexported_alias_names_the_type_across_modules() {
    let lib = "mod repo;\npub use crate::repo::Repo as Store;\n";
    let user = "use crate::Store;\nfn go(s: Store) {\n s.save();\n}\n";
    let got = run(
        &[("repo.rs", REPO), ("lib.rs", lib), ("user.rs", user)],
        "Repo",
        "save",
        Some(("repo.rs", &[])),
    );
    assert_eq!(got.len(), 1, "{got:?}");
    assert_eq!((got[0].1, got[0].2), (3, Confidence::Exact));
    assert_eq!(got[0].3, "Repo (param)");
}

#[test]
fn a_trait_object_reaches_the_implementor_by_hierarchy() {
    // `Mem: Store`: a `&dyn Store` may be a `Mem`, whose own `save` overrides the default.
    let src = "pub trait Store { fn save(&self) {} }\n\
               pub struct Mem;\nimpl Store for Mem { fn save(&self) {} }\n\
               fn go(s: &dyn Store) {\n s.save();\n}\n";
    let got = run(&[("m.rs", src)], "Mem", "save", Some(("m.rs", &[])));
    assert_eq!(got.len(), 1, "{got:?}");
    assert_eq!(got[0].2, Confidence::Hierarchy);
    assert!(got[0].3.contains("via hierarchy (param)"), "{got:?}");
}

#[test]
fn untyped_receiver_is_listed_only_when_no_other_type_defines_the_name() {
    // A receiver the extractor did not parse: no type, and nothing says it is external.
    let call = "fn go(r: &R) {\n let x = 1;\n pick!(r).save();\n}\n";
    let got = run(
        &[("repo.rs", REPO), ("c.rs", call)],
        "Repo",
        "save",
        Some(("repo.rs", &[])),
    );
    assert_eq!(got.len(), 1, "{got:?}");
    assert_eq!(
        (got[0].2, got[0].3.as_str()),
        (Confidence::Unresolved, super::super::UNKNOWN_RECEIVER)
    );
    let other = "pub struct Other;\nimpl Other { pub fn save(&self) {} }\n";
    let got = run(
        &[("repo.rs", REPO), ("c.rs", call), ("other.rs", other)],
        "Repo",
        "save",
        Some(("repo.rs", &[])),
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn a_local_shadows_the_parameter() {
    let other = "pub struct Other;\nimpl Other { pub fn save(&self) {} }\n";
    let call = "use crate::repo::Repo;\nuse crate::other::Other;\n\
                fn go(r: Repo) {\n r.save();\n let r = Other;\n r.save();\n}\n";
    let got = run(
        &[("repo.rs", REPO), ("other.rs", other), ("c.rs", call)],
        "Repo",
        "save",
        Some(("repo.rs", &[])),
    );
    let lines: Vec<usize> = got.iter().map(|g| g.1).collect();
    assert_eq!(lines, [4], "{got:?}");
}

#[test]
fn same_named_types_in_two_modules_are_two_types() {
    let client = "pub struct Client;\nimpl Client { pub fn send(&self) {} }\n";
    let call = "use crate::billing::Client;\nfn go(c: Client) {\n c.send();\n}\n";
    let files = [
        ("billing/mod.rs", client),
        ("shipping/mod.rs", client),
        ("main.rs", call),
    ];
    let got = run(&files, "Client", "send", Some(("billing/mod.rs", &[])));
    assert_eq!(got.len(), 1, "{got:?}");
    assert_eq!(got[0].2, Confidence::Exact);
    assert_eq!(got[0].3, "billing.mod.Client (param)");
    assert!(run(&files, "Client", "send", Some(("shipping/mod.rs", &[]))).is_empty());
}

#[test]
fn a_library_type_is_not_the_repository_type() {
    let call = "use log_crate::Repo;\nfn go(r: Repo) {\n r.save();\n}\n";
    let files = [("repo.rs", REPO), ("c.rs", call)];
    assert!(run(&files, "Repo", "save", Some(("repo.rs", &["Repo"]))).is_empty());
    assert_eq!(run(&files, "Repo", "save", Some(("repo.rs", &[]))).len(), 1);
}

#[test]
fn add_mode_caps_nothing_itself_and_gives_no_reason() {
    let call = "use crate::repo::Repo;\nfn go(r: Repo) {\n r.save();\n}\n";
    let got = run(&[("repo.rs", REPO), ("c.rs", call)], "Repo", "save", None);
    assert_eq!(got.len(), 1, "{got:?}");
    assert_eq!(
        (got[0].2, got[0].3.as_str()),
        (Confidence::Exact, "receiver rules")
    );
}

#[test]
fn a_closure_parameter_takes_the_callback_type_of_the_callee() {
    let src = "pub struct Order;\nimpl Order { pub fn ship(&self) {} }\n\
               pub struct Svc;\nimpl Svc { fn each<F: Fn(&Order)>(&self, f: F) {} }\n\
               fn each<F: Fn(&Order)>(xs: &[Order], f: F) {}\n\
               fn go(v: Vec<Order>, s: Svc) {\n each(&v, |o| o.ship());\n s.each(|p| p.ship());\n}\n";
    let got = run(&[("o.rs", src)], "Order", "ship", Some(("o.rs", &[])));
    let lines: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
    assert_eq!(
        lines,
        [(7, Confidence::Exact), (8, Confidence::Exact)],
        "{got:?}"
    );
}

#[test]
fn an_import_in_another_file_does_not_make_a_name_external() {
    // `amount` bound by a pattern the facts do not record: of unknown type, listed weakly;
    // another file's `use m::amount` does not name it.
    let money = "pub struct Amount;\nimpl Amount { pub fn cents(&self) -> i64 { 0 } }\n";
    let call = "fn go(t: u8) {\n match t {\n  Some(amount) => { amount.cents(); }\n }\n}\n";
    let other = "use crate::macros::amount;\nfn x() {}\n";
    let files = [("money.rs", money), ("c.rs", call), ("o.rs", other)];
    let got = run(&files, "Amount", "cents", Some(("money.rs", &[])));
    assert_eq!(got.len(), 1, "{got:?}");
    assert_eq!(got[0].2, Confidence::Unresolved);
    // A value of an unknown function's: unknown too.
    let call = "fn go(s: &str) {\n let l = serde_json::from_str(s).unwrap();\n l.cents();\n}\n";
    let got = run(
        &[("money.rs", money), ("c.rs", call)],
        "Amount",
        "cents",
        Some(("money.rs", &[])),
    );
    assert_eq!(
        (got.len(), got.first().map(|g| g.2)),
        (1, Some(Confidence::Unresolved))
    );
}

#[test]
fn a_rename_is_exact_through_a_child_module_and_probable_where_unfollowed() {
    // `inner/mod.rs` re-exports `deep::Engine`: `deep` is its own child module.
    let main = "mod inner;\nuse inner::Motor;\nfn go(a: Motor) {\n a.start();\n}\n";
    let deep = "pub struct Engine;\nimpl Engine { pub fn start(&self) {} }\n";
    for (inner, want) in [
        (
            "pub mod deep;\npub use deep::Engine as Motor;\n",
            Confidence::Exact,
        ),
        // A path into no loaded file: the rename is not followed to its declaration.
        ("pub use gone::Engine as Motor;\n", Confidence::Probable),
    ] {
        let files = [
            ("main.rs", main),
            ("inner/mod.rs", inner),
            ("inner/deep.rs", deep),
        ];
        let got = run(&files, "Engine", "start", Some(("inner/deep.rs", &[])));
        assert_eq!(got.len(), 1, "{got:?}");
        assert_eq!(got[0].2, want, "{inner}: {got:?}");
    }
}

#[test]
fn a_bare_name_lists_every_call_and_a_method_on_another_type_weakly() {
    let src = "use std::fs::File;\nmod util { pub fn save(n: i32) {} }\n\
               pub struct Repo;\nimpl Repo { pub fn save(&self, n: i32) {} }\n\
               fn go(r: Repo, f: File, s: String) {\n r.save(1);\n util::save(2);\n \
               f.save(3);\n s.save(4);\n Repo::save(&r, 5);\n}\n";
    let owners = ["Repo".to_string()];
    let (got, _) = run_q(
        &[("m.rs", src)],
        "",
        "save",
        Some(("m.rs", &[])),
        Some((&owners, true)),
        None,
    );
    let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
    // `s.save(4)` on a built-in `String` is no call of the repository's.
    let want = [
        (6, Confidence::Exact),
        (7, Confidence::Exact),
        (8, Confidence::Probable),
        (10, Confidence::Exact),
    ];
    assert_eq!(rows, want, "{got:?}");
    let (got, _) = run_q(
        &[("m.rs", src)],
        "",
        "save",
        Some(("m.rs", &[])),
        Some((&owners, false)),
        None,
    );
    assert_eq!(
        got.iter().find(|g| g.1 == 8).map(|g| g.2),
        Some(Confidence::Exact)
    );
}

#[test]
fn a_named_file_keeps_the_calls_of_files_calling_their_own_function() {
    let main = "fn helper() {}\nfn main() {\n helper();\n}\n";
    let g = "pub fn helper() {}\n";
    let n = "use crate::g::helper;\nfn nb() {\n helper();\n}\n";
    let files = [("main.rs", main), ("g.rs", g), ("n.rs", n)];
    let (got, _) = run_q(
        &files,
        "",
        "helper",
        Some(("g.rs", &[])),
        Some((&[], true)),
        Some("g.rs"),
    );
    let rows: Vec<&str> = got.iter().map(|g| g.0.as_str()).collect();
    assert_eq!(rows, ["n.rs"], "{got:?}");
}

#[test]
fn a_bare_name_skips_the_calls_of_built_in_types() {
    let src = "pub struct Repo;\nimpl Repo { pub fn new() -> Repo { Repo } }\n\
               fn go(w: &mut Vec<u8>) {\n let s = String::new();\n Repo::new();\n w.new();\n}\n";
    let owners = ["Repo".to_string()];
    let (got, _) = run_q(
        &[("m.rs", src)],
        "",
        "new",
        Some(("m.rs", &[])),
        Some((&owners, false)),
        None,
    );
    let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
    assert_eq!(rows, [(5, Confidence::Exact)], "{got:?}");
}

#[test]
fn an_outside_owner_lists_the_values_from_outside() {
    // `Path.join` (no repository `Path`): a value of another outside type's call may be one.
    let call = "use std::path::Path;\nfn go(start: &Path) {\n let cur = start.to_path_buf();\n \
                cur.join(\"a\");\n}\n";
    let (got, unresolved) = run_q(
        &[("c.rs", call)],
        "Path",
        "join",
        Some(("none.rs", &[])),
        None,
        None,
    );
    let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
    assert_eq!(
        (rows, unresolved),
        (vec![(4, Confidence::Unresolved)], 0),
        "{got:?}"
    );
}

#[test]
fn a_local_bound_to_a_name_takes_its_label() {
    let call = "use crate::repo::Repo;\nfn go(o: Option<Repo>) {\n let r = Repo;\n r.save();\n \
                if let Some(x) = o {\n  x.save();\n }\n}\n";
    let got = run(
        &[("repo.rs", REPO), ("c.rs", call)],
        "Repo",
        "save",
        Some(("repo.rs", &[])),
    );
    let rows: Vec<(usize, &str)> = got.iter().map(|g| (g.1, g.3.as_str())).collect();
    assert_eq!(rows, [(4, "Repo (static)"), (6, "Repo (param)")], "{got:?}");
}

#[test]
fn modules_globbing_each_other_mean_the_same_declaration() {
    let m1 = "pub use crate::m2::*;\npub use crate::a::*;\npub fn f(r: Repo) {\n r.save();\n}\n";
    let m2 = "pub use crate::m1::*;\npub fn g(r: Repo) {\n r.save();\n}\n";
    let files = [("a.rs", REPO), ("b.rs", REPO), ("m1.rs", m1), ("m2.rs", m2)];
    let got = run(&files, "Repo", "save", Some(("a.rs", &[])));
    let rows: Vec<(&str, usize, Confidence)> =
        got.iter().map(|g| (g.0.as_str(), g.1, g.2)).collect();
    assert_eq!(
        rows,
        [
            ("m1.rs", 4, Confidence::Exact),
            ("m2.rs", 3, Confidence::Exact)
        ],
        "{got:?}"
    );
}

#[test]
fn an_untyped_call_left_out_is_counted() {
    let call = "fn go(r: &R) {\n pick!(r).save();\n}\n";
    let other = "pub struct Other;\nimpl Other { pub fn save(&self) {} }\n";
    let files = [("repo.rs", REPO), ("c.rs", call), ("other.rs", other)];
    let (got, unresolved) = run_q(&files, "Repo", "save", Some(("repo.rs", &[])), None, None);
    assert_eq!((got.len(), unresolved), (0, 1), "{got:?}");
}

/// C++ rows as `(file, line, label, reason)` in the rules-only mode, the owner's
/// definition the first symbol of the name in `def_file`.
fn cxx(
    files: &[(&str, &str)],
    owner: &str,
    name: &str,
    def_file: &str,
) -> Vec<(usize, Confidence, String)> {
    let got = run(files, owner, name, Some((def_file, &[])));
    got.into_iter().map(|g| (g.1, g.2, g.3)).collect()
}

const CLIENTS: &str = "namespace billing {\nclass Client {\npublic:\n    void send(int n) {}\n};\n}\n\
                       namespace shipping {\nclass Client {\npublic:\n    void send(int n) {}\n};\n}\n";

#[test]
fn cxx_namespace_twins_are_told_apart() {
    let app = "#include \"clients.h\"\nusing billing::Client;\nvoid run(Client& c, shipping::Client& s) {\n    \
               c.send(1);\n    s.send(2);\n}\nnamespace shipping {\nvoid go(Client& x) {\n    x.send(3);\n}\n}\n";
    let got = cxx(
        &[("clients.h", CLIENTS), ("app.cpp", app)],
        "Client",
        "send",
        "clients.h",
    );
    assert_eq!(
        got,
        [(4, Confidence::Exact, "billing.Client (param)".to_string())]
    );
}

#[test]
fn cxx_header_declares_what_the_source_defines() {
    let h = "class Repo {\npublic:\n    void save(int n);\n    void run();\n};\n";
    let src = "#include \"repo.h\"\nvoid Repo::save(int n) {}\nvoid Repo::run() {\n    save(1);\n    \
               this->save(2);\n}\nvoid go(Repo* r) {\n    r->save(3);\n}\n";
    let got = cxx(
        &[("repo.h", h), ("repo.cpp", src)],
        "Repo",
        "save",
        "repo.cpp",
    );
    let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
    assert_eq!(
        rows,
        [
            (4, Confidence::Exact),
            (5, Confidence::Exact),
            (8, Confidence::Exact)
        ],
        "{got:?}"
    );
}

#[test]
fn cxx_a_middle_override_is_the_owners_only_through_the_hierarchy() {
    let h = "class Base {\npublic:\n    virtual void save(int n) {}\n};\nclass Mid : public Base {\npublic:\n    \
             void save(int n) override {}\n};\nclass Leaf : public Mid {};\nclass Other : public Base {};\n\
             void go(Leaf l, Other o, Mid m) {\n    l.save(1);\n    o.save(2);\n    m.save(3);\n}\n";
    let got = cxx(&[("a.cpp", h)], "Base", "save", "a.cpp");
    let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
    let (e, h) = (Confidence::Exact, Confidence::Hierarchy);
    assert_eq!(rows, [(12, h), (13, e), (14, h)], "{got:?}");
}

#[test]
fn cxx_a_bare_call_in_a_class_without_the_method_is_the_free_function() {
    let src =
        "void save(int n) {}\nclass W {\npublic:\n    void f() {\n        save(1);\n    }\n};\n";
    let owners: Vec<String> = Vec::new();
    let (got, _) = run_q(
        &[("m.cpp", src)],
        "",
        "save",
        Some(("m.cpp", &[])),
        Some((&owners, true)),
        None,
    );
    let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.1, g.2)).collect();
    assert_eq!(rows, [(5, Confidence::Exact)], "{got:?}");
}

#[test]
fn cxx_a_bare_call_in_a_method_is_typed_as_this_one() {
    let src = "class Decl;\nclass Node {\npublic:\n    Node* First() { return 0; }\n    Decl* ToDecl() { return 0; }\n    \
               void f() {\n        First()->ToDecl();\n    }\n};\nclass Other {\npublic:\n    Decl* ToDecl() { return 0; }\n};\n";
    let got = cxx(&[("n.cpp", src)], "Node", "ToDecl", "n.cpp");
    assert_eq!(
        got,
        [(
            7,
            Confidence::Exact,
            "Node (inferred via First())".to_string()
        )]
    );
}

#[test]
fn cxx_an_alias_in_a_header_and_make_unique_name_the_type() {
    let h = "#include <memory>\nclass Repo {\npublic:\n    void save(int n) {}\n};\ntypedef Repo RepoT;\nusing RepoA = Repo;\n";
    let src = "#include \"repo.h\"\nint main() {\n    RepoT t;\n    t.save(1);\n    RepoA a;\n    a.save(2);\n    \
               auto u = std::make_unique<Repo>();\n    u->save(3);\n    return 0;\n}\n";
    let other = "class Other {\npublic:\n    void save(int n) {}\n};\n";
    let got = cxx(
        &[("repo.h", h), ("main.cpp", src), ("other.h", other)],
        "Repo",
        "save",
        "repo.h",
    );
    let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
    assert_eq!(
        rows,
        [
            (4, Confidence::Exact),
            (6, Confidence::Exact),
            (8, Confidence::Exact)
        ],
        "{got:?}"
    );
}

#[test]
fn cxx_a_local_named_parent_is_a_value() {
    let src = "class Node {\npublic:\n    Node* Last() { return 0; }\n};\nclass Other {\npublic:\n    Node* Last() { return 0; }\n};\n\
               int main() {\n    {\n        Node* parent = 0;\n        parent->Last();\n    }\n    return 0;\n}\n";
    let got = cxx(&[("m.cpp", src)], "Node", "Last", "m.cpp");
    assert_eq!(got, [(12, Confidence::Exact, "Node (local)".to_string())]);
}

/// `(line, label)` of [`cxx`]'s rows.
fn cxx_rows(files: &[(&str, &str)], owner: &str, def_file: &str) -> Vec<(usize, Confidence)> {
    let got = cxx(files, owner, "save", def_file);
    got.iter().map(|g| (g.0, g.1)).collect()
}

#[test]
fn cxx_a_qualified_or_unparsed_call_in_a_method_is_no_this_call() {
    let src = [
        "namespace util { void save(int n) {} }",
        "void save(int n) {}",
        "class Client { public: static Client* make() { return 0; } void save(int n) {} };",
        "class Repo {",
        "public:",
        "    void save(int n) {}",
        "    void run() {",
        "        util::save(1);",
        "        ::save(2);",
        "        Client::make()->save(3);",
        "        save(4);",
        "    }",
        "};",
    ]
    .join("\n");
    let rows = cxx_rows(&[("r.cpp", &src)], "Repo", "r.cpp");
    assert_eq!(rows, [(11, Confidence::Exact)]);
}

#[test]
fn cxx_base_and_self_are_values() {
    let src = [
        "class Repo { public: void save(int n) {} };",
        "class Root { public: void save(int n) {} };",
        "class Kid : public Root {",
        "public:",
        "    void work(Repo* base, Repo* self) {",
        "        base->save(1);",
        "        self->save(2);",
        "    }",
        "};",
    ]
    .join("\n");
    let got = cxx(&[("k.cpp", &src)], "Repo", "save", "k.cpp");
    let param = |l| (l, Confidence::Exact, "Repo (param)".to_string());
    assert_eq!(got, [param(6), param(7)]);
}

#[test]
fn cxx_an_alias_is_meant_where_it_is_visible() {
    let repo =
        "class Repo { public: void save(int n) {} };\nnamespace detail {\nusing Base = Repo;\n}\n";
    let base = "class Base { public: void save(int n) {} };\n";
    let main = "#include \"base.hpp\"\nvoid go(Base& b) {\n    b.save(1);\n}\n";
    let uses = [
        "#include \"repo.hpp\"",
        "namespace detail {",
        "void f(Base& b) {",
        "    b.save(2);",
        "}",
        "}",
        "void g(detail::Base& d) {",
        "    d.save(3);",
        "}",
    ]
    .join("\n");
    let files = [
        ("repo.hpp", repo),
        ("base.hpp", base),
        ("main.cpp", main),
        ("use.cpp", &uses),
    ];
    let rows = |owner: &str, def: &str| -> Vec<(String, usize, Confidence)> {
        let got = run(&files, owner, "save", Some((def, &[])));
        let file = |p: &str| p.rsplit('/').next().unwrap_or("").to_string();
        got.into_iter().map(|g| (file(&g.0), g.1, g.2)).collect()
    };
    let e = Confidence::Exact;
    assert_eq!(
        rows("Repo", "repo.hpp"),
        [("use.cpp".to_string(), 4, e), ("use.cpp".to_string(), 8, e)]
    );
    assert_eq!(rows("Base", "base.hpp"), [("main.cpp".to_string(), 3, e)]);
}

const STATIC_TWINS: &str = "namespace billing {\nclass Client {\npublic:\n    static void save(int n) {}\n};\n}\n\
                            namespace shipping {\nclass Client {\npublic:\n    static void save(int n) {}\n};\n}\n";

#[test]
fn cxx_a_static_receiver_in_a_free_function_is_its_namespace_s_twin() {
    let app = "namespace shipping {\nvoid a() {\n    Client::save(1);\n}\n}\nnamespace billing {\nvoid z() {\n    Client::save(2);\n}\n}\n";
    let got = cxx(
        &[("clients.hpp", STATIC_TWINS), ("app.cpp", app)],
        "Client",
        "save",
        "clients.hpp",
    );
    assert_eq!(
        got,
        [(8, Confidence::Exact, "billing.Client (static)".to_string())]
    );
}

#[test]
fn cxx_a_closed_namespace_block_no_longer_encloses() {
    let app = "namespace billing {\nvoid helper() {}\n}\nclass App {\n    void run() {\n        Client::save(1);\n    }\n};\n";
    let got = cxx(
        &[("clients.hpp", STATIC_TWINS), ("app.cpp", app)],
        "Client",
        "save",
        "clients.hpp",
    );
    // Outside both namespaces: either twin, only probably.
    let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
    assert_eq!(rows, [(6, Confidence::Probable)], "{got:?}");
}

#[test]
fn cxx_a_using_namespace_in_a_function_body_stays_there() {
    let app = "using namespace shipping;\nvoid run() {\n    Client::save(1);\n}\nvoid inner() {\n    using namespace billing;\n}\n\
               void later() {\n    using namespace billing;\n    Client::save(2);\n}\n";
    let got = cxx(
        &[("clients.hpp", STATIC_TWINS), ("app.cpp", app)],
        "Client",
        "save",
        "clients.hpp",
    );
    let rows: Vec<(usize, Confidence)> = got.iter().map(|g| (g.0, g.1)).collect();
    // `later` opens both: either twin, only probably.
    assert_eq!(rows, [(10, Confidence::Probable)], "{got:?}");
}

#[test]
fn cxx_an_override_below_a_non_overriding_class_is_reached_through_it() {
    let src = [
        "class Base {",
        "public:",
        "    virtual void save(int n) {}",
        "};",
        "class Other : public Base {};",
        "class Sub : public Other {",
        "public:",
        "    void save(int n) override {}",
        "};",
        "class Multi : public Other {};",
        "class Plain { public: void save(int n) {} };",
        "class Kid : public Plain {};",
        "class Hider : public Plain { public: void save(int n) {} };",
        "void go(Other* o, Multi m, Kid k) {",
        "    o->save(1);",
        "    m.save(2);",
        "    k.save(3);",
        "}",
    ]
    .join("\n");
    let (e, h) = (Confidence::Exact, Confidence::Hierarchy);
    let files = [("a.cpp", src.as_str())];
    // `Multi` has no override below it; `Plain::save` is not virtual, so `Hider` hides it.
    assert_eq!(cxx_rows(&files, "Base", "a.cpp"), [(15, h), (16, e)]);
    assert_eq!(cxx_rows(&files, "Sub", "a.cpp"), [(15, h)]);
    assert_eq!(cxx_rows(&files, "Plain", "a.cpp"), [(17, e)]);
}

#[test]
fn cxx_a_class_named_like_a_rust_wrapper_has_its_own_methods() {
    let h = "class Other { public: void save(int n) {} };\n\
             template <class T> class Box {\npublic:\n    T get() { return T(); }\n    void save(int n) {}\n};\n";
    let src = "#include \"r.hpp\"\nint main() {\n    Box<Other> b;\n    b.get().save(1);\n    b.save(2);\n    return 0;\n}\n";
    let files = [("r.hpp", h), ("main.cpp", src)];
    assert_eq!(cxx_rows(&files, "Other", "r.hpp"), [(4, Confidence::Exact)]);
    assert_eq!(cxx_rows(&files, "Box", "r.hpp"), [(5, Confidence::Exact)]);
}

#[test]
fn cxx_a_crtp_call_is_its_deriving_class_s() {
    let crtp = "template <class D> class Crtp {\npublic:\n    void run() { static_cast<D*>(this)->save(1); }\n};\n";
    let h = format!(
        "{crtp}class Impl : public Crtp<Impl> {{\npublic:\n    void save(int n) {{}}\n}};\n\
         class Repo {{ public: void save(int n) {{}} }};\n"
    );
    let files = [("c.hpp", h.as_str())];
    assert_eq!(cxx_rows(&files, "Impl", "c.hpp"), [(3, Confidence::Exact)]);
    assert_eq!(cxx_rows(&files, "Repo", "c.hpp"), []);
    // No class known to derive from it: any class's, only probably.
    let open = format!(
        "{crtp}class Repo {{ public: void save(int n) {{}} }};\nclass Other {{ public: void save(int n) {{}} }};\n"
    );
    let files = [("c.hpp", open.as_str())];
    assert_eq!(
        cxx_rows(&files, "Repo", "c.hpp"),
        [(3, Confidence::Probable)]
    );
}

#[test]
fn cxx_a_call_on_a_cast_is_the_cast_class_s() {
    let src = [
        "class Node {",
        "public:",
        "    const Node* save(int n) const { return 0; }",
        "    Node* save(int n) {",
        "        return const_cast<Node*>(const_cast<const Node*>(this)->save(n));",
        "    }",
        "};",
        "class Handle { public: Node* save(int n) { return 0; } };",
    ]
    .join("\n");
    let files = [("n.hpp", src.as_str())];
    assert_eq!(cxx_rows(&files, "Node", "n.hpp"), [(5, Confidence::Exact)]);
    assert_eq!(cxx_rows(&files, "Handle", "n.hpp"), []);
}

#[test]
fn cxx_a_middle_class_bringing_the_base_s_method_in_keeps_its_callers() {
    let src = [
        "class Base {",
        "public:",
        "    void save(int n) {}",
        "};",
        "class Mid : public Base {",
        "public:",
        "    using Base::save;",
        "    void save(const char* s) {}",
        "};",
        "class Leaf : public Mid {};",
        "void go(Leaf l, Mid m) {",
        "    l.save(1);",
        "    m.save(2);",
        "}",
    ]
    .join("\n");
    let h = Confidence::Hierarchy;
    assert_eq!(
        cxx_rows(&[("a.cpp", &src)], "Base", "a.cpp"),
        [(12, h), (13, h)]
    );
}

#[test]
fn cxx_scopes_track_braces_past_comments_and_strings() {
    let src = "namespace a {\n// }\nconst char* s = \"}\";\nchar c = '}';\nnamespace {\nint x;\n}\n\
               namespace b::c {\nusing namespace d;\n}\n}\nint tail;\n";
    let sc = cxx_scopes(src);
    let at = |w: &str| src.find(w).unwrap_or(0);
    assert_eq!(ns_in(Some(&sc), at("int x")), "a");
    assert_eq!(ns_in(Some(&sc), at("using namespace d")), "a.b.c");
    assert_eq!(ns_in(Some(&sc), at("int tail")), GLOBAL);
    let us: Vec<(&str, bool)> = (sc.usings.iter())
        .map(|(_, w, e)| (w.as_str(), *e < at("int tail")))
        .collect();
    assert_eq!(us, [("d", true)]);
}

#[test]
fn cxx_scopes_count_one_preprocessor_branch_and_prefixed_char_literals() {
    let src = "namespace a {\n#if X\nvoid f() {\n#elif Y\n#ifdef Z\n{\n#endif\nvoid f(int) {\n\
               #else\nvoid f(long) {\n#endif\n}\nchar c = L'}'; char d = u8'{';\nint n = 1'000;\n\
               namespace b { int x; }\n}\nint tail;\n";
    let sc = cxx_scopes(src);
    let at = |w: &str| src.find(w).unwrap_or(0);
    assert_eq!(ns_in(Some(&sc), at("int n")), "a");
    assert_eq!(ns_in(Some(&sc), at("int x")), "a.b");
    assert_eq!(ns_in(Some(&sc), at("int tail")), GLOBAL);
}

#[test]
fn cxx_alias_sites_skip_assignments_comparisons_and_variables() {
    let src = "int Store;\nStore = 1;\nif (Store == 2) {}\nusing Store = Repo;\n\
               typedef struct { int Store; } Store;\nclass X { public: typedef Repo Store; };\n";
    let f = crate::lang::parse_file(Path::new("t.cpp"), src.as_bytes());
    let got: Vec<(usize, Option<(usize, usize)>)> = (f.iter())
        .flat_map(|f| &f.generics.aliases)
        .filter(|a| a.0 == "Store")
        .map(|a| (a.2, a.3))
        .collect();
    let body = src.find("{ public").unwrap_or(0);
    let want = [
        (src.find("using Store = Repo").unwrap_or(0), None),
        (
            src.find("typedef Repo Store").unwrap_or(0),
            Some((body, src.len() - 2)),
        ),
    ];
    assert_eq!(got, want);
}

/// Go rows (file, line, label, reason) for `owner.name` (`owner` empty: a function) defined
/// in `def`; module `m` at `/x`, so `"m/billing"` is the directory `/x/billing`.
fn go_rows(
    files: &[(&str, &str)],
    owner: &str,
    name: &str,
    def: &str,
) -> Vec<(String, usize, Confidence, String)> {
    let path = |p: &str| PathBuf::from(format!("/x/{p}"));
    let facts: Vec<FileFacts> = (files.iter())
        .filter_map(|(p, src)| crate::lang::parse_file(&path(p), src.as_bytes()))
        .collect();
    let pairs: Vec<(&FileFacts, &str)> =
        facts.iter().zip(files).map(|(f, (_, s))| (f, *s)).collect();
    let ctx: Vec<FileCtx> = (facts.iter())
        .map(|f| FileCtx {
            key: (f.path.parent().and_then(Path::file_name))
                .map_or(String::new(), |n| n.to_string_lossy().into_owned()),
            external: HashSet::new(),
            crates: Vec::new(),
            pkgs: (f.imports.iter())
                .map(|i| {
                    let d = i.module_path.strip_prefix("m/").map(path);
                    (i.local_name.clone(), d)
                })
                .collect(),
            lib: String::new(),
            dart: Vec::new(),
        })
        .collect();
    let at = (facts.iter().find(|f| f.path == path(def)))
        .and_then(|f| f.symbols.iter().find(|s| s.name == name))
        .map_or(0, |s| s.span.start_byte);
    let def_files = vec![(path(def), at)];
    let o = Only {
        ctx: &ctx,
        def_files: &def_files,
        bare: None,
        home: owner.is_empty().then(|| def_files[0].0.as_path()),
        langs: &[LangId::Go],
        headers: false,
        judged: None,
        meant: None,
        named: None,
        pin: None,
        fits: None,
        owners: &[],
        signed: false,
        any_count: false,
        explicit_too: false,
        asks: None,
    };
    let (_, flags) = family(LangId::Go);
    let hits = callers(&pairs, owner, name, flags, Some(&o)).hits;
    let mut out: Vec<_> = (hits.into_iter())
        .filter_map(|(fi, ci, l, r)| {
            let line = facts.get(fi)?.calls.get(ci)?.line;
            Some((files.get(fi)?.0.to_string(), line, l, r))
        })
        .collect();
    out.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
    out
}

fn lines(rows: &[(String, usize, Confidence, String)]) -> Vec<(usize, Confidence)> {
    rows.iter().map(|r| (r.1, r.2)).collect()
}

const BILLING: &str = "package billing\n\ntype Client struct{}\n\nfunc (c *Client) Send() {}\n";

#[test]
fn go_twins_are_told_apart_by_package_and_renamed_import() {
    let app = "package app\n\nimport (\n\tb \"m/billing\"\n\t\"m/shipping\"\n)\n\n\
               func run(x *b.Client, y shipping.Client) {\n\tx.Send()\n\ty.Send()\n\
               \tz := &b.Client{}\n\tz.Send()\n}\n";
    let files = [
        ("billing/c.go", BILLING),
        ("shipping/c.go", &BILLING.replace("billing", "shipping")),
        ("app/app.go", app),
    ];
    let got = go_rows(&files, "Client", "Send", "billing/c.go");
    assert_eq!(
        lines(&got),
        [(9, Confidence::Exact), (12, Confidence::Exact)]
    );
    assert!(got[0].3.starts_with("billing.Client"), "{got:?}");
}

#[test]
fn go_a_promoted_method_is_exact_unless_shadowed() {
    let src = "package a\n\ntype Base struct{}\n\nfunc (b *Base) Save() {}\n\n\
               type Mid struct{ *Base }\n\ntype Top struct{ Mid }\n\n\
               type Own struct{ Base }\n\nfunc (o Own) Save() {}\n\n\
               func run(t Top, o Own) {\n\tt.Save()\n\to.Save()\n\to.Base.Save()\n}\n";
    let got = go_rows(&[("a/a.go", src)], "Base", "Save", "a/a.go");
    assert_eq!(
        lines(&got),
        [(16, Confidence::Exact), (18, Confidence::Exact)]
    );
}

#[test]
fn go_interfaces_are_satisfied_by_method_sets() {
    let src = "package a\n\ntype Saver interface{ Save() }\n\n\
               type Repo struct{}\n\nfunc (r *Repo) Save() {}\n\n\
               type Other struct{}\n\nfunc (o *Other) Load() {}\n\n\
               func run(s Saver, r *Repo) {\n\ts.Save()\n\tr.Save()\n}\n";
    let files = [("a/a.go", src)];
    // A call through the interface may reach the struct's method; the struct's own call
    // runs its own method, never the interface's (it compiles without `Saver.Save`).
    let repo = go_rows(&files, "Repo", "Save", "a/a.go");
    assert_eq!(
        lines(&repo),
        [(14, Confidence::Hierarchy), (15, Confidence::Exact)]
    );
    let saver = go_rows(&files, "Saver", "Save", "a/a.go");
    assert_eq!(lines(&saver), [(14, Confidence::Exact)]);
}

#[test]
fn go_an_embedded_outside_interface_of_the_owner_s_name_is_only_probable() {
    let rd = "package rd\n\ntype Reader interface{ Read() string }\n";
    let app = "package app\n\nimport \"io\"\n\ntype Buf struct{ io.Reader }\n\n\
               func f(b Buf, p []byte) {\n\tb.Read(p)\n}\n";
    let got = go_rows(
        &[("rd/rd.go", rd), ("app/app.go", app)],
        "Reader",
        "Read",
        "rd/rd.go",
    );
    assert_eq!(lines(&got), [(8, Confidence::Probable)]);
}

#[test]
fn go_package_values_functions_and_multiple_results_type_receivers() {
    let model = "package model\n\ntype Category int\n\nconst (\n\tTools Category = iota\n\tFood\n)\n\n\
                 func (c Category) Label() string { return \"\" }\n\n\
                 func Parse(s string) (Category, error) { return Tools, nil }\n";
    let app = "package app\n\nimport (\n\t\"errors\"\n\t\"m/model\"\n)\n\n\
               func run() {\n\tmodel.Tools.Label()\n\tmodel.Food.Label()\n\
               \tc, err := model.Parse(\"x\")\n\t_ = err\n\tc.Label()\n\
               \terrors.New(\"x\").Label()\n}\n";
    let files = [("model/m.go", model), ("app/app.go", app)];
    let got = go_rows(&files, "Category", "Label", "model/m.go");
    let e = Confidence::Exact;
    assert_eq!(lines(&got), [(9, e), (10, e), (13, e)]);
    // `model.Parse` is the package's function; `errors.New` an outside one.
    let parse = go_rows(&files, "", "Parse", "model/m.go");
    assert_eq!(lines(&parse), [(11, e)]);
}

#[test]
fn go_generic_receivers_and_field_chains_are_typed() {
    let src = "package a\n\ntype Box[T any] struct{ v T }\n\nfunc (b *Box[T]) Get() T { return b.v }\n\n\
               func NewBox[T any](v T) *Box[T] { return &Box[T]{v: v} }\n\n\
               type Inner struct{ box *Box[int] }\n\ntype Outer struct{ in Inner }\n\n\
               func run(o Outer) {\n\to.in.box.Get()\n\tb := NewBox(1)\n\tb.Get()\n}\n";
    let got = go_rows(&[("a/a.go", src)], "Box", "Get", "a/a.go");
    let e = Confidence::Exact;
    assert_eq!(lines(&got), [(14, e), (16, e)]);
}

#[test]
fn go_embedded_names_keep_their_package() {
    assert_eq!(
        go_embedded("struct{ io.Reader }", "Reader"),
        Some("io.Reader")
    );
    assert_eq!(
        go_embedded("struct {\n\t*bar.Base\n\tx int\n}", "Base"),
        Some("bar.Base")
    );
    assert_eq!(
        go_embedded("interface {\n\tresource.Titled\n}", "Titled"),
        Some("resource.Titled")
    );
    // A named field's type and a longer name are no embedding of `Reader`.
    assert_eq!(go_embedded("struct{ r io.Reader }", "Reader"), None);
    assert_eq!(go_embedded("struct{ io.ReaderAt }", "Reader"), None);
    assert_eq!(go_embedded("struct{ Reader }", "Reader"), None);
}

#[test]
fn go_a_function_field_of_a_wrapper_named_type_is_called() {
    // `Task` is a C# wrapper's name; Go's is a plain struct with a function-typed field.
    let src = "package a\n\ntype Task struct {\n\tRun func(n int) error\n}\n\n\
               func tick(ts []*Task) {\n\tfor _, t := range ts {\n\t\tt.Run(1)\n\t}\n}\n";
    let got = go_rows(&[("a/a.go", src)], "Task", "Run", "a/a.go");
    assert_eq!(lines(&got), [(9, Confidence::Exact)]);
}

/// Dart rows (file, line, label, reason) for `owner.name` defined in `def`; files at
/// `/x/lib/`, package `app`; libraries resolved as the session does (parts, exports and
/// combinators), a URI no file answers undecided.
fn dart_rows(
    files: &[(&str, &str)],
    owner: &str,
    name: &str,
    def: &str,
) -> Vec<(String, usize, Confidence, String)> {
    let path = |p: &str| PathBuf::from(format!("/x/lib/{p}"));
    let facts: Vec<FileFacts> = (files.iter())
        .filter_map(|(p, src)| crate::lang::parse_file(&path(p), src.as_bytes()))
        .collect();
    let pairs: Vec<(&FileFacts, &str)> =
        facts.iter().zip(files).map(|(f, (_, s))| (f, *s)).collect();
    let resolve = |from: &Path, uri: &str| -> Option<PathBuf> {
        let p = match uri.strip_prefix("package:app/") {
            Some(r) => path(r),
            None if uri.contains(':') => return None,
            None => from.parent()?.join(uri),
        };
        // The file's own spelling: `join` puts a `\` in on Windows, and keys compare as text.
        let file = facts.iter().find(|f| f.path == p);
        Some(file.map_or_else(PathBuf::new, |f| f.path.clone()))
    };
    let imports = |p: &Path| -> Vec<crate::ir::Import> {
        (facts.iter().find(|f| f.path == p)).map_or_else(Vec::new, |f| f.imports.clone())
    };
    let ctx: Vec<FileCtx> = (facts.iter())
        .map(|f| {
            let lib = (f.imports.iter().find(|i| i.local_name == "*partof"))
                .and_then(|i| resolve(&f.path, &i.module_path))
                .filter(|l| !l.as_os_str().is_empty())
                .unwrap_or_else(|| f.path.clone());
            let mut dart = vec![DartLib {
                prefix: String::new(),
                file: Some(lib.clone()),
                show: None,
                hide: Vec::new(),
            }];
            for i in imports(&lib) {
                if i.local_name.starts_with('*') && i.local_name != "*" {
                    continue;
                }
                let prefix = if i.local_name == "*" {
                    String::new()
                } else {
                    i.local_name
                };
                let (show, hide) = dart_combinator(&i.original_name);
                let mut stack = vec![(resolve(&lib, &i.module_path), show, hide)];
                while let Some((file, show, hide)) = stack.pop() {
                    for e in file.iter().flat_map(|f| imports(f)) {
                        if e.local_name != "*export" {
                            continue;
                        }
                        let (s2, h2) = dart_combinator(&e.original_name);
                        let s = match (&show, s2) {
                            (Some(a), Some(b)) => {
                                Some(b.into_iter().filter(|n| a.contains(n)).collect())
                            }
                            (a, b) => a.clone().or(b),
                        };
                        let h = hide.iter().cloned().chain(h2).collect();
                        let from = file.clone().unwrap_or_default();
                        stack.push((resolve(&from, &e.module_path), s, h));
                    }
                    dart.push(DartLib {
                        prefix: prefix.clone(),
                        file,
                        show,
                        hide,
                    });
                }
            }
            let pkgs = (dart.iter().filter(|l| !l.prefix.is_empty()))
                .map(|l| (l.prefix.clone(), l.file.clone()))
                .collect();
            FileCtx {
                key: f
                    .path
                    .file_stem()
                    .map_or(String::new(), |s| s.to_string_lossy().into_owned()),
                external: HashSet::new(),
                crates: Vec::new(),
                pkgs,
                lib: lib.to_string_lossy().into_owned(),
                dart,
            }
        })
        .collect();
    let at = (facts.iter().find(|f| f.path == path(def)))
        .and_then(|f| f.symbols.iter().find(|s| s.name == name))
        .map_or(0, |s| s.span.start_byte);
    let def_files = vec![(path(def), at)];
    let o = Only {
        ctx: &ctx,
        def_files: &def_files,
        bare: None,
        home: owner.is_empty().then(|| def_files[0].0.as_path()),
        langs: &[LangId::Dart],
        headers: false,
        judged: None,
        meant: None,
        named: None,
        pin: None,
        fits: None,
        owners: &[],
        signed: false,
        any_count: false,
        explicit_too: false,
        asks: None,
    };
    let (_, flags) = family(LangId::Dart);
    let hits = callers(&pairs, owner, name, flags, Some(&o)).hits;
    let mut out: Vec<_> = (hits.into_iter())
        .filter_map(|(fi, ci, l, r)| {
            let line = facts.get(fi)?.calls.get(ci)?.line;
            Some((files.get(fi)?.0.to_string(), line, l, r))
        })
        .collect();
    out.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
    out
}

fn file_lines(rows: &[(String, usize, Confidence, String)]) -> Vec<(&str, usize, Confidence)> {
    rows.iter().map(|r| (r.0.as_str(), r.1, r.2)).collect()
}

const DART_A: &str = "class Repo {\n  void save() {}\n}\n";

#[test]
fn dart_twins_follow_imports_prefixes_exports_and_parts() {
    let main = "import 'b.dart';\nimport 'a.dart' as pa;\nvoid run() {\n  Repo().save();\n  \
                pa.Repo().save();\n  final r = pa.Repo();\n  r.save();\n}\n";
    // `hub.dart` hides a's `Repo`: b's is seen through it.
    let hub = "export 'a.dart' hide Repo;\nexport 'b.dart';\n";
    let via = "import 'package:app/hub.dart';\nvoid go(Repo r) {\n  r.save();\n}\n";
    let lib = "import 'a.dart';\npart 'p.dart';\n";
    let part = "part of 'lib.dart';\nvoid inPart() {\n  Repo().save();\n}\n";
    let files = [
        ("a.dart", DART_A),
        ("b.dart", DART_A),
        ("main.dart", main),
        ("hub.dart", hub),
        ("via.dart", via),
        ("lib.dart", lib),
        ("p.dart", part),
    ];
    let got = dart_rows(&files, "Repo", "save", "a.dart");
    let want = [
        ("main.dart", 5, Confidence::Exact),
        ("main.dart", 7, Confidence::Exact),
        ("p.dart", 3, Confidence::Exact),
    ];
    assert_eq!(file_lines(&got), want, "{got:?}");
    let got = dart_rows(&files, "Repo", "save", "b.dart");
    let want = [
        ("main.dart", 4, Confidence::Exact),
        ("via.dart", 3, Confidence::Exact),
    ];
    assert_eq!(file_lines(&got), want, "{got:?}");
}

#[test]
fn dart_mixins_and_middle_overrides_decide_hierarchy() {
    let src = "mixin M {\n  void ship() {}\n}\nclass Base {\n  void ship() {}\n}\n\
               class Order extends Base with M {}\nclass Mid extends Base {\n  void ship() {}\n}\n\
               class Leaf extends Mid {}\nclass Plain extends Base {}\n\
               void run(Order o, Leaf l, Plain p) {\n  o.ship();\n  l.ship();\n  p.ship();\n}\n";
    let files = [("app.dart", src)];
    let got = dart_rows(&files, "M", "ship", "app.dart");
    assert_eq!(lines(&got), [(14, Confidence::Exact)], "{got:?}");
    let at = |o: &str| lines(&dart_rows(&files, o, "ship", "app.dart"));
    // Base's `ship` runs on a Plain only; M's runs on an Order, Mid's on a Leaf.
    let want = [
        (14, Confidence::Hierarchy),
        (15, Confidence::Hierarchy),
        (16, Confidence::Exact),
    ];
    assert_eq!(at("Base"), want);
    assert_eq!(at("Mid"), [(15, Confidence::Exact)]);
}

#[test]
fn dart_receivers_are_typed_from_syntax() {
    let src = "class Order {\n  Order();\n  Order.named();\n  factory Order.make() => Order();\n  \
               static Order of() => Order();\n  void ship() {}\n  void pack() {}\n}\n\
               class Other {\n  void ship() {}\n}\nclass Repo {\n  Order get current => Order();\n  \
               late Order last;\n  Future<Order> load() async => Order();\n}\n\
               final top = Order();\n\
               void run(Repo r, List<Order> xs, Map<String, Order> m, Other x) async {\n  \
               final a = Order.named();\n  a.ship();\n  var b = Order.make();\n  b.ship();\n  \
               Order.of().ship();\n  r.current.ship();\n  r.last.ship();\n  \
               (await r.load()).ship();\n  for (final o in xs) {\n    o.ship();\n  }\n  \
               m['k']!.ship();\n  top.ship();\n  Order()\n    ..pack()\n    ..ship();\n  \
               const c = Order();\n  r.current?.ship();\n  x.ship();\n  xs.forEach((o) => o.ship());\n}\n";
    let got = dart_rows(&[("app.dart", src)], "Order", "ship", "app.dart");
    let want: Vec<(usize, Confidence)> = [20, 22, 23, 24, 25, 26, 28, 30, 31, 34, 36, 38]
        .into_iter()
        .map(|l| (l, Confidence::Exact))
        .collect();
    assert_eq!(lines(&got), want, "{got:?}");
}

#[test]
fn dart_bare_calls_mean_the_lexical_function_and_arity_filters_nothing() {
    let src = "void log() {}\nclass Base {\n  void log() {}\n  void save() {}\n}\n\
               class Sub extends Base {\n  void go() {\n    log();\n    save(1, 2);\n  }\n}\n";
    let files = [("app.dart", src)];
    assert_eq!(lines(&dart_rows(&files, "Base", "log", "app.dart")), []);
    assert_eq!(
        lines(&dart_rows(&files, "", "log", "app.dart")),
        [(8, Confidence::Exact)]
    );
    assert_eq!(
        lines(&dart_rows(&files, "Base", "save", "app.dart")),
        [(9, Confidence::Exact)]
    );
}

#[test]
fn dart_functions_follow_prefixes_and_their_library() {
    let util = "void helper() {}\nclass Store {\n  void save() {}\n}\n";
    let other = "void helper() {}\n";
    let main = "import 'util.dart' as u;\nimport 'other.dart';\nvoid run() {\n  u.helper();\n  \
                helper();\n  u.Store().save();\n}\n";
    let files = [
        ("util.dart", util),
        ("other.dart", other),
        ("main.dart", main),
    ];
    let got = dart_rows(&files, "", "helper", "util.dart");
    assert_eq!(
        file_lines(&got),
        [("main.dart", 4, Confidence::Exact)],
        "{got:?}"
    );
    let got = dart_rows(&files, "", "helper", "other.dart");
    assert_eq!(
        file_lines(&got),
        [("main.dart", 5, Confidence::Exact)],
        "{got:?}"
    );
    let got = dart_rows(&files, "Store", "save", "util.dart");
    assert_eq!(
        file_lines(&got),
        [("main.dart", 6, Confidence::Exact)],
        "{got:?}"
    );
}

#[test]
fn dart_unknown_receivers_and_extensions() {
    let src = "class Order {\n  void ship() {}\n}\nextension Fmt on Order {\n  void label() {}\n}\n\
               void run(o, Order p) {\n  o.ship();\n  p.label();\n  'x'.label();\n}\n";
    let files = [("app.dart", src)];
    let got = dart_rows(&files, "Order", "ship", "app.dart");
    assert_eq!(lines(&got), [(8, Confidence::Unresolved)], "{got:?}");
    let got = dart_rows(&files, "Fmt", "label", "app.dart");
    assert_eq!(lines(&got), [(9, Confidence::Exact)], "{got:?}");
    // Another type defining the name keeps an unknown receiver out.
    let two = format!("{src}class Other {{\n  void ship() {{}}\n}}\n");
    assert_eq!(
        lines(&dart_rows(
            &[("app.dart", &two)],
            "Order",
            "ship",
            "app.dart"
        )),
        []
    );
}

#[test]
fn dart_super_calls_bind_statically_and_closures_take_written_function_types() {
    let src = "class Base {\n  void save() {}\n}\nclass Mid extends Base {\n  void save() {\n    \
               super.save();\n  }\n}\nclass Leaf extends Mid {\n  void save() {\n    super.save();\n  \
               }\n}\nclass Other extends Base {\n  void go() {\n    super.save();\n  }\n}\n\
               void each(void Function(Mid m) f) {}\nvoid run() {\n  each((m) => m.save());\n}\n";
    let files = [("app.dart", src)];
    let at = |o: &str| lines(&dart_rows(&files, o, "save", "app.dart"));
    // `super.save()` in Leaf runs Mid's, in Mid and Other Base's. `m` is a Mid: for Base a
    // subtype overriding it, for Leaf a supertype it may be; for Mid exact (as in C++, a
    // receiver of the owner's own type).
    let want = [
        (6, Confidence::Exact),
        (11, Confidence::Hierarchy),
        (16, Confidence::Exact),
        (21, Confidence::Hierarchy),
    ];
    assert_eq!(at("Base"), want);
    assert_eq!(
        at("Mid"),
        [(11, Confidence::Exact), (21, Confidence::Exact)]
    );
    assert_eq!(at("Leaf"), [(21, Confidence::Hierarchy)]);
}
