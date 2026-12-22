//! The language specification coverage maps: `coverage/<lang>/cells.json` lists the spec rules that
//! decide what a name or call binds to, with compiler-confirmed answers for the fixtures beside it.
//! `got` is the recorded result, `ok` or the known gap; any change fails, better ones included, so
//! the counts in README.md stay true.

use std::collections::HashMap;
use std::fs;
use std::path::Path;

use haluz::resolve::{ExploreRequest, ExploreResult, explore_structured};
use serde_json::Value;

#[test]
fn go() {
    check("go", "Go");
}

#[test]
fn csharp() {
    check("csharp", "C#");
}

#[test]
fn typescript() {
    check("typescript", "TypeScript");
}

#[test]
fn java() {
    check("java", "Java");
}

#[test]
fn rust() {
    check("rust", "Rust");
}

fn check(lang: &str, title: &str) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let map = root.join("tests/coverage").join(lang);
    let cells: Vec<Value> =
        serde_json::from_str(&fs::read_to_string(map.join("cells.json")).unwrap()).unwrap();
    // A copy outside the repository: its `.ignore` and the `tests/` in the path would change answers.
    let dir = std::env::temp_dir().join(format!("haluz_coverage_{lang}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    copy_dir(&map.join("fixtures"), &dir);

    let mut answers = HashMap::new();
    let mut changed = Vec::new();
    let mut handled = 0;
    for cell in &cells {
        let mut ok = true;
        for c in cell["checks"].as_array().unwrap() {
            let text = |key: &str| c[key].as_str().unwrap();
            // `file` starts with the fixture's directory, the root of the query.
            let (fixture, file) = text("file").split_once('/').unwrap();
            let answer = answers.entry((fixture, text("query"))).or_insert_with(|| {
                explore_structured(&ExploreRequest {
                    query: text("query").to_string(),
                    path: dir.join(fixture),
                    max_results: 200,
                    include_source: false,
                })
            });
            let line = c["line"].as_u64().unwrap() as usize;
            let got = judge(answer, file, line, text("want"));
            if got != text("got") {
                changed.push(format!("{}: {got} now, recorded {c}", cell["id"]));
            }
            ok &= got == "ok";
        }
        handled += usize::from(ok);
    }
    let _ = fs::remove_dir_all(&dir);
    assert!(
        changed.is_empty(),
        "{} changed:\n{}",
        changed.len(),
        changed.join("\n")
    );

    let row = [title, &cells.len().to_string(), &handled.to_string()].map(str::to_string);
    let readme = fs::read_to_string(root.join("README.md")).unwrap();
    let stated = readme
        .lines()
        .any(|l| l.trim_matches('|').split('|').map(str::trim).eq(&row));
    assert!(
        stated,
        "README.md must have the table row: {}",
        row.join(" | ")
    );
}

fn judge(
    answer: &Result<ExploreResult, String>,
    file: &str,
    line: usize,
    want: &str,
) -> &'static str {
    let Ok(r) = answer else { return "missing" };
    if want == "def" {
        let spans = (r.defs.iter().map(|d| (&d.path, d.start_line, d.end_line)))
            .chain(r.types.iter().map(|t| (&t.path, t.start_line, t.end_line)));
        let found = spans
            .into_iter()
            .any(|(p, s, e)| p == file && (s..=e).contains(&line));
        return if found { "ok" } else { "missing" };
    }
    let rank = |label: &str| {
        ["unresolved", "probable", "hierarchy", "exact"]
            .iter()
            .position(|l| *l == label)
    };
    let best = (r.calls.iter().chain(&r.test_calls))
        .filter(|c| c.path == file && c.line == line)
        .map(|c| rank(c.confidence))
        .max();
    match (want, best) {
        ("absent", None) => "ok",
        (_, None) => "missing",
        ("listed", _) => "ok",
        ("exact", Some(b)) if b == rank("exact") => "ok",
        (_, Some(b)) if b == rank("exact") => "wrong",
        ("absent", _) => "weak",
        (_, Some(b)) if b >= rank(want) => "ok",
        _ => "weak",
    }
}

fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}
