//! The call graph lists every call, checked against a count that does not use
//! scry: each module is printed as text and its call instructions are read from
//! the lines. scry 3.2.4 listed 468 of the 1,360 call sites of the fused module
//! below, and nothing in this repository noticed.

use scry_analyze_core::{AnalysisConfig, AnalysisResult, CallEdge, SoundnessTag, analyze};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// A call site: function, operator position, and the callee of a direct call.
type Site = (u32, u32, Option<u32>);

struct TextCalls {
    sites: Vec<Site>,
    roots: Vec<u32>,
}

/// `(func $name (;3;) …` gives the index and, if there is one, the name.
fn func_header(line: &str) -> Option<(u32, &str)> {
    let rest = line.split_once("(func ")?.1;
    let (name, rest) = rest.split_once("(;")?;
    Some((rest.split_once(";)")?.0.parse().ok()?, name.trim()))
}

fn calls_in_text(wasm: &[u8]) -> TextCalls {
    let text = wasmprinter::print_bytes(wasm).expect("module prints as text");
    let names: BTreeMap<&str, u32> = text
        .lines()
        .filter(|l| l.starts_with("  (func ") || l.starts_with("  (import "))
        .filter_map(func_header)
        .filter(|(_, name)| !name.is_empty())
        .map(|(index, name)| (name, index))
        .collect();
    let index = |s: &str| {
        let s = s.trim();
        s.parse().unwrap_or_else(|_| {
            *names
                .get(s)
                .unwrap_or_else(|| panic!("unknown function {s}"))
        })
    };
    let (mut sites, mut roots) = (Vec::new(), Vec::new());
    let mut body: Option<(u32, u32)> = None;
    for line in text.lines() {
        if let Some((_, target)) = line
            .strip_prefix("  (export ")
            .and_then(|l| l.rsplit_once(" (func "))
        {
            roots.push(index(target.trim_end_matches(')')));
        } else if let Some(target) = line.strip_prefix("  (start ") {
            roots.push(index(target.trim_end_matches(')')));
        } else if line.starts_with("  (func ") {
            body = func_header(line).map(|(f, _)| (f, 0));
        } else if line.starts_with("  )") {
            body = None;
        } else if let Some((func, pc)) = &mut body {
            let op = line.trim_start();
            if op.is_empty() || op.starts_with("(local ") {
                continue;
            }
            let op = op.strip_prefix("return_").unwrap_or(op);
            if let Some(target) = op.strip_prefix("call ") {
                sites.push((*func, *pc, Some(index(target))));
            } else if op.starts_with("call_indirect") || op.starts_with("call_ref") {
                sites.push((*func, *pc, None));
            }
            *pc += 1;
        }
    }
    TextCalls { sites, roots }
}

fn site(e: &CallEdge) -> Site {
    let target = (!e.indirect).then(|| {
        assert_eq!(e.resolved_targets.len(), 1, "direct call: {e:?}");
        e.resolved_targets[0]
    });
    (e.caller_func, e.pc, target)
}

/// What scry's result gets wrong, judged by the text alone.
fn mismatches(text: &TextCalls, r: &AnalysisResult) -> Vec<String> {
    let mut out = Vec::new();
    let mut listed: BTreeMap<Site, i64> = BTreeMap::new();
    for &s in &text.sites {
        *listed.entry(s).or_default() -= 1;
    }
    for e in &r.call_graph {
        *listed.entry(site(e)).or_default() += 1;
        if e.soundness == SoundnessTag::Sound && e.resolved_targets.is_empty() {
            out.push(format!("sound without a target: {:?}", site(e)));
        }
    }
    out.extend(listed.iter().filter(|(_, n)| **n != 0).map(|(s, n)| {
        let kind = if *n < 0 { "missing" } else { "extra" };
        format!("{kind}: {s:?}")
    }));
    // Everything the roots reach through direct calls alone must be listed.
    let reachable: BTreeSet<u32> = r.reachable_from_exports.iter().copied().collect();
    let (mut seen, mut todo) = (BTreeSet::new(), text.roots.clone());
    while let Some(f) = todo.pop() {
        if seen.insert(f) {
            todo.extend(text.sites.iter().filter(|s| s.0 == f).filter_map(|s| s.2));
        }
    }
    out.extend(
        seen.difference(&reachable)
            .map(|f| format!("reachable but not listed: function {f}")),
    );
    out
}

fn run(wasm: Vec<u8>) -> AnalysisResult {
    let config = AnalysisConfig {
        widening_threshold: Some(3),
        emit_diagnostics: false,
        taint_policy: None,
    };
    analyze(wasm, config).expect("analysis succeeds")
}

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn fused() -> Vec<u8> {
    let path = workspace().join("crates/scry-host-tests/fixtures/meld-strings-simple.wasm");
    std::fs::read(path).expect("fused fixture")
}

/// The real modules in `fixtures/` and the small ones other tests use.
fn all_fixtures() -> Vec<(String, Vec<u8>)> {
    let mut out = Vec::new();
    for dir in [
        "crates/scry-host-tests/fixtures",
        "crates/scry-analyzer/test-fixtures",
        "crates/scry-mcdc/fixtures",
    ] {
        for entry in std::fs::read_dir(workspace().join(dir)).expect("fixture directory") {
            let path = entry.expect("directory entry").path();
            if matches!(
                path.extension().and_then(|e| e.to_str()),
                Some("wat" | "wasm")
            ) {
                let bytes = wat::parse_file(&path).expect("fixture assembles");
                out.push((path.display().to_string(), bytes));
            }
        }
    }
    out.sort();
    out
}

#[test]
fn every_call_in_the_text_is_in_the_call_graph() {
    for (name, wasm) in all_fixtures() {
        let text = calls_in_text(&wasm);
        let wrong = mismatches(&text, &run(wasm));
        println!("{name}: {} call sites", text.sites.len());
        assert!(
            wrong.is_empty(),
            "{name}: {} mismatches, first {:?}",
            wrong.len(),
            &wrong[..wrong.len().min(5)]
        );
    }
}

/// The independent count itself, against figures meld took with its own script.
#[test]
fn the_text_count_matches_melds_own() {
    let sites = calls_in_text(&fused()).sites;
    let direct: Vec<_> = sites.iter().filter(|s| s.2.is_some()).collect();
    let pairs: BTreeSet<_> = direct.iter().map(|s| (s.0, s.2)).collect();
    assert_eq!((direct.len(), sites.len() - direct.len()), (1164, 196));
    assert_eq!(pairs.len(), 954);
}

/// Each kind of error is noticed.
#[test]
fn planted_errors_are_noticed() {
    let text = calls_in_text(&fused());
    let good = run(fused());
    assert_eq!(mismatches(&text, &good), Vec::<String>::new());
    let direct = good.call_graph.iter().position(|e| !e.indirect).unwrap();
    let indirect = good.call_graph.iter().position(|e| e.indirect).unwrap();
    type Plant = fn(&mut AnalysisResult, usize, usize);
    let plants: [(&str, Plant); 5] = [
        ("missing", |r, d, _| drop(r.call_graph.remove(d))),
        ("extra", |r, d, _| {
            r.call_graph.push(r.call_graph[d].clone())
        }),
        ("missing", |r, d, _| {
            r.call_graph[d].resolved_targets = vec![0]
        }),
        ("sound without a target", |r, _, i| {
            r.call_graph[i].resolved_targets.clear();
            r.call_graph[i].soundness = SoundnessTag::Sound;
        }),
        ("reachable but not listed", |r, _, _| {
            r.reachable_from_exports.clear()
        }),
    ];
    for (expected, plant) in plants {
        let mut bad = good.clone();
        plant(&mut bad, direct, indirect);
        assert!(
            mismatches(&text, &bad)
                .iter()
                .any(|m| m.starts_with(expected)),
            "{expected}"
        );
    }
}
