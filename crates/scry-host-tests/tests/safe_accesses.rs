//! Contract test for `contracts/scry-safe-accesses-v2.schema.json` (scry#114).
//!
//! scry owns this schema and does not write the file itself yet; loom does.
//! The tests pin what producers and consumers bind to: the schema string, the
//! required fields, and which operator a `pc` names when a body contains `nop`.

#![forbid(unsafe_code)]

use serde_json::{Value, json};
use wasmparser::{Operator, Parser, Payload};

fn schema() -> Value {
    serde_json::from_str(include_str!(
        "../../../contracts/scry-safe-accesses-v2.schema.json"
    ))
    .expect("the schema is valid JSON")
}

fn is_valid(doc: &Value) -> bool {
    jsonschema::JSONSchema::compile(&schema())
        .expect("the schema compiles")
        .is_valid(doc)
}

fn example() -> Value {
    schema()["examples"][0].clone()
}

#[test]
fn the_published_example_is_valid() {
    assert!(is_valid(&example()));
}

#[test]
fn unknown_fields_are_allowed() {
    let mut doc = example();
    doc["counts"] = json!({ "access_sites": 3 });
    assert!(is_valid(&doc));
}

#[test]
fn each_broken_document_is_rejected() {
    let cases: [(&str, Value); 9] = [
        ("/schema", json!("scry/safe-accesses/v1")),
        ("/producer", json!("")),
        ("/module_sha256", json!("A".repeat(64))),
        ("/memory_min_bytes", json!(4_294_967_296_u64)),
        ("/proven_safe/0/func", json!(-1)),
        ("/proven_safe/0/pc", json!(1.5)),
        ("/proven_safe/0/op", json!("i32.add")),
        ("/proven_safe/0/width", json!(3)),
        ("/proven_safe", Value::Null),
    ];
    for (path, bad) in cases {
        let mut doc = example();
        *doc.pointer_mut(path).expect("the path exists") = bad;
        assert!(!is_valid(&doc), "accepted a bad value at {path}");
    }
}

#[test]
fn each_required_field_is_required() {
    for key in [
        "schema",
        "producer",
        "module_sha256",
        "memory_min_bytes",
        "proven_safe",
    ] {
        let mut doc = example();
        doc.as_object_mut().expect("an object").remove(key);
        assert!(!is_valid(&doc), "accepted a document without {key}");
    }
    for key in ["func", "pc", "op", "width"] {
        let mut doc = example();
        doc["proven_safe"][0]
            .as_object_mut()
            .expect("an object")
            .remove(key);
        assert!(!is_valid(&doc), "accepted an entry without {key}");
    }
}

/// The example's entry names the first load by its raw index, with `nop`
/// counted. A reader that drops `nop` would land on the second load, which has
/// the same width, so a width check alone would not notice.
#[test]
fn pc_counts_nop_and_the_final_end() {
    let wasm = wat::parse_str(
        r#"(module
             (import "env" "f" (func))
             (memory 1)
             (func (param i32) (result i32)
               (local i32)
               nop
               i32.const 16
               i32.load
               i32.load))"#,
    )
    .expect("valid wat");
    let mut bodies = Vec::new();
    for payload in Parser::new(0).parse_all(&wasm) {
        if let Payload::CodeSectionEntry(body) = payload.expect("valid module") {
            bodies.push(
                body.get_operators_reader()
                    .expect("operators")
                    .into_iter()
                    .collect::<Result<Vec<_>, _>>()
                    .expect("valid operators"),
            );
        }
    }
    let site = &example()["proven_safe"][0];
    assert_eq!(site["func"], 1, "one imported function comes first");
    let pc = site["pc"].as_u64().expect("pc") as usize;
    let ops = &bodies[0];

    assert!(matches!(ops[0], Operator::Nop));
    assert!(matches!(ops[pc], Operator::I32Load { .. }));
    assert!(matches!(ops[ops.len() - 1], Operator::End));
    assert_eq!(ops.len(), 5);

    let without_nop: Vec<_> = ops
        .iter()
        .enumerate()
        .filter(|(_, op)| !matches!(op, Operator::Nop))
        .collect();
    assert_eq!(
        without_nop[pc].0,
        pc + 1,
        "a nop-free index is a different load"
    );
    assert!(matches!(without_nop[pc].1, Operator::I32Load { .. }));
}
