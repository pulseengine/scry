//! What scry says in words, compared with real runs.
//!
//! `differential.rs` compares verdicts. These tests read every text a user can
//! see: a message that says more than the verdict is wrong too.

use scry_analyze_core::{AnalysisConfig, AnalysisResult, TrapVerdict, analyze};
use wasmtime::{Engine, Instance, Linker, Module, Store, Trap};

fn claims(wat: &str) -> AnalysisResult {
    let config = AnalysisConfig {
        emit_diagnostics: true,
        ..AnalysisConfig::default()
    };
    analyze(wat::parse_str(wat).unwrap(), config).unwrap()
}

/// Every sentence of the result.
fn sentences(r: &AnalysisResult) -> Vec<String> {
    let mut out: Vec<String> = r.diagnostics.iter().map(|d| d.message.clone()).collect();
    for a in &r.advisories {
        out.extend([
            a.code.clone(),
            a.detail.clone(),
            a.suggested_action.clone(),
            a.verification.clone(),
        ]);
    }
    out.extend(r.taint_findings.iter().map(|t| t.message.clone()));
    out
}

fn assert_never_says(r: &AnalysisResult, words: &[&str]) {
    for s in sentences(r) {
        for w in words {
            assert!(!s.to_lowercase().contains(w), "says \"{w}\": {s}");
        }
    }
}

/// Call `f` without arguments in a module without imports.
fn run(wat: &str) -> Result<(), wasmtime::Error> {
    let engine = Engine::default();
    let mut store = Store::new(&engine, ());
    let module = Module::new(&engine, wat).unwrap();
    let instance = Instance::new(&mut store, &module, &[]).unwrap();
    let f = instance.get_func(&mut store, "f").unwrap();
    let mut results = vec![wasmtime::Val::I32(0); f.ty(&store).results().len()];
    f.call(&mut store, &[], &mut results)
}

/// The access is in bounds in the first round of the loop and traps in the second.
#[test]
fn no_message_calls_a_trapping_access_safe() {
    for access in ["i32.load drop", "i32.const 1 i32.store"] {
        let wat = format!(
            r#"(module (memory 1) (func (export "f") (local $a i32)
                 loop $l
                   block local.get $a {access} end
                   i32.const 65536 local.set $a
                   nop
                   br $l
                 end))"#
        );
        let trap = run(&wat).unwrap_err();
        assert_eq!(
            trap.downcast_ref::<Trap>(),
            Some(&Trap::MemoryOutOfBounds),
            "{access}"
        );
        let r = claims(&wat);
        assert!(
            r.trap_checks
                .iter()
                .all(|t| t.verdict == TrapVerdict::PotentialTrap)
        );
        assert_never_says(&r, &["elision safe", "proved", "in bounds", "fits in"]);
    }
}

/// One call site, two targets at run time.
#[test]
fn no_message_counts_fewer_targets_than_run() {
    let wat = r#"(module (type $t (func (result i32))) (table 2 2 funcref)
        (elem (i32.const 0) func $one $two)
        (global $ran (export "ran") (mut i32) (i32.const 0))
        (func $one (type $t) global.get $ran i32.const 1 i32.or global.set $ran i32.const 1)
        (func $two (type $t) global.get $ran i32.const 2 i32.or global.set $ran i32.const 2)
        (func (export "f") (result i32) (local $i i32) (local $r i32)
          loop $l
            local.get $i call_indirect (type $t) local.set $r
            local.get $i i32.const 1 i32.add local.tee $i
            i32.const 2 i32.lt_u br_if $l
          end
          local.get $r))"#;
    let engine = Engine::default();
    let mut store = Store::new(&engine, ());
    let module = Module::new(&engine, wat).unwrap();
    let instance = Instance::new(&mut store, &module, &[]).unwrap();
    let f = instance.get_typed_func::<(), i32>(&mut store, "f").unwrap();
    f.call(&mut store, ()).unwrap();
    let ran = instance.get_global(&mut store, "ran").unwrap();
    assert_eq!(ran.get(&mut store).unwrap_i32(), 3, "both functions ran");

    let r = claims(wat);
    let edge = r.call_graph.iter().find(|e| e.indirect).unwrap();
    assert_eq!(edge.resolved_targets.len(), 2);
    assert_never_says(&r, &["resolved to"]);
}

/// Another module writes this module's memory, through a table it imports.
#[test]
fn no_field_says_the_world_is_closed() {
    let lib = r#"(module (table (export "t") 1 1 funcref) (memory (export "m") 1)
        (elem (i32.const 0) func $outside)
        (func $outside (result i32) i32.const 0 i32.const 77 i32.store i32.const 77))"#;
    let main = r#"(module (type $t (func (result i32)))
        (import "lib" "t" (table 1 1 funcref)) (import "lib" "m" (memory 1))
        (func (export "f") (result i32)
          i32.const 0 i32.const 1 i32.store
          i32.const 0 call_indirect (type $t) drop
          i32.const 0 i32.load))"#;
    let engine = Engine::default();
    let mut store = Store::new(&engine, ());
    let lib = Instance::new(&mut store, &Module::new(&engine, lib).unwrap(), &[]).unwrap();
    let mut linker = Linker::new(&engine);
    linker.instance(&mut store, "lib", lib).unwrap();
    let instance = linker
        .instantiate(&mut store, &Module::new(&engine, main).unwrap())
        .unwrap();
    let f = instance.get_typed_func::<(), i32>(&mut store, "f").unwrap();
    assert_eq!(f.call(&mut store, ()).unwrap(), 77, "not the 1 it wrote");

    let all = format!("{:?}", claims(main));
    assert!(!all.contains("closed_world: true"));
}

/// Another module enlarges the memory this module exports.
#[test]
fn no_field_says_an_exported_memory_is_bounded() {
    let wat = r#"(module (memory (export "m") 1) (func (export "f") (result i32) memory.size))"#;
    let engine = Engine::default();
    let mut store = Store::new(&engine, ());
    let instance = Instance::new(&mut store, &Module::new(&engine, wat).unwrap(), &[]).unwrap();
    let grow = r#"(module (import "lib" "m" (memory 1))
        (func (export "g") i32.const 1 memory.grow drop))"#;
    let mut linker = Linker::new(&engine);
    linker.instance(&mut store, "lib", instance).unwrap();
    let other = linker
        .instantiate(&mut store, &Module::new(&engine, grow).unwrap())
        .unwrap();
    let g = other.get_typed_func::<(), ()>(&mut store, "g").unwrap();
    let f = instance.get_typed_func::<(), i32>(&mut store, "f").unwrap();
    assert_eq!(f.call(&mut store, ()).unwrap(), 1);
    g.call(&mut store, ()).unwrap();
    assert_eq!(f.call(&mut store, ()).unwrap(), 2);

    let all = format!("{:?}", claims(wat));
    assert!(!all.contains("bounded_memory: true"));
}

/// A host whose handles are numbers: a drop frees the number, `new` hands out
/// the lowest free one, and using a free number traps.
fn run_with_handles(wat: &str) -> Result<i32, wasmtime::Error> {
    #[derive(Default)]
    struct Handles(Vec<bool>);
    let engine = Engine::default();
    let mut store = Store::new(&engine, Handles::default());
    let mut linker: Linker<Handles> = Linker::new(&engine);
    linker
        .func_wrap(
            "h",
            "[constructor]r",
            |mut c: wasmtime::Caller<'_, Handles>| -> i32 {
                let live = &mut c.data_mut().0;
                let n = live.iter().position(|l| !l).unwrap_or(live.len());
                if n == live.len() {
                    live.push(true);
                } else {
                    live[n] = true;
                }
                n as i32
            },
        )
        .unwrap();
    linker
        .func_wrap(
            "h",
            "[resource-drop]r",
            |mut c: wasmtime::Caller<'_, Handles>, n: i32| -> Result<(), wasmtime::Error> {
                match c.data_mut().0.get_mut(n as usize) {
                    Some(live) if *live => *live = false,
                    _ => return Err(wasmtime::Error::msg("unknown handle")),
                }
                Ok(())
            },
        )
        .unwrap();
    let instance = linker.instantiate(&mut store, &Module::new(&engine, wat).unwrap())?;
    let f = instance.get_typed_func::<(), i32>(&mut store, "f")?;
    f.call(&mut store, ())
}

const HANDLES: &str = r#"(import "h" "[constructor]r" (func $new (result i32)))
    (import "h" "[resource-drop]r" (func $drop (param i32)))"#;

/// The two drops scry sees never fault: the second one never runs, or the
/// number belongs to a new handle by then.
#[test]
fn no_fault_is_called_certain_that_does_not_happen() {
    let bodies = [
        "local.get 0 call $drop return_call $g local.get 0 call $drop",
        "local.get 0 call $drop i32.const 1 return local.get 0 call $drop local.get 0 call $drop",
        "local.get 0 call $drop call $new drop local.get 0 call $drop i32.const 1",
    ];
    for body in bodies {
        let wat = format!(
            r#"(module {HANDLES} (func $g (result i32) i32.const 1)
                (func (export "f") (result i32) (local i32)
                  call $new local.set 0 {body}))"#
        );
        assert_eq!(run_with_handles(&wat).unwrap(), 1, "{body}");
        let r = claims(&wat);
        assert!(!format!("{r:?}").contains("DefiniteFault"), "{body}");
        for s in sentences(&r) {
            assert!(!s.contains("already dropped"), "{body}: {s}");
        }
    }
}

/// Call `f` with `args` and return its first result.
fn call(wat: &str, args: &[wasmtime::Val]) -> Result<wasmtime::Val, wasmtime::Error> {
    let engine = Engine::default();
    let mut store = Store::new(&engine, ());
    let module = Module::new(&engine, wat).unwrap();
    let instance = Instance::new(&mut store, &module, &[]).unwrap();
    let f = instance.get_func(&mut store, "f").unwrap();
    let mut results = vec![wasmtime::Val::I32(0); f.ty(&store).results().len()];
    f.call(&mut store, args, &mut results)?;
    Ok(results[0])
}

/// The result is 0 for every secret, so nothing leaks.
#[test]
fn no_taint_finding_says_that_a_secret_leaks() {
    let wat = r#"(module (func (export "f") (param i32) (result i32)
        local.get 0 local.get 0 i32.xor))"#;
    for secret in [0, 1, -1, 77, i32::MIN] {
        let result = call(wat, &[wasmtime::Val::I32(secret)]).unwrap();
        assert_eq!(result.unwrap_i32(), 0);
    }
    let r = tainted(wat);
    assert_eq!(r.taint_findings.len(), 1, "scry cannot rule it out");
    assert_never_says(&r, &["violation", "leaks", "carries high", "flow —"]);
}

fn tainted(wat: &str) -> AnalysisResult {
    let config = AnalysisConfig {
        emit_diagnostics: true,
        taint_policy: Some(scry_analyze_core::TaintPolicy {
            high_params: vec![0],
            low_results: vec![0],
        }),
        ..AnalysisConfig::default()
    };
    analyze(wat::parse_str(wat).unwrap(), config).unwrap()
}

/// The secret only decides which constant comes back: no data flows.
#[test]
fn no_taint_finding_calls_a_decision_a_data_flow() {
    for body in [
        "local.get 0 if i32.const 1 return end i32.const 0",
        "i32.const 1 i32.const 0 local.get 0 select",
    ] {
        let wat = format!(r#"(module (func (export "f") (param i32) (result i32) {body}))"#);
        for (secret, want) in [(0, 0), (5, 1), (6, 1)] {
            let result = call(&wat, &[wasmtime::Val::I32(secret)]).unwrap();
            assert_eq!(result.unwrap_i32(), want);
        }
        let r = tainted(&wat);
        assert_eq!(r.taint_findings.len(), 1);
        assert_never_says(&r, &["explicit"]);
        let all = format!("{:?}", r.taint_findings);
        assert!(!all.contains("Explicit"), "{body}: {all}");
    }
}

/// A NaN is not less than or equal to its own copy.
#[test]
fn no_relation_between_floats() {
    let wat = r#"(module (func (export "f") (param f64) (result i32) (local f64)
        local.get 0 local.set 1
        local.get 0 local.get 1 f64.le))"#;
    let nan = wasmtime::Val::F64(f64::NAN.to_bits());
    assert_eq!(call(wat, &[nan]).unwrap().unwrap_i32(), 0);
    for p in claims(wat).invariants.points {
        assert!(p.relational.is_empty(), "pc {}: {:?}", p.pc, p.relational);
        assert!(p.linear.is_empty(), "pc {}: {:?}", p.pc, p.linear);
    }
}

/// The function in the table returns an i64, the call expects an i32.
#[test]
fn no_value_has_another_type_than_the_program_gives_it() {
    let wat = r#"(module (type $t (func (result i32))) (table 2 2 funcref)
        (elem (i32.const 0) func $wide $fits) (func $wide (result i64) i64.const 7)
        (func $fits (type $t) i32.const 7)
        (func (export "f") (result i32) i32.const 0 call_indirect (type $t)))"#;
    let trap = call(wat, &[]).unwrap_err();
    assert_eq!(trap.downcast_ref::<Trap>(), Some(&Trap::BadSignature));
    let r = claims(wat);
    let points = r.invariants.points.iter().filter(|p| p.func_index == 2);
    for p in points {
        let stack = format!("{:?}", p.operand_stack);
        assert!(!stack.contains("I64"), "pc {}: {stack}", p.pc);
    }
}

/// The memory has grown, so the address the example calls out of bounds is not.
#[test]
fn no_example_mistakes_the_first_size_for_the_current_one() {
    let wat = r#"(module (memory 1) (func (export "f") (param i32) (result i32)
        i32.const 1 memory.grow drop local.get 0 i32.load))"#;
    let r = claims(wat);
    let a = r.advisories.iter().find(|a| a.code == "out-of-bounds");
    let example = a.unwrap().counterexample.as_ref().unwrap();
    let address = i32::try_from(example.witness[0].value).unwrap();
    call(wat, &[wasmtime::Val::I32(address)]).expect("no trap at this address");
    assert!(!example.trigger.contains("current"), "{}", example.trigger);
}

/// This `if` has no type.
#[test]
fn no_gap_calls_an_untyped_region_typed() {
    let r = claims(
        r#"(module (func (export "f") (param i32) (local i32)
             local.get 0 if i32.const 1 local.set 1 end))"#,
    );
    assert!(!r.gaps.is_empty());
    assert_never_says(&r, &["typed"]);
}

/// A loop body is walked several times, the place is still one place.
#[test]
fn no_gap_is_counted_twice() {
    let r = claims(
        r#"(module (func (export "f") (param i32) (local i32)
             loop $l
               loop $m
                 local.get 0 if i32.const 1 local.set 1 end
                 local.get 1 br_if $m
               end
               local.get 0 br_if $l
             end))"#,
    );
    assert!(!r.gaps.is_empty());
    let mut places: Vec<_> = r.gaps.iter().map(|g| (g.func_index, g.pc)).collect();
    places.dedup();
    assert_eq!(places.len(), r.gaps.len(), "{:?}", r.gaps);
}

/// An i64 local is never shown as an i32, whatever scry gives up on.
#[test]
fn no_i64_is_shown_as_i32() {
    for body in [
        "local.get 0 if i64.const 5 local.set 1 end",
        "i32.const 1 i32.const 1 i32.rotl drop",
    ] {
        let wat = format!(r#"(module (func (export "f") (param i32) (local i64) {body}))"#);
        for p in claims(&wat).invariants.points {
            let value = format!("{:?}", p.locals[1].value);
            assert!(!value.contains("I32"), "{body}, pc {}: {value}", p.pc);
        }
    }
}

/// The load reads the second memory, which has ten pages.
#[test]
fn no_example_is_about_another_memory() {
    let wat = r#"(module (memory 1) (memory $b 10)
        (func (export "f") (param i32) (result i32) local.get 0 i32.load $b))"#;
    let first_end = wasmtime::Val::I32(65536);
    call(wat, &[first_end]).expect("no trap at this address");
    for a in claims(wat).advisories {
        if let Some(example) = a.counterexample {
            assert_ne!(example.witness[0].value, 65536, "{}", example.trigger);
        }
    }
}

/// Nothing comes in or goes out, so there are no functions of other modules.
#[test]
fn no_foreign_functions_in_a_private_table() {
    let r = claims(
        r#"(module (table 2 funcref) (elem declare func $g) (type $t (func (result i32)))
             (func $g (result i32) i32.const 3)
             (func (export "f") (result i32) i32.const 0 call_indirect (type $t)))"#,
    );
    assert_never_says(&r, &["other modules", "non-i32"]);
}

/// The address is an i32 that scry has no value for.
#[test]
fn no_i32_address_is_called_something_else() {
    let r = claims(
        r#"(module (memory 1) (global $g (mut i32) (i32.const 0))
             (func (export "f") (result i32) global.get $g i32.load))"#,
    );
    assert_never_says(&r, &["non-i32", "not an i32"]);
}

/// Each call that scry cannot follow says which of the reasons applies.
#[test]
fn an_incomplete_target_list_says_why() {
    let reason = |tables: &str, before: &str, call: &str| {
        let r = claims(&format!(
            r#"(module (type $t (func (result i32))) {tables}
                 (func $g (result i32) i32.const 3)
                 (func (export "f") (result i32) {before} i32.const 0 {call} (type $t)))"#
        ));
        let said: Vec<_> = r
            .diagnostics
            .iter()
            .filter(|d| d.message.contains("list of targets"))
            .map(|d| d.message.clone())
            .collect();
        assert_eq!(said.len(), 1, "{said:?}");
        said[0].clone()
    };
    let own = "(table 1 1 funcref) (elem (table 0) (i32.const 0) func $g)";
    let second = "(table 1 1 funcref) (table 1 1 funcref) (elem (table 1) (i32.const 0) func $g)";
    let exported = r#"(table (export "t") 1 1 funcref) (elem (i32.const 0) $g)"#;
    let growing = "(table 1 funcref) (elem (table 0) (i32.const 0) func $g)";
    let may_grow = "(table 1 5 funcref) (elem (table 0) (i32.const 0) func $g)";
    let write = "i32.const 0 ref.null func table.set 0";
    for (said, expected) in [
        (
            reason(second, "", "call_indirect 1"),
            "scry follows only table 0",
        ),
        (
            reason(exported, "", "call_indirect"),
            "imported or exported",
        ),
        (reason(own, write, "call_indirect"), "module writes to it"),
        (reason(growing, "", "call_indirect"), "maximum is missing"),
        (
            reason(may_grow, "", "call_indirect"),
            "larger than its size",
        ),
    ] {
        assert!(said.contains(expected), "{expected}: {said}");
    }
}
