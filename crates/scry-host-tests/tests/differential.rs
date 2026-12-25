//! Differential soundness test (#284): generate small modules, run them under
//! wasmtime, and fail if anything that happened contradicts what scry claims.
//!
//! Each module gets several calls of its exports, in a random order on ONE
//! instance, so globals, memory and the stack pointer carry over. Between calls
//! the host changes exported globals, memory and table slots. Checked:
//!
//! - a trap at a site whose verdict is `ProvenSafe`;
//! - an indirect call whose target is missing from an edge tagged `Sound`;
//! - a function that ran but is not in `reachable_from_exports`.
//!
//! The generator is seeded, so a failure prints the seed and the module.
//! `SCRY_DIFF_SEEDS=<count>` runs more than the default.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use scry_analyze_core::{
    AnalysisConfig, AnalysisResult, SoundnessTag, TrapKind, TrapVerdict, analyze,
};
use wasmparser::{Operator, Parser, Payload};
use wasmtime::{
    Caller, Config, Engine, Instance, Linker, Module, Ref, Store, Trap, Val, WasmBacktrace,
};

const DEFAULT_SEEDS: u64 = 2000;

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 16
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn one_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }
    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }
}

const CONSTS: &[i32] = &[
    0,
    0,
    1,
    2,
    5,
    7,
    16,
    100,
    -1,
    -16,
    65532,
    65536,
    i32::MIN,
    i32::MAX,
];
/// Locals 0 and 1 are the parameters, 2..=4 scratch, 5 the frame pointer, 6.. the
/// loop counters.
const LOCALS: u64 = 5;
const FRAME: u32 = 5;
const FIRST_COUNTER: u32 = 6;
/// The address of a store near the stack pointer, for the instrumented copy.
const ADDRESS: u32 = FIRST_COUNTER + MAX_LOOPS;
const MAX_LOOPS: u32 = 3;

struct Gen<'r> {
    rng: &'r mut Rng,
    out: String,
    /// Functions with a lower index can be called, so there is no recursion
    /// except through the table.
    func: u64,
    loops: u32,
    /// Open labels, innermost last; `true` for a loop.
    labels: Vec<bool>,
    frame: Option<i32>,
    sp: u32,
}

impl Gen<'_> {
    fn op(&mut self, s: impl AsRef<str>) {
        self.out.push_str(s.as_ref());
        self.out.push('\n');
    }

    /// Push one i32.
    fn expr(&mut self, depth: u32) {
        let choice = if depth == 0 {
            self.rng.below(2)
        } else {
            self.rng.below(15)
        };
        match choice {
            0 => {
                let c = self.rng.pick(CONSTS);
                self.op(format!("i32.const {c}"));
            }
            1 => {
                let l = self.rng.below(LOCALS);
                self.op(format!("local.get {l}"));
            }
            2..=5 => {
                self.expr(depth - 1);
                self.expr(depth - 1);
                let op = self.rng.pick(&[
                    "add", "sub", "mul", "and", "or", "xor", "shl", "shr_u", "shr_s", "eq", "lt_s",
                    "lt_u", "ge_s", "gt_u",
                ]);
                self.op(format!("i32.{op}"));
            }
            6 => {
                self.expr(depth - 1);
                self.op("i32.eqz");
            }
            7 | 8 => {
                self.expr(depth - 1);
                self.expr(depth - 1);
                let op = self.rng.pick(&["div_u", "div_s", "rem_u", "rem_s"]);
                self.op(format!("i32.{op}"));
            }
            9 => {
                self.expr(depth - 1);
                let off = self.offset();
                let op = self.rng.pick(&["load", "load", "load8_u", "load16_s"]);
                self.op(format!("i32.{op} offset={off}"));
            }
            10 => {
                // A typed region, with a way out that skips its last value.
                self.expr(depth - 1);
                self.op("if (result i32)");
                self.expr(depth - 1);
                self.op("else");
                self.expr(depth - 1);
                self.op("end");
            }
            11 => {
                self.op("block (result i32)");
                self.expr(depth - 1);
                self.expr(0);
                self.op("br_if 0");
                self.op("drop");
                self.expr(depth - 1);
                self.op("end");
            }
            12 => {
                self.expr(depth - 1);
                self.expr(depth - 1);
                self.expr(0);
                self.op("select");
            }
            13 if self.func > 0 => {
                self.expr(depth - 1);
                self.expr(0);
                let f = self.rng.below(self.func);
                self.op(format!("call $f{f}"));
            }
            14 => {
                self.expr(0);
                self.expr(0);
                self.expr(depth - 1);
                if self.rng.one_in(2) {
                    self.op("i32.const 3\ni32.and");
                }
                self.op("(; site ;) call_indirect (type $t)");
            }
            _ => self.expr(0),
        }
    }

    fn offset(&mut self) -> u32 {
        self.rng
            .pick(&[0, 0, 0, 4, 16, 65532, 65536, u32::MAX, u32::MAX - 15])
    }

    fn stmts(&mut self, n: u64, depth: u32) {
        for _ in 0..n {
            self.stmt(depth);
        }
    }

    /// A statement leaves the operand stack as it found it.
    fn stmt(&mut self, depth: u32) {
        let choice = self.rng.below(if depth == 0 { 9 } else { 14 });
        match choice {
            0..=3 => {
                self.expr(2);
                let l = self.rng.below(LOCALS);
                self.op(format!("local.set {l}"));
            }
            4 => {
                self.expr(1);
                self.expr(1);
                let off = self.offset();
                let op = self.rng.pick(&["store", "store", "store8"]);
                self.op(format!("i32.{op} offset={off}"));
            }
            5 => {
                let op =
                    self.rng
                        .pick(&["nop", "f32.const 1 drop", "i32.const 1 memory.grow drop"]);
                self.op(op);
            }
            6 if !self.labels.is_empty() => {
                let d = self.rng.below(self.labels.len() as u64);
                self.guard();
                self.op(format!("br_if {d}"));
            }
            7 => {
                self.expr(1);
                self.op("if");
                if self.labels.is_empty() || self.rng.one_in(2) {
                    self.leave();
                } else {
                    let d = self.rng.below(self.labels.len() as u64) + 1;
                    self.op(format!("br {d}"));
                }
                self.op("end");
            }
            8 if self.rng.one_in(2) => self.store_below_sp(),
            8 => self.move_sp(),
            9 | 10 => {
                self.op("block");
                self.labels.push(false);
                let n = 1 + self.rng.below(3);
                self.stmts(n, depth - 1);
                if self.labels.len() > 1 && self.rng.one_in(4) {
                    self.expr(0);
                    let last = self.labels.len() as u64;
                    let (a, b) = (self.rng.below(last), self.rng.below(last));
                    self.op(format!("br_table {a} {b}"));
                }
                self.labels.pop();
                self.op("end");
            }
            11 => {
                self.expr(1);
                self.op("if");
                self.labels.push(false);
                let n = 1 + self.rng.below(2);
                self.stmts(n, depth - 1);
                if self.rng.one_in(2) {
                    self.op("else");
                    self.stmts(1, depth - 1);
                }
                self.labels.pop();
                self.op("end");
            }
            _ if self.loops < MAX_LOOPS => {
                // The counter is taken at the header, so any back-edge ends.
                let counter = FIRST_COUNTER + self.loops;
                self.loops += 1;
                let trips = 1 + self.rng.below(4);
                self.op(format!("i32.const {trips}\nlocal.set {counter}"));
                self.op("block\nloop");
                self.labels.push(false);
                self.labels.push(true);
                self.op(format!(
                    "local.get {counter}\ni32.eqz\nbr_if 1\nlocal.get {counter}\n\
                     i32.const 1\ni32.sub\nlocal.set {counter}"
                ));
                let n = 1 + self.rng.below(3);
                self.stmts(n, depth - 1);
                self.op("br 0");
                self.labels.pop();
                self.labels.pop();
                self.op("end\nend");
            }
            _ => self.op("nop"),
        }
    }

    /// A branch condition, often one of the shapes scry refines on.
    fn guard(&mut self) {
        let l = self.rng.below(LOCALS);
        let c = self.rng.pick(CONSTS);
        match self.rng.below(4) {
            0 => self.op(format!("local.get {l}")),
            1 => self.op(format!("local.get {l}\ni32.eqz")),
            2 => {
                let op = self.rng.pick(&["lt_s", "lt_u", "ge_s", "ge_u", "eq", "ne"]);
                self.op(format!("local.get {l}\ni32.const {c}\ni32.{op}"));
            }
            _ => self.expr(1),
        }
    }

    /// Return from the function, usually with the stack pointer restored.
    fn leave(&mut self) {
        self.epilogue();
        self.expr(0);
        self.op("return");
    }

    fn set_sp(&mut self) {
        let sp = self.sp;
        self.op(format!("global.set $sp{sp}"));
    }

    fn prologue(&mut self) {
        if let Some(size) = self.frame {
            let sp = self.sp;
            self.op(format!(
                "global.get $sp{sp}\ni32.const {size}\ni32.sub\nlocal.tee {FRAME}"
            ));
            self.set_sp();
        }
    }

    fn epilogue(&mut self) {
        if let Some(size) = self.frame
            && !self.rng.one_in(12)
        {
            self.op(format!("local.get {FRAME}\ni32.const {size}\ni32.add"));
            self.set_sp();
        }
    }

    /// A store near the stack pointer, whose address takes a detour.
    fn store_below_sp(&mut self) {
        let sp = self.sp;
        match self.rng.below(if self.frame.is_some() { 4 } else { 3 }) {
            0 => self.op(format!("global.get $sp{sp}")),
            1 => self.op(format!("call $get{sp}")),
            2 => self.op(format!(
                "global.get $sp{sp}\nglobal.get $sp{sp}\ni32.const 8\ni32.add\nlocal.get 0\nselect"
            )),
            _ => self.op(format!("local.get {FRAME}")),
        }
        if self.rng.one_in(3) {
            self.op("i32.const -16\ni32.and");
        }
        if !self.rng.one_in(4) {
            let k = self.rng.pick(&[8, 64, 500]);
            self.op(format!("i32.const {k}\ni32.sub"));
        }
        self.op(format!("local.tee {ADDRESS}"));
        self.expr(0);
        self.op("i32.store");
    }

    /// The stack-pointer moves a fixed prologue does not cover.
    fn move_sp(&mut self) {
        if self.frame.is_none() || !self.rng.one_in(3) {
            return self.op("nop");
        }
        let sp = self.sp;
        match self.rng.below(4) {
            0 => self.op(format!(
                "local.get {FRAME}\nlocal.get 0\ni32.const 255\ni32.and\ni32.sub"
            )),
            1 => self.op(format!("global.get $sp{sp}\ni32.const -48\ni32.add")),
            2 => self.op(format!(
                "global.get $sp{sp}\ni32.const 100\ni32.sub\ni32.const -64\ni32.and"
            )),
            _ => self.op(format!("global.get $sp{sp}\ni32.const 8\ni32.sub")),
        }
        self.set_sp();
        if self.rng.one_in(2) {
            self.op(format!("local.get {FRAME}"));
            self.set_sp();
        }
    }
}

const FUNCS: u64 = 4;
const SP_START: i32 = 60_000;

/// The module text. `(; enter ;)` and `(; site ;)` are comments in the analysed
/// module and calls to the host in the one that runs.
fn generate(rng: &mut Rng) -> String {
    let mut m =
        String::from("(module\n(type $t (func (param i32 i32) (result i32)))\n(; host ;)\n");
    // What is exported, the host changes between calls.
    let shared = |rng: &mut Rng, name: &str| {
        if rng.one_in(3) {
            format!("(export \"{name}\") ")
        } else {
            String::new()
        }
    };
    let mem = shared(rng, "mem");
    let _ = writeln!(m, "(memory {mem}1 3)");
    for sp in 0..2 {
        let _ = writeln!(
            m,
            "(global $sp{sp} (export \"sp{sp}\") (mut i32) (i32.const {SP_START}))"
        );
    }
    // Functions 0..3 in the table, so calls cannot recurse through it: only
    // function 3 and the others' table calls reach further down.
    let init = if rng.one_in(4) {
        " (ref.func $leaf0)"
    } else {
        ""
    };
    let tab = shared(rng, "tab");
    let _ = writeln!(m, "(table {tab}4 4 funcref{init})");
    let first = rng.below(2);
    let _ = writeln!(m, "(elem (i32.const {first}) func $leaf1 $leaf0)");
    if rng.one_in(6) {
        m.push_str("(elem (offset (i32.add (i32.const 3) (i32.const -3))) func $leaf0)\n");
    }
    m.push_str("(func $leaf0 (type $t) (; enter ;) i32.const 0)\n");
    m.push_str(
        "(func $leaf1 (type $t) (; enter ;)\n\
         global.get $sp0 i32.const 64 i32.sub global.set $sp0 \
         global.get $sp0 i32.const 64 i32.add global.set $sp0 i32.const 3)\n",
    );
    for sp in 0..2 {
        let _ = writeln!(
            m,
            "(func $get{sp} (result i32) (; enter ;) global.get $sp{sp})"
        );
    }
    for f in 0..FUNCS {
        let frame = (!rng.one_in(3)).then(|| rng.pick(&[16, 32, 400]));
        let sp = rng.below(2) as u32;
        let export = if f == 0 || rng.one_in(3) {
            String::new()
        } else {
            format!(" (export \"f{f}\")")
        };
        let mut g = Gen {
            rng,
            out: String::new(),
            func: f,
            loops: 0,
            labels: Vec::new(),
            frame,
            sp,
        };
        g.prologue();
        let n = 2 + g.rng.below(5);
        g.stmts(n, 2);
        if g.rng.one_in(3) {
            g.leave();
        }
        g.epilogue();
        g.expr(1);
        let body = g.out;
        let _ = writeln!(
            m,
            "(func $f{f}{export} (param i32 i32) (result i32) (local i32 i32 i32 i32 i32 i32 i32 i32)\n\
             (; enter ;)\n{body})"
        );
    }
    // Always something to call.
    m.push_str(
        "(func (export \"main\") (param i32 i32) (result i32) (; enter ;)\n\
         local.get 0 local.get 1 call $f3)\n)\n",
    );
    m
}

/// What one instance did.
#[derive(Default)]
struct Seen {
    entered: Vec<bool>,
    pending_site: Option<usize>,
    indirect: Vec<(usize, usize)>,
}

/// The analysed module with the host calls put in. Returns the text.
fn instrument(wat: &str) -> String {
    let mut out = String::new();
    let (mut site, mut func) = (0, 0);
    let mut rest = wat;
    while let Some(i) = rest.find("(; ") {
        out.push_str(&rest[..i]);
        let tag = &rest[i..];
        if let Some(r) = tag.strip_prefix("(; host ;)") {
            out.push_str(
                "(import \"h\" \"enter\" (func $enter (param i32)))\n\
                 (import \"h\" \"site\" (func $site (param i32)))\n",
            );
            rest = r;
        } else if let Some(r) = tag.strip_prefix("(; enter ;)") {
            let _ = write!(out, "i32.const {func} call $enter");
            func += 1;
            rest = r;
        } else if let Some(r) = tag.strip_prefix("(; site ;)") {
            let _ = write!(out, "i32.const {site} call $site");
            site += 1;
            rest = r;
        } else {
            unreachable!("unknown tag");
        }
    }
    out.push_str(rest);
    out
}

fn linker(engine: &Engine) -> Linker<Seen> {
    let mut l = Linker::new(engine);
    l.func_wrap("h", "enter", |mut c: Caller<'_, Seen>, f: i32| {
        let seen = c.data_mut();
        let f = f as usize;
        if seen.entered.len() <= f {
            seen.entered.resize(f + 1, false);
        }
        seen.entered[f] = true;
        if let Some(site) = seen.pending_site.take() {
            seen.indirect.push((site, f));
        }
    })
    .unwrap();
    l.func_wrap("h", "site", |mut c: Caller<'_, Seen>, s: i32| {
        c.data_mut().pending_site = Some(s as usize);
    })
    .unwrap();
    l
}

/// Byte offset of every operator, and the position of every indirect call, as
/// `(function, pc)`.
type Sites = (BTreeMap<usize, (u32, u32)>, Vec<(u32, u32)>);

fn sites(bytes: &[u8]) -> Sites {
    let mut offsets = BTreeMap::new();
    let mut indirect = Vec::new();
    let mut func = 0;
    for payload in Parser::new(0).parse_all(bytes) {
        if let Payload::CodeSectionEntry(body) = payload.unwrap() {
            let ops = body
                .get_operators_reader()
                .unwrap()
                .into_iter_with_offsets();
            for (pc, item) in ops.enumerate() {
                let (op, offset) = item.unwrap();
                offsets.insert(offset as usize, (func, pc as u32));
                if matches!(op, Operator::CallIndirect { .. }) {
                    indirect.push((func, pc as u32));
                }
            }
            func += 1;
        }
    }
    (offsets, indirect)
}

#[derive(Default, Debug)]
struct Totals {
    modules: u64,
    calls: u64,
    host_writes: u64,
    traps: u64,
    trap_sites_checked: u64,
    proven_safe_sites: u64,
    indirect_calls: u64,
    sound_indirect_calls: u64,
}

/// Change what `instance` exports, as a host may between two calls.
fn host_writes(store: &mut Store<Seen>, instance: &Instance, rng: &mut Rng) {
    for name in ["sp0", "sp1"] {
        let g = instance.get_global(&mut *store, name).expect("exported");
        if rng.one_in(3) {
            let v = SP_START - 512 * rng.below(40) as i32;
            g.set(&mut *store, Val::I32(v)).unwrap();
        }
    }
    if let Some(mem) = instance.get_memory(&mut *store, "mem") {
        for _ in 0..8 {
            let at = rng.below(32) as usize;
            mem.data_mut(&mut *store)[at] = rng.next() as u8;
        }
        if rng.one_in(4) {
            let _ = mem.grow(&mut *store, 1);
        }
    }
    if let Some(tab) = instance.get_table(&mut *store, "tab") {
        let f = instance.get_func(&mut *store, "main").expect("exported");
        let slot = rng.below(4);
        let f = (!rng.one_in(3)).then_some(f);
        tab.set(&mut *store, slot, Ref::Func(f)).unwrap();
    }
}

/// Contradictions between `claim` and real runs of `wat`.
fn contradictions(
    engine: &Engine,
    wat: &str,
    claim: &AnalysisResult,
    rng: &mut Rng,
    totals: &mut Totals,
) -> Vec<String> {
    let plain_bytes = wat::parse_str(wat).expect("generated module parses");
    let plain = Module::new(engine, &plain_bytes).expect("generated module is valid");
    let watched = Module::new(engine, instrument(wat)).expect("instrumented module is valid");
    let (offsets, indirect) = sites(&plain_bytes);
    let exports: Vec<String> = plain
        .exports()
        .filter(|e| e.ty().func().is_some())
        .map(|e| e.name().to_string())
        .collect();
    let mut wrong = Vec::new();
    totals.modules += 1;
    totals.proven_safe_sites += claim
        .trap_checks
        .iter()
        .filter(|t| t.verdict == TrapVerdict::ProvenSafe)
        .count() as u64;
    let linker = linker(engine);
    for _ in 0..4 {
        let mut a = Store::new(engine, Seen::default());
        let mut b = Store::new(engine, Seen::default());
        for s in [&mut a, &mut b] {
            s.set_fuel(200_000).unwrap();
        }
        let plain = linker.instantiate(&mut a, &plain).unwrap();
        let watched = linker.instantiate(&mut b, &watched).unwrap();
        for _ in 0..4 {
            let name = &exports[rng.below(exports.len() as u64) as usize];
            let args = [0, 1].map(|_| Val::I32(rng.pick(CONSTS)));
            if rng.one_in(2) {
                totals.host_writes += 1;
                // The same writes in both copies.
                let seed = rng.next();
                host_writes(&mut a, &plain, &mut Rng::new(seed));
                host_writes(&mut b, &watched, &mut Rng::new(seed));
            }
            totals.calls += 1;
            let mut out = [Val::I32(0)];
            let f = plain.get_func(&mut a, name).unwrap();
            let result = f.call(&mut a, &args, &mut out);
            let g = watched.get_func(&mut b, name).unwrap();
            let _ = g.call(&mut b, &args, &mut out);
            let Err(e) = result else { continue };
            let Some(trap) = e.downcast_ref::<Trap>() else {
                panic!("not a trap: {e:?}");
            };
            totals.traps += 1;
            let kind = match trap {
                Trap::IntegerDivisionByZero => Some(TrapKind::DivByZero),
                Trap::IntegerOverflow => Some(TrapKind::SignedOverflow),
                Trap::MemoryOutOfBounds => Some(TrapKind::OutOfBounds),
                _ => None,
            };
            if let Some(kind) = kind {
                let at = e
                    .downcast_ref::<WasmBacktrace>()
                    .and_then(|t| t.frames().first()?.module_offset())
                    .expect("a trap has a position");
                let (func, pc) = *offsets.get(&at).expect("the position is an operator");
                totals.trap_sites_checked += 1;
                let verdict = claim
                    .trap_checks
                    .iter()
                    .find(|t| (t.func_index, t.pc, t.kind) == (func, pc, kind))
                    .map(|t| t.verdict);
                if verdict != Some(TrapVerdict::PotentialTrap) {
                    wrong.push(format!(
                        "{name}{args:?}: {kind:?} at fn{func} pc{pc}: {verdict:?}"
                    ));
                }
            }
            // A trap ends the life of the instance.
            break;
        }
        let seen = b.data();
        for (f, _) in seen.entered.iter().enumerate().filter(|(_, ran)| **ran) {
            if !claim.reachable_from_exports.contains(&(f as u32)) {
                wrong.push(format!("fn{f} ran but is reported unreachable"));
            }
        }
        for &(site, target) in &seen.indirect {
            totals.indirect_calls += 1;
            let (func, pc) = indirect[site];
            let edge = claim
                .call_graph
                .iter()
                .find(|e| (e.caller_func, e.pc) == (func, pc));
            match edge {
                None => wrong.push(format!("no edge for the call at fn{func} pc{pc}")),
                Some(e) if e.soundness == SoundnessTag::Sound => {
                    totals.sound_indirect_calls += 1;
                    if !e.resolved_targets.contains(&(target as u32)) {
                        wrong.push(format!(
                            "fn{func} pc{pc} called fn{target}, edge says {:?}",
                            e.resolved_targets
                        ));
                    }
                }
                Some(_) => {}
            }
        }
    }
    wrong.sort();
    wrong.dedup();
    wrong
}

fn engine() -> Engine {
    let mut config = Config::new();
    config.consume_fuel(true);
    config.wasm_function_references(true);
    Engine::new(&config).unwrap()
}

fn claims(wat: &str) -> Result<AnalysisResult, String> {
    let config = AnalysisConfig {
        widening_threshold: Some(3),
        emit_diagnostics: false,
        taint_policy: None,
    };
    analyze(wat::parse_str(wat).expect("module parses"), config)
        .map_err(|e| format!("a valid module is refused: {e:?}"))
}

#[test]
fn no_claim_is_contradicted_by_a_real_run() {
    let seeds = std::env::var("SCRY_DIFF_SEEDS")
        .ok()
        .map_or(DEFAULT_SEEDS, |s| s.parse().expect("a number"));
    let engine = engine();
    let mut totals = Totals::default();
    let mut failures = Vec::new();
    for seed in 1..=seeds {
        let mut rng = Rng::new(seed);
        let wat = generate(&mut rng);
        let wrong = match claims(&wat) {
            Ok(claim) => contradictions(&engine, &wat, &claim, &mut rng, &mut totals),
            Err(e) => vec![e],
        };
        if !wrong.is_empty() {
            failures.push((seed, wrong, wat));
        }
    }
    eprintln!("differential: {totals:?}");
    for what in ["refused", "ProvenSafe", "unreachable", "edge"] {
        let n = failures
            .iter()
            .filter(|(_, wrong, _)| wrong.iter().any(|w| w.contains(what)))
            .count();
        eprintln!("differential: {n} modules with a wrong claim about: {what}");
    }
    if let Some((seed, wrong, wat)) = failures.iter().min_by_key(|(_, _, wat)| wat.len()) {
        panic!(
            "{} of {seeds} modules contradict scry; shortest, seed {seed}: {wrong:#?}\n{wat}",
            failures.len()
        );
    }
    // A run that never met a claim would pass without testing anything.
    assert!(totals.trap_sites_checked > seeds / 10, "{totals:?}");
    assert!(totals.proven_safe_sites > seeds / 10, "{totals:?}");
    assert!(totals.sound_indirect_calls > seeds / 50, "{totals:?}");
}

/// The comparison must be able to fail: turn true claims into false ones.
#[test]
fn planted_false_claims_are_caught() {
    let engine = engine();
    let mut caught = [0; 3];
    for seed in 1..=100 {
        for (plant, caught) in caught.iter_mut().enumerate() {
            let mut rng = Rng::new(seed);
            let wat = generate(&mut rng);
            let mut claim = claims(&wat).unwrap();
            match plant {
                0 => claim
                    .trap_checks
                    .iter_mut()
                    .for_each(|t| t.verdict = TrapVerdict::ProvenSafe),
                1 => claim.reachable_from_exports.retain(|&f| f > 1),
                _ => claim.call_graph.iter_mut().for_each(|e| {
                    e.soundness = SoundnessTag::Sound;
                    e.resolved_targets.clear();
                }),
            }
            let mut totals = Totals::default();
            if !contradictions(&engine, &wat, &claim, &mut rng, &mut totals).is_empty() {
                *caught += 1;
            }
        }
    }
    assert!(
        caught.iter().all(|&n| n > 0),
        "planted claims caught: {caught:?}"
    );
}
