;; fixture-16-stack-measured — FEAT-021 slice-2b (live kill-criterion).
;;
;; A 2-deep call chain (entry frame 32 -> deep frame 16) that SELF-MEASURES its
;; runtime shadow-stack peak: each function, after lowering the __stack_pointer
;; (global 0), copies it into a second global `min_sp` (global 1). `deep` runs last
;; and lowest, so the copy that remains is the minimum. Both globals are exported so the host harness can read the
;; true peak (sp_init - min_sp) after a concrete wasmtime run.
;; True peak = 32 + 16 = 48. Since v4.0.0 scry reports `unknown` for every
;; stack size.
;;
;; `min_sp` only ever receives a copy of another global, so it does not count as
;; a stack pointer itself.
(module
  (global $sp     (mut i32) (i32.const 65536))   ;; global 0 = __stack_pointer
  (global $min_sp (mut i32) (i32.const 65536))   ;; global 1 = running min(sp)
  (export "sp" (global $sp))
  (export "min_sp" (global $min_sp))

  (func $deep (result i32)
    global.get $sp  i32.const 16  i32.sub  global.set $sp        ;; frame 16
    global.get $sp  global.set $min_sp                         ;; the deepest point
    global.get $sp  i32.const 16  i32.add  global.set $sp        ;; restore
    i32.const 7)

  (func $entry (export "run") (result i32)
    global.get $sp  i32.const 32  i32.sub  global.set $sp        ;; frame 32
    global.get $sp  global.set $min_sp
    call $deep
    global.get $sp  i32.const 32  i32.add  global.set $sp))      ;; restore
