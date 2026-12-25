# Fixtures

Real fused modules for `tests/call_sites.rs`. Each `meld-<name>.wasm` comes
from a file in pulseengine/meld (Apache-2.0, commit 61b4a7e), fused with
meld 0.77.0 and stripped of custom sections:

    meld fuse <source> -o fused.wasm
    wasm-tools strip -a fused.wasm -o meld-<name>.wasm

| File | Source in meld | sha256 |
|---|---|---|
| `meld-strings-simple.wasm` | `tests/wit_bindgen/fixtures/strings-simple.wasm` | `8e97eb9ce9186df0643894b99b63bba39dae4ab922b0eba61c04c939bc418fc4` |
| `meld-hello-c-cli.wasm` | `tests/wit_bindgen/fixtures/release-0.2.0/hello_c_cli.wasm` | `a62e1f6b57a473d53989db8fa469e3d8b2a1b414ff97abc5f75414929baf861c` |
| `meld-hello-rust.wasm` | `tests/wit_bindgen/fixtures/release-0.2.0/hello_rust.wasm` | `1f038e1e07218ff87a2dee636c6575b0e02b2bf3646b2f253fec5edb9f62578c` |
| `meld-calculator.wasm` | `tests/wit_bindgen/fixtures/release-0.2.0/calculator.wasm` | `5d034e406555173a6b4aedb81d270797c66ab9f123cf4bb3c647f3801bc180ac` |
