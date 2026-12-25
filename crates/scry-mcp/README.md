# scry-sai-mcp

MCP (Model Context Protocol) server exposing the scry static
analyzer to AI agents (FEAT-066): JSON-RPC 2.0, newline-delimited, over
stdio. Agents cannot run `cargo`; this crate replaces shelling out to a CLI or
scraping a multi-MB JSON dump with two structured tools:

- **`analyze`** — run scry over a Wasm module (`.wasm` or `.wat`, by path) and
  get a compact summary: advisory counts by actionability class and code,
  runtime-trap verdicts (proven-safe vs potential-trap), and precision-gap
  counts. Never HTML, never a full dump.
- **`query`** — filter the advisories (FEAT-067): `class`, `code`,
  `func_index`, `op`, `gap_kind`, ANDed, each optional. Matches carry their
  ids and honesty flags. Don't compare ids of two builds: the same id can name
  another operation there.

There is no `verify` tool: scry gives no verdict on whether an edit fixed
something.

## Use

```jsonc
// MCP client config (stdio server):
{ "command": "scry-mcp" }
```

Install: `cargo install scry-sai-mcp`.

The JSON-RPC layer is hand-rolled on `serde_json` — no MCP SDK dependency.
