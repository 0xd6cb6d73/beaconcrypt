# Repository Guidelines

## Project Structure & Module Organization

The repository root is a virtual Cargo workspace. The public adapter crate lives in `beaconcrypt/`; `beaconcrypt/src/beacon.rs` and `beaconcrypt/src/server.rs` implement the protocol roles, while `beaconcrypt/src/cbinds.rs`, `beaconcrypt/src/pybinds.rs`, and the Go module in `go/` expose language bindings. Cap'n Proto schemas are under `beaconcrypt/src/schema/`. The dependency-free, `no_std` state-machine boundary is the workspace crate in `beaconcrypt-core/`, with Lean/VCVio and ProVerif material in its `proofs/` directory. Rust integration tests live in `beaconcrypt/tests/`, while root `tests/` contains only Python tests. The Rust example lives in `beaconcrypt/examples/rust/`; C, Go, and Python examples remain under root `examples/`. Go module tooling lives in `go/scripts/`. Read and write implementation plans, completion guides, and historical implementation records in the gitignored root `var/` directory. Keep only `persistence.md`, `protocol.md`, `threat_model.md`, `multi-opening-fixture.md`, and `ctx-commitment.md` in `doc/`; store other documentation in the gitignored root `var/` directory. `wycheproof/` and `rooterberg/` are pinned test-vector submodules; do not edit them as source trees.

## Build, Test, and Development Commands

Install Rust 1.99.1 for the runtime crates, Cap'n Proto binaries, and initialize submodules. `beaconcrypt-core` retains Rust 1.92 compatibility and its separately pinned Aeneas extraction toolchain:

```bash
git submodule update --init --recursive
cargo build
cargo test
cargo check -p beaconcrypt --no-default-features --features pqxdh,beacon --lib
cargo check -p beaconcrypt --no-default-features --features pqxdh,server --lib
```

For bindings, run `cargo build -p beaconcrypt-ffi --release --features gobinds` before `go test -race ./...` from the `go/` directory. Build the Python extension with `uv run maturin develop --uv`, then run `uv run pytest tests`. Core changes require `make -C beaconcrypt-core verify`; this uses the locked Nix proof environment and checks generated proofs. Run `make -C beaconcrypt-core check-inventory` separately for the trust-boundary inventory. After the final Nix-backed verification command completes and no other Nix build or shell for this repository is active, run `nix-collect-garbage` to release temporary proof-shell store paths and prevent disk exhaustion; never run it while another agent or process is still using Nix.

## Coding Style & Naming Conventions

Use Rust 2024 idioms and run `cargo fmt --all` plus `cargo clippy --workspace --all-targets --all-features` before review. Rust formatting uses hard tabs and a 100-column limit (`rustfmt.toml`). Follow Rust naming: `snake_case` for modules, functions, and tests; `CamelCase` for types; `SCREAMING_SNAKE_CASE` for constants. Format Python with Black and Go with `gofmt`. Keep FFI behavior synchronized across Rust, `beaconcrypt/bindings.h` and its copy `go/bindings.h`, Go, Python stubs, and examples when public APIs change.

Mid-sentence line breaks MUST NOT be added in Markdown or other text files.

## Testing Guidelines

Add Rust integration coverage as `beaconcrypt/tests/<area>.rs` and Python tests as `tests/test_<area>.py`. Exercise success, authentication failure, replay, malformed input, and state-rollback behavior for cryptographic changes. New behavior and regressions should receive focused tests. After every substantial code addition, run the complete mutation suite and fix every missed or timed-out viable mutant before considering the work complete. Never silently regenerate known-answer or proof artifacts—review their diffs and document why they changed. New proofs and substantial changes to existing proofs MUST include a plain-English explanation in `var/formal-verification-analysis.md`.

## Commit & Pull Request Guidelines

History favors short, imperative, sentence-case subjects such as `Add rooterberg tests` or `Protect go interface with mutex`. Keep commits focused; isolate version bumps and generated artifacts when practical. Pull requests should explain protocol/security impact, list commands run, link relevant issues or design documents, and call out wire-format, binding, persistence, test-vector, or trust-boundary changes.
