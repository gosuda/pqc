# Contributing to `gosuda.org/pqc`

Before spending time polishing a pull request, run `make ctaudit` early. Most PR failures here aren't unit test failures; they come from accidental package imports, mutable globals, or codegen drift that `ctaudit` and `go2lean` catch right away.

If you're reporting a security bug, don't open a public issue or PR. Follow the disclosure process in [SECURITY.md](SECURITY.md).

## Setup

- Go 1.26+. Use Go 1.27+ if you're changing `sign/mldsa/stdinterop` or Go stdlib `crypto/mldsa` / `crypto/hpke` delegation.
- `gglint` (`v0.1.5+`) and `sloplint` (`v0.2.0+`), which CI runs across the root module and tool/test modules.
- Optional provers if you want live proofs locally instead of committed-artifact checks: Lean 4 (`lake`), `bitwuzla`, `z3`, `clang`, `gobra`, `proverif`, `cryptoverif`, CryptoLine (`cv`), and `binsec`.

## Checks to run before opening a PR

Fast local loop:

```sh
make build
make test
make test-purego
make test-race
make ctaudit
```

Linting (same checks CI runs on every module):

```sh
sloplint check .
gglint run -mode strict ./...
```

Formal verification targets:

```sh
make lean4
make go2lean-check
make gobra
make proverif
make cryptoverif
```

If an external prover isn't on your `PATH`, the formal `Makefile` targets still check soundness tokens, non-vacuity rules, and committed proof artifacts. To run the full local audit sweep, including `go2lean` drift checks and reproducible builds:

```sh
./scripts/reproduce_audit.sh
```

Pass `--require-external-tools` if you have the provers installed and want the script to error out when a prover is missing instead of falling back to artifact checks.

## Package isolation and no-panic rules

Everything lives in one Go module (`gosuda.org/pqc`) so users don't juggle multiple `go.mod` files, but small binaries still shouldn't drag in FrodoKEM, Classic McEliece, stateful hash trees, or experimental signers. `ctaudit isolation` ([isolation.go](tools/ctaudit/audit/isolation.go)) and `ctaudit globals` enforce that boundary:

- Runtime dependencies stay limited to the standard library, `golang.org/x/sys`, and `golang.org/x/crypto/chacha20poly1305` (no other `golang.org/x/crypto/*` packages).
- Packages outside `sign/exp/*` (including `tools/*` and `test/diffuzz`) cannot import `gosuda.org/pqc/sign/exp/*`. Production code cannot import test helpers (`internal/kemtest`, `sign/stateful/statefultest`, `sign/exp/internal/sigtest`).
- Baseline packages (`secretbox`, `sealbox`, `authbox`, `cascade`, `kem/hybrid/xwing`, `registry`) cannot transitively depend on conservative KEMs or stateful hash signers. The box packages and `xwing` also stay decoupled from `cascade`, and `xwing` cannot pull in `sign/mldsa` or `sign/slhdsa`.
- Never register suites in `init()` or add mutable package-level state (`internal/cpu` feature detection is the only allowlisted `init()` exception). For each of those six baseline packages, `ctaudit isolation` compiles a standalone probe binary and runs `go tool nm` to verify no forbidden conservative, stateful, cascade, or experimental symbols get linked in.

Public packages also have to pass `ctaudit nopanic` ([nopanic.go](tools/ctaudit/audit/nopanic.go)) so malformed packets or bad inputs return errors instead of crashing a caller's process. Caller-reachable `panic(` calls are rejected across functions and package `var` initializers, with three narrow exceptions: annotated `crypto.Encapsulator.Encapsulate()` methods (`// nopanic:allow-stdlib-encapsulator`), annotated `cipher.AEAD.Seal()` methods (`// nopanic:allow-stdlib-aead-seal`), and unexported bounds-check guards in `sign/mldsa/pack.go`.

## Generated code and models

Don't edit generated kernels, protocol models, or Lean 4 Go models by hand. Change the generator inputs under `tools/pqcgen` or `spec/protocol`, or update the Go source files, then regenerate:

```sh
make pqcgen
make go2lean
```

Any change to a `Go2Lean-Pure` unit listed in `verify/go2lean.yml` needs `make go2lean` so `spec/lean4/Spec/GoModel/` stays in sync; otherwise CI's drift check fails.

## License

Contributions are dual-licensed under `MIT OR Apache-2.0` ([LICENSE-MIT](LICENSE-MIT) and [LICENSE-APACHE](LICENSE-APACHE)).
