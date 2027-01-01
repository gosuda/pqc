# Contributing to `gosuda.org/pqc`

Run `go list -m all` from the repository root on a fresh checkout. It generates the untracked `go.work.sum` needed by the isolation check. Run `make ctaudit` early when changing imports, package state, or verifier harnesses.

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

Without the external provers on your `PATH`, the formal `Makefile` targets check committed artifacts but do not rerun the proofs. To check extraction drift, proof artifacts, and build reproducibility in one pass:

```sh
./scripts/reproduce_audit.sh
```

Pass `--require-external-tools` if you have the provers installed and want the script to error out when a prover is missing instead of falling back to artifact checks.

## Package isolation and no-panic rules

`ctaudit isolation` checks imports and linked symbols. Keep opt-in KEMs, stateful signatures, and experimental signers out of the baseline packages. The default AuthBox and registry probes also check for linked SLH-DSA functions.

- Runtime dependencies stay limited to the standard library, `golang.org/x/sys`, and `golang.org/x/crypto/chacha20poly1305` (no other `golang.org/x/crypto/*` packages).
- Packages outside `sign/exp/*` (including `tools/*` and `test/diffuzz`) cannot import `gosuda.org/pqc/sign/exp/*`. Production code cannot import test helpers (`internal/acvptest`, `internal/kemtest`, `sign/stateful/statefultest`, `sign/exp/internal/sigtest`).
- Baseline packages (`secretbox`, `sealbox`, `authbox`, `cascade`, `kem/hybrid/xwing`, `registry`) cannot transitively depend on conservative KEMs or stateful hash signers. The box packages and `xwing` also stay decoupled from `cascade`, and `xwing` cannot pull in `sign/mldsa` or `sign/slhdsa`.
- Never register suites in `init()` or add mutable package-level state (`internal/cpu` feature detection is the only allowlisted `init()` exception). For each of those six baseline packages, `ctaudit isolation` compiles a standalone probe binary and runs `go tool nm` to verify no forbidden conservative, stateful, cascade, or experimental symbols get linked in.

Return errors for malformed input in public APIs. `ctaudit nopanic` checks caller-reachable panics; see [the audit rule](tools/ctaudit/audit/nopanic.go) before adding an exception for a standard-library interface.

## Generated code and models

Don't edit generated kernels, protocol models, or Lean 4 Go models by hand. Change the generator inputs under `tools/pqcgen` or `spec/protocol`, or update the Go source files, then regenerate:

```sh
make pqcgen
make go2lean
```

Any change to a `Go2Lean-Pure` unit listed in `verify/go2lean.yml` needs `make go2lean` so `spec/lean4/Spec/GoModel/` stays in sync; otherwise CI's drift check fails.

## Checking a wire change

Use the independent [wire tables](docs/wire-spec.md#suite-ids), not the implementation table alone, to review Go and extracted Lean together. Exercise all byte-1 IDs and low nibbles as well as valid round trips. Keep the four README Go blocks runnable when changing public constructors. CI runs each block in a scratch module.

Run `./scripts/fuzz_parsers.sh` to replay the corpus. Add `--fuzztime=2s` to also run the same short fuzz pass as PR CI.

## Release checks

The release uses two different Go 1.27 builds. `official-vectors` needs deterministic test hooks. `production-check` must reject them. To run both locally:

```sh
./scripts/test_official_vectors.sh
./scripts/check_production.sh
```

The first command downloads the NIST projections unless `PQC_ACVP_DIR` points to a [local copy](docs/verification-vectors.md). Both jobs must pass on the release commit.

Check the 13 [audit receipts](SECURITY.md#verification-layers-and-tcb) on the PR and again on `main`. The `execution` field distinguishes cache reuse from a fresh run. `./scripts/reproduce_audit.sh --require-external-tools` also checks that builds from two source directories yield identical SHA-256 digests.

## License

Contributions are dual-licensed under `MIT OR Apache-2.0` ([LICENSE-MIT](LICENSE-MIT) and [LICENSE-APACHE](LICENSE-APACHE)).
