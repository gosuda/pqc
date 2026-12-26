# Security Policy and Verification Scope

Before pulling a package from this repo into a service, verify which Go module it belongs to. `gosuda.org/pqc` ships finalized standards with frozen wire headers. `gosuda.org/pqc/conservative` provides conservative KEMs and stateful hash-based signatures, including provisional HQC `Draft2025` wire suites that remain flagged until FIPS 207 publishes. `gosuda.org/pqc/exp` stays at `v0` permanently for experimental FIPS 206 `fndsa`, Round 3 signatures, and the PQNoise session protocol in [session-spec.md](docs/session-spec.md); don't deploy it where long-term wire compatibility matters.

## Operational hazards

Stateful hash-based signatures in `conservative/sign/stateful/lms` and `xmss` lose security completely if a leaf index is ever reused. Never restore a VM snapshot or clone a state directory backing `FileStateStore`. Those keys omit `Bytes()` and `NewPrivateKey(seed)` on purpose, reserve indices monotonically on disk before signing, and abort if the process PID changes across `fork()`, but an external filesystem rollback still breaks one-time security.

HQC `Draft2025` suites in `conservative/suite` follow NIST Round 4 / HQC v5.0 serialization and use provisional `0x8000`-`0x8FFF` SuiteIDs with `FlagProvisionalSpec` set. If you want a frozen conservative wire format that won't break when FIPS 207 finalizes, choose `SealBoxFrodo976X448AEGIS` or `SealBoxSNTRUP761Frodo976X448AEGIS`.

Call `Destroy()` on private keys, HPKE contexts, and sessions once you're done with them. On Linux `amd64` or `arm64` builds with `GOEXPERIMENT=runtimesecret`, sensitive key operations in `kem/*`, `sign/*`, `conservative/kem/*`, and `hpke` execute inside `runtime/secret.Do` and `subtle.WithDataIndependentTiming`. For zeroization, `ctaudit objdump` checks that `Destroy()` stores aren't eliminated on `kem/*`, `sign/*`, `conservative/kem/*`, and `conservative/sign/stateful/{lms,xmss}`. High-level boxes (`hpke`, `secretbox`, `sealbox`, `authbox`), `conservative/sign/stateful` key-blob helpers, and `exp` packages use `//go:noinline` `clear` with `runtime.KeepAlive` outside `ctaudit objdump` scope.

## Verification layers and TCB

Rather than trusting `tools/pqcgen` or `avo` templates, we verify the generated Go SSA and linked Linux ELF assembly leaves directly against specs exported from `spec/lean4/`. Each verification layer assumes its own TCB:

| Layer and target | Mechanism | Assurance | TCB and mitigations |
| --- | --- | --- | --- |
| L0 scalar arithmetic (`spec/lean4/Spec/`) | Lean 4 `bv_decide` LRAT proofs and `#print axioms` check | Formal LRAT proof; CaDiCaL untrusted | Lean 4 kernel and runtime (`Lean.ofReduceBool`/`Lean.trustCompiler`), exporters |
| L0 algebraic NTT, `sntrup` poly ops, X448 field | Lean 4 algebraic proofs (`Int.emod`, `omega`) | Lean 4 kernel proof | Lean 4 kernel and exporters |
| L1 pure-Go orchestration (`kem/mlkem/`, `sign/mldsa/`, `conservative/sign/stateful/`, `authbox/`) | Gobra (Viper and Z3) with stubs and scripts in `verify/gobra/` | Modular separation-logic contracts | Gobra, Viper, Z3, generated stubs, outer lock/I/O wrappers, Go compiler |
| L2 generated `purego` and `unsafe` kernels and C23 `C_LLVM` parity | `tools/pqctv` (`go/ssa` and pure-Go LLVM IR parser to `QF_ABV`, Bitwuzla and Z3) | Dual-SMT translation validation | `pqctv` lifters, SMT solvers, Go compiler backend |
| L3 `amd64` AVX2 and `arm64` NEON algebraic assembly leaves | CryptoLine over linked Linux ELF harnesses (`verify/cryptoline/`) | Machine-code algebraic and range proof | `go_to_zdsl.py`, CryptoLine lifter, Singular, Bitwuzla |
| Production `ABIInternal` Go scalar constant-time | `Binsec/Rel` on `-tags=purego` Linux ELF (`verify/binsec/`) and `ctaudit objdump` | Bounded machine-code 2-hypersafety and static audit | Microarchitectural leaks mitigated via `ctaudit`, `dudect`, and `WithDataIndependentTiming` |
| Non-lifted targets (`386`, `riscv64`, BE `s390x`/`ppc64`, `wasip1/wasm`) | L2 `go/ssa` 32/64-bit LE/BE proof and cross-arch KAT digests | Go SSA proof and digest regression | Backend miscompiles caught against `META.yml` `testvectors-sha256` |
| End-to-end schemes and C reference parity | Composition, `META.yml` KATs, C23/UBSan `cgodiff`, `test/diffuzz` | Kernel proofs and differential fuzzing | Full-scheme end-to-end ITP proofs (including SHAKE) are out of scope |
| Experimental module (`gosuda.org/pqc/exp`: `exp/session`, `exp/sign/*`, `exp/internal/voleith`) | Unit tests, deterministic KATs, `-race` fuzzing, `ctaudit globals` and `isolation` | Experimental v0 only (NOT audited by L0-L3, `Binsec/Rel`, `dudect`, or `ctaudit objdump`/`check-bce`) | `exp/sign/*` implementations are NOT constant-time; do not rely on side-channel resistance or wire stability |

Non-algebraic SIMD and hash kernels (AVX-512 EVEX, `FEAT_SHA3`, `keccak_f1600_x4`, `AEGIS-256`, and `GOEXPERIMENT=simd`) are outside L3 CryptoLine scope. We validate them through L2 portable translation validation, `ctaudit`, KATs, and differential tests against the pure-Go backend.

## Module isolation

`tools/ctaudit isolation` (defined in [isolation.go](tools/ctaudit/audit/isolation.go)) enforces four import and binary boundaries:

- Root `gosuda.org/pqc` runtime code may only import the standard library, `golang.org/x/sys`, and `golang.org/x/crypto/chacha20poly1305`.
- Neither `gosuda.org/pqc` nor `gosuda.org/pqc/conservative` may import `gosuda.org/pqc/exp`.
- Neither `conservative` nor `exp` may import `gosuda.org/pqc/internal/*`.
- A standalone binary importing only `kem/hybrid/xwing` is inspected with `go tool nm` to confirm no conservative or stateful-signature symbols leak into root builds.

## Reproducing the audit bundle

Run `./scripts/reproduce_audit.sh` from the repository root. By default, targets whose external solvers aren't installed verify the committed proof artifacts; pass `--require-external-tools` to require every external prover on `PATH`. The script also compiles binaries from two separate source directories and checks that both produce identical SHA-256 hashes with no local paths or Go build IDs embedded.

## Reporting a vulnerability

Please use GitHub's private security advisory flow on this repository instead of opening a public issue. Include the affected package path, Go version, and a minimal reproducer or failing test if you have one.
