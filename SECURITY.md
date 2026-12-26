# Security Policy and Verification Scope

Before importing a package from this repository, check which Go module owns it. `gosuda.org/pqc` ships finalized NIST standards, root `x448`, and frozen `WireVersion = 0x01` serial cascaded boxes. `gosuda.org/pqc/conservative` provides conservative KEMs (HQC v5.1, FrodoKEM, Classic McEliece, Streamlined NTRU Prime) and stateful hash-based signatures, where HQC-5 suites remain flagged with `FlagProvisionalSpec` until FIPS 207 publishes. `gosuda.org/pqc/exp` stays at `v0` permanently for `CascadePQS` ([cascade-pqs-spec.md](docs/cascade-pqs-spec.md)) and experimental FIPS 206 / Round 3 signatures; don't deploy it where long-term wire compatibility or constant-time guarantees are required.

Exact security notions (IND-CCA2, NM-CCA2, SUF-CMA, CMT-4, OAE2, compromise matrices, and FIPS 140 delegation) live in [security-models.md](docs/security-models.md). Frozen binary packet and key layouts are specified in [wire-spec.md](docs/wire-spec.md).

## Operational hazards

Stateful hash-based signatures in `conservative/sign/stateful/lms` and `xmss` lose security completely if a leaf index is ever reused. Never restore a VM snapshot or clone a state directory backing `FileStateStore`. Those keys omit `Bytes()` and `NewPrivateKey(seed)` on purpose, reserve indices monotonically on disk with `fsync`/`F_FULLFSYNC` before signing, and abort if the process PID changes across `fork()`, but an external filesystem rollback still breaks one-time security.

HQC-5 suites in `conservative/suite` follow HQC Specification v5.1 (reference `v5.1.1`) and use provisional `0x8111..0x8212` SuiteIDs with `FlagProvisionalSpec` set. If you need a frozen conservative wire format that won't change when FIPS 207 finalizes, use `SuiteSealBoxX448Frodo976`, `SuiteSealBoxX448SNTRUP761Frodo976`, or `SuiteSealBoxX448McEliece460896`.

Never use raw KEM packages (`kem/*`, `conservative/kem/*`) to wrap arbitrary user bytes, passwords, or pre-existing keys. Raw KEMs only encapsulate fresh internal uniform randomness and use implicit rejection; encrypt arbitrary application payloads with `sealbox`, `authbox`, `authbox/psk`, or `hpke`.

Call `Destroy()` on private keys, workspaces, HPKE contexts, streams, and sessions as soon as you're done with them. By default (`fips140=off`), ML-KEM and ML-DSA run our formally verified cleanroom cores so private keys stay inside zeroizable memory rather than opaque stdlib handles; under `GODEBUG=fips140=on`, FIPS-approved primitives delegate to Go's FIPS 140 module. On Linux `amd64` and `arm64` builds with `GOEXPERIMENT=runtimesecret`, pure lock-free secret compute cores run inside `runtime/secret.Do` and `subtle.WithDataIndependentTiming`. `ctaudit zeroize` audits destructors across all Tier 1 and Tier 2 packages on `linux/amd64`, `linux/arm64`, and `-tags=purego` (AST 1-hop secret-field clearing-call audit, ban on raw `clear()` in destructors, fixed-point CFG must-zero dataflow DSE checks, and `x509key` `ClearBytes` preservation).

## Verification layers and TCB

Rather than trusting `tools/pqcgen` or `avo` templates, we verify the generated Go SSA, linked Linux ELF assembly leaves, and generated protocol models directly against specifications in `spec/lean4/` and `spec/protocol/`. Each verification layer assumes its own TCB:

| Layer and target | Mechanism | Assurance | TCB and mitigations |
| --- | --- | --- | --- |
| L0 scalar arithmetic (`spec/lean4/Spec/`) | Lean 4 `bv_decide` LRAT proofs and `#print axioms` check | Formal LRAT proof; CaDiCaL untrusted | Lean 4 kernel and runtime (`Lean.ofReduceBool`/`Lean.trustCompiler`), exporters |
| L0 algebraic NTT, `sntrup` poly ops, X448 field | Lean 4 algebraic proofs (`Int.emod`, `omega`) | Lean 4 kernel proof | Lean 4 kernel and exporters |
| L1 pure-Go orchestration (`kem/mlkem/`, `sign/mldsa/`, `conservative/sign/stateful/internal/statecore/`, `authbox/`) | Gobra (Viper and Z3) with stubs and scripts in `verify/gobra/` | Modular separation-logic contracts | Gobra, Viper, Z3, generated stubs, outer lock/I/O wrappers, Go compiler |
| L2 generated `purego` and `unsafe` kernels and C23 `C_LLVM` parity | `tools/pqctv` (`go/ssa` and pure-Go LLVM IR parser to `QF_ABV`, Bitwuzla and Z3) | Dual-SMT translation validation | `pqctv` lifters, SMT solvers, Go compiler backend |
| L3 `amd64` AVX2 and `arm64` NEON algebraic assembly leaves | CryptoLine over linked Linux ELF harnesses (`verify/cryptoline/`) | Machine-code algebraic and range proof | `go_to_zdsl.py`, CryptoLine lifter, Singular, Bitwuzla |
| Symbolic protocol proofs (`spec/protocol/*.yml` -> `verify/proverif/generated/*.pv`) | ProVerif on 16 generated models (9 IES + 7 CascadePQS, 2-stage and 3-stage) | Symbolic secrecy, authentication, forward secrecy, PCS, and PSK Stage 0 gating | ProVerif, symbolic Dolev-Yao model (CMT-4 modeled as assumed primitive) |
| Production `ABIInternal` Go scalar constant-time and zeroization | `Binsec/Rel` on `-tags=purego` Linux ELF (`verify/binsec/`) and `ctaudit` (`objdump`, `zeroize`, `check-bce`, `nopanic`) | Bounded machine-code 2-hypersafety and static DSE/AST audit | Microarchitectural leaks mitigated via `ctaudit`, `dudect`, and `WithDataIndependentTiming` |
| Non-lifted targets (`386`, `riscv64`, BE `s390x`/`ppc64`, `wasip1/wasm`) | L2 `go/ssa` 32/64-bit LE/BE proof and cross-arch KAT digests | Go SSA proof and digest regression | Backend miscompiles caught against `META.yml` `testvectors-sha256` |
| End-to-end schemes and C reference parity | Composition, `META.yml` KATs (`kat-provenance`), C23/UBSan `cgodiff`, `test/diffuzz` | Kernel proofs and differential fuzzing | Full-scheme end-to-end ITP proofs (including SHAKE) are out of scope |
| Experimental module (`gosuda.org/pqc/exp`: `exp/cascade`, `exp/sign/*`, `exp/internal/voleith`) | Unit tests, deterministic KATs, `-race` fuzzing, ProVerif (`exp/cascade`), `ctaudit globals`/`isolation`/`nopanic` | Experimental v0 only (`exp/sign/*` NOT audited by L0-L3, `Binsec/Rel`, or `ctaudit objdump`) | `exp/sign/*` implementations are NOT constant-time; do not rely on side-channel resistance or wire stability |

Non-algebraic SIMD and hash kernels (AVX-512 EVEX, `FEAT_SHA3`, `keccak_f1600_x4`, `AEGIS-256`, and `GOEXPERIMENT=simd`) are outside L3 CryptoLine scope. We validate them through L2 portable translation validation, `ctaudit`, KATs, and differential tests against the pure-Go backend.

## Module isolation

`tools/ctaudit isolation` (defined in [isolation.go](tools/ctaudit/audit/isolation.go)) enforces four import and binary boundaries:

- Root `gosuda.org/pqc` runtime code may only import the standard library, `golang.org/x/sys`, and `golang.org/x/crypto/chacha20poly1305`.
- Neither `gosuda.org/pqc` nor `gosuda.org/pqc/conservative` may import `gosuda.org/pqc/exp`.
- Neither `conservative` nor `exp` may import `gosuda.org/pqc/internal/*`.
- A standalone binary importing only `kem/hybrid/xwing` is inspected with `go tool nm` to confirm no conservative or stateful-signature symbols leak into root builds.

## Reproducing the audit bundle

Run `./scripts/reproduce_audit.sh` from the repository root. The summary reports `LIVE_PROVED` vs `ARTIFACT_CHECK_ONLY` for each verification layer depending on whether external provers are on `PATH`; pass `--require-external-tools` to require live execution of every external prover. The script also compiles binaries from two separate source directories and checks that both produce identical SHA-256 hashes with no local paths or Go build IDs embedded.

## Reporting a vulnerability

Please use GitHub's private security advisory flow on this repository instead of opening a public issue. Include the affected package path, Go version, and a minimal reproducer or failing test if you have one.
