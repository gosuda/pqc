# Security Policy and Verification Scope

This repository is split into three Go modules with different stability and side-channel rules:

- `gosuda.org/pqc`: finalized NIST standards, root `x448` and `ed448`, and the frozen `WireVersion = 0x01` serial cascaded boxes.
- `gosuda.org/pqc/conservative`: non-lattice KEMs (HQC v5.1, FrodoKEM, Classic McEliece, Streamlined NTRU Prime) and stateful hash-based signatures. HQC-5 suites carry `FlagProvisionalSpec` until NIST publishes FIPS 207.
- `gosuda.org/pqc/exp`: stays at `v0` for `CascadePQS` ([cascade-pqs-spec.md](docs/cascade-pqs-spec.md)) and tracking implementations of FIPS 206 / NIST Round 3 signatures. Don't put `exp` into services that require wire compatibility or constant-time execution.

Security notions and compromise matrices are in [security-models.md](docs/security-models.md). Binary packet and key formats are in [wire-spec.md](docs/wire-spec.md).

## Operational hazards

Stateful hash-based signatures in `conservative/sign/stateful/lms` and `xmss` break completely if a leaf index is ever reused. Never restore a VM snapshot or clone a directory backing `FileStateStore`. Those keys omit `Bytes()` and `NewPrivateKey(seed)` so raw state cannot be copied accidentally. `FileStateStore` reserves indices on disk with `fsync`/`F_FULLFSYNC` before signing and aborts if the PID changes across `fork()`, though an external filesystem rollback still breaks one-time security.

HQC-5 suites in `conservative/suite` follow HQC Specification v5.1 and use provisional SuiteIDs `0x8111..0x8212` with `FlagProvisionalSpec` set. If your wire format cannot change before FIPS 207 lands, pick `SuiteSealBoxX448Frodo976`, `SuiteSealBoxX448SNTRUP761Frodo976`, or `SuiteSealBoxX448McEliece460896`.

Raw KEM packages (`kem/*` and `conservative/kem/*`) only encapsulate fresh internal randomness and rely on implicit rejection. Never pass arbitrary application bytes, passwords, or existing keys into a raw KEM; use `sealbox`, `authbox`, `authbox/psk`, or `hpke`.

Call `Destroy()` on private keys, workspaces, HPKE contexts, streams, and sessions when you finish with them. By default (`fips140=off`), ML-KEM and ML-DSA use our cleanroom cores so key material stays in buffers we can zero directly instead of opaque stdlib handles. Setting `GODEBUG=fips140=on` switches FIPS-approved primitives over to Go's FIPS 140 module.

On Linux `amd64` and `arm64` with `GOEXPERIMENT=runtimesecret`, lock-free secret compute cores run inside `runtime/secret.Do` and `subtle.WithDataIndependentTiming`. Across all three modules, `tools/ctaudit zeroize` rejects raw `clear()` in destructors and inspects compiled object files to verify zeroing loops survive dead-store elimination.

## Verification layers and TCB

CI runs six formal proof jobs live on every commit (Lean 4, Gobra, `pqctv` + `smt-asm`, CryptoLine, Binsec/Rel, and ProVerif) and requires per-commit `LIVE_PROVED` receipts in `audit-gate`. Rather than trusting `tools/pqcgen` or `avo` templates, these jobs verify generated Go SSA, linked Linux ELF assembly, and generated protocol models directly against `spec/lean4/` and `spec/protocol/`.

| Layer | Target | Mechanism | TCB and scope limits |
| --- | --- | --- | --- |
| L0 (Lean 4) | Scalar, field, AEAD, McEliece, and slice aliasing in `spec/lean4/Spec/` | `bv_decide` LRAT proofs, `omega`, and `#print axioms` gate (CaDiCaL untrusted) | Lean 4 kernel, `Lean.ofReduceBool`/`Lean.trustCompiler`, exporters |
| L1 (Gobra) | Pure-Go cores in `kem/mlkem`, `sign/mldsa`, `authbox`, `internal/cascade`, `exp/cascade`, `internal/slicealias`, and `conservative/.../statecore` | Modular separation-logic contracts over Viper and Z3 | Gobra, Viper, Z3, stubs in `verify/gobra/`, outer lock and I/O wrappers, Go compiler |
| L2 (`pqctv`) | Generated `purego`/`unsafe` kernels and C23 parity | Dual-SMT (`Bitwuzla` + `Z3`) over `go/ssa` and LLVM IR (`QF_ABV`) | `pqctv` lifters, SMT solvers, Go compiler backend |
| L3 (CryptoLine) | Algebraic `amd64` AVX2 and `arm64` NEON assembly leaves | Machine-code algebraic and range proofs over linked Linux ELFs in `verify/cryptoline/` | Python lifters, CryptoLine, Singular, Bitwuzla |
| L3 (`smt-asm`) | Non-algebraic `amd64`/`arm64` assembly in `internal/aegis256` and `internal/keccak` 4-way | Bit-exact `QF_UFBV` AES-round and `QF_BV` Keccak + `.rodata` RC proofs over linked ELFs | `verify/smt_asm/verify_smt_asm.py`, Bitwuzla, Z3 |
| L4 (ProVerif) | Protocol specs in `spec/protocol/*.yml` (CascadeIES, CascadePQS, HPKE, authbox STREAM, hybrid combiners, AEAD CMT-4) | Symbolic proofs of secrecy, auth, FS, PCS, key commitment, and PSK Stage 0 gating | ProVerif, symbolic Dolev-Yao model |
| Binary CT & safety | Linux `amd64`/`arm64` ELFs across root and `conservative` | `Binsec/Rel` bounded 2-hypersafety (`verify/binsec/`) plus `tools/ctaudit` (`objdump`, `asm`, `unsafe`, `zeroize`, `check-bce`, `nopanic`) | `Binsec/Rel`, `ctaudit`, microarchitectural leaks mitigated via `dudect` and `WithDataIndependentTiming` |
| Parsers & non-lifted arches | Untrusted decoders plus `386`, `riscv64`, BE `s390x`/`ppc64`, `wasip1/wasm` | `scripts/fuzz_parsers.sh`, L2 32/64-bit LE/BE SSA proofs, cross-arch KAT digests | Backend miscompiles caught against `META.yml` `testvectors-sha256` |
| End-to-end & interop parity | Full schemes and stateful signing persistence | `META.yml` KATs, C23/UBSan `cgodiff`, `test/diffuzz`, isolated Cloudflare CIRCL suite (`test/circlinterop`), LMS/XMSS crash-durability tests | Full-scheme end-to-end ITP proofs (including SHAKE) are out of scope |
| Experimental (`exp`) | `exp/cascade`, `exp/sign/*`, `exp/internal/voleith` | Unit tests, KATs, `-race` fuzzing, Gobra + ProVerif for `exp/cascade`, `ctaudit` hygiene/zeroize, parser fuzzing | `exp/sign/*` is excluded from L0-L3, `Binsec/Rel`, and `ctaudit objdump` and is NOT constant-time |

The `GOEXPERIMENT=simd` Go 1.27 code paths aren't lifted by CryptoLine or `verify/smt_asm/`. They are checked by `ctaudit zeroize`, KATs, and differential tests against the pure-Go backend.

## Module isolation

`tools/ctaudit isolation` ([isolation.go](tools/ctaudit/audit/isolation.go)) enforces four boundaries:

- Root `gosuda.org/pqc` runtime packages may only import the standard library, `golang.org/x/sys`, and `golang.org/x/crypto/chacha20poly1305`.
- Root and `conservative` cannot import `gosuda.org/pqc/exp`.
- `conservative` and `exp` cannot import `gosuda.org/pqc/internal/*`.
- A test binary importing only `kem/hybrid/xwing` is checked with `go tool nm` so no conservative or stateful-signature symbols enter root builds.

## Reproducing the audit bundle

Run the local audit script from the repository root:

```sh
./scripts/reproduce_audit.sh --out audit-bundle
./scripts/reproduce_audit.sh --require-external-tools --json
```

Each layer reports `LIVE_PROVED` when its external prover is on `PATH` and `ARTIFACT_CHECK_ONLY` otherwise. The script also builds binaries from two separate source directories and checks that both produce identical SHA-256 digests with no local paths or Go build IDs embedded.

## Reporting a vulnerability

Report security issues through GitHub's private security advisory flow on this repository rather than opening a public issue. Include the affected module and package path, Go version, and a minimal reproducer or failing test. Security reports are tracked for `main` across `gosuda.org/pqc` and `gosuda.org/pqc/conservative` (`gosuda.org/pqc/exp` is unsupported experimental code).
