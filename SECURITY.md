# Security Policy and Verification Scope

This repo is split into separate Go modules with different stability and side-channel rules:

- `gosuda.org/pqc`: finalized NIST standards, `x448`, `ed448`, and the frozen `WireVersion = 0x01` serial cascaded boxes.
- `gosuda.org/pqc/conservative`: non-lattice KEMs (HQC v5.1, FrodoKEM, Classic McEliece, Streamlined NTRU Prime) and stateful hash-based signatures.
- `gosuda.org/pqc/exp`: permanently `v0` for `CascadePQS` ([cascade-pqs-spec.md](docs/cascade-pqs-spec.md)) and tracking implementations of FIPS 206 and NIST Round 3 signatures. Don't put `exp` in services that need wire compatibility or constant-time code.

Compromise matrices live in [security-models.md](docs/security-models.md) and binary formats are in [wire-spec.md](docs/wire-spec.md).

## Operational hazards

Stateful hash-based signatures (`conservative/sign/stateful/lms` and `xmss`) lose security completely if a leaf index is ever reused. Never restore a VM snapshot or clone a directory backing `FileStateStore`. Those keys omit `Bytes()` and `NewPrivateKey(seed)` so raw state can't be copied out by accident. `FileStateStore` reserves indices on disk with `fsync`/`F_FULLFSYNC` before signing and aborts if the PID changes across `fork()`, though an external filesystem rollback still breaks one-time security.

HQC-5 suites in `conservative/suite` track HQC Specification v5.1 under provisional SuiteIDs `0x8111..0x8212` with `FlagProvisionalSpec` set until NIST finalizes FIPS 207. If you need a frozen wire format today, use the FrodoKEM, sntrup, or Classic McEliece suites in `conservative/suite` instead.

Raw KEMs under `kem/*` and `conservative/kem/*` only encapsulate fresh internal randomness and use implicit rejection. Don't pass passwords, application bytes, or existing keys into a raw KEM. Use `sealbox`, `authbox`, `authbox/psk`, or `hpke` when encrypting data to a public key.

Call `Destroy()` when you're finished with a private key, workspace, HPKE context, stream, or session. By default (`fips140=off`), ML-KEM and ML-DSA run our cleanroom cores instead of opaque stdlib handles so `Destroy()` can wipe the underlying buffers directly. Setting `GODEBUG=fips140=on` switches FIPS-approved primitives over to Go's FIPS 140 module. On Linux `amd64`/`arm64` with `GOEXPERIMENT=runtimesecret`, lock-free secret compute paths also run under `runtime/secret.Do` and `subtle.WithDataIndependentTiming`.

## Verification layers and TCB

CI runs live proof jobs on every commit (Lean 4, Gobra, `pqctv`, `smt-asm`, CryptoLine, Binsec/Rel, and ProVerif) and gates merges on per-commit `LIVE_PROVED` receipts in `audit-gate`. We don't put `tools/pqcgen` or `avo` templates in the TCB. The provers check generated Go SSA, linked Linux ELF assembly, and generated protocol models directly against `spec/lean4/` and `spec/protocol/`.

| Layer | Target | Mechanism | TCB and scope limits |
| --- | --- | --- | --- |
| L0 (Lean 4) | Scalar, field, AEAD, McEliece, and slice aliasing in `spec/lean4/Spec/` | `bv_decide` LRAT proofs, `omega`, `#print axioms` gate (CaDiCaL untrusted) | Lean 4 kernel, `Lean.ofReduceBool`/`Lean.trustCompiler`, exporters |
| L1 (Gobra) | Pure-Go cores in `kem/mlkem`, `sign/mldsa`, `authbox`, `internal/cascade`, `exp/cascade`, `internal/slicealias`, and `conservative/.../statecore` | Separation-logic contracts over Viper and Z3 | Gobra, Viper, Z3, stubs in `verify/gobra/`, outer lock/I/O wrappers, Go compiler |
| L2 (`pqctv`) | Generated `purego`/`unsafe` kernels and C23 parity | Dual-SMT (Bitwuzla + Z3) over `go/ssa` and LLVM IR (`QF_ABV`) | `pqctv` lifters, SMT solvers, Go compiler backend |
| L3 (CryptoLine) | Algebraic `amd64` AVX2 and `arm64` NEON assembly leaves | Algebraic and range proofs over linked Linux ELFs in `verify/cryptoline/` | Python lifters, CryptoLine, Singular, Bitwuzla |
| L3 (`smt-asm`) | Non-algebraic assembly in `internal/aegis256` and 4-way `internal/keccak` | Bit-exact `QF_UFBV` AES-round and `QF_BV` Keccak + `.rodata` RC proofs over linked ELFs | `verify/smt_asm/verify_smt_asm.py`, Bitwuzla, Z3 |
| L4 (ProVerif) | Protocol specs in `spec/protocol/*.yml` | Symbolic secrecy, auth, FS, PCS (`CascadePQS` + prospective `authbox` design), key commitment, PSK Stage 0 gating | ProVerif, symbolic Dolev-Yao model |
| Binary CT & safety | Linux `amd64`/`arm64` ELFs across root and `conservative` | `Binsec/Rel` bounded 2-hypersafety (`verify/binsec/`) plus `tools/ctaudit` (including `zeroize` DSE checks on compiled `.o` files) | `Binsec/Rel`, `ctaudit`. Microarchitectural leaks rely on `dudect` and `WithDataIndependentTiming` |
| Parsers & non-lifted arches | Untrusted decoders and `386`, `riscv64`, `s390x`, `ppc64`, `wasip1/wasm` | `scripts/fuzz_parsers.sh`, L2 32/64-bit LE/BE SSA proofs, cross-arch `META.yml` KAT digests | Go compiler backend for non-lifted arches. Parser fuzzing is bounded, not a proof |
| End-to-end & interop parity | Full schemes and stateful signing persistence | `META.yml` KATs, C23/UBSan `cgodiff`, `test/diffuzz`, `test/circlinterop`, LMS/XMSS crash tests | Full-scheme end-to-end ITP proofs (including SHAKE) are out of scope |
| Experimental (`exp`) | `exp/cascade`, `exp/sign/*`, `exp/internal/voleith` | Unit tests, KATs, `-race` fuzzing, Gobra + ProVerif for `exp/cascade`, `ctaudit` hygiene/zeroize | `exp/sign/*` is excluded from L0-L3, `Binsec/Rel`, and `ctaudit objdump` and is NOT constant-time |

The `GOEXPERIMENT=simd` Go 1.27 code paths aren't lifted by CryptoLine or `verify/smt_asm/`. They rely on `ctaudit zeroize`, KATs, and differential tests against pure Go.

Note on `authbox_stream_rekey_pcs.pv`: that file is a prospective bidirectional signed-KEM rekey design model for post-compromise healing, separate from implemented `authbox` code. `authbox.StreamWriter.Rekey` performs unidirectional symmetric FS rekeying (verified in `authbox_stream_rekey_fs.pv`) and doesn't provide PCS.

## Module isolation

`tools/ctaudit isolation` ([isolation.go](tools/ctaudit/audit/isolation.go)) enforces import and linking boundaries:

- Root `gosuda.org/pqc` runtime packages may only import the standard library, `golang.org/x/sys`, and `golang.org/x/crypto/chacha20poly1305`.
- Root and `conservative` cannot import `gosuda.org/pqc/exp`.
- `conservative` and `exp` cannot import `gosuda.org/pqc/internal/*`.
- A test binary importing only `kem/hybrid/xwing` is inspected with `go tool nm` so conservative or stateful-signature symbols can't leak into root builds.

## Reproducing the audit bundle

Run the local audit script from the repository root:

```sh
./scripts/reproduce_audit.sh --out audit-bundle
./scripts/reproduce_audit.sh --require-external-tools --json
```

Layers report `LIVE_PROVED` when their prover is on `PATH` and `ARTIFACT_CHECK_ONLY` otherwise. The script also builds from two separate source directories and checks that both produce identical SHA-256 digests with no local paths or Go build IDs embedded.

## Reporting a vulnerability

Open a private GitHub security advisory rather than a public issue, and include the affected package path, Go version, and a reproducer or failing test. Security fixes are tracked on `main` for `gosuda.org/pqc` and `gosuda.org/pqc/conservative`. `gosuda.org/pqc/exp` is unsupported experimental code.
