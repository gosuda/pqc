# Security Policy and Verification Scope

Everything ships in one Go module (`gosuda.org/pqc`), though stability and side-channel guarantees differ across package groups:

- Baseline boxes and primitives (`secretbox`, `sealbox`, `authbox`, `hpke`, `curve/*`, `aead/*`, `kem/mlkem`, `sign/mldsa`, `sign/slhdsa`, `kem/hybrid/*`, `sign/hybrid/*`, `x509key`, `registry`) target `WireVersion = 0x02` and finalized NIST or IETF standards.
- `cascade` (`cascade/cookie`, `cascade/netconn`) implements CascadePQS v2 on constant-time primitives with formal protocol proofs, marked `pqc.StatusProvisional` until v1.0 freezes the wire format.
- Conservative opt-in packages (`suites`, `kem/sntrup`, `kem/hqc`, `kem/frodo`, `kem/mceliece`, `sign/stateful/lms`, `sign/stateful/xmss`) are constant-time and stay unlinked from baseline binaries unless imported directly.
- `sign/exp/*` (`fndsa`, `faest`, `mayo`, `sdith`, `uov`) are permanently `StatusExperimental`. We don't recommend them for services that need wire compatibility or end-to-end constant-time signing.

Compromise matrices live in [security models](docs/security-models.md), packet encodings in [wire spec](docs/wire-spec.md), and the interactive session protocol in [CascadePQS spec](docs/cascade-pqs-spec.md).

## Operational hazards

Stateful hash-based signatures (`sign/stateful/lms` and `sign/stateful/xmss`) lose forgery resistance completely if a leaf index is ever reused. `FileStateStore` is meant strictly for a single local host filesystem: restoring a VM snapshot, cloning a volume, or mounting over NFS/SMB can rewind state and break one-time security. Stateful private keys omit `Bytes()` and `NewPrivateKey(seed)` so raw state cannot be copied out by accident. Before signing, `FileStateStore` takes an exclusive lock (`flock`/`LockFileEx`), writes alternating CRC32C+SHA-256 slots with `fsync`/`F_FULLFSYNC`, and aborts if the PID changes across `fork()`, but it cannot detect an external disk rollback. Put stateful keys behind a distributed CAS store or an HSM if your environment snapshots volumes.

HQC-5 tracks HQC Specification v5.1 (reference `v5.1.1`) and its suites in `suites` carry `pqc.StatusProvisional` until NIST finalizes FIPS 207. Use FrodoKEM, sntrup, or Classic McEliece if your wire format cannot change before FIPS 207 lands.

Raw KEMs under `kem/*` only encapsulate fresh internal randomness and use implicit rejection (`FO_not-perp`). Never feed passwords, application data, or existing keys into a raw KEM. Use `sealbox` (anonymous or PSK mode), `authbox`, `cascade`, or `hpke` when encrypting data to a public key.

Call `Destroy()` when you finish with a private key, workspace, HPKE context, stream, or session. By default (`fips140=off`), ML-KEM and ML-DSA run our cleanroom cores instead of opaque stdlib handles so `Destroy()` can wipe private buffers directly in memory. Setting `GODEBUG=fips140=on` delegates FIPS-approved primitives to Go's FIPS 140 module when keys are created. On cleanroom secret compute paths, `internal/secretmem.Do` enables `subtle.WithDataIndependentTiming` everywhere and wraps execution in `runtime/secret.Do` on Linux `amd64`/`arm64` builds using `GOEXPERIMENT=runtimesecret`.

All five `sign/exp/*` packages report `ConstantTime: false` in `Security()`. Pure-integer leaves in `fndsaint`, `voleith`, `faest`, `mayo`, `sdith`, and `uov` have hardware-division-free arithmetic checked by `ctaudit objdump` and Binsec/Rel Shard 3 (`exp`). The main side-channel gap is `sign/exp/fndsa`, where floating-point FFT, NTRU tower keygen, discrete Gaussian `ffSampling`, and Golomb-Rice `compEncode` are not constant-time and remain excluded from Binsec/Rel and `ctaudit objdump`.

## Verification layers and TCB

CI runs live proof jobs on every commit and `audit-gate` validates 13 per-commit `LIVE_PROVED` receipts before merge: 2 Lean 4 shards (`specs`, `refinement`), 3 Gobra shards (`core`, `stateful`, `cascade-exp`), `pqctv` (including `smt-asm`), CryptoLine, 3 Binsec/Rel shards (`core`, `conservative`, `exp`), ProVerif, CryptoVerif, and `ctaudit`. We keep `tools/pqcgen` and `avo` templates out of the TCB. The provers check extracted Go models, Go SSA, linked Linux ELFs, and generated protocol files directly.

| Layer | Target | Mechanism | TCB and scope limits |
| --- | --- | --- | --- |
| L0 Lean 4 Specs (`formal-lean4-specs`) | Mathematical specs, exports, `Spec/ProbabilisticCT.lean`, and `verify_go_models` in `spec/lean4/Spec/` | Lean 4.16.0, 841 public theorems across 80 files, 12,300+ kernel-swept declarations, `verify_go_models` 39/39 KATs, allowed axioms `{propext, Classical.choice, Quot.sound, Lean.ofReduceBool}` (no `Lean.trustCompiler`) | Lean 4 kernel, `Lean.ofReduceBool`, exporters. No `sorry`, `partial`, `axiom`, `native_decide`, `unsafe`, `opaque`, or `import Lean` |
| L0b `tools/go2lean` | `-tags=purego` Go AST/types across 39 packages (39 units, 1,014 functions) | Translates the `Go2Lean-Pure` subset into total Lean 4 modules under `spec/lean4/Spec/GoModel/` with SHA-256 provenance headers and drift checks | `tools/go2lean` and Go2Lean runtime (`Runtime.lean`, `StdCrypto.lean`). Excludes OS/mutex/I/O wrappers, `sign/exp/fndsa` float code, and unextracted elimination loops in MAYO, UOV, and McEliece. Models Go `int` as mathematical `Int` and `uint` as 64-bit `UInt64`, relying on explicit bounds guards, L1 Gobra, and L2 `pqctv` for machine-width overflow freedom |
| L0c Lean 4 Refinements (`formal-lean4-refinement`) | 5 modules in `spec/lean4/Spec/Refinement/` covering all 39/39 `go2lean` units | 196 public refinement theorems proved against independent specs, gated by `scripts/check_lean_nonvacuity.py` | Lean 4 kernel, `tools/go2lean`, non-vacuity checker. Covers extracted pure functions from L0b only |
| L1 Gobra (3 shards) | Pure-Go cores across `core` (25 targets), `stateful` (10), and `cascade_exp` (8) | Pinned Gobra v26.09 separation-logic proofs over Viper and Z3 | Gobra, Viper, Z3, stubs in `verify/gobra/`, outer lock/I/O wrappers, Go compiler |
| L2 `tools/pqctv` | 106 kernels across 4 manifests (`purego`/`unsafe` Go SSA and C23 parity) | Dual-SMT (Bitwuzla + Z3) + Clang `QF_ABV` equivalence over `go/ssa` and LLVM IR on 32/64-bit LE/BE | `pqctv` lifters, Bitwuzla, Z3, Clang, Go compiler backend |
| L3 CryptoLine & `smt-asm` | Linked Linux `amd64` AVX2 and `arm64` NEON leaves, scalar field/NTT kernels, `aead/aegis256`, 4-way `internal/keccak` | CryptoLine (`cv` + Singular + Bitwuzla) algebraic/range proofs and `smt-asm` bit-exact `QF_UFBV` AES-round and `QF_BV` Keccak + `.rodata` RC proofs over linked ELFs | Python ELF lifters, CryptoLine, Singular, Bitwuzla, Z3 |
| L4 Binary CT (`Binsec/Rel`) | 120 targets across 3 shards: `core` (64), `conservative` (41), `exp` (15) | Bounded 2-hypersafety over linked Linux ELFs (`verify/binsec/`), AST harness enforcement, `DeclassifyBool` hooking | `Binsec/Rel`, bounded exploration depth. Excludes `sign/exp/fndsa`; microarchitectural leaks rely on DIT and `dudect` |
| L4 Static & binary audit (`tools/ctaudit`) | Production packages across `linux/{amd64,arm64}`, `darwin/arm64`, `windows/amd64` | 4-target `objdump` and `zeroize` DSE checks, Mach-O/PE post-link smoke audit, fail-closed `memsafe-gate` (no boundary/panic/div/cast/direct-nil findings + SSA ratchet), `declassify`, `dit`, `isolation`, `globals` (no `init()`), `nopanic`, `ci-cache` | Go toolchain disassembly, static SSA heuristics, audit rules in `tools/ctaudit/`. Go 1.26 builds exempt the 6 `amd64` AVX2 NTT assembly symbols (`mlkem*Asm`, `mldsa*Asm`) from `ctaudit objdump` because Go 1.26 `x86asm` lacks `VPBROADCASTW`, leaving direct ELF inspection to L3 CryptoLine until Go 1.27+ enables full `objdump` scanning |
| L5 ProVerif | 37 generated `.pv` models (112 queries across `sealbox`, `authbox`, `hpke`, hybrids, CMT-4, CascadePQS v2) | ProVerif 2.05 symbolic secrecy, auth, FS, PCS, key commitment, weak-PSK, downgrade, and PSK Stage 0 gating | ProVerif, symbolic Dolev-Yao model |
| L6 CryptoVerif | 5 generated `.ocv` models (30 queries) for CascadePQS v2 | CryptoVerif 2.09 computational proofs (XX/IK classical-sound, PQ-sound, header masking IND-$) | CryptoVerif, computational assumptions |

`scripts/check_lean_nonvacuity.py` enforces four rules so refinement proofs don't degenerate into tautologies:

1. Independent `Spec.*` modules cannot import `Spec.GoModel.*`.
2. Every public refinement theorem signature must name at least one symbol from an imported `Spec.GoModel.*` unit and one from an independent `Spec.*` spec.
3. Trivial proofs (`rfl`, `Eq.refl`, `trivial`, single-tactic `simp` variants) and soundness escape tokens are rejected, with `#print axioms` required on every public theorem.
4. Every unit in `verify/go2lean.yml` must be refined, and `spec/lean4/lakefile.lean` must declare the `Refinement` library target.

Known limits outside formal proof:

- `GOEXPERIMENT=simd` Go 1.27 paths aren't lifted by CryptoLine or `smt-asm`. They rely on `ctaudit objdump` and `zeroize`, KATs, and differential tests against pure Go.
- Untrusted wire parsers and non-lifted architectures (`386`, `riscv64`, `s390x`, `ppc64`, `wasip1/wasm`) rely on bounded parser fuzzing (`scripts/fuzz_parsers.sh`), L2 32/64-bit LE/BE SSA proofs, cross-arch builds, C23/UBSan `test/diffuzz`, `test/circlinterop`, and `META.yml` KATs rather than full-scheme ITP proofs.
- Deterministic binary CT cannot prove rejection-sampling branches directly, so those branches go through explicit `DeclassifyBool` hooks. `ctaudit declassify` ties every callsite 1:1 to a uniformity proof in `Spec/ProbabilisticCT.lean` (11 theorems).
- `authbox_stream_rekey_pcs.pv` models a prospective bidirectional signed-KEM rekey design for post-compromise healing, separate from shipped `authbox` code. `authbox.StreamWriter.Rekey` performs unidirectional symmetric FS rekeying (verified in `authbox_stream_rekey_fs.pv`) and doesn't provide PCS.
- `hpke_auth.pv` and `hpke_auth_psk.pv` are reference RFC 9180 models (6 of the 112 ProVerif queries), while shipped `gosuda.org/pqc/hpke` implements `ModeBase`, `ModePSK`, and `ExportOnly`.

## Package and binary isolation

Never enable `-tags=pqckat` in production builds or downstream workspaces. It exposes deterministic test entry points that let callers supply randomness. The `*_pqckat.go` files are outside the DIT and memory-safety audits. Run `./scripts/test_wycheproof.sh` to exercise them in an isolated test module.

On a fresh checkout, run `go list -m all` from the repository root before `make test` or `make ctaudit`. Go generates the untracked `go.work.sum` file that the isolation check needs. Neither CIRCL nor Wycheproof belongs in the workspace dependency graph or that file.

`tools/ctaudit isolation` ([isolation.go](tools/ctaudit/audit/isolation.go)) checks import and linking boundaries inside `gosuda.org/pqc`:

- Runtime dependencies in `go.mod` stay limited to the standard library, `golang.org/x/sys`, and `golang.org/x/crypto/chacha20poly1305`.
- Packages outside `sign/exp/*`, all `tools/*` modules, and `test/diffuzz` cannot import `gosuda.org/pqc/sign/exp/*`, and production code cannot import test-helper packages.
- Baseline packages (`secretbox`, `sealbox`, `authbox`, `cascade`, `kem/hybrid/xwing`, `registry`) cannot transitively depend on conservative KEMs or stateful hash signers, and box packages plus `xwing` cannot depend on `gosuda.org/pqc/cascade`.
- One standalone probe binary per baseline package above is compiled and scanned with `go tool nm` to confirm forbidden conservative, stateful, cascade, or experimental symbols never link in.

## Reproducing the audit bundle

Run the local audit script from the repository root:

```sh
./scripts/reproduce_audit.sh --out audit-bundle
./scripts/reproduce_audit.sh --require-external-tools --json
```

Layers report `LIVE_PROVED` when their prover is on `PATH` and `ARTIFACT_CHECK_ONLY` otherwise. The script also builds `tools/ctaudit`, `tools/pqctv`, `tools/go2lean`, and a library harness from two separate source directories and checks that both produce identical SHA-256 digests without embedded paths or Go build IDs.

## Reporting a vulnerability

Please open a private GitHub security advisory rather than a public issue, and include the affected package path, Go version, and a reproducer or failing test. We track security fixes on `main`; packages under `sign/exp/*` are unsupported experimental code.
