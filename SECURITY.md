# Security Policy and Verification Scope

Wire v3 rejects v2 box packets and serialized box keys. Library wire formats are separate from standardized primitive formats and HPKE. A suite's `Security()` metadata describes intended properties and status, not a proof report or certification.

All Cascade profiles and the suites containing HQC-5 are provisional. The opt-in profiles are isolated from baseline binaries, including the two AuthBox profiles that use SLH-DSA. `sign/exp/*` remains experimental and unsupported for production.

See the [security models](docs/security-models.md) for compromise assumptions, the [wire spec](docs/wire-spec.md) for packet and key encodings, and the [CascadePQS spec](docs/cascade-pqs-spec.md) for peer and PSK requirements.

## Reporting a vulnerability

Please open a private GitHub security advisory rather than a public issue, and include the affected package path, Go version, and a reproducer or failing test. We track security fixes on `main`; packages under `sign/exp/*` are unsupported experimental code.

## Operational hazards

Store the ML-KEM seed when possible. An expanded key can contain a valid public key and a private key that doesn’t match it. Import now rejects that case by testing the pair, including [RFC 9935 C.4.1 example 2](https://www.rfc-editor.org/rfc/rfc9935#appendix-C.4.1).

Upgrade raw McEliece readers before writers. v0.3.0 cannot read newly generated non-`f` expanded keys. This restriction does not affect box or Cascade keys.

Stateful hash-based signatures (`sign/stateful/lms` and `sign/stateful/xmss`) lose forgery resistance completely if a leaf index is ever reused. `FileStateStore` is meant strictly for a single local host filesystem: restoring a VM snapshot, cloning a volume, or mounting over NFS/SMB can rewind state and break one-time security. Stateful private keys omit `Bytes()` and `NewPrivateKey(seed)` so raw state cannot be copied out by accident. Before signing, `FileStateStore` takes an exclusive lock (`flock`/`LockFileEx`), writes alternating CRC32C+SHA-256 slots with `fsync`/`F_FULLFSYNC`, and aborts if the PID changes across `fork()`, but it cannot detect an external disk rollback. Use a rollback-resistant store or HSM if the host can be restored or cloned.

HQC-5 tracks HQC Specification v5.1 (reference `v5.1.1`) and its suites in `suites` carry `pqc.StatusProvisional` until NIST finalizes FIPS 207. Choose a profile without HQC-5 if you cannot accommodate changes to that primitive. Classic McEliece and FrodoKEM are raw KEMs only in v3.

Raw KEMs under `kem/*` encapsulate fresh randomness and use implicit rejection (`FO_not-perp`). Never feed passwords, application data, or existing keys into a raw KEM. Use `sealbox` (anonymous or PSK mode), `authbox`, `cascade`, or `hpke` when encrypting data to a public key.

Check `Close()` on streams. To stop without authenticating the remainder, call `Abort()`. A reader closed before it sees the final frame reports `pqc.ErrStreamIncomplete` unless it already encountered an error. Call `Destroy()` on private keys, workspaces and sessions when finished. By default, ML-KEM and ML-DSA use cleanroom cores so `Destroy()` can wipe private buffers directly. See [FIPS 140 runtime modes](docs/security-models.md#fips-140-runtime-modes) before switching backends. On cleanroom secret compute paths, `internal/secretmem.Do` calls `subtle.WithDataIndependentTiming` on both build paths and wraps execution in `runtime/secret.Do` on Linux `amd64`/`arm64` builds using `GOEXPERIMENT=runtimesecret`.

All five `sign/exp/*` packages report `ConstantTime: false` in `Security()`. Pure-integer leaves in `fndsaint`, `voleith`, `faest`, `mayo`, `sdith`, and `uov` have hardware-division-free arithmetic checked by `ctaudit objdump` and Binsec/Rel Shard 3 (`exp`). The main side-channel gap is `sign/exp/fndsa`, where floating-point FFT, NTRU tower keygen, discrete Gaussian `ffSampling`, and Golomb-Rice `compEncode` are not constant-time and remain excluded from Binsec/Rel and `ctaudit objdump`.

## Verification layers and TCB

CI requires 13 `LIVE_PROVED` receipts for the commit: two Lean shards, three Gobra shards, `pqctv` (including `smt-asm`), CryptoLine, three Binsec/Rel shards, ProVerif, CryptoVerif, and `ctaudit`.

Each receipt identifies the source tree, toolchain and producer job. `fresh` runs the verifier. `reused` accepts an exact result, and `incremental` rechecks Lean using a verified build directory. The gate rejects a missing original receipt or a failed producer job. Check the execution field to distinguish fresh proofs from repeats.

| Layer | Target | Mechanism | TCB and scope limits |
| --- | --- | --- | --- |
| L0 Lean 4 Specs (`formal-lean4-specs`) | Mathematical specs, exports, `Spec/ProbabilisticCT.lean`, and `verify_go_models` in `spec/lean4/Spec/` | Lean 4.16.0, kernel checks and `verify_go_models` executable cross-checks, allowed axioms `{propext, Classical.choice, Quot.sound, Lean.ofReduceBool}` (no `Lean.trustCompiler`) | Lean 4 kernel, `Lean.ofReduceBool`, exporters. No `sorry`, `partial`, `axiom`, `native_decide`, `unsafe`, `opaque`, or `import Lean` |
| L0b `tools/go2lean` | `-tags=purego` Go AST/types across 39 packages (39 units, 1,016 functions) | Translates the `Go2Lean-Pure` subset into total Lean 4 modules under `spec/lean4/Spec/GoModel/` with SHA-256 provenance headers and drift checks | `tools/go2lean` and Go2Lean runtime (`Runtime.lean`, `StdCrypto.lean`). Excludes OS/mutex/I/O wrappers, `sign/exp/fndsa` float code, and unextracted elimination loops in MAYO, UOV, and McEliece. Models Go `int` as mathematical `Int` and `uint` as 64-bit `UInt64`, relying on explicit bounds guards, L1 Gobra, and L2 `pqctv` for machine-width overflow freedom |
| L0c Lean 4 Refinements (`formal-lean4-refinement`) | 8 modules in `spec/lean4/Spec/Refinement/` covering all 39 `go2lean` units | Refinement theorems against independent specs, gated by `scripts/check_lean_nonvacuity.py` | Lean 4 kernel, `tools/go2lean`, non-vacuity checker. The theorems concern pure transitions, not compiled applications |
| L1 Gobra (3 shards) | Pure-Go cores across `core` (25 targets), `stateful` (10), and `cascade_exp` (8) | Pinned Gobra v26.09 separation-logic proofs over Viper and Z3 | Gobra, Viper, Z3, stubs in `verify/gobra/`, outer lock/I/O wrappers, Go compiler |
| L2 `tools/pqctv` | 106 kernels across 4 manifests (`purego`/`unsafe` Go SSA and C23 parity) | Dual-SMT (Bitwuzla + Z3) + Clang `QF_ABV` equivalence over `go/ssa` and LLVM IR on 32/64-bit LE/BE | `pqctv` lifters, Bitwuzla, Z3, Clang, Go compiler backend |
| L3 CryptoLine & `smt-asm` | Linked Linux `amd64` AVX2 and `arm64` NEON leaves, scalar field/NTT kernels, `aead/aegis256`, 4-way `internal/keccak` | CryptoLine (`cv` + Singular + Bitwuzla) algebraic/range proofs and `smt-asm` bit-exact `QF_UFBV` AES-round and `QF_BV` Keccak + `.rodata` RC proofs over linked ELFs | Python ELF lifters, CryptoLine, Singular, Bitwuzla, Z3 |
| L4 Binary CT (`Binsec/Rel`) | 120 targets across 3 shards: `core` (64), `conservative` (41), `exp` (15) | Bounded 2-hypersafety over linked Linux ELFs (`verify/binsec/`), typed source harness checks, `DeclassifyBool` hooking | `Binsec/Rel`, bounded exploration depth. Excludes `sign/exp/fndsa`; does not prove freedom from microarchitectural leakage |
| L4 Static & binary audit (`tools/ctaudit`) | Production packages across `linux/{amd64,arm64}`, `darwin/arm64`, `windows/amd64` | 4-target `objdump` and `zeroize` DSE checks, Mach-O/PE post-link smoke audit, fail-closed `memsafe-gate` (no boundary/panic/div/cast/direct-nil findings + SSA ratchet), `declassify`, `dit`, `isolation`, `globals` (no `init()`), `nopanic`, `ci-cache` | Go toolchain disassembly, static SSA heuristics, audit rules in `tools/ctaudit/`. Go 1.26 builds exempt the 6 `amd64` AVX2 NTT assembly symbols (`mlkem*Asm`, `mldsa*Asm`) from `ctaudit objdump` because Go 1.26 `x86asm` lacks `VPBROADCASTW`, leaving direct ELF inspection to L3 CryptoLine until Go 1.27+ enables full `objdump` scanning |
| L5 ProVerif | 40 generated `.pv` models (124 queries across `sealbox`, `authbox`, `hpke`, hybrids, CMT-4, CascadePQS v3) | ProVerif 2.05 symbolic secrecy, auth, FS, PCS, key commitment, weak-PSK, downgrade, and PSK Stage 0 gating | ProVerif, symbolic Dolev-Yao model; CMT-4 is assumed |
| L6 CryptoVerif | 5 generated `.ocv` models (30 queries) for CascadePQS v3 | CryptoVerif 2.09 computational proofs (XX/IK classical-sound, PQ-sound, header masking IND-CPA and INT-CTXT) | CryptoVerif, computational assumptions; two-stage abstraction only |

`scripts/check_lean_nonvacuity.py` enforces four rules so refinement proofs don't degenerate into tautologies:

1. Independent `Spec.*` modules cannot import `Spec.GoModel.*`.
2. Every public refinement theorem signature must name at least one symbol from an imported `Spec.GoModel.*` unit and one from an independent `Spec.*` spec.
3. Trivial proofs (`rfl`, `Eq.refl`, `trivial`, single-tactic `simp` variants) and soundness escape tokens are rejected, with `#print axioms` required on every public theorem.
4. Every unit in `verify/go2lean.yml` must be refined, and `spec/lean4/lakefile.lean` must declare the `Refinement` library target.

`scripts/check_lean_baseline.py` compares independent specifications, two runtime model files and public refinement statements with [the original fingerprints](scripts/lean_baseline.json) and [post-baseline theorem statements](scripts/lean_additions.json). A change needs review even when Lean still accepts the proof. The separate release check compares transitive definitions and per-theorem axioms with a pinned review repository. A successful build alone cannot authorize a changed specification. Neither check proves equivalence of arbitrary compiled code to Lean.

The `statecore_reservation_trace_refines` theorem in `Conservative.lean` relates any finite sequence of successful lease acquisitions and reservations to the independent range specification. It proves that the issued ranges are disjoint. It excludes failed calls, range splits and file I/O.

`WireTranslation.lean` checks two big-endian decoders and the stream header bounds check with 32-bit and 64-bit signed arithmetic. It distinguishes invalid inputs from out-of-bounds execution. The second translation still trusts Go build selection, parsing, type checking and the [AST translator](tools/go2lean/cmd/wirecheck). Go tests check that the parsed salt or encapsulation still shares storage with the input.

`StreamHistory.lean` tracks authenticated release and closure across direct and delegated AuthBox streams and transport rekeys. Authentication results are inputs to the model. The proof doesn't cover buffering, EOF handling or erasure. See the [release evidence](docs/release-evidence.md) for separate consumer checks.

`CascadeHistory.lean` models one receive direction after handshake split. It uses full epoch numbers and treats authentication and parsing results as inputs. Rejecting authentication does not mark a sequence number or promote a pending epoch. A real call may still select datagram mode or cache a derived key. A failure installing keys **after** authentication is different: the receiver may already have marked the packet. A datagram Close is an event, not `Session.Destroy`. The session model does not prove the lock and copy operations in `NextPSK`.

Create the Cascade writer before closing the reader if you need to keep sending. Closing or failing the reader leaves an existing writer usable, but Go rejects a new writer with `pqc.ErrInvalidInput`. The history model treats closure as directional and doesn't model this restriction on acquiring the other role.

Known limits outside formal proof:
- `GOEXPERIMENT=simd` Go 1.27 paths aren't lifted by CryptoLine or `smt-asm`. They rely on `ctaudit objdump` and `zeroize`, KATs, and differential tests against pure Go.
- Untrusted wire parsers and non-lifted architectures (`386`, `riscv64`, `s390x`, `ppc64`, `wasip1/wasm`) rely on bounded parser fuzzing (`scripts/fuzz_parsers.sh`), L2 32/64-bit LE/BE SSA proofs, cross-arch builds, C23/UBSan `test/diffuzz`, `test/circlinterop`, and `META.yml` KATs rather than full-scheme ITP proofs.
- Deterministic binary CT cannot prove rejection-sampling branches directly, so those branches go through explicit `DeclassifyBool` hooks. `ctaudit declassify` ties every callsite 1:1 to a uniformity proof in `Spec/ProbabilisticCT.lean` (11 theorems).
- Three-stage Cascade has different assumptions for XX and IK. The XX model gives up Stage 0 and the first PQ stage. The [IK model](docs/cascade-pqs-spec.md#formal-verification) assumes honest peers with pinned identities and uncompromised keys. Only the two-stage protocols have CryptoVerif models.
- `authbox_stream_direct_rekey` and `authbox_stream_delegate_rekey` start with authenticated setup and check one Data, one empty symmetric Rekey and one Final. The delegated case authenticates the ephemeral signing key first. These models check confidentiality and sender correspondence for that history, not arbitrary interleavings. CMT-4 remains an assumption of the commitment models. Cascade does not require per-record CMT-4.
- `authbox_stream_rekey_pcs.pv` models a prospective bidirectional signed-KEM rekey design for post-compromise healing, separate from shipped `authbox` code. `authbox.StreamWriter.Rekey` performs unidirectional symmetric FS rekeying (verified in `authbox_stream_rekey_fs.pv`) and doesn't provide PCS.
- `hpke_auth.pv` and `hpke_auth_psk.pv` are reference RFC 9180 models (6 of the 124 ProVerif queries), while shipped `gosuda.org/pqc/hpke` implements `ModeBase`, `ModePSK`, and `ExportOnly`.

## Bounded validation gates

For a Cascade change, run `python3 -B scripts/check_cryptoverif_traces.py --out cryptoverif-traces.json`. Look at `differences` before interpreting a match. For instance, the IK responder prepares the outer key and uses it at different points in the two schedules. The [comparison guide](docs/cascade-pqs-spec.md#computational-model-checks) explains which steps line up. A match covers the common steps, not byte-level equivalence. CI records a new trace even when it reuses an earlier proof.

To rerun the 30 computational proof queries locally, install CryptoVerif 2.09 with its default and PQ libraries and run `make cryptoverif-ci`.

Run `python3 -B scripts/check_protocol_traces.py` to check the order of selected calls, domain labels and frame counters. CI runs it even on a ProVerif cache hit. The checker compares six model roles and 28 executions against one schedule. A temporary Go overlay records only public operations and counters.

The IK runs replay PSK handshakes for `0x24` and `0x25` and truncate each flight in turn. The `0x44` and `0x45` tests open both direct and delegated streams. A damaged Final must withhold the final plaintext even if the reader has already delivered the first chunk. The checker samples these paths. The model check also verifies the field order in symbolic transcript tuples. Go traces omit the hash inputs, so the checker cannot establish byte-for-byte equivalence.

`ctaudit dit` checks wrapper selection in eight build configurations. For each of the five binary audit targets it looks for a non-stub `secretmem.Do` callback in 32 packages, including `authbox`. Review individual paths by hand: the syntax check can't resolve local import shadowing, reassignment or reachability. Hardware timing needs separate measurement.

After a process stops between shrinking a parent range and creating its child, the missing range must stay unavailable. Recovery tests exercise this interruption and termination after a successful reservation. They also cover an incomplete write to the inactive slot and refusal to allocate when both slots are corrupt. Recovery requires the last acknowledged slot to survive.

`ctaudit memsafe-gate` audits one module on `linux/amd64` with `CGO_ENABLED=0` and `GOFLAGS` and `GOEXPERIMENT` cleared. Both Go versions require zero fatal findings, at least 45 packages and 700 Gobra boundary calls. Go 1.27 enforces a cap per package and warning kind: a new unregistered finding fails, and a cap with zero remaining findings must be removed. Go 1.26 skips only the numeric ratchet because its SSA differs.

The [per-package limits](tools/ctaudit/audit/memsafe_ratchet.go) prevent one package from using another's allowance. The [site inventory](verify/memory-contracts.json) also binds each file to the exact warnings and their assumptions. Even a same-count replacement in one file requires review.

The Binsec source gate loads each manifest entry in its declared build mode on `linux/amd64`. It checks the ABI and requires fixed-width scalars or flat, pointer-free regions of the declared size (1 to 65,536 bytes). `abi0_ptr` is reserved for assembly declarations.

In the 66 wrappers, secret inputs must reach production calls in the target package before control flow branches. The FN-DSA norm wrapper uses `s2Ptr` directly in its return value instead. This check tracks local assignments, not aliases, field or element writes, opaque pointer mutations or algebraic cancellation. Binsec/Rel checks bounded noninterference on the binary.

Parser checks replay committed corpora and fuzz for two seconds per target in PR CI. The minimum is 22 targets. `FuzzV3Profiles` takes packets up to 256 KiB so the signed 64 KiB frames fit. Linux `amd64` and `arm64` jobs run Clang/UBSan differential checks for `internal/kernels/cgodiff` and `test/diffuzz`. The Go 1.27 arm64 job checks Keccak with `GOEXPERIMENT=simd`.

Timing tests in `test/diffuzz` are smoke tests. They run Welch's t-test with interleaved input classes under `subtle.WithDataIndependentTiming`, at 200 samples per class by default. The symmetric test uses two keys and takes the rejection path in both classes. CI does not gate on the magnitude of the t-statistic. A controlled local run can set `PQC_DUDECT_SAMPLES` and `PQC_DUDECT_STRICT=1` to fail on `|t| > 4.5`. Neither result establishes that a path is constant-time. The SLH-DSA stream benchmark measures signing cost, not leakage.

Independent Lean tables check the extracted Go model against the approved wire profiles, including rejected headers and reachable valid inputs. The refinements cover the extracted subset of Go. Neither the CI receipts nor the model checks constitute an independent external audit.

## Package and binary isolation

To check a deployment, inspect the binary you actually ship. The [CI probe](scripts/check_production.sh) builds a baseline consumer with `GOFIPS140=certified`, checks the standard-library module version and registry, and runs ML-KEM-768/1024 round trips. It rejects test tags and unexpected linked symbols. The module's certification doesn't extend to the library or your application. [Vector tests](docs/verification-vectors.md) run in a separate build.

Never enable `-tags=pqckat` in production builds or downstream workspaces. It exposes deterministic test entry points that let callers supply randomness. The `*_pqckat.go` files are outside the DIT and memory-safety audits. Run `./scripts/test_wycheproof.sh` to exercise them in an isolated test module.

On a fresh checkout, run `go list -m all` from the repository root before `make test` or `make ctaudit`. Go generates the untracked `go.work.sum` file that the isolation check needs. Keep the CIRCL, Wycheproof and external provider tests outside the workspace. None of their test-only dependencies belong in the production module.

`tools/ctaudit isolation` ([isolation.go](tools/ctaudit/audit/isolation.go)) checks import and linking boundaries inside `gosuda.org/pqc`:

- Runtime dependencies in `go.mod` stay limited to the standard library, `golang.org/x/sys`, and `golang.org/x/crypto/chacha20poly1305`.
- Packages outside `sign/exp/*`, all `tools/*` modules, and `test/diffuzz` cannot import `gosuda.org/pqc/sign/exp/*`, and production code cannot import test-helper packages.
- Baseline packages (`secretbox`, `sealbox`, `authbox`, `cascade`, `kem/hybrid/xwing`, `registry`) cannot transitively depend on conservative KEMs or stateful hash signers, and box packages plus `xwing` cannot depend on `gosuda.org/pqc/cascade`.
- One standalone probe binary per baseline package above is compiled and scanned with `go tool nm` to confirm forbidden conservative, stateful, cascade, or experimental symbols never link in. The default AuthBox and registry probes also reject function symbols from `sign/slhdsa`.

## Reproducing the audit bundle

Run the local audit script from the repository root:

```sh
./scripts/reproduce_audit.sh --out audit-bundle
./scripts/reproduce_audit.sh --require-external-tools --json
```

Layers report `LIVE_PROVED` when their prover is on `PATH` and `ARTIFACT_CHECK_ONLY` otherwise. The script also builds `tools/ctaudit`, `tools/pqctv`, `tools/go2lean`, and a library harness from two separate source directories and checks that both produce identical SHA-256 digests without embedded paths or Go build IDs.
