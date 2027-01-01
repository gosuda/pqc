# Changelog

All notable changes to `gosuda.org/pqc` are documented in this file.

## [0.4.0]

Upgrading from v0.3 requires [source changes](docs/migration.md), but no re-encryption of Wire v3 data or conversion of stateful keys.

### Breaking API changes
- Zero now means `StatusUnknown`. [Migrate stored numeric status codes](docs/migration.md#stored-maturity-codes) before reading them with v0.4.
- Replace `Security.IsFIPS()` with an operation-specific `Support` check.
- Secret keys no longer implement automatic binary marshaling. Choose an `x509key` codec before parsing PKCS#8.
- Replace `SeedTo` with `ExportSeed` except on FAEST. Replace `BytesTo` with HPKE `Bytes` or SecretBox `ExportRaw`.
- Check the third result from `Encapsulate`. Use `AsSigner` when a Go interface is required. Expanded ML-KEM keys must pass the pairwise check before use.
- Configure each Cascade peer explicitly. A missing trust policy is an error. Replace `SessionInfo.PeerConfirmed` with `Session.PeerConfirmed()`.
- Stream readers report incomplete verification on early close. Use `VerifyEnd` to finish verification, or `Abort` to discard the rest.

### Additions
- `pqcfile` publishes complete files and refuses to replace an existing destination by default.
- `rng/drbg` provides optional Hash, HMAC and CTR generators. Supplying a provider to one operation doesn't change later operations.

## [0.3.3]
### Verification
- CI now checks selected operations in all five Cascade CryptoVerif models against Go executions for suites `0x21`, `0x22` and `0x26`. The [comparison scope](docs/cascade-pqs-spec.md#computational-model-checks) explains where the model and implementation use different schedules.
- Added masked datagram checks on both sides of a KEM ratchet, including a failed open followed by a valid retry and delivery of an old packet after rotation.
- The proof runner now rejects a change in the expected query identities or result count for any of the five models.

## [0.3.2]

### Verification
- Added symbolic checks for three-stage Cascade IK and for direct and delegated AuthBox signing across a symmetric rekey. CI compares the order of selected operations in the generated roles and Go execution traces. [Verification scope](SECURITY.md#bounded-validation-gates) describes which executions are checked.
- Extended the Lean reservation proof to finite sequences and added recovery tests using real state files and subprocesses. The tests assume the last acknowledged write survives. Snapshot rollback still requires protection from the storage layer.
This is a verification-only update. Existing deployments need no key or wire migration.

## [0.3.1]

### Compatibility
- New non-`f` Classic McEliece expanded private keys use the round-four submission's 32-bit pivot mask. This version still reads v0.3.0 keys. Upgrade readers before writers: v0.3.0 rejects new non-`f` expanded keys. The change does not affect `f` keys or Wire v3 suites.

### Verification
- RFC 9935 Appendix C.4.1 example 2 illustrates an existing limit: expanded-only ML-KEM import checks the encoding and public key hash, not pairwise consistency. Prefer seed keys.
- Added [published NIST, RFC and submission tests](docs/verification-vectors.md), including both SLH-DSA-256s variants. The unsupported tr1 `-24` sets and LMS W1/W2 are excluded.
- Added reference-generated LMS and XMSS fixtures where published examples do not cover a supported profile.
- Wire v3 compatibility tests now replay archived v0.3.0 traffic for all 21 suite IDs, independently of the external vector tests. PR fuzzing includes full signed frames.
- CI checks the default registry in a `GOFIPS140=certified` build and compares Lean specifications and theorem statements against a reviewed baseline.
- Extended secret-memory handling and checks for the runtime and fallback implementations. No suite changed its assurance status.

## [0.3.0]

### Breaking Changes
- Wire v3 (`0x03`) rejects v2 packets and serialized box keys. The two-byte headers now carry a family/profile ID in byte 1. Library wire domains changed with the version. HPKE, standalone primitive formats and domains, and stateful signature storage are unchanged. Upgrade the whole deployment before writing v3 data. There is no compatibility reader or migration tool. Roll back to v0.2.0 only as a whole deployment and before writing v3 data.
- Replaced baseline `FIPS()` constructors with `NIST()` and `secretbox.XChaCha()` with `secretbox.Alternative()`. Opt-in constructors now use the profile names in the [suite table](docs/wire-spec.md#suite-ids). There are no aliases for the old constructors.
- `registry.NewDefault()` still registers nine suites. `suites.All()` now supplies eleven, and deterministic suite `0x1A` remains outside the registry. FrodoKEM and Classic McEliece are no longer used by suites. Their primitive APIs and checks remain.

### Added and Changed
- Cascade `0x24` pairs CPace-Decaf448 and ML-KEM-1024 → HQC-5 with AES-GCM-CTX handshakes and AES-GCM transport. AES transport retains session commitment but does not provide per-record CMT-4.
- SealBox `0x34` and AuthBox `0x44` use 48-byte XAES-256-GCM-CTX tags at both inner stages. AuthBox `0x43` combines sntrup1277 with ML-DSA-87+Ed448. `0x44` and `0x45` use standalone SLH-DSA (SHAKE-256s and SHA2-256s) for single-shot, direct-stream, and delegated-stream signatures.
- Injected KEMs must match the registered stage names, order, and sizes. New AES profiles reject unsupported strict FIPS operations before processing packets or writing streams.

### Security and Verification
- Added NTRU Prime Round 3 known-answer tests for all three sntrup parameter sets, RFC 10073 raw and DER tests for ML-DSA-87+Ed448, and FIPS 205 cross-checks for the two SLH-DSA AuthBox profiles. The custom v3 combinations are checked against independent wire sizes and profile tables, not external v3 vectors.
- Updated Go extraction and Lean, Gobra, ProVerif, and CryptoVerif models for v3. Three-stage protocol models are symbolic. The Cascade computational models remain two-stage.
- Tightened typed Binsec harness and memory-safety checks, added LMS and XMSS parser fuzz targets, and expanded Linux differential checks. Audit receipts distinguish fresh, incremental, and reused results. See [Verification layers and TCB](SECURITY.md#verification-layers-and-tcb) for the limits of those checks.

## [0.2.0]

### Breaking Changes
- With `GODEBUG=fips140=only`, unsupported operations now return `pqc.ErrUnsupportedSuite` before processing packets or writing persistent signing state. On Go 1.27, use pure ML-DSA if the same process must sign and verify. See [FIPS 140 runtime modes](docs/security-models.md#fips-140-runtime-modes) for the affected suites.
- Consolidated the separate `conservative` and `exp` sub-modules into the single Go module `gosuda.org/pqc` (zero `init()` registration and binary isolation enforced by `ctaudit isolation`), organizing packages under `curve/*`, `aead/*`, `kem/*`, `sign/stateful/*`, `sign/exp/*`, `suites`, `cascade`, and `registry`.
- Cut over wire packets and serialized keys to `WireVersion = 0x02`, replacing 9-byte and 8-byte ASCII-magic headers with 2-byte `StartHeader` and `KeyHeader` prefixes across 23 immutable `SuiteSpec` entries and 9 `KeyKind` tags.
- Migrated `secretbox`, `sealbox`, `authbox`, and `cascade` to key-method APIs; folded PSK encryption (`ModeSinglePSK` and `ModeStreamPSK` with early pre-PQ rejection) into `sealbox` and removed `authbox/psk` and `pqc.StageKEM`.
- Replaced v1 `exp/cascade` with `gosuda.org/pqc/cascade` (CascadePQS v2) and removed temporary `ClassicalKEMP384` and `AEADAES256GCMCTX` identifiers.

### Added
- Root cryptographic contracts (`pqc.Security`, `pqc.KEM`, `pqc.KEMDecapsulator`, `pqc.AEAD`) with zero algorithm imports, plus public `aead/aegis256`, `aead/xaes256gcm`, `aead/aesgcmsiv` (`NewCTX`), `curve/decaf448` (RFC 9496 and `draft-irtf-cfrg-cpace-18` `DeriveGenerator`), and SHA-512/256 CMT-4 CTX commitment (`internal/ctxaead`).
- CascadePQS v2 (`cascade`) implementing `PatternXX` (2-RTT, 4-flight) and `PatternIK` (1-RTT, 2-flight and XX resumption) over `HKDF-SHA-512`, `SHA-512`, `CPace-decaf448` or `P-521`, and `ML-KEM-1024` (plus optional Stage 2 PQ KEMs). Includes 4-case `PSKResolver` with lock-free resolving guard and dummy PSK indistinguishability, encrypted `PSKHint` tickets up to 1024 bytes, `PeerConfirmed()`-gated `NextPSK()` resumption export, 9-byte datagram headers with optional AES-256-CTR header masking, `2^18`-packet segment ratcheting, bilateral PQ KEM ratcheting, and OAE2 stream mode under an irreversible mode lock.
- CascadePQS v2 adapters: `cascade/cookie` (stateless HMAC-SHA-512 UDP admission guard defending against spoofed-source handshake DoS and reflection amplification) and `cascade/netconn` (`net.Conn` adapter with 64 KiB length-prefixed handshake framing and full-duplex OAE2 streams).
- Opt-in `suites` package exporting 13 non-baseline `cascade`, `sealbox`, and `authbox` presets for explicit registration alongside `registry.NewDefault()` (9 baseline suites).
- `authbox` delegated streaming (`WithEphemeralDelegate()`, `ModeStreamDelegate = 0x2`) and FIPS suite `0x82` (`ML-DSA-87` + `P-521 -> ML-KEM-1024 -> XAES-256-GCM-CTX`).

### Security and Verification
- Added 36 C2SP Wycheproof suites. Run `./scripts/test_wycheproof.sh` to check the pinned vectors without adding test dependencies to the production workspace. The `pqckat` build tag exposes deterministic test helpers and must stay out of production builds.
- Added CryptoVerif 2.09 as the 7th formal verification layer in CI (`formal-cryptoverif`), verifying 5 generated computational `.ocv` models (30 queries covering CascadePQS v2 XX/IK classical-sound, PQ-sound, and header masking IND-$).
- Expanded ProVerif 2.05 suite to 37 generated `.pv` models covering IES v2 boxes, `hpke`, hybrid primitives, CMT-4 binding, and CascadePQS v2 (weak-PSK active/passive, downgrade resistance, and 2-epoch PCS).
- Constant-time and binary audit hardening: sharded `Binsec/Rel` across 3 CI jobs (`core`: 64, `conservative`: 41, `exp`: 15 = 120 targets total, excluding floating-point `sign/exp/fndsa`), added `Spec/ProbabilisticCT.lean` (11 theorems) with 1:1 `ctaudit declassify` callsite enforcement, expanded `ctaudit objdump`, `zeroize`, `check-bce`, and `globals` across 4 targets (`linux/{amd64,arm64}`, `darwin/arm64`, `windows/amd64`) plus Mach-O/PE post-link smoke checks, added `ctaudit dit` enforcing `subtle.WithDataIndependentTiming` and `secretmem.Do` (`runtime/secret.Do` under `GOEXPERIMENT=runtimesecret`), and added fail-closed `ctaudit memsafe-gate` and `ctaudit ci-cache` gates.
- Go-to-Lean 4 extraction and non-vacuous refinement: added `tools/go2lean` extracting 39 `-tags=purego` packages (1,014 functions) into total, zero-`partial` Lean 4.16.0 models under `spec/lean4/Spec/GoModel/` with `verify_go_models` verifying 39/39 KATs; added 10 independent Lean 4 specs (`AESGCMSIV`, `BoxProtocols`, `ExpSigs`, `HPKE`, `HybridKEM`, `HybridSign`, `Keccak`, `SLHDSA`, `StatefulHBS`, `SubtleExt`) and 196 public non-vacuous refinement theorems across all 39/39 units (841 total public theorems across 80 Lean files, 12,300+ kernel-swept declarations, zero `Lean.trustCompiler`); enforced the 4-rule non-vacuity gate (`scripts/check_lean_nonvacuity.py`); and split Lean 4 CI into `formal-lean4-specs` and `formal-lean4-refinement`, bringing `audit-gate` to 13 per-commit `LIVE_PROVED` receipts.
- Sharded Layer 1 Gobra v26.09 into `core` (25 targets), `stateful` (10), and `cascade_exp` (8) across 43 verified targets, and expanded `tools/pqctv` to 106 kernels including 45 root bitops specs.

## [0.1.0]

### Added
- `curve/x448` (RFC 7748) and `curve/ed448` (RFC 8032 pure Ed448 and Ed448ph, `crypto.Signer`/`crypto.MessageSigner`/`crypto.PrivateKey`/`crypto.PublicKey`, small-order public-key rejection) backed by L0/L2/L3-verified Goldilocks field kernels (`X448CarryStep`, `X448FeMul`, `X448FeSqr`), a shared constant-time MLSB-set precomputed fixed-base comb table, and RFC 8410 OID `1.3.101.111`/`1.3.101.113` support in `x509key`.
- Stack-backed constant-time 62-bit Montgomery NTT and 2-bit bitsliced GF(3) inversion for `sntrup761`/`sntrup1013`/`sntrup1277` key generation (~96x faster on `sntrup1277`).
- Isolated Cloudflare CIRCL (`v1.6.5`) bit-level interoperability test module (`test/circlinterop`) covering X448, Ed448/Ed448ph, ML-KEM, ML-DSA, all 12 SLH-DSA parameter sets, X-Wing, and HPKE X-Wing suites without adding third-party dependencies to `gosuda.org/pqc`.
- Root `pqc.ClearBytes`, `pqc.ErrNoSeed`, `pqc.ClassicalKEMID`, `pqc.InspectPacket`, and `pqc.InspectKey`.
- RFC 9370-inspired full serial cascaded hybrid IES (`internal/cascade`) across `sealbox`, `authbox`, and `suites`, with high-strength classical defaults (`X448`, `P-521`, `Ed448`) and 3-stage Category 5 suites (`X448 -> ML-KEM-1024 -> HQC-5`, `X448 -> sntrup1277 -> HQC-5`).
- HQC Specification v5.1 (`v5.1.1`) implementation (`HQC-1`, `HQC-3`, `HQC-5`) with compressed 32-byte `dk_KEM`, GF(2^8) mod `0x11b` (`alpha = 0x03`), and official `pqc-hqc/hqc` `v5.1.1` KATs.
- Declarative protocol codegen (`spec/protocol/*.yml` via `tools/pqcgen protocol`) emitting synchronized Go state machines and focused ProVerif `.pv` security models verified in CI (`formal-proverif`).
- Initial CascadePQS protocol prototype (`C-IK` and `C-XX` handshakes, symmetric rekey, and cascaded KEM ratcheting), later superseded by CascadePQS v2 in `0.2.0`.
- Zero-allocation BYOB `AppendSeal`/`AppendOpen` on `secretbox` (`AEGIS-256-CMT`) and `hpke` (steady-state non-FIPS); `secretbox.DeterministicKey` (`0x0005`); Go 1.27-aligned top-level `hpke` API with `DeriveKeyPair` and stdlib interop.
- `mceliece.NewPrivateKeyFromExpanded` 128-bit Freivalds PK/SK algebraic consistency verification.
- Strict canonical DER TLV parser/writer in `x509key` supporting RFC 5958 v0/v1, RFC 8410 `X448`/`Ed448`, and all three RFC 9881/9935 CHOICE encodings (`0x80`, `0x04`, `0x30`).
- `FileStateStore` durability (`F_FULLFSYNC` + `EINTR` flock retry + `.create.lock` cross-process `SplitRange` serialization) and optional `LeaseRenewer` interface.
- `ctaudit nopanic` public-package panic gate and `kat-provenance` manifest validation.
- Dual `MIT OR Apache-2.0` licensing (`LICENSE-MIT`, `LICENSE-APACHE`).
