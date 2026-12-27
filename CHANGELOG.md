# Changelog

All notable changes to `gosuda.org/pqc`, `gosuda.org/pqc/conservative`, and `gosuda.org/pqc/exp` are documented in this file.

## [Unreleased]

### Added
- Root `gosuda.org/pqc/x448` (RFC 7748) and `gosuda.org/pqc/ed448` (RFC 8032 pure Ed448 and Ed448ph, `crypto.Signer`/`crypto.MessageSigner`/`crypto.PrivateKey`/`crypto.PublicKey`, small-order public-key rejection) backed by L0/L2/L3-verified Goldilocks field kernels (`X448CarryStep`, `X448FeMul`, `X448FeSqr`), a shared constant-time MLSB-set precomputed fixed-base comb table, and RFC 8410 OID `1.3.101.111`/`1.3.101.113` support in `x509key`.
- Stack-backed constant-time 62-bit Montgomery NTT and 2-bit bitsliced GF(3) inversion for `sntrup761`/`sntrup1013`/`sntrup1277` key generation (~96x faster on `sntrup1277`).
- Isolated Cloudflare CIRCL (`v1.6.5`) bit-level interoperability test module (`test/circlinterop`) covering X448, Ed448/Ed448ph, ML-KEM, ML-DSA, all 12 SLH-DSA parameter sets, X-Wing, and HPKE X-Wing suites without adding third-party dependencies to runtime modules.
- Root `pqc.ClearBytes`, `pqc.ErrNoSeed`, `pqc.ClassicalKEMID`, `pqc.StageKEM`, `pqc.InspectPacket`, and `pqc.InspectKey`.
- RFC 9370-inspired full serial cascaded hybrid IES (`internal/cascade`) across `sealbox`, `authbox`, `authbox/psk`, and `conservative/suite`, with high-strength classical defaults (`X448`, `P-384`, `P-521`, `Ed448`) and 3-stage Category 5 suites (`X448 -> ML-KEM-1024 -> HQC-5`, `X448 -> sntrup1013 -> HQC-5`).
- HQC Specification v5.1 (`v5.1.1`) implementation (`HQC-1`, `HQC-3`, `HQC-5`) with compressed 32-byte `dk_KEM`, GF(2^8) mod `0x11b` (`alpha = 0x03`), and official `pqc-hqc/hqc` `v5.1.1` KATs.
- Declarative protocol codegen (`spec/protocol/*.yml` via `tools/pqcgen protocol`) emitting synchronized Go state machines and 33 focused ProVerif `.pv` security models verified in CI (`formal-proverif`).
- `CascadePQS` (`gosuda.org/pqc/exp/cascade`) replacing `exp/session`, supporting `C-IK` (1-RTT, 2-flight) and `C-XX` (2-RTT, 4-flight pure-KEM PQ mutual authentication), 40-byte `"GPCS"` master-seed static keys, 30-byte `"GPCT"` transport frames, unilateral symmetric rekey, and cascaded KEM ratcheting.
- Zero-allocation BYOB `AppendSeal`/`AppendOpen` on `secretbox` (`AEGIS-256-CMT`), `hpke` (steady-state non-FIPS), and `exp/cascade`; `secretbox.DeterministicKey` (`0x0005`); Go 1.27-aligned top-level `hpke` API with `DeriveKeyPair` and stdlib interop.
- `mceliece.NewPrivateKeyFromExpanded` 128-bit Freivalds PK/SK algebraic consistency verification.
- Strict canonical DER TLV parser/writer in `x509key` supporting RFC 5958 v0/v1, RFC 8410 `X448`/`Ed448`, and all three RFC 9881/9935 CHOICE encodings (`0x80`, `0x04`, `0x30`).
- `FileStateStore` durability (`F_FULLFSYNC` + `EINTR` flock retry + `.create.lock` cross-process `SplitRange` serialization) and optional `LeaseRenewer` interface.
- `ctaudit nopanic` public-package panic gate and `kat-provenance` manifest validation.
- Dual `MIT OR Apache-2.0` licensing (`LICENSE-MIT`, `LICENSE-APACHE`).
