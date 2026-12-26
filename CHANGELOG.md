# Changelog

All notable changes to `gosuda.org/pqc`, `gosuda.org/pqc/conservative`, and `gosuda.org/pqc/exp` are documented in this file.

## [Unreleased]

### Added
- Root `gosuda.org/pqc/x448` RFC 7748 package backed by L0/L2/L3-verified Goldilocks field kernels (`X448CarryStep`, `X448FeMul`, `X448FeSqr`) and RFC 8410 X.509 OID `1.3.101.111` support in `x509key`.
- Root `pqc.ClearBytes`, `pqc.ErrNoSeed`, `pqc.ClassicalKEMID`, `pqc.StageKEM`, `pqc.InspectPacket`, and `pqc.InspectKey`.
- RFC 9370-inspired full serial cascaded hybrid IES (`internal/cascade`) across `sealbox`, `authbox`, `authbox/psk`, and `conservative/suite`, with high-strength classical defaults (`X448`, `P-384`, `P-521`, `Ed448`) and 3-stage Category 5 suites (`X448 -> ML-KEM-1024 -> HQC-5`, `X448 -> sntrup1013 -> HQC-5`).
- HQC Specification v5.1 (`v5.1.1`) implementation (`HQC-1`, `HQC-3`, `HQC-5`) with compressed 32-byte `dk_KEM`, GF(2^8) mod `0x11b` (`alpha = 0x03`), and official `pqc-hqc/hqc` `v5.1.1` KATs.
- Declarative protocol codegen (`spec/protocol/{cascade_ies.yml,cascade_pqs.yml}` via `tools/pqcgen protocol`) emitting synchronized Go state machines and 16 focused ProVerif `.pv` security models verified in CI (`formal-proverif`).
- `CascadePQS` (`gosuda.org/pqc/exp/cascade`) replacing `exp/session`, supporting `C-IK` (1-RTT, 2-flight) and `C-XX` (2-RTT, 4-flight pure-KEM PQ mutual authentication), 40-byte `"GPCS"` master-seed static keys, 30-byte `"GPCT"` transport frames, unilateral symmetric rekey, and cascaded KEM ratcheting.
- Zero-allocation BYOB `AppendSeal`/`AppendOpen` on `secretbox` (`AEGIS-256-CMT`), `hpke` (steady-state non-FIPS), and `exp/cascade`; `secretbox.DeterministicKey` (`0x0005`); Go 1.27-aligned top-level `hpke` API with `DeriveKeyPair` and stdlib interop.
- `mceliece.NewPrivateKeyFromExpanded` 128-bit Freivalds PK/SK algebraic consistency verification.
- Strict canonical DER TLV parser/writer in `x509key` supporting RFC 5958 v0/v1, RFC 8410 `X448`, and all three RFC 9881/9935 CHOICE encodings (`0x80`, `0x04`, `0x30`).
- `FileStateStore` durability (`F_FULLFSYNC` + `EINTR` flock retry + `.create.lock` cross-process `SplitRange` serialization) and optional `LeaseRenewer` interface.
- `ctaudit nopanic` public-package panic gate and `kat-provenance` manifest validation.
- Dual `MIT OR Apache-2.0` licensing (`LICENSE-MIT`, `LICENSE-APACHE`).
