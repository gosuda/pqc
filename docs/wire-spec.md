# Wire Format Specification (`WireVersion = 0x03`)

Multi-byte integers are unsigned big-endian everywhere except inside the `GPST` stateful-signature slot file, which uses little-endian integers. In the formulas below, `u8(x)`, `u16(x)`, `u32(x)`, and `u64(x)` encode `x` as 1, 2, 4, or 8 big-endian bytes, `lp(x)` is `u64(len(x)) || x`, and `SHAKE256(in)[0:L]` reads `L` bytes from a fresh SHAKE256 sponge after absorbing `in`.

Wire v3 rejects v2 `StartHeader` and `KeyHeader` values even where the suite byte overlaps. Changing a profile’s status leaves its wire bytes unchanged. Look up `SuiteSpec.Security.Status` locally. Interactive flights and transport records are in the [CascadePQS spec](cascade-pqs-spec.md).

## Headers

### StartHeader

Every `secretbox`, `sealbox`, `authbox`, STREAM, and `CascadePQS v3` Flight 1 packet starts with a 2-byte `StartHeader`:

| Byte | Bits | Field | Values |
| --- | --- | --- | --- |
| 0 | `7..4` | `Version` | `0x03` (`pqc.WireVersion`) |
| 0 | `3..0` | `Mode` | Family-scoped mode nibble (`0x0..0xF`) |
| 1 | `7..4` | `Family` | `1` SecretBox, `2` Cascade, `3` SealBox, `4` AuthBox |
| 1 | `3..0` | `Profile` | Assigned within the family, see [Suite IDs](#suite-ids) |

`pqc.InspectPacket` and `pqc.InspectKey` validate the version, look up byte 1 as a `SuiteID` in the fixed `SuiteSpec` table, then check the family-scoped mode or key kind. Unassigned family/profile combinations are invalid. Inspecting a header does not validate its payload.

| `SuiteID` (hex) | `Mode` | `KeyKind` |
| --- | --- | --- |
| `11`, `12`, `13` | `0` single-shot, `1` stream | `1` |
| `1A` | `0` deterministic single-shot | `1` |
| `21`–`26` | `0` XX, `1` IK | `8`, `9` |
| `31`–`35` | `0` single-shot, `1` stream, `2` single-shot PSK, `3` stream PSK | `2`, `3` |
| `41`–`46` | `0` single-shot, `1` stream, `2` delegated stream | `4`, `5`, `6`, `7` |

### KeyHeader

Serialized v3 keys start with a 2-byte `KeyHeader` followed by raw key bytes:

| Byte | Bits | Field | Values |
| --- | --- | --- | --- |
| 0 | `7..4` | `Version` | `0x03` (`pqc.WireVersion`) |
| 0 | `3..0` | `KeyKind` | `0x1..0x9` |
| 1 | `7..4` | `Family` | `1` SecretBox, `2` Cascade, `3` SealBox, `4` AuthBox |
| 1 | `3..0` | `Profile` | Assigned within the family, see [Suite IDs](#suite-ids) |

The raw key payload depends on the suite and key kind:

| `KeyKind` | Constant | Family | Raw payload after 2-byte header |
| --- | --- | --- | --- |
| `0x1` | `KeyKindSymKey` | SecretBox | 32-byte symmetric key (34 bytes total) |
| `0x2` | `KeyKindSealPK` | SealBox | Concatenated stage public keys `pk_0 || pk_1 [|| pk_2]` |
| `0x3` | `KeyKindSealSK` | SealBox | 32-byte master seed (34 bytes total) |
| `0x4` | `KeyKindAuthVK` | AuthBox | Sender verifying key (see AuthBox signature table below) |
| `0x5` | `KeyKindAuthSK` | AuthBox | Sender signing seed (32 or 96 bytes, see below) |
| `0x6` | `KeyKindAuthRecipPK` | AuthBox | Concatenated stage public keys `pk_0 || pk_1 [|| pk_2]` |
| `0x7` | `KeyKindAuthRecipSK` | AuthBox | 32-byte master seed (34 bytes total) |
| `0x8` | `KeyKindCascadeStaticPK` | Cascade | Concatenated stage public keys `pk_0 || pk_1 [|| pk_2]` |
| `0x9` | `KeyKindCascadeStaticSK` | Cascade | 32-byte master seed (34 bytes total) |

`sealbox.PSK` and `cascade.PSK` are suite-agnostic secret byte objects and carry no `KeyHeader`.

## Suite IDs

Sizes are in bytes. `EncOrSalt` gives the nonce or salt width for SecretBox and the `CascadedEnc` width for SealBox and AuthBox. Cascade frames its handshake separately; its tag column gives the transport tag. Blank KEM public-key widths mean the suite has no KEM.

Call `AddBaseline()` on a registry builder for IDs `11`–`13`, `21`, `22`, `31`, `32`, `41` and `42`. To include the optional profiles too, call `Add(suites.All()...)` before taking a snapshot with `Build()`. Deterministic suite `1A` needs a separate `secretbox.DeterministicKey` and cannot be registered.

| ID (hex) | Constructor | Exchange / AEAD | `EncOrSalt` | KEM PK | Tag | Status |
| --- | --- | --- | --- | --- | --- | --- |
| `11` | `secretbox.Default()` | AEGIS-256-CMT | 32 | | 32 | Final |
| `12` | `secretbox.NIST()` | XAES-256-GCM-CTX | 24 | | 48 | Final |
| `13` | `secretbox.Alternative()` | XChaCha20-Poly1305-CTX | 24 | | 48 | Final |
| `1A` | Deterministic key API | AES-256-GCM-SIV-Det-CTX | 0 | | 48 | Final |
| `21` | `cascade.Default()` | Decaf448 → ML-KEM-1024 / AEGIS-256-CMT | 0 | 1624 | 32 | Provisional |
| `22` | `cascade.NIST()` | P-521 → ML-KEM-1024 / AES-256-GCM | 0 | 1701 | 16 | Provisional |
| `23` | `suites.CascadeAlternative()` | Decaf448 → sntrup1277 / AEGIS-256-CMT | 0 | 2123 | 32 | Provisional |
| `24` | `suites.CascadeConservative()` | Decaf448 → ML-KEM-1024 → HQC-5 / AES-256-GCM | 0 | 8861 | 16 | Provisional |
| `25` | `suites.CascadeConservativeAlt()` | Decaf448 → sntrup1277 → HQC-5 / AEGIS-256-CMT | 0 | 9360 | 32 | Provisional |
| `26` | `suites.CascadeHybridAES()` | Decaf448 → ML-KEM-1024 / AES-256-GCM | 0 | 1624 | 16 | Provisional |
| `31` | `sealbox.Default()` | X448 → ML-KEM-1024 / AEGIS-256-CMT | 1656 | 1624 | 32 | Final |
| `32` | `sealbox.NIST()` | P-521 → ML-KEM-1024 / XAES-256-GCM-CTX | 1749 | 1701 | 48 | Final |
| `33` | `suites.SealBoxAlternative()` | X448 → sntrup1277 / AEGIS-256-CMT | 1935 | 2123 | 32 | Final |
| `34` | `suites.SealBoxConservative()` | X448 → ML-KEM-1024 → HQC-5 / XAES-256-GCM-CTX | 16141 | 8861 | 48 | Provisional |
| `35` | `suites.SealBoxConservativeAlt()` | X448 → sntrup1277 → HQC-5 / AEGIS-256-CMT | 16388 | 9360 | 32 | Provisional |
| `41` | `authbox.Default()` | X448 → ML-KEM-1024 / AEGIS-256-CMT | 1656 | 1624 | 32 | Final |
| `42` | `authbox.NIST()` | P-521 → ML-KEM-1024 / XAES-256-GCM-CTX | 1749 | 1701 | 48 | Final |
| `43` | `suites.AuthBoxAlternative()` | X448 → sntrup1277 / AEGIS-256-CMT | 1935 | 2123 | 32 | Final |
| `44` | `suites.AuthBoxConservative()` | X448 → ML-KEM-1024 → HQC-5 / XAES-256-GCM-CTX | 16141 | 8861 | 48 | Provisional |
| `45` | `suites.AuthBoxConservativeAlt()` | X448 → sntrup1277 → HQC-5 / AEGIS-256-CMT | 16388 | 9360 | 32 | Provisional |
| `46` | `suites.AuthBoxHybridAES()` | P-521 → ML-KEM-1024 / XAES-256-GCM-CTX | 1749 | 1701 | 48 | Final |

| AuthBox ID (hex) | Signer | `SigAlgID` | Raw verifying key | Raw signing seed | Signature |
| --- | --- | --- | --- | --- | --- |
| `41`, `43`, `46` | ML-DSA-87+Ed448 | `0x0012` | 2649 | 32 | 4741 |
| `42` | ML-DSA-87 | `0x0003` | 2592 | 32 | 4627 |
| `44` | SLH-DSA-SHAKE-256s | `0x002B` | 64 | 96 | 29792 |
| `45` | SLH-DSA-SHA2-256s | `0x0025` | 64 | 96 | 29792 |

RFC 10073 composite signatures concatenate the ML-DSA-87 and Ed448 fields, in that order. For SLH-DSA, a serialized verifying key is `34 44` or `34 45` followed by the 64-byte key. A serialized signing key is `35 44` or `35 45` followed by the 96-byte seed. These parsers reject a header for a different suite and do not accept a 128-byte expanded signing key.

## Committing AEADs

SecretBox, SealBox, and AuthBox require a 32-byte key and CMT-4 key and context commitment. For the different Cascade transport requirements, see [Suite profiles](cascade-pqs-spec.md#suite-profiles).

`AEGIS-256-CMT` takes a 32-byte nonce and emits a 32-byte tag. It pre-hashes associated data to 64 bytes via `adDigest = SHA3-512("gosuda.pqc.aegis256cmt.ad.v1" || ad)` and runs RFC 10032 AEGIS-256 with `adDigest` as associated data (`adBitLen = 512`).

The three CTX-committed AEADs wrap an inner 16-byte-tag AEAD with a 32-byte SHA-512/256 commitment tag, writing `T_raw(16B) || T_ctx(32B)` for a 48-byte wire tag:

```
T_ctx = SHA-512/256(
    u16(len(domain)) || domain ||
    key(32B) ||
    u16(len(nonce)) || nonce ||
    u64(len(aad)) || aad ||
    T_raw(16B)
)
```

| AEAD | Nonce | Tag | Single-shot CTX domain | Stream CTX domain |
| --- | --- | --- | --- | --- |
| `AEGIS-256-CMT` | 32B | 32B | AD prehash `"gosuda.pqc.aegis256cmt.ad.v1"` | Same AD prehash |
| `XAES-256-GCM-CTX` | 24B | 48B | `"gosuda.pqc.ctx.xaes256gcm.v3"` | `"gosuda.pqc.stream.ctx.v3"` |
| `XChaCha20-Poly1305-CTX` | 24B | 48B | `"gosuda.pqc.ctx.xchacha20.v3"` | `"gosuda.pqc.stream.ctx.v3"` |
| `AES-256-GCM-SIV-Det-CTX` | 12B (fixed `0^12`) | 48B | `"gosuda.pqc.ctx.aesgcmsiv.v3"` | Disallowed |

The standalone `xaes256gcm.NewCTX` and `aesgcmsiv.NewCTX` APIs retain `gosuda.pqc.ctx.xaes256gcm.v2` and `gosuda.pqc.ctx.aesgcmsiv.v2`, respectively. The table gives the Box wire domains.

`XAES-256-GCM-CTX` runs C2SP XAES-256-GCM: it splits the 24-byte nonce into `N1(12B) || N2(12B)`, derives a 32-byte subkey via NIST SP 800-108r1 CMAC-AES-256 over `N1`, and encrypts with AES-256-GCM under `N2`.

On decryption, every CTX-committed AEAD recomputes `T_ctx` and compares it in constant time first. If `T_ctx` does not match, decryption returns `pqc.ErrOpenFailed` without calling inner AEAD `Open`.

Per-message plaintext and AAD ceilings:

- `AEGIS-256-CMT`: plaintext `<= 2^61 - 1` bytes, AAD `<= 2^64 - 1` bytes.
- `XChaCha20-Poly1305-CTX`: plaintext `<= 2^38 - 64` bytes, AAD `<= 2^64 - 1` bytes.
- `XAES-256-GCM-CTX`: plaintext `<= 2^36 - 32` bytes, AAD `<= 2^61 - 1` bytes.
- `AES-256-GCM-SIV-Det-CTX`: plaintext `<= 2^36` bytes, AAD `<= 2^36` bytes.

## SecretBox

Randomized single-shot suites (`ModeSingle = 0x0` on `0x11..0x13`) sample a fresh random nonce matching the AEAD's extended nonce width and pass the key directly to the AEAD:

```
StartHeader(2B) || Nonce(32B on 0x11; 24B on 0x12/0x13) || Ciphertext(len(pt)) || Tag(32B or 48B)
```

AAD is `StartHeader(2B) || Nonce || lp(userAAD)`.

Deterministic `0x1A` (`DeterministicKey`, `ModeSingle = 0x0`) carries no nonce bytes on the wire and fixes the internal AES-256-GCM-SIV nonce to 12 zero bytes:

```
StartHeader(2B) || Ciphertext(len(pt)) || Tag(48B)
```

AAD for `0x1A` is `StartHeader(2B) || lp(userAAD)`.

## Cascaded boxes

`sealbox` and `authbox` share a serial cascade header envelope (`spec/protocol/cascade_ies.yml`). Let `S` be the number of PQ stages (`1` for 2-stage suites, `2` for 3-stage suites), and let `N_len` and `T_len` be the suite AEAD's nonce and tag sizes. Classical Stage 0 public keys are 56-byte RFC 7748 keys for `X448` or 133-byte SEC 1 uncompressed points (`0x04 || X(66B) || Y(66B)`) for `P-521`.

Master-seed private keys expand each stage seed deterministically:

```
stageSeed = SHAKE256("gosuda.org/pqc/keygen/v3" || u16(suiteID) || u8(stageIdx) || lp(stageAlgName) || masterSeed)[0:outLen]
```

Stage 0 uses `stageIdx = 0` with `"X448"` (56B) or `"P-521"` (66B fed into RFC 9180 Section 7.1.3 `DeriveKeyPair`). PQ stages use `stageIdx = 1` and `2` with exact `stageAlgName` and `outLen`: `"ML-KEM-1024"` (64B), `"sntrup1277"` (32B), and `"HQC-5"` (32B). Injected stages must match the registered names, order and key/ciphertext sizes. The caller must trust the implementation behind each name.

### Sealing the cascade envelope

1. Recipient public-key hash:
   `pkHash = SHAKE256("gosuda.org/pqc/pkhash/v3" || u16(suiteID) || lp(pk_0) || lp(pk_1) [|| lp(pk_2)])[0:32]`
2. Sample Stage 0 ephemeral keypair `(esk_0, epk_0)`.
3. Transcript `h_0` and chaining key `ck_0`:
   `h_0 = SHAKE256("gosuda.org/pqc/cascade/h0/v3" || StartHeader(2B) || pkHash || epk_0 || lp(userAAD) [|| u32(chunkSize)] [|| lp(senderVK)])[0:32]`
   Anonymous `sealbox` and `authbox`: `ck_0 = SHAKE256("gosuda.org/pqc/cascade/ck0/v3" || u16(suiteID) || h_0)[0:32]`
   PSK `sealbox` (`ModeSinglePSK = 0x2`, `ModeStreamPSK = 0x3`, `len(psk) >= 32`): `ck_0 = SHAKE256("gosuda.org/pqc/cascade/ck0-psk/v3" || u16(suiteID) || h_0 || lp(psk))[0:32]`
   `u32(chunkSize)` appears only in streaming modes, and `lp(senderVK)` appears only in `authbox`.
4. Stage 0 DH: `ss_0 = DH(esk_0, pk_0)`, then:
   `ck_1(32B) || k_0(32B) || n_0(N_len) = SHAKE256("gosuda.org/pqc/cascade/step/v3" || u8(0) || ck_0 || h_0 || ss_0)[0 : 64 + N_len]`
5. For each PQ stage `i = 1..S`:
   - `(ss_i, ct_i) = Encap(pk_i)`
   - `h_i = SHAKE256("gosuda.org/pqc/cascade/hi/v3" || u8(i) || h_{i-1} || ct_i)[0:32]`
   - `ck_{i+1}(32B) || k_i(32B) || n_i(N_len) = SHAKE256("gosuda.org/pqc/cascade/step/v3" || u8(i) || ck_i || h_i || ss_i)[0 : 64 + N_len]`
6. Nested envelope sealing:
   - 2-stage (`S = 1`): `env_0 = AEAD.Seal(k_0, n_0, ct_1, aad = h_0)`
   - 3-stage (`S = 2`): `env_1 = AEAD.Seal(k_1, n_1, ct_2, aad = h_1)`, then `env_0 = AEAD.Seal(k_0, n_0, ct_1 || env_1, aad = h_0)`
7. Final DEM key `(k_dem, n_dem)` and final transcript hash `h_final = h_S`:
   - Anonymous `sealbox` and `authbox`: `(k_dem, n_dem) = (k_S, n_S)` and `ck_final = ck_{S+1}`.
   - PSK `sealbox`: `ck_final(32B) || k_dem(32B) || n_dem(N_len) = SHAKE256("gosuda.org/pqc/cascade/psk-final/v3" || ck_{S+1} || h_S || lp(psk))[0 : 64 + N_len]`.

`CascadedEnc` on the wire is `epk_0 || env_0`. `len(env_0)` is `len(ct_1) + T_len` on 2-stage suites and `len(ct_1) + len(ct_2) + 2*T_len` on 3-stage suites. Thus `34`/`44` use `56 + 1568 + 14421 + 2×48 = 16141` bytes and `35`/`45` use `56 + 1847 + 14421 + 2×32 = 16388` bytes.

### Opening the cascade envelope

The recipient parses `epk_0 || env_0`, checks `epk_0`, computes `ss_0 = DH(sk_0, epk_0)`, derives `(h_0, ck_0, ck_1, k_0, n_0)`, and opens `env_0` with `aad = h_0`. If `env_0` fails authentication, opening stops with `pqc.ErrOpenFailed` before running any PQ decapsulation.

On a 2-stage suite, the plaintext of `env_0` is `ct_1`; the recipient decapsulates `ct_1` and advances Stage 1 to obtain `(ck_2, k_1, n_1)`. On a 3-stage suite, `env_0` decrypts to `ct_1 || env_1`; the recipient decapsulates `ct_1`, computes `h_1` and `(ck_2, k_1, n_1)`, opens `env_1` with `aad = h_1` to recover `ct_2`, decapsulates `ct_2`, and advances Stage 2 to obtain `(ck_3, k_2, n_2)`. PSK modes finish by running the `psk-final/v3` mixing step. Any length mismatch, bad curve point, or AEAD failure returns uniform `pqc.ErrOpenFailed`.

### Single-shot `sealbox` and `authbox`

Single-shot `sealbox` (`ModeSingle = 0x0`, `ModeSinglePSK = 0x2`):

```
StartHeader(2B) || CascadedEnc || AEAD.Seal(k_dem, n_dem, plaintext, aad = h_final)
```

Single-shot `authbox` (`ModeSingle = 0x0`, plaintext capped at 64 MiB):

```
bind   = SHA3-512("gosuda.org/pqc/authbox/sig/v3" || h_final || pkHash || lp(senderVK) || u64(len(plaintext)) || SHA3-512(plaintext))
sig    = Sign(senderSK, bind, Context = "gosuda.org/pqc/authbox/v3")
packet = StartHeader(2B) || CascadedEnc || AEAD.Seal(k_dem, n_dem, sig || plaintext, aad = h_final)
```

For `44` and `45`, `Sign` uses FIPS 205 pure message signing of `bind` with the context shown. In stream mode it signs the corresponding delegation or chunk binding under that operation's context. No Ed448 key or signature is involved.

On open, `authbox` decrypts `CascadedEnc` and the DEM AEAD before checking the signature. If either AEAD check fails, `Verify` is not called and `pqc.ErrOpenFailed` is returned. Otherwise `OpenFrom` splits `sig || plaintext`, verifies `sig` against `senderVK`, and wipes the decrypted buffer on verification failure.

## Streaming

OAE2 streaming runs over `secretbox` (`ModeStream = 0x1` on `0x11..0x13`), `sealbox` (`ModeStream = 0x1`, `ModeStreamPSK = 0x3`), and `authbox` (`ModeStream = 0x1`, `ModeStreamDelegate = 0x2`).

### Stream header and initial state

- `secretbox`: `StreamHeader = StartHeader(2B) || Salt(32B on 0x11; 24B on 0x12/0x13) || u32(ChunkSize)`. `streamKey` is the 32-byte symmetric key.
- `sealbox` and `authbox`: `StreamHeader = StartHeader(2B) || CascadedEnc || u32(ChunkSize)`. `streamKey` is the 48-byte value `SHAKE256("gosuda.org/pqc/cascade/stream/v3" || ck_final || h_final)[0:48]`.

`ChunkSize` must be in `[1 KiB, 1 MiB]` for `secretbox` and `sealbox` (default 64 KiB), and `[64 KiB, 1 MiB]` for `authbox` (default 512 KiB).

Streams start with `epoch = 0`, `seq = 0`, and zero processed epoch bytes. Epoch 0 derives:

```
key_0(32B) || noncePrefix_0(np) = SHAKE256("gosuda.pqc.stream.init.v3" || StreamHeader || streamKey)[0 : 32 + np]
```

`np` is 23 bytes for `AEGIS-256-CMT` (32-byte nonce) and 15 bytes for `XAES-256-GCM-CTX` and `XChaCha20-Poly1305-CTX` (24-byte nonce).

### Frames and epoch rotation

Each frame starts with a 5-byte unencrypted prefix:

```
u32(PlaintextLen) || u8(FrameType) || AEAD.Seal(key_epoch, nonce, payload, frameAAD)
```

Frame types:

- `0x00` `FrameData`: plaintext chunk (`PlaintextLen > 0`).
- `0x01` `FrameFinal`: terminal chunk (`PlaintextLen >= 0`). Trailing bytes after `FrameFinal` return `pqc.ErrTrailingData`; EOF before `FrameFinal` returns `pqc.ErrTruncatedStream`.
- `0x02` `FrameRekey`: empty epoch-rotation frame (`PlaintextLen = 0`). Back-to-back rekeys are rejected.
- `0x03` `FrameDelegate`: `authbox` ephemeral signing delegation frame (`PlaintextLen > 0`), valid only as the first frame in `ModeStreamDelegate`.

Each frame uses nonce `noncePrefix(np) || u64(seq) || u8(FrameType)` (`np + 9` bytes). Frame AAD is `u64(epoch) || u64(seq) || u8(FrameType) || u32(PlaintextLen)`, with `StreamHeader || lp(userAAD)` appended on the first frame `(epoch == 0, seq == 0)`.

After successfully sealing or opening `FrameData` or `FrameDelegate`, advance `seq` by one. A successful `FrameFinal` closes the stream. After sealing or opening `FrameRekey` at `(epoch, seq)`, both sides derive the next epoch, increment `epoch`, and reset `seq` and the epoch byte count to `0`:

```
key_{e+1}(32B) || noncePrefix_{e+1}(np) =
    SHAKE256("gosuda.pqc.stream.rekey.v3" || key_e || noncePrefix_e || u64(epoch) || u64(seq))[0 : 32 + np]
```

On `XAES-256-GCM-CTX`, writers emit an automatic `FrameRekey` once `seq >= 2^23` or epoch plaintext bytes reach `16 GiB`, and readers reject non-rekey frames beyond either limit. Any write error poisons the stream state immediately to prevent nonce reuse.

### AuthBox stream payloads

An `authbox` stream tracks `chunkSeq` (initialized to `0`) and a 64-byte SHA3-512 hash chain:

```
chain_0 = SHA3-512("gosuda.pqc.authstream.v3.init" || h_final || pkHash || lp(senderVK) || SHA3-512(userAAD))
```

In `ModeStreamDelegate` (`0x2`), frame 0 is `FrameDelegate` (`0x03`):

```
u16(ephAlgID) || u32(len(ephPK)) || ephPK || u32(len(sigDeleg)) || sigDeleg
```

`ephAlgID` must equal the suite's `SigAlgID`. On `44` and `45`, the plaintext delegation frame is `u16(SigAlgID) || u32(64) || ephPK || u32(29792) || sigDeleg` (29,866 bytes). `sigDeleg` signs:

```
delegDigest = SHA3-512("gosuda.pqc.authstream.v3.delegate" || chain_0 || h_final || pkHash || lp(senderVK) || u16(ephAlgID) || lp(ephPK))
```

under `senderSK` with context `"gosuda.pqc.authstream.v3.delegate.sig"`, advancing the chain to:

```
chain_1 = SHA3-512("gosuda.pqc.authstream.v3.chain" || chain_0 || delegDigest || sigDeleg)
```

Each `FrameData` and `FrameFinal` payload encodes `u32(len(sigChunk)) || sigChunk || chunk`. `sigChunk` signs:

```
SHA3-512("gosuda.pqc.authstream.v3.chunk.msg" || chain || u64(chunkSeq) || u8(FrameType) || SHA3-512(chunk))
```

with context `"gosuda.pqc.authstream.v3.chunk.sig"` under `ephSK` (delegate mode) or `senderSK` (direct mode), updates `chain = SHA3-512("gosuda.pqc.authstream.v3.chain" || chain || sigChunk)`, and increments `chunkSeq`. `FrameRekey` rotates symmetric keys without altering `chain` or `chunkSeq`.

SLH-DSA Data and Final frames add 29,796 bytes to the chunk before AEAD sealing: a four-byte length and 29,792 signature bytes. The largest plaintext frame is 1,078,372 bytes. Readers check the frame limit before allocating the body.

## Stateful signature storage

`sign/stateful` (`lms` and `xmss`) keeps its version `0x01` on-disk state and key-wrapping formats.

### Slot file

`FileStateStore` stores each key's reservation state in a 264-byte dual-slot file (two alternating 132-byte slots with little-endian integer fields) updated under an exclusive file lock and synced to disk on every change. On open, both slots are verified and the valid slot with the higher monotonic `Seq` wins:

| Offset | Length | Field |
| --- | --- | --- |
| 0 | 4 | Magic `"GPST"` |
| 4 | 1 | Version (`0x01`) |
| 5 | 3 | Reserved (`0x00 0x00 0x00`) |
| 8 | 8 | `Seq` (`uint64` LE, monotonic slot counter) |
| 16 | 32 | `KeyID` |
| 48 | 8 | `NextIndex` (`uint64` LE) |
| 56 | 8 | `MaxIndex` (`uint64` LE) |
| 64 | 8 | `LeaseEpoch` (`uint64` LE) |
| 72 | 8 | `LeaseLo` (`uint64` LE, lower 8 bytes of 16-byte `leaseID`) |
| 80 | 8 | `LeaseHi` (`uint64` LE, upper 8 bytes of 16-byte `leaseID`) |
| 88 | 1 | `Flags` (bit 0: `HasLease`, bit 1: `Initialized`) |
| 89 | 7 | Reserved (`0`) |
| 96 | 4 | `CRC32C` (`uint32` LE over bytes `0..95`, Castagnoli) |
| 100 | 32 | `SHA-256` over bytes `0..99` |

`FileStateStore` is for a single local host filesystem only. Restoring a VM snapshot or filesystem backup rewinds the counter and causes OTS key reuse. Signing also checks the current PID against the PID recorded when the key was opened and aborts across a `fork()`.

### Sealed key blob

Stateful private keys are encrypted under a caller-supplied 32-byte `wrapKey` using AES-256-GCM with a SHAKE256 subkey:

```
subkey = SHAKE256("gosuda.pqc.stateful.wrap.v1" || u16(SchemeID) || KeyID(32B) || wrapKey(32B))[0:32]
```

Wire layout (55-byte header, max plaintext 1 MiB):

```
"GPQS"(4B) || u8(0x01) || u16(SchemeID) || u32(ParamID) || KeyID(32B) || Nonce(12B) || AEAD_CT || Tag(16B)
```

`SchemeID` is `0x0031` for LMS and `0x0032` for XMSS. Bytes `0..42` (`"GPQS"` through `KeyID`) are authenticated as AES-256-GCM AAD. `OpenPrivateKey` rejects any blob whose `KeyID` is not already present in `StateStore` (`pqc.ErrStateNotFound`) rather than initializing a missing counter at zero.
