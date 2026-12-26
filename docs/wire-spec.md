# Wire Format Specification (`WireVersion = 0x01`)

All multi-byte integers in this specification are unsigned big-endian unless stated otherwise. All suites outside `0x8000..0x8FFF` (the root suites plus ISO conservative suites `0x0191..0x0193`) are frozen for `WireVersion = 0x01`. Suites in `0x8000..0x8FFF` carry `FlagProvisionalSpec` (`0x01`) and may change when FIPS 207 finalizes. The experimental `CascadePQS` wire format is specified separately in [cascade-pqs-spec.md](cascade-pqs-spec.md).

Throughout this document, `lp(x)` denotes `uint64_be(len(x)) || x`, and `SHAKE256(in)[0:L]` denotes reading `L` bytes from a fresh SHAKE256 sponge after absorbing `in`.

## Headers and key blobs

### GPQC packet header (9 bytes)

Every `secretbox`, `sealbox`, `authbox`, `authbox/psk`, and STREAM payload starts with a 9-byte fixed header (`Header9`):

| Offset | Length | Field | Values |
| --- | --- | --- | --- |
| 0 | 4 | `Magic` | `"GPQC"` (`0x47 0x50 0x51 0x43`) |
| 4 | 1 | `Version` | `0x01` |
| 5 | 1 | `Kind` | `0x01` SecretBox, `0x02` SecretStream, `0x03` SealBox, `0x04` SealStream, `0x05` AuthBox, `0x06` AuthStream, `0x07` AuthBoxPSK |
| 6 | 2 | `SuiteID` | Big-endian `uint16` suite ID from `suite.go` |
| 8 | 1 | `Flags` | Bit 0: `FlagProvisionalSpec` (`0x01`), Bit 1: `FlagEphemeralDelegate` (`0x02`), Bits 2..7 must be `0` |

`SuiteID` assignments:

- `0x0001..0x0005`: symmetric `secretbox` (`AEGIS-256-CMT`, `XChaCha20-Poly1305-CTX`, `AES-256-GCM-CTX`, `AES-256-GCM-SIV-CTX`, deterministic `AES-256-GCM-SIV-Det-CTX`)
- `0x0111..0x0114`: root 2-stage `sealbox` (`0x0111` X448+AEGIS-256-CMT, `0x0112` P-384+AES-256-GCM-CTX, `0x0113` P-521+AEGIS-256-CMT, `0x0114` X448+XChaCha20-Poly1305-CTX; all with `ML-KEM-1024`)
- `0x0191..0x0193`: conservative ISO-frozen `sealbox` (`X448 -> Frodo976`, `X448 -> sntrup761 -> Frodo976`, `X448 -> McEliece460896`)
- `0x0211..0x0213`: root 2-stage `authbox` (`ML-DSA-87+Ed448` with `X448/P-384/P-521` -> `ML-KEM-1024`)
- `0x0291..0x0292`: root 2-stage `authbox/psk` (`X448/P-384` -> `ML-KEM-1024`)
- `0x8111..0x8112` (`sealbox`), `0x8211..0x8212` (`authbox`): conservative 3-stage Category 5 provisional `HQC-5` suites (`X448 -> ML-KEM-1024 -> HQC-5` and `X448 -> sntrup1013 -> HQC-5`; `FlagProvisionalSpec` required)

### GPQK key header (8 bytes)

Serialized box keys start with an 8-byte header followed by raw key bytes:

| Offset | Length | Field | Values |
| --- | --- | --- | --- |
| 0 | 4 | `Magic` | `"GPQK"` (`0x47 0x50 0x51 0x4B`) |
| 4 | 1 | `Version` | `0x01` |
| 5 | 1 | `KeyKind` | `0x01` SealPK, `0x02` SealSK, `0x03` AuthVK, `0x04` AuthSK, `0x05` SymKey, `0x06` AuthRecipPK, `0x07` AuthRecipSK, `0x08` AuthPSK, `0x09` AuthPSKRecipPK, `0x0A` AuthPSKRecipSK |
| 6 | 2 | `SuiteID` | Big-endian `uint16` suite ID |

Raw payload after the 8-byte header by `KeyKind`:

- `SymKey` (`0x05`) and `AuthPSK` (`0x08`): 32-byte symmetric key (40 bytes total).
- `SealSK` (`0x02`), `AuthRecipSK` (`0x07`), `AuthPSKRecipSK` (`0x0A`): 32-byte master seed expanded deterministically across all cascade stages (40 bytes total).
- `SealPK` (`0x01`), `AuthRecipPK` (`0x06`), `AuthPSKRecipPK` (`0x09`): concatenated stage public keys `pk_0 || pk_1 [|| pk_2]`.
- `AuthVK` (`0x03`): 2649-byte `ML-DSA-87+Ed448` composite public key.
- `AuthSK` (`0x04`): 32-byte `ML-DSA-87+Ed448` composite private seed (40 bytes total).

## Committing AEADs (CMT-4)

All box AEADs use a 32-byte key and enforce 256-bit key and context commitment:

- `AEGIS-256-CMT` (`0x0001`): 32-byte nonce, 32-byte tag. Raw RFC 10032 AEGIS-256 already commits to `(K, N, AAD, CT)` in its 256-bit tag.
- `XChaCha20-Poly1305-CTX` (`0x0002`): 24-byte nonce, 32-byte tag. Replaces the 16-byte Poly1305 tag `T_raw` with `T_cmt = SHA3-256(dom || K || N || lp(AAD) || T_raw)`, where `dom = "gosuda.pqc.sb.xchacha.ctx.v1"` for single-shot and `"gosuda.pqc.stream.ctx.v1"` for STREAM.
- `AES-256-GCM-CTX` (`0x0003`): 12-byte nonce, 48-byte tag encoded as `T_raw(16B) || T_cmt(32B)` (`dom = "gosuda.pqc.sb.aesgcm.ctx.v1"` or `"gosuda.pqc.stream.ctx.v1"`). Keeping `T_raw` intact lets FIPS 140 builds verify `T_raw` through stdlib AES-GCM before comparing `T_cmt` in constant time.
- `AES-256-GCM-SIV-CTX` (`0x0004`) and deterministic `AES-256-GCM-SIV-Det-CTX` (`0x0005`): 12-byte nonce, 48-byte tag `T_raw(16B) || T_cmt(32B)` (`dom = "gosuda.pqc.sb.gcmsiv.ctx.v1"` or `"gosuda.pqc.stream.ctx.v1"`).

## SecretBox packets (`Kind = 0x01`)

```text
Header9(9B) || Nonce(N_len) || Ciphertext(len(pt)) || Tag(T_len)
```

For `SuiteSecretBoxAES256GCMSIVDetCTX` (`0x0005`), the 12-byte `Nonce` on the wire is all zeros (`0^12`). AEAD AAD is `Header9 || userAAD`.

## Serial cascaded header envelope (`sealbox`, `authbox`, `authbox/psk`)

Let `S` be the number of PQ stages (`S = 1` for 2-stage suites, `S = 2` for 3-stage suites), and let `N_len` and `T_len` be the suite AEAD's nonce and tag lengths.

1. Compute the recipient public-key hash:
   `pkHash = SHAKE256("gosuda.org/pqc/pkhash/v1" || suiteID_be2 || lp(pk_0) || lp(pk_1) [|| lp(pk_2)])[0:32]`
2. Generate the Stage 0 ephemeral classical keypair `(esk_0, epk_0)` (`X448`, `P-384`, or `P-521`).
3. Initialize transcript hash `h_0` and chaining key `ck_0`:
   `h_0 = SHAKE256("gosuda.org/pqc/cascade/h0/v1" || Header9 || pkHash || epk_0 || lp(userAAD) [|| chunkSize_be4] [|| lp(senderVK)] [|| lp(pskID)])[0:32]`
   For `sealbox` and `authbox`: `ck_0 = SHAKE256("gosuda.org/pqc/cascade/ck0/v1" || suiteID_be2 || h_0)[0:32]`
   For `authbox/psk`: `ck_0 = SHAKE256("gosuda.org/pqc/cascade/ck0-psk/v1" || suiteID_be2 || h_0 || lp(psk) || lp(pskID))[0:32]`
4. Stage 0 (classical DH): compute `ss_0 = DH(esk_0, pk_0)`, then derive:
   `ck_1(32B) || k_0(32B) || n_0(N_len) = SHAKE256("gosuda.org/pqc/cascade/step/v1" || 0x00 || ck_0 || h_0 || ss_0)[0 : 64 + N_len]`
5. For each PQ stage `i = 1 .. S`:
   - Encapsulate `(ss_i, ct_i) = Encap(pk_i)`.
   - Seal `ct_i` under the previous stage key: `env_{i-1} = AEAD.Seal(k_{i-1}, n_{i-1}, ct_i, aad = h_{i-1})`.
   - Update transcript: `h_i = SHAKE256("gosuda.org/pqc/cascade/hi/v1" || byte(i) || h_{i-1} || ct_i)[0:32]`.
   - Advance key schedule: `ck_{i+1}(32B) || k_i(32B) || n_i(N_len) = SHAKE256("gosuda.org/pqc/cascade/step/v1" || byte(i) || ck_i || h_i || ss_i)[0 : 64 + N_len]`.
6. Final DEM key `(k_dem, n_dem)` and final transcript hash `h_final = h_S`:
   - For `sealbox` and `authbox`: `(k_dem, n_dem) = (k_S, n_S)` and `ck_final = ck_{S+1}`.
   - For `authbox/psk`: `ck_final(32B) || k_dem(32B) || n_dem(N_len) = SHAKE256("gosuda.org/pqc/cascade/psk-final/v1" || ck_{S+1} || h_S || lp(psk) || lp(pskID))[0 : 64 + N_len]`.

Wire layout of `CascadedEnc`:

- 2-stage (`S = 1`): `epk_0 || env_0` (`len(env_0) = len(ct_1) + T_len`)
- 3-stage (`S = 2`): `epk_0 || env_0 || env_1` (`len(env_1) = len(ct_2) + T_len`)

Single-shot `sealbox` (`Kind = 0x03`) and `authbox/psk` (`Kind = 0x07`) packet:

```text
Header9(9B) || CascadedEnc || AEAD.Seal(k_dem, n_dem, plaintext, aad = h_final)
```

## Inside-bound AuthBox packets (`Kind = 0x05`)

`authbox` encrypts the sender's signature inside the DEM payload:

```text
sigInput = "gosuda.org/pqc/authbox/sig/v1" || h_final || pkHash || lp(senderVK) || lp(plaintext)
sig      = Sign(senderSK, sigInput, Context = "gosuda.org/pqc/authbox/v1")
packet   = Header9(9B) || CascadedEnc || AEAD.Seal(k_dem, n_dem, sig || plaintext, aad = h_final)
```

On open, the recipient decrypts `CascadedEnc` and the DEM AEAD first, checks `len(inner) >= SigSize`, and verifies `sig` against `senderVK` before returning `plaintext`.

## OAE2 STREAM framing (`Kind = 0x02`, `0x04`, `0x06`)

### Stream header and root key

- `KindSecretStream` (`0x02`): `StreamHeader = Header9(9B) || Salt(32B) || ChunkSize(4B BE)`. `streamKey` is the 32-byte symmetric key.
- `KindSealStream` (`0x04`) and `KindAuthStream` (`0x06`): `StreamHeader = Header9(9B) || CascadedEnc || ChunkSize(4B BE)`. `streamKey` is the 48-byte output `SHAKE256("gosuda.org/pqc/cascade/stream/v1" || ck_final || h_final)[0:48]`.

Allowed `ChunkSize` bounds are `[1024, 1 MiB]` for `secretbox` and `sealbox`, and `[65536, 1 MiB]` for `authbox`.

Epoch 0 state derives `key_0(32B) || noncePrefix_0(np) = SHAKE256("gosuda.pqc.stream.init.v1" || StreamHeader || streamKey)[0 : 32 + np]`, where `np` is 23 bytes for `AEGIS-256-CMT`, 15 bytes for `XChaCha20-Poly1305-CTX`, and 3 bytes for `AES-256-GCM-CTX` / `AES-256-GCM-SIV-CTX`.

### Encrypted frames and rekeying

Every frame on the wire has a 5-byte unencrypted prefix followed by AEAD ciphertext and tag:

```text
PlaintextLen(4B BE) || FrameType(1B) || AEAD.Seal(key_epoch, nonce, payload, frameAAD)
```

Frame types:

- `0x00` (`FrameData`): plaintext data chunk
- `0x01` (`FrameFinal`): final chunk; any trailing bytes after `FrameFinal` or EOF before `FrameFinal` fail authentication
- `0x02` (`FrameRekey`): empty-payload epoch rotation (`PlaintextLen = 0`). After sealing/opening a `FrameRekey` at `(epoch, seq)`, both sides derive `key_{e+1}(32B) || noncePrefix_{e+1}(np) = SHAKE256("gosuda.pqc.stream.rekey.v1" || key_e || noncePrefix_e || epoch_be8 || seq_be8)[0 : 32 + np]`, increment `epoch`, and reset `seq = 0`. Automatic rekeying triggers at `seq == 2^30` for 96-bit nonce AEADs (`AES-256-GCM-CTX`, `AES-256-GCM-SIV-CTX`)
- `0x03` (`FrameDelegate`): `authbox` ephemeral delegation certificate frame (must appear before any `FrameData`/`FrameFinal` when `FlagEphemeralDelegate` is set)

Per-frame nonce is `noncePrefix(np) || seq_be8 || FrameType(1B)` (total length `np + 9` = 32B, 24B, or 12B). Per-frame AAD is `epoch_be8 || seq_be8 || FrameType(1B) || PlaintextLen(4B BE)` for all frames, with `StreamHeader || lp(userAAD)` appended on the very first frame `(epoch == 0, seq == 0)`.

### AuthBox stream payloads (`Kind = 0x06`)

An `authstream` maintains a 64-byte SHA3-512 hash chain initialized as:

```text
chain_0 = SHA3-512("gosuda.pqc.authstream.v1.init" || h_final || pkHash || lp(senderVK) || SHA3-512(userAAD))
```

When `FlagEphemeralDelegate` (`0x02`) is set, frame 0 is a `FrameDelegate` (`0x03`) whose plaintext payload is `ephAlgID(2B BE) || uint32_be(len(ephPK)) || ephPK || uint32_be(len(sigDeleg)) || sigDeleg`, where `sigDeleg` signs `delegDigest = SHA3-512("gosuda.pqc.authstream.v1.delegate" || chain_0 || h_final || pkHash || lp(senderVK) || ephAlgID(2B) || lp(ephPK))` under `senderSK` with context `"gosuda.pqc.authstream.v1.delegate.sig"`, and updates `chain` via `"gosuda.pqc.authstream.v1.chain"`.

Each `FrameData` (`0x00`) and `FrameFinal` (`0x01`) payload encodes `uint32_be(len(chunk)) || chunk || sigChunk`, where `sigChunk` signs `SHA3-512("gosuda.pqc.authstream.v1.chunk.msg" || chain || chunkSeq_be8 || FrameType(1B) || SHA3-512(chunk))` with context `"gosuda.pqc.authstream.v1.chunk.sig"` under `ephSK` (delegate mode) or `senderSK` (direct mode), then advances `chain` via `"gosuda.pqc.authstream.v1.chain"`.

## Stateful signature persistence (`conservative/sign/stateful`)

### GPST state record (72 bytes)

`FileStateStore` writes a fixed 72-byte record atomically with `fsync` / `F_FULLFSYNC` and parent directory sync on every index reservation:

| Offset | Length | Field |
| --- | --- | --- |
| 0 | 4 | Magic `"GPST"` |
| 4 | 1 | Version (`0x01`) |
| 5 | 3 | Reserved (`0x00 0x00 0x00`) |
| 8 | 32 | `KeyID` |
| 40 | 8 | `NextIndex` (`uint64` BE) |
| 48 | 8 | `MaxIndex` (`uint64` BE) |
| 56 | 8 | `LeaseEpoch` (`uint64` BE) |
| 64 | 8 | `LeaseExpiryUnixNano` (`int64` BE) |

### GPQS sealed key blob

Stateful private keys are sealed under a caller-provided 32-byte `wrapKey` using `AEGIS-256-CMT`:

```text
"GPQS"(4B) || Version(0x01) || SchemeID(1B: 0x01=LMS, 0x02=XMSS) || Reserved(2B=0) ||
ParamID(4B BE) || KeyID(32B) || Nonce(32B) || AEAD_CT || Tag(32B)
```

The 44-byte header (`"GPQS" .. KeyID`) is authenticated as AEAD AAD. `OpenPrivateKey` rejects any blob whose `KeyID` does not already exist in `StateStore`, preventing an empty state directory from resetting a one-time signature counter back to 0.
