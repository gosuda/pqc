# Experimental PQNoise Session Specification (`exp/session`)

This spec defines the wire format, handshake state machine, ratcheting rules, and anti-replay window for `gosuda.org/pqc/exp/session`. The package lives in the permanently `v0` `exp` module and sets `FlagProvisionalSpec` (`0x01`) on every frame header. Wire compatibility is not frozen yet.

## Rationale and suites

Standardized post-quantum KEMs do not support non-interactive Diffie-Hellman between two static keys. Following PQNoise (Angel, Dowling, Hulsing, Schwabe, and Weber, CCS 2022; Noise Protocol Framework Rev. 34), static identities are authenticated by KEM encapsulation to each peer's static public key (`skem`), while forward secrecy relies on an ephemeral KEM keypair (`e`, `ekem`) during the handshake and asymmetric KEM ratchets during transport.

Two suites are defined for v0:

| Suite ID | Name | KEM | KDF / Hash | AEAD |
| --- | --- | --- | --- | --- |
| `0xE001` | `PQSession-XWing-SHAKE256-AES256GCM-CTX` | X-Wing (`ML-KEM-768+X25519`) | SHAKE256 / SHA3-256 | AES-256-GCM-CTX (CMT-4) |
| `0xE002` | `PQSession-MLKEM768-SHAKE256-AES256GCM-CTX` | ML-KEM-768 (FIPS 203) | SHAKE256 / SHA3-256 | AES-256-GCM-CTX (CMT-4) |

Because raw AES-256-GCM is not key-committing, both suites append a 32-byte SHA3-256 CTX commitment tag (per Chan and Rogaway / Bellare and Hoang) for 48 bytes of total tag overhead:

```text
origCT || origTag(16B) = AES256-GCM.Seal(key, nonce, aad, plaintext)
ctxTag(32B)            = SHA3-256("gosuda.pqc.session.v1.aesgcm.ctx" || key || nonce || LP64(aad) || origTag)
ciphertext             = origCT || origTag || ctxTag
```

Decryption checks `ctxTag` in constant time before calling AES-GCM `Open`.

## Symmetric state and key schedule

A handshake tracks a 32-byte chaining key `ck`, a 32-byte transcript hash `h`, a 32-byte encryption key `k`, a boolean `hasKey`, and a 64-bit nonce counter `n`. `LP64(x)` denotes `uint64_be(len(x)) || x`.

```text
Initialize(patternName, suiteName, prologue):
    protocolName = "gosuda.pqc.session.v1." || patternName || "." || suiteName
    h            = SHA3-256(protocolName)
    ck           = h
    hasKey       = false
    n            = 0
    MixHash(prologue)

MixHash(data):
    h = SHA3-256("gosuda.pqc.session.v1.hash" || h || LP64(data))

MixKey(ikm):
    (ck, k) = SHAKE256("gosuda.pqc.session.v1.mixkey" || ck || LP64(ikm), 64)
    hasKey  = true
    n       = 0

EncryptAndHash(plaintext):
    if !hasKey:
        MixHash(plaintext)
        return plaintext
    nonce = uint32_be(0) || uint64_be(n)
    ct    = AES256GCM-CTX.Seal(k, nonce, aad = h, pt = plaintext)
    n     = n + 1
    MixHash(ct)
    return ct

DecryptAndHash(ciphertext):
    if !hasKey:
        MixHash(ciphertext)
        return ciphertext
    nonce = uint32_be(0) || uint64_be(n)
    pt    = AES256GCM-CTX.Open(k, nonce, aad = h, ct = ciphertext)
    n     = n + 1
    MixHash(ciphertext)
    return pt

Split():
    (k_i2r, k_r2i, ratchetCK) = SHAKE256("gosuda.pqc.session.v1.split" || ck || h, 96)
```

The final `h` at `Split()` is exported as the 32-byte channel-binding hash. The initiator destroys its ephemeral KEM private key `e_sk` immediately upon decapsulating `ct_e` in Flight 2, and both peers wipe `ck` and `k` once `Split()` runs.

## Handshake patterns

`protocolName` binds the ASCII `patternName` (`"PQIK"` or `"PQXX"`), and every handshake frame header carries the corresponding 1-byte `Pattern` ID (`0x01` for `PQIK`, `0x02` for `PQXX`). Because peer authentication relies on static KEM possession (`skem`) rather than signatures, handshakes do not provide third-party non-repudiation. Any unexpected step, wrong pattern byte, suite mismatch, or decryption failure aborts the handshake permanently and zeroes secret state.

### `PQIK` (1-RTT, pre-known responder static key)

Use `PQIK` when the initiator already has an authenticated copy of the responder's static KEM public key `rs`.

```text
Pre-message:
    <- rs                       // MixHash(rs) on both peers before flight 1

Flight 1 (Initiator -> Responder):
    -> e, skem(rs), s_i, payload1
       1. Generate ephemeral KEM keypair (e_sk, e_pk); MixHash(e_pk)
       2. (ct_rs, ss_rs) = Encap(rs); MixHash(ct_rs); MixKey(ss_rs)
       3. enc_s  = EncryptAndHash(s_i_pk)
       4. enc_p1 = EncryptAndHash(payload1)
       Body = e_pk || ct_rs || enc_s || enc_p1

Flight 2 (Responder -> Initiator):
    <- ekem(e), skem(s_i), payload2
       1. (ct_e, ss_e) = Encap(e_pk); MixHash(ct_e); MixKey(ss_e)
       2. (ct_s, ss_s) = Encap(s_i_pk); MixHash(ct_s); MixKey(ss_s)
       3. enc_p2 = EncryptAndHash(payload2)
       Body = ct_e || ct_s || enc_p2
       Initiator wipes e_sk after decapsulating ct_e; both peers run Split().
```

As in classical Noise `IK`, Flight 1 encrypts `s_i_pk` and `payload1` only under the key derived from `ss_rs = Encap(rs)`. Passive observers cannot read `s_i_pk` on the wire, but a later compromise of `rs` exposes recorded Flight 1 ciphertexts. Flight 2 and transport traffic mix in `ss_e` from `e_sk` and retain forward secrecy against static-key compromise.

### `PQXX` (2-RTT mutual authentication, unknown static keys)

Use `PQXX` when neither peer knows the other's static KEM public key ahead of time. Callers should verify `RemoteStaticPublicKey()` against a certificate or pinned allowlist before trusting decrypted application data.

```text
Pre-message:
    (none)

Flight 1 (Initiator -> Responder):
    -> e, payload1
       1. Generate ephemeral KEM keypair (e_sk, e_pk); MixHash(e_pk)
       2. enc_p1 = EncryptAndHash(payload1)    // cleartext (hasKey == false)
       Body = e_pk || enc_p1

Flight 2 (Responder -> Initiator):
    <- ekem(e), s_r, payload2
       1. (ct_e, ss_e) = Encap(e_pk); MixHash(ct_e); MixKey(ss_e)
       2. enc_sr = EncryptAndHash(s_r_pk)
       3. enc_p2 = EncryptAndHash(payload2)
       Body = ct_e || enc_sr || enc_p2

Flight 3 (Initiator -> Responder):
    -> skem(s_r), s_i, payload3
       1. (ct_sr, ss_sr) = Encap(s_r_pk); MixHash(ct_sr); MixKey(ss_sr)
       2. enc_si = EncryptAndHash(s_i_pk)
       3. enc_p3 = EncryptAndHash(payload3)
       Body = ct_sr || enc_si || enc_p3

Flight 4 (Responder -> Initiator):
    <- skem(s_i), payload4
       1. (ct_si, ss_si) = Encap(s_i_pk); MixHash(ct_si); MixKey(ss_si)
       2. enc_p4 = EncryptAndHash(payload4)
       Body = ct_si || enc_p4
       Both peers run Split() (initiator already wiped e_sk in Flight 2).
```

In `PQXX`, Flight 1's `payload1` is transmitted in cleartext (authenticated into `h` only). Static public keys and all payloads from Flight 2 onward are encrypted under keys incorporating `ss_e`.

### Per-flight security properties

| Pattern / Flight | Payload confidentiality | Sender authentication | Replayable without external state? |
| --- | --- | --- | --- |
| `PQIK` Flight 1 | Encrypted under `rs` (no FS if `rs` later compromised) | None (anyone knowing `rs` can forge `s_i` and `payload1`) | Yes |
| `PQIK` Flight 2 | Encrypted under `rs`, `e`, `s_i` (FS) | Explicit responder (`rs` decapsulation proven via `ss_rs`) | No (bound to fresh `e`) |
| `PQIK` Responder `Finish()` | Transport keys established | Implicit initiator only (explicit once first initiator transport frame opens) | N/A |
| `PQXX` Flight 1 | Cleartext | None | Yes |
| `PQXX` Flight 2 | Encrypted under `e` (FS) | None (responder static key `s_r` not yet proven) | No (bound to fresh `e`) |
| `PQXX` Flight 3 | Encrypted under `e`, `s_r` (FS) | None (initiator static key `s_i` not yet proven) | No |
| `PQXX` Flight 4 | Encrypted under `e`, `s_r`, `s_i` (FS) | Explicit responder (`s_r` decapsulation proven) | No |
| `PQXX` Responder `Finish()` | Transport keys established | Implicit initiator only (explicit once first initiator transport frame opens) | N/A |

Optional static-key pinning: passing `RemoteStatic` in `HandshakeConfig` for `PQIK` responder or `PQXX` validates the key at initialization and aborts with `pqc.ErrOpenFailed` if the peer's static key does not match.

## Wire framing

Every frame begins with the 9-byte GPQC `FixedHeader`:

```text
Magic("GPQC", 4B) | Version(0x01) | Kind(0x08) | SuiteID(2B BE) | Flags(0x01)
```

Handshake frames add a 6-byte handshake subheader (15 bytes total):

```text
FixedHeader(9B) | Pattern(1B: 0x01=PQIK, 0x02=PQXX) | Step(1B: 1..4) | BodyLen(4B BE) | Body
```

Inside `Body`, KEM public keys and ciphertexts sit at their suite byte lengths (`PKSize`, `CTSize`, and `PKSize + 48` for encrypted static keys), with the encrypted flight payload occupying the remainder of `Body`. Plaintext handshake payloads are capped at 64 KiB (`65536` bytes).

Transport frames add a 21-byte transport subheader (30 bytes total):

```text
FixedHeader(9B) | FrameType(1B) | Epoch(8B BE) | Counter(8B BE) | BodyLen(4B BE) | Ciphertext | Tag(48B)
```

`BodyLen` is the plaintext byte length (excluding the 48-byte `Tag`), so total frame length is `30 + BodyLen + 48`. Plaintext `FrameData` payloads are capped at 1 MiB (`1048576` bytes).

| `FrameType` | Name | Plaintext payload |
| --- | --- | --- |
| `0x10` | `FrameData` | Application data (`0`..`1048576` B) |
| `0x11` | `FrameRekeySym` | Empty (`0` B); unidirectional symmetric epoch advance |
| `0x12` | `FrameKEMRatchetReq` | `uint64_be(nextEpoch) || rk_pk` |
| `0x13` | `FrameKEMRatchetResp` | `uint64_be(nextEpoch) || ct_r` |

Transport AEAD nonce and associated data:

```text
nonce = dirByte(1B: 0x00=I2R, 0x01=R2I) || uint8(frameType) || uint16_be(epoch & 0xFFFF) || uint64_be(counter)
aad   = header(30B) || channelBinding(32B) || LP64(userAAD)
```

Only the low 16 bits of `epoch` fit in the 12-byte nonce, while the full 64-bit `epoch` is authenticated inside `aad` and every epoch uses a distinct derived key.

## Ratcheting and PCS recovery

A transport session maintains directional keys `(sendKey, recvKey)`, directional epochs `(sendEpoch, recvEpoch)`, a shared `ratchetCK`, and a 64-bit `sendCounter`.

### Symmetric rekey (`FrameRekeySym`)

```text
nextKey = SHAKE256("gosuda.pqc.session.v1.symrekey" || curKey || uint64_be(curEpoch), 32)
```

`curEpoch` is the pre-increment epoch value. The sender emits an empty `FrameRekeySym` under `(sendEpoch, sendCounter)`, rotates `sendKey` using `sendEpoch`, wipes the old key, increments `sendEpoch` by 1, and resets `sendCounter = 0`. Upon authenticating `FrameRekeySym`, the receiver runs the same derivation on `recvKey` with `recvEpoch`, increments `recvEpoch`, and resets its receive replay window.

Symmetric rekeying only updates one direction and provides forward secrecy only; an attacker who already cloned live session state can track `symrekey` forward.

### Asymmetric PQ KEM ratchet (`FrameKEMRatchetReq` / `FrameKEMRatchetResp`)

Post-compromise security recovery uses an ephemeral KEM exchange:

1. The initiating peer sets `nextEpoch = max(sendEpoch, recvEpoch) + 1`, generates an ephemeral KEM keypair `(rk_sk, rk_pk)`, and sends `uint64_be(nextEpoch) || rk_pk` inside `FrameKEMRatchetReq`. At most one outbound ratchet may be pending per peer, and both `Seal` and `SymmetricRekey` return `pqc.ErrInvalidInput` while a ratchet is pending (half-duplex epoch barrier) so callers cannot emit old-epoch data frames or conflicting symmetric rekeys that would split session epochs. If a peer-initiated concurrent `FrameRekeySym` advances `max(sendEpoch, recvEpoch) >= pendingNextEpoch`, the stale pending ratchet is cleared automatically; datagram callers can also call `CancelPendingKEMRatchet()` on timeout (cancelling a merely delayed request can desynchronize epochs if the peer later receives it).
2. The receiving peer checks `nextEpoch > max(sendEpoch, recvEpoch)`, runs `(ct_r, ss_r) = Encap(rk_pk)`, sends `uint64_be(nextEpoch) || ct_r` inside `FrameKEMRatchetResp` under its current epoch (sealed with the same `userAAD` passed to `Receive`), and executes `ApplyKEMRatchet(nextEpoch, ss_r)`.
3. The initiating peer checks that the echoed `nextEpoch` matches its pending ratchet, decapsulates `ss_r = Decap(rk_sk, ct_r)`, destroys `rk_sk`, and executes `ApplyKEMRatchet(nextEpoch, ss_r)`.

```text
ApplyKEMRatchet(nextEpoch, ss_r):
    (ratchetCK', k_i2r', k_r2i') = SHAKE256(
        "gosuda.pqc.session.v1.kemratchet" || ratchetCK || channelBinding || uint64_be(nextEpoch) || ss_r,
        96
    )
    Wipe old ratchetCK, sendKey, recvKey.
    Install ratchetCK' and directional keys (k_i2r', k_r2i') according to handshake role.
    Set sendEpoch = recvEpoch = nextEpoch, sendCounter = 0, and reset the receive replay window.
```

If both peers emit `FrameKEMRatchetReq` simultaneously, the handshake initiator wins: the initiator rejects the responder's inbound `FrameKEMRatchetReq` with `pqc.ErrOpenFailed` while its own request is pending, while the responder yields, accepts the initiator's request, destroys its own pending `rk_sk`, and moves to the initiator's `nextEpoch`.

### Trigger limits

By default, `NeedsRatchet()` returns true after `1 << 20` messages or `1 GiB` (`1 << 30` bytes) sent in one epoch (configurable via `RatchetConfig`). `Seal` also enforces a hard ceiling of `1 << 30` `FrameData` messages per epoch for AES-256-GCM safety and fails with `pqc.ErrMessageTooLarge` once reached, while reserving 4 control-frame slots (`1 << 30 + 4`) so `SymmetricRekey` and KEM ratchet control frames can still advance the epoch instead of wedging the session.

## Anti-replay window and epoch transitions

Each receive epoch keeps a sliding anti-replay window of `W` messages (default `128`, configurable in `[1, 128]`; `W = 1` enforces strictly increasing counters).

- Before decryption, a frame is rejected if `epoch != recvEpoch`, if `counter` is already marked seen in the bitmap, or if at least one frame has already been accepted with `highest >= W` and `counter <= highest - W`.
- The replay window mutates only after AEAD verification succeeds, so forged frames with large counters fail with `pqc.ErrOpenFailed` and cannot shift `highest`.
- On a valid frame with `counter > highest`, the bitmap shifts left by `delta = counter - highest` (clearing all prior bits when `delta >= W`), `highest` becomes `counter`, and bit 0 is set. On a valid frame with `counter < highest`, bit `highest - counter` is set.

A session tracks only one active `recvEpoch`, with no dual-epoch receive overlap for reordered UDP datagrams. Any older-epoch packet arriving after `FrameRekeySym` or `FrameKEMRatchetResp` completes is rejected with `pqc.ErrOpenFailed`, so datagram callers should drain prior-epoch traffic before advancing epochs or run `exp/session` over an ordered stream.

## Errors and zeroization

Authentication errors, replays, wrong epochs, unexpected frame types passed to `Open`, and malformed frames return `pqc.ErrOpenFailed`. Unsupported wire versions return `pqc.ErrUnsupportedSuite`, mismatched SuiteIDs in the fixed header return `pqc.ErrSuiteMismatch`, and malformed static keys or nil/zero-value `Session` calls return `pqc.ErrInvalidKey`. Calls on a destroyed `Handshake` or `Session` return `pqc.ErrKeyDestroyed`. `Destroy()` clears symmetric keys, chaining keys, channel-binding bytes, and any pending ephemeral KEM private keys.
