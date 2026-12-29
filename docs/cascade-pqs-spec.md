# CascadePQS v2 Protocol Specification

`CascadePQS v2` (`gosuda.org/pqc/cascade`) is an interactive post-quantum hybrid authenticated key exchange and transport protocol. It combines nested static-key encryption (`ModeXX` and `ModeIK`), CPace-decaf448 balanced PAKE with deferred Flight 2 PSK verification against offline dictionary attacks, and `Block3A` authentication gating before Responder static PQ decapsulation.

The baseline `cascade` package ships Sans-I/O byte-slice APIs for `cascade.Default()` and `cascade.FIPS()`, with a stateless UDP DoS cookie guard in `cascade/cookie` and a `net.Conn` wrapper in `cascade/netconn`. Non-baseline suites (`sntrup1277`, `HQC-5`, and hybrid AES) live in `gosuda.org/pqc/suites`. All six `CascadePQS v2` suites (`0x0011..0x0032`) remain provisional while the protocol is pre-1.0.

## Suite profiles

Every suite uses `HKDF-SHA-512` and `SHA-512` for its handshake and transport key schedule ([cascade_pqs.yml](../spec/protocol/cascade_pqs.yml)). The `Raw static PK` column gives the concatenated stage public key size; serialized static keys add the 2-byte `KeyHeader`.

| `SuiteID` | Constructor | Stage 0 | Stage 1 | Stage 2 | AEAD (HS / TR tag) | Raw static PK | Notes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `0x0011` | `cascade.FIPS()` | `P-521` (133B) | `ML-KEM-1024` | none | `AES-256-GCM` (48B CTX / 16B) | 1701B | FIPS-delegated; no CPace PAKE (PSK >= 32B) |
| `0x0012` | `suites.CascadeHybridAES()` | `decaf448` (56B) | `ML-KEM-1024` | none | `AES-256-GCM` (48B CTX / 16B) | 1624B | Hybrid FIPS; CPace-448 PAKE |
| `0x0021` | `cascade.Default()` | `decaf448` (56B) | `ML-KEM-1024` | none | `AEGIS-256-CMT` (32B / 32B) | 1624B | Default; CPace-448 PAKE, per-record `CMT-4` |
| `0x0022` | `suites.CascadeNonNIST()` | `decaf448` (56B) | `sntrup1277` | none | `AEGIS-256-CMT` (32B / 32B) | 2123B | Non-NIST lattice + CPace-448 + `CMT-4` |
| `0x0031` | `suites.CascadeConservative()` | `decaf448` (56B) | `ML-KEM-1024` | `HQC-5` | `AEGIS-256-CMT` (32B / 32B) | 8861B | 3-stage Cat 5; CPace-448 + `CMT-4` |
| `0x0032` | `suites.CascadeConservativeNonNIST()` | `decaf448` (56B) | `sntrup1277` | `HQC-5` | `AEGIS-256-CMT` (32B / 32B) | 9360B | 3-stage non-NIST + `HQC-5` + `CMT-4` |

During handshakes, `0x0011` and `0x0012` wrap AES-256-GCM with the 32-byte SHA-512/256 CTX commitment tag defined in [wire-spec.md](wire-spec.md) under domain `"gosuda.pqc.ctx.cascade.hs.v2"` (12-byte IV, 48-byte total tag). That gives handshake transcripts key and context commitment. Once transport starts, `0x0011` and `0x0012` switch to raw 16-byte AES-256-GCM tags, while `0x0021..0x0032` run `AEGIS-256-CMT` (32-byte IV, 32-byte tag) for both handshake and transport.

## Wire framing

All multi-byte integers are unsigned big-endian. `u16(x)`, `u32(x)`, and `u64(x)` encode 2, 4, or 8 big-endian bytes, `lp8(s)` is `u8(len(s)) || s`, `lp16(b)` is `u16(len(b)) || b`, and `lp64(b)` is `u64(len(b)) || b`.

### Static keys

Static identities use the v2 2-byte `KeyHeader` from [wire-spec.md](wire-spec.md) with Byte 1 set to the low byte of `SuiteID` (`0x11..0x32`):

- Private static identity (`KeyKindCascadeStaticSK = 0x9`, byte 0 = `0x29`): `KeyHeader(2B) || masterSeed(32B)` (34 bytes).
- Public static key (`KeyKindCascadeStaticPK = 0x8`, byte 0 = `0x28`): `KeyHeader(2B) || pk_0 || pk_1 [|| pk_2]`.

Stage keys derive deterministically from `masterSeed` via:

```
SHAKE256("cascade.v2.id" || lp8(stageLabel) || u16(suiteID) || masterSeed(32B) || u32(counter))
```

Stage 0 uses `stageLabel = "s0"` with rejection sampling (`counter = 0..1023`): 112-byte wide reduction for `decaf448`, or a 66-byte candidate with `cand[0] &= 0x01` for `P-521`. PQ stages use `"kem1"` and `"kem2"` with `counter = 0` and output length `KEM.SeedSize()` (64B for `ML-KEM-1024`, 32B for `sntrup1277` and `HQC-5`).

### Handshake flights

Flight 1 begins with a v2 2-byte `StartHeader`: Byte 0 is `0x20` for `ModeXX` (Go `PatternXX`) or `0x21` for `ModeIK` (Go `PatternIK`), and Byte 1 is the low byte of `SuiteID`. Flights 2, 3, and 4 have no outer header prefix; the underlying transport (UDP datagrams or `netconn`'s length prefix) frames each flight. `NewServer` dispatches `PatternXX` vs `PatternIK` automatically from Flight 1's mode nibble.

Ephemeral keys `ek_I` and `ct_eI` travel in the clear in `ModeXX` Flights 1-2 (as does `ct_eI` in `ModeIK` Flight 2), while static identities (`rs`, `is`), `PSKHint`, and static PQ ciphertexts (`ct_sR`, `ct_sI`) are always encrypted. In 3-stage suites (`0x0031`, `0x0032`), `ek_I`, `ct_eI`, `ct_sR`, and `ct_sI` concatenate both PQ stages in order (`stage1 || stage2`) everywhere except `ModeIK` Flight 1, where Stage 2 is encrypted inside Stage 1's envelope.

### Stateless UDP cookie guard

`cascade/cookie` adds a WireGuard-style stateless reachability check before the server runs any DH or PQ KEM work. `CookieGuard` requires `len(F1) >= 64` (`MinF1Size`) so every 49-byte challenge is strictly smaller than the packet that triggered it and can't be abused for UDP reflection.

Three 1-byte-prefixed envelopes wrap Flight 1:

- `0x01` Initial: `0x01 || F1`
- `0x03` Challenge (49 bytes): `0x03 || u64(bucket) || SHA-512(F1)[0:8] || cookie(32B)`
- `0x02` Retry: `0x02 || u64(bucket) || mac2(16B) || F1`

Both MACs use `HMAC-SHA-512` under a rotating 32-byte server key:

```
cookie = HMAC-SHA-512(key, "cascade.v2.cookie" || u64(bucket) || u8(addrLen) || unmappedIP || u16(port) || SHA-512(F1))[0:32]
mac2   = HMAC-SHA-512(cookie, "cascade.v2.mac2" || u64(bucket) || F1)[0:16]
```

`addrLen` is `4` for IPv4 and `16` for IPv6. Calling `CookieGuard.Rotate()` keeps the previous key and its bounded `SHA-512(F1)` replay set (`DefaultReplayCapacity = 4096`) active for one rotation window so retries already in flight still pass. `Unwrap` checks `mac2` in constant time and inserts `SHA-512(F1)` into the replay filter only after authentication succeeds.

### Datagram packets and header masking

In datagram mode, every packet has a 9-byte header followed by ciphertext and tag:

```
Header(9B) || AEAD.Seal(segKey, nonce, u8(FrameType) || payload, datagramAAD)
```

`Header(9B)` encodes `Byte 0 = (epoch & 0x03) << 6` (bits `5..0` must be `0`) followed by `u64(seq)`. `datagramAAD` is `u32(epoch) || plainHdr(9B) || lp64(userAAD)`.

With `Config.HeaderMask` enabled, the sender XORs `Header(9B)` with 9 bytes of `AES-256-CTR` keystream under directional `k_hp`, taking the last 16 bytes of `ciphertext || tag` as the CTR IV. On the wire, masked datagrams look indistinguishable from uniform random bytes. Receivers unmask candidate headers for each active epoch before checking reserved bits, epoch tags, and the replay window.

Encrypted inner `FrameType` values:

| Value | Name | Scope |
| --- | --- | --- |
| `0x01` | `Data` | Application payload (datagram and stream) |
| `0x02` | `AppControl` | Upper-layer control metadata (datagram only) |
| `0x03` | `Rekey` | Empty-payload segment jump (stream only) |
| `0x04` | `KEMRatchetInit` | Bilateral PQ ratchet initiation (datagram only) |
| `0x05` | `KEMRatchetResp` | Bilateral PQ ratchet response (datagram only) |
| `0x06` | `Close` | Empty-payload graceful close (datagram and stream) |
| `0x07` | `Padding` | Discarded padding bytes (datagram and stream) |

Datagram payloads are capped at 64 KiB on `0x0011` and `0x0012`, and at 1 MiB on `0x0021..0x0032`.

### Stream mode and `netconn`

A `Session` starts unbound and locks permanently into either datagram mode or OAE2 stream mode on its first transport call. Calling stream methods on a datagram session (or vice versa) returns `pqc.ErrInvalidInput`.

Stream frames drop the 9-byte datagram header and use a 4-byte length prefix instead:

```
u32(CiphertextLen) || AEAD.Seal(segKey, nonce, u8(FrameType) || payload, streamAAD)
```

`streamAAD` is `u32(0) || u64(seq) || lp64(userAAD)`. Streams accept only `Data`, `Rekey`, `Close`, and `Padding`. `StreamReader` rejects runs of more than 64 consecutive control frames, maps `FrameClose` to `io.EOF`, and returns `pqc.ErrTruncatedStream` if the underlying reader hits EOF without `FrameClose`. Chunk and max-frame sizes run from 1 KiB to 1 MiB on AEGIS suites and are capped at 64 KiB on AES-256-GCM suites (default 64 KiB).

`cascade/netconn` wraps a `net.Conn` with the handshake and a full-duplex stream session. Handshake flights are framed as `u32(FlightLen) || FlightBytes`, rejecting zero-length or `> 64 KiB` frames before allocating and rejecting non-empty handshake app payloads. After `Handshake.Finish()`, `netconn.Conn` attaches a `StreamWriter` and `StreamReader` with nil stream AAD. `Close()` sends a best-effort `FrameClose` with a 2-second write deadline when no `Write` is in flight, then closes the underlying connection and wipes all keys.

## Handshake key schedule and patterns

### Transcript primitives

Handshakes maintain a 64-byte chaining key `ck` and 64-byte transcript hash `h`:

```
h_0  = SHA-512("cascade.v2.h0" || StartHeader(2B) || lp64(context) [|| rs_raw if IK])
ck_0 = HKDF-Extract(salt = "cascade.v2.ck0", ikm = h_0)

mixHash(label, data):   h  = SHA-512("cascade.v2.h" || lp8(label) || h || lp64(data))
mixKey(ikm):            ck = HKDF-Extract(salt = ck, ikm = ikm)
mixDH(raw):             mixKey(SHA-512(raw))
deriveKeyIV(label, L):  HKDF-Expand(ck, "cascade.v2.k" || lp8(label) || h, 32 + L)
confirmTag(role):       HKDF-Expand(ck, "cascade.v2.confirm" || lp8(role) || h, 32)
```

`Config.Context` is capped at 255 bytes. Every handshake AEAD encryption passes the current 64-byte `h` as AAD. Notice the distinction between `mixKey` and `mixDH`: raw classical DH outputs (`DH(e_I, e_R)`, `DH(e_I, rs_0)`, `DH(is_0, e_R)`) go through `mixDH`, while `ISK`, PQ KEM shared secrets, and `kSym` go straight into `mixKey`.

### PSK derivation and CPace-448 PAKE

Both PSK and non-PSK handshakes run the same PSK schedule. When no PSK is configured, `pskBytes` is 32 zero bytes and `modeStr` is `"NOPSK"`; otherwise `modeStr` is `"PSK"`.

```
prk   = HKDF-Extract(salt = "cascade.v2.psk.salt", ikm = pskBytes)
kPake = HKDF-Expand(prk, "cascade.v2.cpace", 64)
kSym  = HKDF-Expand(prk, "cascade.v2.sym", 64)
```

On Decaf448 suites (`0x0012..0x0032`), Stage 0 runs `CPACE-DECAF448-SHAKE256` (`draft-irtf-cfrg-cpace-18` over RFC 9496 `decaf448`). Both peers form `sid = StartHeader(2B) || lp64(context)` and derive the password-bound generator `G = decaf448.DeriveGenerator(kPake, "cascade.v2.cpace.ci", sid)`. The Initiator sends `Y_I = x_I * G` in Flight 1, the Responder sends `Y_R = x_R * G` in Flight 2, and both compute `Z = x_I * Y_R = x_R * Y_I` (rejecting identity and non-canonical encodings). The 64-byte intermediate key uses LEB128-prefixed `lv(...)` encoding:

```
ISK = SHAKE256(lv("CPaceDecaf448_ISK") || lv(sid) || lv(Z) || lv(Y_I) || lv("cascade.v2.cpace.ad") || lv(Y_R) || lv("cascade.v2.cpace.ad"))[0:64]
```

We defer PSK verification until Flight 2, after both `ISK` (or `DH(e_I, e_R)` on `0x0011`) and the ephemeral PQ shared secrets `ss_e` enter `ck` along with `kSym`. Because an attacker can't verify a password guess without completing the online CPace exchange, weak PSKs stay safe against offline dictionary attacks even under an active MITM. FIPS suite `0x0011` (`P-521`) doesn't run CPace and rejects any PSK shorter than 32 bytes.

### `ModeXX` (2-RTT, 4 flights)

Used when the client doesn't know the server's static key (`Config.RemoteStatic == nil`).

1. Flight 1 (I -> R, no app payload): `StartHeader(2B) || pub0 || ek_I`, where `pub0` is `Y_I` (CPace) or `e_I` (P-521). `mixHash("xx.f1", flight1)`.
2. Flight 2 (R -> I, no app payload): `pub0 || ct_eI || AEAD("xx.f2", [e_R if CPace ||] rs || confirmTag("r1"))`. Here `pub0` is `Y_R` (CPace) or `e_R` (P-521). Both peers run `mixHash("xx.f2a", pub0 || ct_eI)`, `mixHash("mode", modeStr)`, then `mixKey(ISK)` on CPace suites or `mixDH(DH(e_I, e_R))` on `0x0011`, followed by `mixKey(ss_e)` for each PQ stage and `mixKey(kSym)`. On CPace suites, R's basepoint ephemeral `e_R` travels inside the encrypted F2 payload. After sealing or opening F2, both peers run `mixHash("xx.f2c", f2CT)` and the client destroys its ephemeral PQ private keys.
3. Flight 3 (I -> R, optional `appPayload` in `Block3B`): `Block3A || Block3B`.
   - `Block3A = AEAD("xx.f3a", [e_I if CPace ||] ct_sR)`.
   - On the Responder, `Block3A` acts as an authentication gate before static PQ decapsulation. The Responder decrypts `Block3A` first and touches its static PQ keys only if `Block3A` authenticates. Up to 3 bad `Block3A` messages fail without mutating state before the handshake permanently aborts and wipes secrets.
   - Once `Block3A` passes, both sides run `mixHash("xx.f3a", Block3A)`, `mixDH(DH(e_I, rs_0))`, `mixDH(DH(e_I, e_R))` (CPace only), and `mixKey(ss_sR)` per PQ stage.
   - `Block3B = AEAD("xx.f3b", is || confirmTag("i1") || appPayload)`, followed by `mixHash("xx.f3b", Block3B)`.
4. Flight 4 (R -> I, no app payload): `AEAD("xx.f4", ct_sI || confirmTag("r2"))`. Both sides run `mixHash("xx.f4", flight4)`, `mixDH(DH(is_0, e_R))`, `mixKey(ss_sI)` per PQ stage, and `splitTransportKeys()`.

### `ModeIK` (1-RTT, 2 flights)

Used when `Config.RemoteStatic` is known up front or when resuming a session with `NextPSK`. We don't allow 0-RTT application payloads in Flight 1; the Responder can send an optional application payload in Flight 2.

1. Flight 1 (I -> R, no app payload): `prefix || OuterCT`, where `prefix = StartHeader(2B) || [Y_I(56B) if CPace ||] e_I`.
   - Both sides run `mixHash("ik.f1a", prefix)` and `mixDH(DH(e_I, rs_0))`.
   - `OuterCT` (`"ik.f1o"`) encrypts `ek_I || ct_sR1 || InnerEnc`. Both run `mixHash("ik.f1b", ek_I || ct_sR1)` and `mixKey(ss_sR1)`.
   - On 2-stage suites, `InnerEnc` (`"ik.f1i"`) encrypts `is || lp16(pskHint)` (`len(pskHint) <= 1024`).
   - On 3-stage suites (`0x0031`, `0x0032`), `InnerEnc` (`"ik.f1s1"`) encrypts `ct_sR2 || InnerDeep`, running `mixHash("ik.f1b2", ct_sR2)` and `mixKey(ss_sR2)`, and `InnerDeep` (`"ik.f1i"`) encrypts `is || lp16(pskHint)`.
   - Both run `mixHash("ik.f1c", OuterCT)`.
   - If the server configured `Config.PSKResolver`, it invokes the callback outside the handshake mutex after decrypting `is` and `pskHint`. Returning `cascade.ErrPSKNotFound` (or an empty PSK when `RequirePSK` is set) makes the server substitute a fresh random 32-byte dummy PSK and continue to Flight 2 instead of aborting early, hiding whether the hint existed.
2. Flight 2 (R -> I, optional `appPayload`): `[Y_R(56B) if CPace ||] e_R || ct_eI || OuterCT`.
   - Both run `mixHash("ik.f2a", prefix)` and `mixHash("mode", modeStr)`.
   - Key mixing runs in order: `mixKey(ISK)` (CPace only), `mixDH(DH(e_I, e_R))`, `mixDH(DH(is_0, e_R))`, `mixKey(ss_e)` per PQ stage, and `mixKey(kSym)`.
   - `OuterCT` (`"ik.f2pre"`) encrypts `ct_sI || InnerCT`. After `mixKey(ss_sI)` per PQ stage and `mixHash("ik.f2s", ct_sI)`, `InnerCT` (`"ik.f2post"`) encrypts `confirmTag("r1") || appPayload`.
   - Both run `mixHash("ik.f2c", OuterCT)` and `splitTransportKeys()`.

### Session split and stateless resumption tickets

`splitTransportKeys()` expands seven values from `(ck, h)`:

| Output | Length | HKDF-Expand info prefix | Purpose |
| --- | --- | --- | --- |
| `c_i2r`, `c_r2i` | 64B each | `"cascade.v2.tr.i2r"`, `"cascade.v2.tr.r2i"` | Epoch-0 directional segment chains |
| `k_hp_i2r`, `k_hp_r2i` | 32B each | `"cascade.v2.hp.i2r"`, `"cascade.v2.hp.r2i"` | Directional AES-256 header-masking keys |
| `r_root` | 64B | `"cascade.v2.ratchet.0"` | Bilateral PQ KEM ratchet root |
| `nextPSK` | 32B | `"cascade.v2.psk.next"` | Resumption PSK returned by `Session.NextPSK()` |
| `nextPSKID` | 8B | `"cascade.v2.psk.id"` | 8-byte resumption identifier returned with `nextPSK` |

At `Finish()`, the Responder has only implicit confirmation of the Initiator's static key, so `Session.NextPSK()` (and `netconn.Conn.NextPSK()`) returns `cascade.ErrNotConfirmed` on the Responder until `PeerConfirmed()` flips to `true` on the first authenticated inbound transport frame.

Servers can resume sessions statelessly by sealing `nextPSK` into a `PSKHint` ticket bound to the client's serialized static public key with `secretbox.FIPS()`. The resulting ticket is 106 bytes, well under the 1024-byte `PSKHint` cap. Mapping decryption failures to `cascade.ErrPSKNotFound` keeps tampered tickets on the dummy-PSK path:

```go
ticketKey, _ := secretbox.FIPS().GenerateKey()
ticket, _ := ticketKey.Seal(nextPSK[:], peerPubRaw)

resolver := func(r *cascade.StaticPublicKey, hint []byte) ([]byte, error) {
	pub, _ := r.MarshalBinary()
	if psk, err := ticketKey.Open(hint, pub); err == nil {
		return psk, nil
	}
	return nil, cascade.ErrPSKNotFound
}
```

## Transport rekeying, anti-replay, and KEM ratcheting

### Segment chain and stream rekeying

Each directional epoch chain derives per-segment keys every `2^18` packets (`seg = seq / 262144`, `localSeq = seq % 262144`):

```
segKey(32B)    = HKDF-Expand(chain, "cascade.v2.seg.k"   || u64(seg), 32)
baseIV(ivLen)  = HKDF-Expand(chain, "cascade.v2.seg.iv"  || u64(seg), ivLen)
nextChain(64B) = HKDF-Expand(chain, "cascade.v2.seg.nxt" || u64(seg), 64)
```

Each packet XORs `u64(localSeq)` into the trailing 8 bytes of `baseIV` (`ivLen = 12` for AES-256-GCM, `32` for AEGIS-256-CMT). Crossing a `2^18`-packet boundary advances the segment automatically. On datagram receivers, the previous segment stays alive for `replayWindow` authenticated packets to tolerate reordering, and `seg + 1` is computed as a read-only lookahead until an authenticated packet promotes it.

In stream mode, `StreamWriter.Rekey()` sends an empty `FrameRekey` (`0x03`) that immediately steps the directional segment chain forward and jumps `seq` to `(seg + 1) * 2^18`. Repeated `Rekey()` calls without data in between are a no-op on the writer, and consecutive `FrameRekey` frames on the wire are rejected by the reader.

### Anti-replay window

Datagram receivers keep a constant-memory 128-packet sliding replay bitmap per epoch (configurable via `Config.ReplayWindow` up to `MaxReplayWindow = 128`, defaulting to `128`). Header checks, segment bounds, and replay lookups run before AEAD decryption, and the sequence number is marked in the bitmap only after authentication succeeds.

### Bilateral KEM ratcheting

In datagram mode, either peer can heal both traffic directions after state compromise by running a fresh classical + PQ exchange across all stages:

1. The initiator calls `Session.AppendKEMRatchetInit(dst, aad)`, sending `FrameKEMRatchetInit` (`0x04`) with payload `u32(ratchetID) || E_r || ek_r` (fresh Stage 0 classical key plus fresh ephemeral PQ keys).
2. If both peers initiate at the same time, the peer whose raw static public key is lexicographically smaller wins (with the handshake Initiator winning if equal). The winner ignores the peer's init as `EventPadding`. The loser discards its outbound init state and accepts `EventKEMRatchetInit`.
3. The responder calls `Session.AppendKEMRatchetResp(dst, ev.RatchetInit, aad)`, sending `FrameKEMRatchetResp` (`0x05`) with payload `u32(ratchetID) || u32(newEpoch) || E_r2 || ct_r || confirmTag(32B)`.

Both peers fold the ratchet outputs into `r_root`:

```
h_r        = SHA-512("cascade.v2.ratchet.h" || u32(ratchetID) || u32(newEpoch) || E_r || ek_r || E_r2 || ct_r)
rk         = HKDF-Extract(salt = r_root, ikm = SHA-512(dhRaw))
rk         = HKDF-Extract(salt = rk, ikm = ss_i)          // once per PQ stage
confirmTag = SHA-512/256("cascade.v2.ratchet.confirm" || rk || h_r)
```

Expanding `(rk, h_r)` with `"cascade.v2.r.c.i2r"`, `"cascade.v2.r.c.r2i"`, `"cascade.v2.r.hp.i2r"`, `"cascade.v2.r.hp.r2i"`, and `"cascade.v2.r.root"` yields the new directional chains, header-masking keys, and next `r_root`.

Epoch promotion is staged so packets reordered across the boundary aren't dropped. After sending `FrameKEMRatchetResp`, the responder installs the new epoch as a pending receive slot while keeping its current send epoch. When the initiator verifies `FrameKEMRatchetResp`, it switches its send epoch immediately and installs the new epoch as its pending receive slot. Once the responder authenticates the initiator's first packet under `newEpoch`, it promotes the pending slot to current, switches its own send epoch to `newEpoch`, and keeps the old epoch alive for `2 * replayWindow` authenticated packets before wiping it.

## Formal verification

Key-schedule constants, transcript helpers, and formal models are generated together from [cascade_pqs.yml](../spec/protocol/cascade_pqs.yml).

In `verify/proverif/generated/`, 13 ProVerif `.pv` models (49 queries, out of 37 generated `.pv` models / 112 queries across the module) verify `CascadePQS v2`:

- `ModeXX` secrecy, forward secrecy, and mutual authentication under normal assumptions, CRQC Stage-0 compromise, Stage-1 PQ compromise, and 3-stage Stage-0+PQ1 compromise (`cascade_v2_xx_normal_fs`, `cascade_v2_xx_crqc_stage0`, `cascade_v2_xx_pq1_broken`, `cascade_v2_3stage`).
- `ModeXX` Block3A gating before static PQ decapsulation (`cascade_v2_xx_auth_before_decaps`).
- `ModeIK` secrecy, forward secrecy, KCI, and CRQC Stage-0 compromise (`cascade_v2_ik_normal_fs`, `cascade_v2_ik_crqc_stage0`).
- Weak-PSK offline dictionary resistance under passive and active attackers (`cascade_v2_xx_weakpsk`, `cascade_v2_xx_weakpsk_active`, `cascade_v2_ik_weakpsk`).
- Downgrade resistance (`cascade_v2_downgrade`), `ModeXX` to `ModeIK` resumption (`cascade_v2_xx_to_ik_resume`), and 2-epoch PCS KEM ratcheting (`cascade_v2_pcs_2epoch`).

Computational proofs in `verify/cryptoverif/generated/` cover 5 CryptoVerif `.ocv` models (30 proved queries total): classical and post-quantum soundness for `ModeXX` (`cascade_v2_xx_classical_sound.ocv`, `cascade_v2_xx_pq_sound.ocv`), classical and post-quantum soundness with KCI and FS for `ModeIK` (`cascade_v2_ik_classical_sound.ocv`, `cascade_v2_ik_pq_sound.ocv`), and independent `k_hp` header-masking `IND-CPA` and `INT-CTXT` across `KEMRatchet` epoch rotation (`cascade_v2_header_mask.ocv`).
