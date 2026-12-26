# CascadePQS Protocol Specification (`gosuda.org/pqc/exp/cascade`, Experimental `v0`)

CascadePQS is an experimental interactive post-quantum session protocol built on RFC 9370-style full serial cascaded KEM envelopes, single-pass CMT-4 AEAD transport framing, unilateral symmetric rekeying, and cascaded post-compromise KEM ratcheting. It replaces the retired parallel-hybrid session prototype and remains permanently in `gosuda.org/pqc/exp` (`v0`) without wire stability promises.

## Suite profiles and custom 3-stage composition

The package ships two 2-stage suites and a constructor for custom 3-stage Category 5 suites:

- `SuiteX448MLKEM1024AEGIS256()` (`0xE101`, default): Stage 0 `X448`, Stage 1 `ML-KEM-1024`, `AEGIS-256-CMT` (32-byte nonce, 32-byte tag, 62-byte frame overhead).
- `SuiteP384MLKEM1024AES256GCM()` (`0xE102`): Stage 0 `P-384`, Stage 1 `ML-KEM-1024`, `AES-256-GCM-CTX` (12-byte nonce, 48-byte tag, 78-byte frame overhead).
- `NewThreeStageSuite(id, outer, stage2)` (`0xE800..0xEFFF`): composes an optional Stage 2 PQ KEM (such as `HQC-5` from `gosuda.org/pqc/conservative/kem/hqc`) inside either 2-stage outer suite.

## Wire formats

All integers are unsigned big-endian.

Static keys use an 8-byte `"GPCS"` header:

```text
"GPCS"(4B) || Version(0x01) || Kind(0x01=PrivateSeed, 0x02=PublicKey) || SuiteID(2B BE)
```

Private static keys serialize uniformly as 40 bytes (`8B header || 32B masterSeed`). Public static keys serialize as `8B header || pk_0 || pk_1 [|| pk_2]`.

Handshake flights begin with a 10-byte `"GPCP"` header:

```text
"GPCP"(4B) || Version(0x01) || Pattern(0x01=C-IK, 0x02=C-XX) || SuiteID(2B BE) || Flight(1B) || Flags(1B=0)
```

Transport frames begin with a 30-byte `"GPCT"` header authenticated as AEAD AAD:

```text
"GPCT"(4B) || Version(0x01) || SuiteID(2B BE) || FrameType(1B) || Epoch(4B BE) ||
Seq(8B BE) || Flags(2B=0) || RatchetID(4B BE) || CiphertextLen(4B BE)
```

Transport frame types are `0x01` (Data), `0x02` (SymRekey), `0x03` (KEMRatchetInit), and `0x04` (KEMRatchetResp).

## Handshake patterns and security guarantees

Key schedule constants and transcript mixing functions are generated directly from `spec/protocol/cascade_pqs.yml` alongside 10 ProVerif models in `verify/proverif/` (covering both 2-stage and 3-stage `C-IK` and `C-XX` handshakes and KEM ratcheting).

### `PatternCIK` (`0x01`, 1-RTT, 2 flights)

Use `C-IK` when the Initiator already knows the Responder's static public key `rs`.

Flight 1 sends the Initiator's ephemeral classical key `ie_0`, encrypts the Initiator's ephemeral PQ public key(s) and static public key `is` under cascaded `DH(ie_0, rs_0)` followed by `Encap(rs_1 [, rs_2])`, and encrypts optional 0-RTT `payload_1` under classical `DH(is_0, rs_0)` (single payload pass). Because the Responder has not yet encapsulated to `is_1`, Flight 1 `payload_1` has classical authentication only and is replayable if the Responder does not deduplicate Flight 1 messages.

Flight 2 sends the Responder's ephemeral classical key `re_0` and encrypts cascaded encapsulations to both the Initiator's ephemeral PQ key(s) and static PQ key(s) `is_1 [, is_2]`, completing full PQ Responder authentication, forward secrecy, and implicit PQ Initiator authentication. Explicit PQ confirmation of the Initiator happens when the Responder decrypts the Initiator's first transport frame.

### `PatternCXX` (`0x02`, 2-RTT, 4 flights)

Use `C-XX` when neither peer knows the other's static key up front.

Flight 1 carries the Initiator's ephemeral public keys (`ie_0 || ie_1 [|| ie_2]`). Flight 2 establishes ephemeral classical + PQ secrecy and encrypts the Responder's static public key `rs` (passive-only Responder identity hiding; an active MITM can complete Flight 2 and observe `rs`). Flight 3 encrypts the Initiator's static key `is` and cascaded encapsulations to `rs_1 [, rs_2]`, hiding `is` from active attackers. Flight 4 completes cascaded encapsulations to `is_1 [, is_2]`, establishing full mutual PQ authentication and forward secrecy before transport begins.

## Transport, anti-replay, and ratcheting

Per-frame nonces are derived via `SHAKE256("gosuda.org/pqc/cascadepqs/nonce/v1" || dir || dirKey || epoch_be4 || seq_be8)` so reusing a key with distinct `(dir, epoch, seq)` never repeats a nonce.

Inbound transport maintains a constant-memory 128-packet sliding anti-replay bitmap (`[2]uint64`). Sequence numbers are checked against the window before calling AEAD open and marked in the bitmap only after authentication succeeds.

- `SymRekey` rotates the sender's outbound directional key unilaterally (`epoch` unchanged, `SymRekey` frame tells the peer to advance its inbound key).
- `InitiateKEMRatchet`, `RespondKEMRatchet`, and `FinalizeKEMRatchet` run a fresh cascaded KEM exchange across all suite stages (`Stage 0 -> Stage 1 [-> Stage 2]`) to re-establish post-compromise security (PCS) for both directions at `epoch + 1, seq = 0`.
