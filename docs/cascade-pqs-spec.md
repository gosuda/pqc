# CascadePQS Protocol Specification (Experimental `v0`, `gosuda.org/pqc/exp/cascade`)

CascadePQS is an experimental interactive post-quantum session protocol built on RFC 9370-style full serial cascaded KEM envelopes, single-pass CMT-4 AEAD transport framing, unilateral symmetric rekeying, and cascaded post-compromise KEM ratcheting.

## 1. Suite Profiles and Custom 3-Stage Composition

- `SuiteX448MLKEM1024AEGIS256()` (`0xE101`, default): Stage 0 `X448`, Stage 1 `ML-KEM-1024`, `AEGIS-256-CMT` (32B nonce, 32B tag, 62B frame overhead).
- `SuiteP384MLKEM1024AES256GCM()` (`0xE102`): Stage 0 `P-384`, Stage 1 `ML-KEM-1024`, `AES-256-GCM-CTX` (12B nonce, 48B tag, 78B frame overhead).
- `NewThreeStageSuite(id, outer, stage2)` (`0xE800..0xEFFF`): composes an optional Stage 2 PQ KEM (such as `HQC-5` from `gosuda.org/pqc/conservative/kem/hqc`) inside a 2-stage outer suite.

## 2. Wire Formats

- **Static Keys (`"GPCS"`, 8B header)**: `"GPCS" || ver(0x01) || kind(0x01=PrivateSeed, 0x02=PublicKey) || suiteID(2B BE)`. Private keys are uniformly 40 bytes (`8B header || 32B masterSeed`); public keys carry `pk_0 || pk_1 [|| pk_2]`.
- **Handshake Flight Header (`"GPCP"`, 10B)**: `"GPCP" || ver(0x01) || pattern(0x01=C-IK, 0x02=C-XX) || suiteID(2B BE) || flight(1B) || flags(1B=0)`.
- **Transport Frame Header (`"GPCT"`, 30B)**: `"GPCT" || ver(0x01) || suiteID(2B BE) || frameType(1B) || epoch(4B BE) || seq(8B BE) || flags(2B=0) || ratchetID(4B BE) || ctLen(4B BE)`.

## 3. Handshake Patterns and Security Guarantees

- **`PatternCIK` (`0x01`, 1-RTT, 2 flights)**: Known Responder static key `rs`. Flight 1 encrypts Initiator ephemeral PQ keys and static identity under cascaded `DH(ie_0, rs_0)` and `Encap(rs_1 [, rs_2])`, then authenticates trailing `payload_1` under classical `DH(is_0, rs_0)` (Option A, 1x payload pass; 0-RTT Flight 1 payload has classical authentication only, while implicit PQ Initiator auth completes at Flight 2 and explicit PQ confirmation occurs on Initiator's first transport frame).
- **`PatternCXX` (`0x02`, 2-RTT, 4 flights)**: Unknown static keys; provides full pure-KEM post-quantum mutual authentication and passive-only Responder identity hiding in Flight 2.

## 4. Transport, Replay Protection, and Ratcheting

- Nonces are derived per `(dir, dirKey, epoch, seq)` via `SHAKE256("gosuda.org/pqc/cascadepqs/nonce/v1" || ...)`.
- Inbound transport enforces a constant-memory 128-packet sliding anti-replay window (`[2]uint64`) checked before AEAD decryption and marked only after authentication succeeds.
- `SymRekey` rotates the sender's outbound directional key unilaterally; `InitiateKEMRatchet` / `RespondKEMRatchet` / `FinalizeKEMRatchet` execute a fresh cascaded KEM exchange across all suite stages to re-establish post-compromise security (PCS) for both directions at `epoch + 1, seq = 0`.
