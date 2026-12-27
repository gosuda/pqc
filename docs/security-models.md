# Security Models

## Raw KEMs only encapsulate fresh randomness

`Encapsulate` in `kem/*` and `conservative/kem/*` samples uniform randomness internally and returns `(sharedKey, ciphertext)`. We deliberately don't expose an encryption API over the underlying PKE.

The reason comes down to two properties of the Fujisaki-Okamoto (FO) transform. First, FO derives encryption coins deterministically from the encapsulated message `m`. Passing low-entropy application bytes into `m` lets anyone with the public key test guesses offline against the ciphertext. Second, letting untrusted callers query a raw PKE decryption oracle makes failure-boosting practical on schemes with non-zero decryption failure rates (`DFR`) like ML-KEM, FrodoKEM, and HQC.

Raw `Decapsulate` is unauthenticated as well. Every FO KEM in this repo uses implicit rejection (`FO_not-perp`): a tampered ciphertext returns a deterministic fallback secret derived from the secret key and ciphertext rather than an error, with no integrity check and no AAD binding. If you need to encrypt application payloads to a public key, reach for `sealbox`, `authbox`, `authbox/psk`, or `hpke` instead.

## Serial cascades instead of parallel hybrids

Older hybrid formats concatenate the classical share and the post-quantum ciphertext in plaintext on the wire. That leaks which PQ scheme is in use to passive observers and lets unauthenticated packets reach PQ decapsulation directly.

`sealbox`, `authbox`, `authbox/psk`, and `exp/cascade` chain their key exchanges serially inside one DEM envelope, following the RFC 9370 chaining pattern:

1. Stage 0 runs a classical exchange (`X448`, `P-384`, or `P-521`), absorbs it into `ck_0` and transcript hash `h_0`, and derives `(ck_1, k_0, n_0)`.
2. Stage 0 encrypts the Stage 1 PQ ciphertext under `(k_0, n_0)`.
3. In 3-stage Category 5 suites (`X448 -> ML-KEM-1024 -> HQC-5` and `X448 -> sntrup1013 -> HQC-5`), Stage 1 folds its secret and ciphertext into `ck_1` to derive `(ck_2, k_1, n_1)` and encrypts Stage 2.
4. The application payload is encrypted once at the end under the final DEM key, keeping the envelope to one round trip and one pass over the plaintext.

Without a PSK (`sealbox` and `authbox`), Stage 0 encryption only hides the PQ ciphertext from passive observers. Anyone who has the recipient's public key can still form a valid Stage 0 header and trigger PQ decapsulation. Adding a 32-byte PSK in `authbox/psk` changes that: `DomainCK0PSK` mixes the PSK into `ck_0` before Stage 0 runs, so a forged packet fails the Stage 0 AEAD tag and gets dropped before any PQ code touches it.

If a quantum attacker breaks Stage 0 completely, Stage 1 (and Stage 2 in 3-stage suites) still holds because each stage feeds its own fresh shared secret and ciphertext into the chaining key and transcript hash. Breaking confidentiality on `X448 -> ML-KEM-1024 -> HQC-5` requires breaking X448, module lattices, and quasi-cyclic codes simultaneously.

We dropped 256-bit curves (`X25519`, `P-256`, `Ed25519`) from the cascaded box defaults. They remain only in `kem/hybrid/xwing`, `kem/hybrid/mlkemecdh`, `sign/hybrid/mldsaed25519`, and `conservative/kem/openssh` where external wire formats require them.

## Security notions

For public-key encryption and KEMs we use the BDPR98 hierarchy (`IND-CCA2 <=> NM-CCA2 => NM-CCA1 => IND-CCA1 => IND-CPA`, with `NM-CCA1 => NM-CPA => IND-CPA` and `IND-CCA1` incomparable to `NM-CPA`). Symmetric boxes target `IND-CPA + INT-CTXT = IND-CCA3 => NM-CCA2`, so every IND-CCA2 KEM and IND-CCA3 box resists adaptive ciphertext malleability. `AES-256-GCM-SIV-CTX` additionally provides `MRAE`/`DAE` nonce-misuse resistance, and `secretbox`/`sealbox`/`authbox` AEADs target `CMT-4` key commitment. Raw RFC 9180 `hpke` over AES-GCM or ChaCha20-Poly1305 is not key-committing, and our ProVerif models assume AEAD `CMT-4` collision resistance rather than deriving it from block-cipher internals.

KEM binding follows Cremers-Dax-Medinger (`MAL-BIND-K-CT`, `MAL-BIND-K-PK`, `HON-BIND-K-CT`). Hybrid KEMs combining an explicit-reject curve with an implicit-reject PQ KEM have `mixed` rejection: invalid curve points error out immediately, while bad PQ ciphertexts fall back implicitly.

Stateless signatures target `SUF-CMA` and `BUFF`. Stateful LMS and XMSS trees provide bounded `q`-EUF-CMA.

Streaming writers and readers (`secretbox`, `sealbox`, `authbox`) implement `OAE2` using monotonic frame sequence numbers, a required `FrameFinal` terminator, and automatic epoch rekeying at `2^30` frames on 96-bit nonce AEADs.

`authbox` places the signature inside the DEM ciphertext over the cascaded transcript hash, `pkHash`, `senderVK`, and plaintext. That gives outsider `IND-CCA2`/`SUF-CMA` and insider `KCI`/`UKS`/surreptitious-forwarding resistance while hiding the signature from wire observers. Note that because the signature is still a real asymmetric signature once decrypted, a recipient who discloses the plaintext and inner signature can prove origin to a third party; `authbox/psk` is the deniable alternative.

## Algorithm and suite matrix

### Root module (`gosuda.org/pqc`)

| Package / Suite | Security notion | Rejection / Binding | Notes |
| --- | --- | --- | --- |
| `x448` | Classical CDH / DH (224-bit) | Explicit low-order all-zero rejection | Verified Goldilocks core, never delegates to stdlib |
| `ed448` | Classical SUF-CMA (RFC 8032, 224-bit) | Explicit, rejects 4-torsion and non-canonical encodings | Pure Ed448 and Ed448ph, cofactorless verification |
| `kem/mlkem` | IND-CCA2 / NM-CCA2 (QROM FO), DFR `2^-139`..`2^-174` | Implicit; MAL-BIND-K-CT, MAL-BIND-K-PK | Cleanroom core by default, stdlib on `fips140=on` |
| `kem/hybrid/xwing` | IND-CCA2 (ML-KEM-768 + X25519) | Mixed; MAL-BIND-K-CT | IETF HPKE interop |
| `kem/hybrid/mlkemecdh` | IND-CCA2 (ML-KEM-768/P-256, ML-KEM-1024/P-384) | Mixed; MAL-BIND-K-CT | IETF HPKE interop |
| `sign/mldsa` | SUF-CMA, BUFF | Explicit | Pure, `ExternalMu`, and HashML-DSA |
| `sign/slhdsa` | SUF-CMA, BUFF | Explicit | All 12 FIPS 205 SHA2 and SHAKE parameter sets |
| `sign/hybrid/mldsaed25519` | SUF-CMA, BUFF (RFC 10073) | Explicit, requires both signatures | Cofactorless Ed25519 verification |
| `sign/hybrid/mldsaed448` | SUF-CMA, BUFF (RFC 10073) | Explicit, requires both signatures | Default composite signer for `authbox` |
| `secretbox` (`AEGIS-256-CMT`) | IND-CCA3 / NM-CCA2, CMT-4 | Explicit | 256-bit key, 256-bit nonce, 256-bit tag |
| `secretbox` (`*-CTX`) | IND-CCA3 / NM-CCA2, CMT-4 | Explicit | 32B SHA3-256 CTX commitment (GCM-SIV adds MRAE/DAE) |
| `sealbox` | IND-CCA2 / NM-CCA2, CMT-4, STREAM OAE2 | Explicit outer, implicit PQ, explicit DEM | 2-stage `X448`/`P-384`/`P-521` -> `ML-KEM-1024`, ProVerif checked |
| `authbox` | Outsider & Insider IND-CCA2 + SUF-CMA, CMT-4, OAE2 | Explicit | Inside-bound `ML-DSA-87+Ed448`, ProVerif checked |
| `authbox/psk` | Deniable IND-CCA2 + INT-CTXT | Explicit (rejects before PQ on bad PSK) | Dual PSK mixing (`ck_0` and `ck_N`), ProVerif checked |
| `hpke` | RFC 9180bis IND-CCA2 (ModeBase, ModePSK) | Explicit | Non-committing AEADs, stdlib delegation on `fips140=on` |

### Conservative module (`gosuda.org/pqc/conservative`)

| Package / Suite | Security notion | Rejection / Binding | Notes |
| --- | --- | --- | --- |
| `conservative/kem/sntrup` | IND-CCA2 (DFR = 0) | Implicit; HON-BIND-K-CT | `sntrup761`, `1013`, `1277` |
| `conservative/kem/hqc` | IND-CCA2 (HQC v5.1, DFR `< 2^-128`..`< 2^-256`) | Implicit; MAL-BIND-K-CT | Provisional until FIPS 207 publishes |
| `conservative/kem/frodo` | IND-CCA2 (plain LWE, ISO/IEC 18033-2) | Implicit; MAL-BIND-K-CT | Unstructured lattice, frozen ISO wire format |
| `conservative/kem/mceliece` | IND-CCA2 (Goppa code, DFR = 0, ISO/IEC 18033-2) | Implicit; MAL-BIND-K-CT | 128-bit Freivalds PK/SK check on expanded load |
| `conservative/kem/openssh` | IND-CCA2 (OpenSSH wire compat) | Mixed; no MAL-BIND-K-CT | `SHA-512(ss_sntrup761 || ss_x25519)` per OpenSSH spec |
| `conservative/sign/stateful/lms` | `q`-EUF-CMA (SP 800-208 / RFC 8554) | Explicit | Leaf reuse breaks security completely, requires `StateStore` |
| `conservative/sign/stateful/xmss` | `q`-EUF-CMA (SP 800-208 / RFC 8391) | Explicit | Leaf reuse breaks security completely, requires `StateStore` |
| `conservative/suite` | IND-CCA2 / NM-CCA2, CMT-4 | Explicit | Provisional 3-stage `HQC-5` suites plus ISO-frozen 2/3-stage suites |

### Experimental module (`gosuda.org/pqc/exp`, permanently `v0`)

`exp/cascade` (`CascadePQS`) has ProVerif proofs for transport secrecy with forward secrecy, mutual authentication (Responder at handshake completion, Initiator on the first transport frame), and 2-epoch PCS via KEM ratcheting. Its wire format isn't frozen.

`exp/sign/{fndsa,faest,mayo,sdith,uov}` track FIPS 206 and NIST Round 3 signature candidates. They aren't constant-time and sit outside the L0-L3 proofs, `Binsec/Rel`, and `ctaudit objdump`.

## Compromise tables

### Cascaded boxes (`sealbox`, `authbox`, `authbox/psk`)

| What broke | Confidentiality | Integrity / Auth | Caveat |
| --- | --- | --- | --- |
| Stage 0 classical curve (CRQC) | Holds (Stage 1 [+ Stage 2]) | Holds (`authbox` PQ sig / `authbox/psk` PSK) | Passive wire hiding of Stage 1 ciphertext is lost in public-key modes (`authbox/psk` still hides Stage 1 under the PSK) |
| Stage 1 PQ KEM | Holds (Stage 0 [+ Stage 2]) | Holds | In 3-stage suites, Stage 2 still holds against a CRQC |
| Stage 2 PQ KEM (3-stage) | Holds (Stage 0 + Stage 1) | Holds | Degrades to 2-stage CRQC protection |
| Long-term `senderSK` (`authbox`) | Holds (ephemeral KEM keys) | Attacker can forge new messages | Rotate `senderSK` immediately |
| Long-term `recipSK` | Past ciphertexts exposed | `authbox` sender auth holds (KCI-resistant) | One-shot boxes lack FS; use `exp/cascade` if you need FS |
| `PSK` (`authbox/psk`) | Holds (Stage 0 + Stage 1) | Active Stage 0 gating and sender auth lost | Degrades to anonymous `sealbox` |

### CascadePQS (`exp/cascade`) per-flight guarantees

| Pattern and flight | Confidentiality | Sender authentication | Identity hiding |
| --- | --- | --- | --- |
| `C-IK` F1 (`payload_1`, 0-RTT) | Classical + PQ to known `rs` | Classical only (`DH(is_0, rs_0)`), replayable | Initiator static hidden from passive observers |
| `C-IK` F2 | Classical + PQ + FS | Full PQ Responder auth + implicit PQ Initiator auth | Both static keys encrypted after F1 |
| `C-IK` Transport | Full FS, 2-epoch PCS after `KEMRatchet` | Explicit mutual PQ auth on Initiator's first transport frame | Encrypted under transport keys |
| `C-XX` F1 | None | None | None |
| `C-XX` F2 | Ephemeral classical + PQ | None yet | Passive-only Responder hiding (active MITM learns `rs`) |
| `C-XX` F3 | Ephemeral + Responder static (classical + PQ) | None yet (Initiator proves possession of `is` after F4) | Initiator static hidden from active MITM |
| `C-XX` F4 | Full FS (classical + PQ) | Full PQ Responder auth + implicit PQ Initiator auth | Encrypted under F4 keys |
| `C-XX` Transport | Full FS, 2-epoch PCS after `KEMRatchet` | Explicit mutual PQ auth on Initiator's first transport frame | Encrypted under transport keys |

## IPR and specification notes

RFC 10073 composite signatures (`sign/hybrid/mldsaed25519`, `sign/hybrid/mldsaed448`) are referenced in IETF IPR disclosure `#4761` (ISARA). This repository is dual-licensed under `MIT OR Apache-2.0`, whose patent grant covers contributor patents rather than third-party claims.

`conservative/kem/hqc` implements HQC v5.1 (reference `v5.1.1`: `HQC-1`, `HQC-3`, `HQC-5` over `GF(2^8)` mod `0x11b`, `alpha = 0x03`, compressed 32-byte `dk_KEM`). HQC-5 wire suites carry provisional SuiteIDs (`0x8111..0x8212`) with `FlagProvisionalSpec` until FIPS 207 publishes. `conservative/kem/mceliece` and `conservative/kem/frodo` follow ISO/IEC 18033-2:2006/Amd 2:2026 with frozen SuiteIDs (`0x0191..0x0193`).

## FIPS 140 delegation (`GODEBUG=fips140=on`)

By default (`fips140=off`), ML-KEM and ML-DSA use our cleanroom cores so private keys live in buffers audited by `ctaudit zeroize`. Setting `GODEBUG=fips140=on` switches FIPS-approved primitives to Go's FIPS 140 module at key construction time:

| Primitive / Suite | Default (`fips140=off`) | `GODEBUG=fips140=on` |
| --- | --- | --- |
| `kem/mlkem` (768, 1024) | Cleanroom verified core | Go stdlib `crypto/mlkem` |
| `kem/mlkem` (512) | Cleanroom verified core | Cleanroom core (not in stdlib) |
| `sign/mldsa` (44, 65, 87; Go 1.27+) | Cleanroom verified core | Go stdlib `crypto/mldsa` |
| `x448`, `ed448` | Cleanroom Goldilocks core | Cleanroom core (not in Go's FIPS 140 module) |
| `P-384`/`P-521`, `AES-256-GCM`, `SHA-3` | Cleanroom SHAKE / stdlib ECDH & AES | Go stdlib FIPS 140 module |
| `SuiteSealBoxP384MLKEM1024AES256GCM` (`0x0112`) | Cleanroom ML-KEM + SHAKE | Full FIPS 140 delegation |
| `SuiteAuthBoxPSKP384MLKEM1024AES256GCM` (`0x0292`) | Cleanroom ML-KEM + SHAKE | Full FIPS 140 delegation |
| `hpke` (standard IDs) | Local cleanroom | Go stdlib `crypto/hpke` |
| `AEGIS-256-CMT`, `XChaCha20-CTX`, `conservative/*`, `exp/*` | Cleanroom core | Cleanroom core (not FIPS-approved) |
