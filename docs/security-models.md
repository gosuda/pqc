# Security Models and Cryptographic Guarantees

This page covers the security properties of the primitives and boxes in `gosuda.org/pqc`, what holds when individual layers break, and which paths delegate to Go's FIPS 140 module.

## Why raw KEMs don't take caller plaintext

Packages under `kem/*` and `conservative/kem/*` expose `Encapsulate` and `Decapsulate`. `Encapsulate` generates fresh uniform randomness inside the library and returns `(sharedKey, ciphertext)`.

We don't expose a caller-supplied-message entry point over the underlying PKE. Under the Fujisaki-Okamoto (FO) transform, encryption coins are derived deterministically from the encapsulated message `m`. If a caller passes a password, predictable token, or reused key as `m`, anyone with the recipient's public key can test guesses offline against the ciphertext and break IND-CPA. Similarly, exposing a raw PKE oracle where untrusted callers can probe decryption failures opens up failure-boosting attacks against schemes with non-zero decryption failure rates like ML-KEM, FrodoKEM, and HQC.

Raw decapsulation also provides no authentication. Every FO KEM here uses implicit rejection (`FO_not-perp`). Feeding a tampered ciphertext to `Decapsulate` does not return an error. Instead it returns a pseudorandom fallback secret derived from the secret key and ciphertext, with no integrity check and no application context bound.

For encrypting arbitrary payloads to a public key, use `sealbox`, `authbox`, `authbox/psk`, or `hpke`.

## Serial cascade vs. parallel hybrid envelopes

`sealbox`, `authbox`, `authbox/psk`, and `exp/cascade` chain their key exchanges serially inside a single-pass DEM envelope. Concatenating raw post-quantum ciphertexts directly onto the wire (as older parallel hybrids do) exposes PQ structure to passive observers and lets unauthenticated traffic reach PQ decapsulation code.

Following the RFC 9370 sequential chaining pattern, Stage 0 runs a classical exchange (`X448`, `P-384`, or `P-521`), mixes the result into the initial chaining key `ck_0` and transcript hash `h_0`, and derives `(ck_1, k_0, n_0)`. Stage 0 encrypts the Stage 1 PQ ciphertext under `(k_0, n_0)`. In 3-stage Category 5 suites (`X448 -> ML-KEM-1024 -> HQC-5` and `X448 -> sntrup1013 -> HQC-5`), Stage 1 folds its shared secret and ciphertext into `ck_1` to derive `(ck_2, k_1, n_1)` and encrypts the Stage 2 ciphertext. The payload is encrypted once at the end under the final DEM key, so there is one round trip and one pass over the plaintext.

Stage 0 encryption behaves differently depending on whether the peers share a PSK:

- In public-key `sealbox` and `authbox`, an active attacker knows the recipient's public key and can build a valid Stage 0 ephemeral exchange to reach Stage 1. Stage 0 only hides PQ ciphertexts from passive observers.
- In `authbox/psk`, the 32-byte PSK is mixed into `ck_0` before Stage 0 runs (`DomainCK0PSK`). An attacker without the PSK cannot produce a valid Stage 0 envelope tag, so the recipient drops forged packets before running PQ decapsulation.

If a quantum adversary breaks Stage 0 completely, Stage 1 (and Stage 2 when present) still protects payload confidentiality because each stage mixes its own fresh shared secret and ciphertext into the chaining key and transcript hash. Breaking confidentiality in a 3-stage suite (`ML-KEM-1024` plus `HQC-5`) requires breaking the classical curve and both PQ families: module lattices and quasi-cyclic codes.

We removed 256-bit curves (`X25519`, `P-256`, `Ed25519`) from the cascaded box defaults. They stay only in standalone interop packages (`kem/hybrid/xwing`, `kem/hybrid/mlkemecdh`, `sign/hybrid/mldsaed25519`, `conservative/kem/openssh`) where external RFC or OpenSSH formats require them.

## Security notions

Public-key encryption and KEM notions follow the Bellare-Desai-Pointcheval-Rogaway (BDPR98) hierarchy:

- `IND-CCA2 <=> NM-CCA2 => NM-CCA1 => IND-CCA1 => IND-CPA`
- `NM-CCA1 => NM-CPA => IND-CPA` (`IND-CCA1` and `NM-CPA` are incomparable)

Symmetric AEAD boxes target `IND-CPA + INT-CTXT = IND-CCA3 => NM-CCA2`. Because `IND-CCA2` and `NM-CCA2` coincide, every IND-CCA2 KEM and IND-CCA3 box resists adaptive ciphertext malleability. Nonce-misuse-resistant schemes (`AES-256-GCM-SIV-CTX`) also provide `MRAE` / `DAE`. `CMT-4` means the tag commits to all four inputs `(key, nonce, AAD, plaintext)` so no attacker can decrypt one ciphertext under two different contexts.

Two AEAD caveats are worth keeping separate:

- Raw RFC 9180 `hpke` over AES-GCM or ChaCha20-Poly1305 is not key-committing.
- Our ProVerif models treat `CMT-4` as an assumed collision-resistance property of the AEAD rather than proving it from block-cipher internals.

KEM binding follows Cremers-Dax-Medinger. `MAL-BIND-K-CT` prevents even a malicious key generator from producing two ciphertexts that decapsulate to the same shared secret, `MAL-BIND-K-PK` commits the shared secret to the public key, and `HON-BIND-K-CT` guarantees ciphertext binding under honest key generation. Hybrid KEMs pairing an explicit-reject curve with an implicit-reject PQ KEM have `mixed` rejection: malformed curve points return an error immediately while bad PQ ciphertexts fall back implicitly.

Signatures target `SUF-CMA` (no new valid signature even on a previously signed message) or `EUF-CMA` (no forgery on a fresh message). Stateful LMS and XMSS trees provide the bounded-query version `q`-EUF-CMA. `BUFF` adds exclusive ownership, message-bound signatures, and non-resignability.

Streaming APIs (`secretbox`, `sealbox`, `authbox`) implement `OAE2` to block chunk reordering, dropping, truncation, and splicing using monotonic sequence numbers, a mandatory `FrameFinal` frame, and automatic `2^30`-frame epoch rekeying on 96-bit nonce AEADs.

In `authbox`, the signature sits inside the final DEM ciphertext over the cascaded transcript hash, `pkHash`, `senderVK`, and plaintext. That provides outsider `IND-CCA2` and `SUF-CMA` plus insider resistance to key-compromise impersonation (`KCI`), unknown key-share (`UKS`), and surreptitious forwarding. Because the signature is encrypted, a passive third party cannot verify origin from the wire ciphertext alone. If the recipient later discloses the decrypted plaintext and inner signature, the signature remains non-repudiable. Use `authbox/psk` when you want deniable symmetric authentication.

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

`exp/cascade` (`CascadePQS`) has symbolic ProVerif proofs for transport secrecy with forward secrecy (`FS`), mutual authentication (Responder at handshake completion, Initiator on the first transport frame), and 2-epoch post-compromise security (`PCS`) via KEM ratcheting. Its wire format is not frozen.

`exp/sign/{fndsa,faest,mayo,sdith,uov}` track FIPS 206 and NIST Round 3 signature candidates. They are not constant-time and are excluded from the L0-L3 formal verification stack, `Binsec/Rel`, and `ctaudit objdump`.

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

- RFC 10073 composite signatures (`sign/hybrid/mldsaed25519`, `sign/hybrid/mldsaed448`) fall under IETF IPR disclosure `#4761` (ISARA). Review your patent requirements before deploying them commercially. This repository is dual-licensed under `MIT OR Apache-2.0`.
- `conservative/kem/hqc` implements HQC v5.1 (reference `v5.1.1`: `HQC-1`, `HQC-3`, `HQC-5` over `GF(2^8)` mod `0x11b` with `alpha = 0x03`, compressed 32-byte `dk_KEM`). Until FIPS 207 publishes, HQC-5 wire suites carry provisional SuiteIDs (`0x8111..0x8212`) with `FlagProvisionalSpec`.
- `conservative/kem/mceliece` and `conservative/kem/frodo` follow ISO/IEC 18033-2:2006/Amd 2:2026 with frozen SuiteIDs (`0x0191..0x0193`).

## FIPS 140 delegation (`GODEBUG=fips140=on`)

By default (`fips140=off`), ML-KEM and ML-DSA run our cleanroom cores so key material stays in zeroizable buffers audited by `ctaudit zeroize`. Setting `GODEBUG=fips140=on` switches FIPS-approved primitives to Go's FIPS 140 module at key construction time:

| Primitive / Suite | Default (`fips140=off`) | `GODEBUG=fips140=on` |
| --- | --- | --- |
| `kem/mlkem` (768, 1024) | Cleanroom verified core | Go stdlib `crypto/mlkem` |
| `kem/mlkem` (512) | Cleanroom verified core | Cleanroom core (not in stdlib) |
| `sign/mldsa` (44, 65, 87; Go 1.27+) | Cleanroom verified core | Go stdlib `crypto/mldsa` |
| `x448`, `ed448` | Cleanroom Goldilocks core | Cleanroom core (not FIPS-approved curves) |
| `P-384`/`P-521`, `AES-256-GCM`, `SHA-3` | Cleanroom SHAKE / stdlib ECDH & AES | Go stdlib FIPS 140 module |
| `SuiteSealBoxP384MLKEM1024AES256GCM` (`0x0112`) | Cleanroom ML-KEM + SHAKE | Full FIPS 140 delegation |
| `SuiteAuthBoxPSKP384MLKEM1024AES256GCM` (`0x0292`) | Cleanroom ML-KEM + SHAKE | Full FIPS 140 delegation |
| `hpke` (standard IDs) | Local cleanroom | Go stdlib `crypto/hpke` |
| `AEGIS-256-CMT`, `XChaCha20-CTX`, `conservative/*`, `exp/*` | Cleanroom core | Cleanroom core (not FIPS-approved) |
