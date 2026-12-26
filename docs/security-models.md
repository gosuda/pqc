# Security Models and Cryptographic Guarantees

If you import a raw KEM from this repository and feed a password, user message, or pre-existing data key into it, you break the security reduction. This page documents what each primitive and box in `gosuda.org/pqc` actually guarantees, what breaks when a component is compromised, and which paths delegate to Go's FIPS 140 module.

## Raw KEMs only encapsulate fresh randomness

Packages under `kem/*` and `conservative/kem/*` are key encapsulation mechanisms, not public-key encryption schemes. `Encapsulate` generates fresh uniform randomness inside the library and hands back `(sharedKey, ciphertext)`.

Feeding caller-chosen or low-entropy bytes into a KEM's underlying PKE fails in practice for three reasons:

- Under the Fujisaki-Okamoto (FO) transform, encryption coins are derived deterministically by hashing the encapsulated message `m`. If `m` comes from a low-entropy distribution (a password, a predictable token, or a reused key), anyone with the recipient's public key can run an offline dictionary attack to confirm guesses against the ciphertext. That violates IND-CPA immediately.
- If an API lets untrusted callers choose `m` and observe decapsulation outcomes, an attacker can grind inputs offline to find failure-inducing coins (failure boosting) and extract information about the secret key from rare decryption failures in ML-KEM, FrodoKEM, or HQC.
- Every FO KEM here uses implicit rejection (`FO_not-perp`). Feeding a tampered ciphertext to `Decapsulate` does not return an error. It returns a pseudorandom fallback secret derived from the secret key and ciphertext. Raw decapsulation provides no integrity check and binds no application context.

When you need to encrypt arbitrary bytes to a public key, use `sealbox`, `authbox`, `authbox/psk`, or `hpke`. They encapsulate fresh internal randomness and encrypt your payload under a symmetric AEAD.

## Why we chose a serial cascade over a parallel hybrid

`sealbox`, `authbox`, `authbox/psk`, and `exp/cascade` use a serial cascaded header envelope with a single-pass DEM. We dropped the older parallel hybrid boxes because concatenating raw PQ ciphertexts directly onto the wire leaks PQ structure to passive observers and exposes PQ decapsulators before outer authentication runs.

Our layout follows the RFC 9370 sequential chaining pattern. Stage 0 runs a high-strength classical exchange (`X448`, `P-384`, or `P-521`), mixes the result into the chaining key `ck_0` and initial transcript hash `h_0`, and uses the derived stage key `(k_0, n_0)` to encrypt the Stage 1 PQ ciphertext. In 3-stage Category 5 suites (`X448 -> ML-KEM-1024 -> HQC-5` and `X448 -> sntrup1013 -> HQC-5`), Stage 1 feeds `(ck_2, k_1, n_1)` to encrypt the Stage 2 ciphertext. The application payload is encrypted once at the end under the final DEM key, so there are no extra round trips and only one pass over the payload.

Stage 0 encryption behaves differently depending on whether the peers share a PSK:

- In public-key `sealbox` and `authbox`, an active attacker knows the recipient's public key and can always construct a valid Stage 0 ephemeral exchange to reach Stage 1. Stage 0 only gives passive wire privacy for PQ ciphertexts in those modes.
- In `authbox/psk`, the 32-byte PSK is mixed into `ck_0` before Stage 0 runs (`DomainCK0PSK`). An attacker without the PSK cannot produce a valid Stage 0 envelope tag, so the recipient drops forged packets before running any PQ decapsulation code.

Against a quantum adversary breaking Stage 0 completely, Stage 1 (and Stage 2 when present) still keep the payload confidential because each stage mixes its own fresh shared secret and ciphertext into `ck_i` and `h_i`. In 3-stage suites (`ML-KEM-1024` plus `HQC-5`), confidentiality survives losing both the classical curve and one entire PQ hardness family (module lattices or quasi-cyclic codes).

We also removed 256-bit curves (`X25519`, `P-256`, `Ed25519`) from the cascaded box defaults. Those curves stay only in standalone interop packages (`kem/hybrid/xwing`, `kem/hybrid/mlkemecdh`, `sign/hybrid/mldsaed25519`, `conservative/kem/openssh`) where external RFC or OpenSSH formats require them.

## Security notions used in this repo

For public-key encryption and KEMs we follow the Bellare-Desai-Pointcheval-Rogaway (BDPR98) partial order:

- `IND-CCA2 <=> NM-CCA2 => NM-CCA1 => IND-CCA1 => IND-CPA`
- `NM-CCA1 => NM-CPA => IND-CPA` (`IND-CCA1` and `NM-CPA` are incomparable)

Because `IND-CCA2` and `NM-CCA2` are equivalent, every IND-CCA2 KEM and IND-CCA3 box resists adaptive ciphertext malleability.

For KEM binding (Cremers-Dax-Medinger), `MAL-BIND-K-CT` means even a malicious key generator cannot produce two ciphertexts yielding the same shared secret, `MAL-BIND-K-PK` means the shared secret commits to the public key, and `HON-BIND-K-CT` guarantees ciphertext binding under honest key generation. Hybrid KEMs combining an explicit-reject curve with an implicit-reject PQ KEM have `mixed` rejection: malformed curve points return an error immediately while tampered PQ ciphertexts fall back implicitly.

For signatures, `SUF-CMA` prevents forging a new signature even on a previously signed message, `EUF-CMA` prevents forging a signature on a fresh message, and `q`-EUF-CMA is the bounded-count version for stateful LMS/XMSS trees. `BUFF` (beyond unforgeability) covers exclusive ownership, message-bound signatures, and non-resignability.

For symmetric encryption, `IND-CPA + INT-CTXT = IND-CCA3 => NM-CCA2`. `MRAE` / `DAE` marks nonce-misuse resistance (`AES-256-GCM-SIV-CTX`). `CMT-4` means the AEAD tag commits to all four inputs `(key, nonce, AAD, plaintext)` so no attacker can find two different contexts that decrypt one ciphertext validly. Keep in mind that raw RFC 9180 `hpke` over AES-GCM or ChaCha20-Poly1305 is NOT key-committing, and our ProVerif models treat `CMT-4` as an assumed collision-resistance property of the underlying AEAD.

For streaming (`secretbox`, `sealbox`, `authbox`), `OAE2` prevents chunk reordering, dropping, truncation, and splicing via monotonic sequence numbers, a mandatory `FrameFinal` frame, and automatic `2^30`-frame epoch rekeying on 96-bit nonce AEADs.

In `authbox`, the signature sits inside the final DEM ciphertext and signs the cascaded transcript hash, `pkHash`, `senderVK`, and plaintext. That gives outsider `IND-CCA2` and `SUF-CMA`, plus insider resistance to key-compromise impersonation (`KCI`), unknown key-share (`UKS`), and surreptitious forwarding. Because the signature is encrypted, a third party cannot verify origin from the wire ciphertext alone; if the recipient later discloses the decrypted plaintext and inner signature, the signature is non-repudiable. Use `authbox/psk` when you want deniable symmetric authentication instead.

## Algorithm and suite matrix

### Root module (`gosuda.org/pqc`)

| Package / Suite | Security notion | Rejection / Binding | Notes |
| --- | --- | --- | --- |
| `x448` | Classical CDH / DH (224-bit) | Explicit low-order all-zero rejection | Verified Goldilocks core; never delegates to stdlib |
| `kem/mlkem` | IND-CCA2 / NM-CCA2 (QROM FO), DFR `2^-139`..`2^-174` | Implicit; MAL-BIND-K-CT, MAL-BIND-K-PK | Cleanroom core by default; stdlib only on `fips140=on` |
| `kem/hybrid/xwing` | IND-CCA2 (ML-KEM-768 + X25519) | Mixed; MAL-BIND-K-CT | IETF HPKE interop |
| `kem/hybrid/mlkemecdh` | IND-CCA2 (ML-KEM-768/P-256, ML-KEM-1024/P-384) | Mixed; MAL-BIND-K-CT | IETF HPKE interop |
| `sign/mldsa` | SUF-CMA, BUFF | Explicit | Pure, `ExternalMu`, HashML-DSA; cleanroom core by default |
| `sign/slhdsa` | SUF-CMA, BUFF | Explicit | All 12 FIPS 205 SHA2 and SHAKE sets |
| `sign/hybrid/mldsaed25519` | SUF-CMA, BUFF (RFC 10073) | Explicit; requires both signatures | Cofactorless Ed25519 verification |
| `sign/hybrid/mldsaed448` | SUF-CMA, BUFF (RFC 10073) | Explicit; requires both signatures | Default composite signer for `authbox` |
| `secretbox` (`AEGIS-256-CMT`) | IND-CCA3 / NM-CCA2, CMT-4 | Explicit | 256-bit key, 256-bit nonce, 256-bit tag |
| `secretbox` (`*-CTX`) | IND-CCA3 / NM-CCA2, CMT-4 | Explicit | 32B SHA3-256 CTX commitment; GCM-SIV adds MRAE/DAE |
| `sealbox` | IND-CCA2 / NM-CCA2, CMT-4, STREAM OAE2 | Explicit outer + implicit PQ + explicit DEM | 2-stage `X448`/`P-384`/`P-521` -> `ML-KEM-1024`; ProVerif checked |
| `authbox` | Outsider & Insider IND-CCA2 + SUF-CMA, CMT-4, OAE2 | Explicit | Inside-bound `ML-DSA-87+Ed448`; ProVerif checked |
| `authbox/psk` | Deniable IND-CCA2 + INT-CTXT | Explicit (rejects before PQ on bad PSK) | Dual PSK mixing (`ck_0` and `ck_N`); ProVerif checked |
| `hpke` | RFC 9180bis IND-CCA2 (ModeBase, ModePSK) | Explicit | Non-committing AEADs; stdlib delegation on `fips140=on` |

### Conservative module (`gosuda.org/pqc/conservative`)

| Package / Suite | Security notion | Rejection / Binding | Notes |
| --- | --- | --- | --- |
| `conservative/kem/sntrup` | IND-CCA2 (DFR = 0) | Implicit; HON-BIND-K-CT | `sntrup761`, `1013`, `1277` |
| `conservative/kem/hqc` | IND-CCA2 (HQC v5.1, DFR `< 2^-128`..`< 2^-256`) | Implicit; MAL-BIND-K-CT | Provisional until FIPS 207 publishes |
| `conservative/kem/frodo` | IND-CCA2 (plain LWE, ISO/IEC 18033-2) | Implicit; MAL-BIND-K-CT | Unstructured lattice; frozen ISO wire format |
| `conservative/kem/mceliece` | IND-CCA2 (Goppa code, DFR = 0, ISO/IEC 18033-2) | Implicit; MAL-BIND-K-CT | 128-bit Freivalds PK/SK check on expanded load |
| `conservative/kem/openssh` | IND-CCA2 (OpenSSH wire compat) | Mixed; NO MAL-BIND-K-CT | `SHA-512(ss_sntrup761 || ss_x25519)` per OpenSSH spec |
| `conservative/sign/stateful/lms` | `q`-EUF-CMA (SP 800-208 / RFC 8554) | Explicit | Catastrophic break on leaf reuse; requires `StateStore` |
| `conservative/sign/stateful/xmss` | `q`-EUF-CMA (SP 800-208 / RFC 8391) | Explicit | Catastrophic break on leaf reuse; requires `StateStore` |
| `conservative/suite` | IND-CCA2 / NM-CCA2, CMT-4 | Explicit | 3-stage `HQC-5` suites (provisional) and ISO-frozen 2/3-stage suites |

### Experimental module (`gosuda.org/pqc/exp`, permanently `v0`)

`exp/cascade` (`CascadePQS`) has symbolic ProVerif proofs for transport secrecy with forward secrecy, mutual authentication (Responder authentication at handshake completion and Initiator authentication on the first transport frame), and 2-epoch post-compromise security via KEM ratcheting, but its wire format is unstable. `exp/sign/{fndsa,faest,mayo,sdith,uov}` track FIPS 206 and NIST Round 3 candidates; they are NOT constant-time and are excluded from L0-L3, `Binsec/Rel`, and `ctaudit objdump`.

## Compromise tables

### Cascaded boxes (`sealbox`, `authbox`, `authbox/psk`)

| What broke | Confidentiality | Integrity / Auth | Caveat |
| --- | --- | --- | --- |
| Stage 0 classical curve (CRQC) | Holds (Stage 1 [+ Stage 2]) | Holds (`authbox` PQ sig / `authbox/psk` PSK) | Passive wire hiding of Stage 1 ciphertext is lost |
| Stage 1 PQ KEM | Holds (Stage 0 [+ Stage 2]) | Holds | In 3-stage suites, Stage 2 still protects against a CRQC |
| Stage 2 PQ KEM (3-stage) | Holds (Stage 0 + Stage 1) | Holds | Both Stage 0 and Stage 1 remain intact |
| Long-term `senderSK` (`authbox`) | Holds (ephemeral KEM keys) | Attacker can forge new messages | Past ciphertexts stay secret |
| Long-term `recipSK` | Past ciphertexts exposed | `authbox` sender auth holds (KCI-resistant) | One-shot boxes have no FS; use `exp/cascade` for FS |
| `PSK` (`authbox/psk`) | Holds (Stage 0 + Stage 1) | Active Stage 0 gating and sender auth lost | Degrades to anonymous `sealbox` |

### CascadePQS (`exp/cascade`) per-flight guarantees

| Pattern and flight | Confidentiality | Sender authentication | Identity hiding |
| --- | --- | --- | --- |
| `C-IK` F1 (`payload_1`, 0-RTT) | Classical + PQ to known `rs` | Classical only (`DH(is_0, rs_0)`), replayable | Initiator static hidden from passive observers |
| `C-IK` F2 | Classical + PQ + FS | Full PQ Responder auth + implicit PQ Initiator auth | Both static keys encrypted after F1 |
| `C-IK` Transport | Full FS; 2-epoch PCS after `KEMRatchet` | Explicit mutual PQ auth on Initiator's first transport frame | Encrypted under transport keys |
| `C-XX` F1 | None | None | None |
| `C-XX` F2 | Ephemeral classical + PQ | None yet | Passive-only Responder hiding (active MITM learns `rs`) |
| `C-XX` F3 | Ephemeral + Responder static (classical + PQ) | None yet (Initiator proves possession of `is` after F4) | Initiator static hidden from active MITM |
| `C-XX` F4 | Full FS (classical + PQ) | Full PQ Responder auth + implicit PQ Initiator auth | Encrypted under F4 keys |
| `C-XX` Transport | Full FS; 2-epoch PCS after `KEMRatchet` | Explicit mutual PQ auth on Initiator's first transport frame | Encrypted under transport keys |

## IPR and specification notes

- RFC 10073 composite signatures (`sign/hybrid/mldsaed25519`, `sign/hybrid/mldsaed448`) fall under IETF IPR disclosure `#4761` (ISARA). Review your own patent requirements before deploying composite signatures commercially; our code is dual-licensed under `MIT OR Apache-2.0`.
- `conservative/kem/hqc` implements HQC Specification v5.1 (reference `v5.1.1`: `HQC-1`, `HQC-3`, `HQC-5` over `GF(2^8)` mod `0x11b` with `alpha = 0x03`, compressed 32-byte `dk_KEM`). Until FIPS 207 publishes, HQC-5 wire suites carry provisional SuiteIDs (`0x8111..0x8212`) and `FlagProvisionalSpec`.
- `conservative/kem/mceliece` and `conservative/kem/frodo` follow ISO/IEC 18033-2:2006/Amd 2:2026 and use frozen SuiteIDs (`0x0191..0x0193`).

## FIPS 140 delegation (`GODEBUG=fips140=on`)

With `fips140=off` (the default), ML-KEM and ML-DSA run our cleanroom cores so key material stays in zeroizable buffers checked by `ctaudit zeroize`. When `GODEBUG=fips140=on` is set, FIPS-approved primitives delegate to Go's FIPS 140 module at key-construction time:

| Primitive / Suite | Default (`fips140=off`) | `GODEBUG=fips140=on` |
| --- | --- | --- |
| `kem/mlkem` (768, 1024) | Cleanroom verified core | Go stdlib `crypto/mlkem` |
| `kem/mlkem` (512) | Cleanroom verified core | Cleanroom core (absent from stdlib) |
| `sign/mldsa` (44, 65, 87; Go 1.27+) | Cleanroom verified core | Go stdlib `crypto/mldsa` |
| `x448`, `internal/ed448` | Cleanroom Goldilocks core | Cleanroom core (not FIPS-approved curves) |
| `P-384`/`P-521`, `AES-256-GCM`, `SHA-3` | Cleanroom SHAKE / stdlib ECDH & AES | Go stdlib FIPS 140 module |
| `SuiteSealBoxP384MLKEM1024AES256GCM` (`0x0112`) | Cleanroom ML-KEM + SHAKE | Full FIPS 140 delegation |
| `SuiteAuthBoxPSKP384MLKEM1024AES256GCM` (`0x0292`) | Cleanroom ML-KEM + SHAKE | Full FIPS 140 delegation |
| `hpke` (standard IDs) | Local cleanroom | Go stdlib `crypto/hpke` |
| `AEGIS-256-CMT`, `XChaCha20-CTX`, `conservative/*`, `exp/*` | Cleanroom core | Cleanroom core (not FIPS-approved) |
