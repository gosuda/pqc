# Security Models

## Raw KEMs only encapsulate fresh randomness

`Encapsulate` in `kem/*` samples uniform randomness internally and returns `(sharedKey, ciphertext)`. We don't expose an encryption API over the underlying PKE in any KEM package.

The Fujisaki-Okamoto (FO) transform forces that boundary. Encryption coins are derived deterministically from the encapsulated message `m`, so passing low-entropy application bytes into `m` lets anyone with the public key test guesses offline against the ciphertext. Giving an untrusted caller a PKE decryption oracle also makes failure-boosting practical on schemes with a non-zero decryption failure rate (`DFR`), namely ML-KEM, FrodoKEM, and HQC. Streamlined NTRU Prime (`kem/sntrup`) and Classic McEliece (`kem/mceliece`) have `DFR = 0`, and we still keep raw PKE access off the API so every KEM obeys the same contract.

Raw `Decapsulate` is unauthenticated too. Every FO KEM here uses implicit rejection (`FO_not-perp`): a tampered ciphertext yields a deterministic fallback secret derived from the secret key and ciphertext rather than an error, with no integrity tag and no AAD binding. For encrypting application payloads to a public key, use `sealbox`, `authbox`, or `hpke`.

## Serial cascades instead of parallel hybrids

Parallel hybrids send the classical share and the post-quantum ciphertext side by side in the clear. Passive observers can see which PQ algorithm is running, and unauthenticated packets reach PQ decapsulation directly.

`sealbox` and `authbox` chain their key exchanges serially inside one DEM envelope following RFC 9370:

1. Stage 0 runs a classical exchange (`X448` or `P-521`), absorbs the shared secret into chaining key `ck_0` and transcript hash `h_0`, and derives `(ck_1, k_0, n_0)`.
2. Stage 0 encrypts the Stage 1 PQ ciphertext under `(k_0, n_0)`.
3. In 3-stage suites (`X448 -> ML-KEM-1024 -> HQC-5` and `X448 -> sntrup1277 -> HQC-5`), Stage 1 folds its shared secret and ciphertext into `ck_1` to derive `(ck_2, k_1, n_1)` and encrypts Stage 2 inside Stage 0's payload.
4. The application payload is encrypted once under the final DEM key, so adding a stage increases the envelope instead of adding another pass over the payload.

In anonymous `sealbox` and `authbox`, Stage 0 encryption only hides the PQ ciphertext from passive observers. Anyone who holds the recipient's public key can still build a valid Stage 0 ciphertext and trigger PQ decapsulation. Adding a pre-shared key of at least 32 bytes in `sealbox` PSK mode (`SealWithPSK` or `NewWriterWithPSK`) changes that behavior: the PSK enters `ck_0` before Stage 0 runs and is mixed again before the DEM. Forged packets fail the Stage 0 AEAD tag and get dropped before any PQ code runs.

The cascade is designed to retain confidentiality when an earlier exchange is compromised, provided an uncompromised stage still supplies a secret and the key schedule and AEADs meet their assumptions. The three-stage symbolic model checks this case with abstract KEMs. It does not prove that an attacker must break the specific X448, ML-KEM, and HQC implementations independently.

We skipped 256-bit curves (`X25519`, `P-256`, `Ed25519`) and `P-384` in cascaded box defaults. Pairing `ML-KEM-1024` and a 256-bit committing AEAD with a 128-bit classical curve leaves the classical floor weaker than the post-quantum layer, so `sealbox` and `authbox` use `X448` or `P-521` at Stage 0. Those curves remain only in `kem/hybrid/xwing`, `kem/hybrid/mlkemecdh`, `kem/hybrid/openssh`, and `sign/hybrid/mldsaed25519` where external wire formats require them.

## Security notions

Public-key encryption and KEMs follow the BDPR98 implication hierarchy:

```
IND-CCA2 <=> NM-CCA2 => NM-CCA1 => IND-CCA1 => IND-CPA
                         NM-CCA1 => NM-CPA  => IND-CPA
```

`IND-CCA1` and `NM-CPA` are incomparable. Symmetric boxes and envelopes target `IND-CPA + INT-CTXT = IND-CCA3 => NM-CCA2`, so every `IND-CCA2` KEM and `IND-CCA3` box resists adaptive ciphertext malleability. `secretbox.DeterministicKey` (`AES-256-GCM-SIV-Det-CTX`) adds `MRAE`/`DAE` deterministic authenticated encryption, trading semantic security for identical ciphertexts when the same plaintext and AAD are encrypted under the same key.

Every box AEAD (`AEGIS-256-CMT`, `XAES-256-GCM-CTX`, `XChaCha20-Poly1305-CTX`, and `AES-256-GCM-SIV-Det-CTX`) targets `CMT-4` key and context commitment with a 128-bit collision-resistance target. Our ProVerif models assume AEAD `CMT-4` collision resistance as an idealized primitive rather than deriving it from block-cipher internals.

KEM binding follows Cremers-Dax-Medinger (`HON-BIND-K-CT`, `HON-BIND-K-PK`, `MAL-BIND-K-CT`, `MAL-BIND-K-PK`). Standalone FIPS 203 ML-KEM and HQC v5.1 give honest-key binding (`HON-BIND-K-CT` and `HON-BIND-K-PK`). `sntrup`, `frodo`, `mceliece`, `xwing`, and `mlkemecdh` also achieve `MAL-BIND-K-CT`, while `mceliece` omits `HON-BIND-K-PK` because its public key doesn't enter the final hash. Hybrid KEMs combining an explicit-reject curve with an implicit-reject PQ KEM have mixed rejection: invalid curve points fail with an error immediately, while bad PQ ciphertexts fall back implicitly.

Stateless signatures (`sign/mldsa`, `sign/slhdsa`, and `sign/hybrid/*`) target `SUF-CMA` and `BUFF`. Stateful LMS and XMSS trees (`sign/stateful/lms`, `sign/stateful/xmss`) provide bounded `q`-EUF-CMA where reusing a single leaf breaks unforgeability completely.

AuthBox encrypts the sender's signature inside the DEM ciphertext. The signature binds the cascade transcript, recipient public-key hash, sender verifying key, and plaintext digest. `OpenFrom` checks the envelope and payload AEAD tags before signature verification. A recipient with the decrypted signature and its binding data can disclose evidence of origin, so this is not deniable authentication. For deniable authentication use SealBox with a PSK or consider Cascade with its separate peer assumptions.

Streaming in `secretbox`, `sealbox`, and `authbox` implements `OAE2` online authenticated encryption with monotonic frame counters, a required `FrameFinal` terminator that catches truncation and trailing bytes, and automatic epoch rekeying on `XAES-256-GCM-CTX` at `2^23` frames or 16 GiB per epoch. In `authbox`, `StreamWriter.Rekey()` provides unidirectional symmetric forward-secret rekeying, not post-compromise security.

## HPKE vs cascaded boxes

`hpke` implements RFC 9180bis and `draft-ietf-hpke-pq` (`ModeBase`, `ModePSK`, `ExportOnly`) aligned with Go 1.27's `crypto/hpke`. Use it when you need wire interoperability with external HPKE peers or Go's standard library.

We keep `hpke` separate from `sealbox` and `authbox` because standard HPKE AEADs (`AES-128-GCM`, `AES-256-GCM`, `ChaCha20-Poly1305`) are not key-committing, HPKE does not define OAE2 streaming, and HPKE hybrid KEMs transmit PQ ciphertexts in the clear. `sealbox` and `authbox` define a library wire format (`WireVersion = 0x03`) to provide Stage 0 hiding, `CMT-4` commitment, streaming, and 3-stage cascades.

## Packages and suites

Pick a profile explicitly through `suites` if you need one outside the baseline registry. For standard keys, `x509key` provides DER and PEM codecs for ML-KEM, ML-DSA, SLH-DSA, X448, Ed448, and RFC 10073 composites.

### Primitives

| Package | Security notion | Rejection / Binding | Notes |
| --- | --- | --- | --- |
| `curve/x448` | Classical DH (224-bit) | Explicit all-zero rejection | Verified Goldilocks core, never delegates to stdlib |
| `curve/ed448` | Classical `SUF-CMA` (RFC 8032, 224-bit) | Explicit; rejects 4-torsion and non-canonical points | Pure Ed448 and Ed448ph, cofactorless verify |
| `curve/decaf448` | Prime-order group + CPace PAKE (224-bit) | Explicit RFC 9496 canonical decode, rejects identity | Distinct `BasePoint` and `DynamicPoint` types |
| `aead/aegis256` | `IND-CCA3`, `IND-$` (`CMT-4` via `NewCMT`) | Explicit | RFC 10032 AEGIS-256; 32B key, 32B nonce, 32B tag |
| `aead/xaes256gcm` | `IND-CCA3`, `IND-$` (`CMT-4` via `NewCTX`) | Explicit | C2SP XAES-256-GCM; 24B nonce, 16B raw or 48B CTX tag |
| `aead/aesgcmsiv` | `IND-CCA3`, `MRAE` (`CMT-4` via `NewCTX`) | Explicit | RFC 8452 AES-256-GCM-SIV; 12B nonce, 16B raw or 48B CTX tag |
| `kem/mlkem` | `IND-CCA2` / `NM-CCA2` (FIPS 203, Cat 1/3/5), DFR `2^-139`..`2^-174` | Implicit; `HON-BIND-K-CT`, `HON-BIND-K-PK` | Cleanroom core by default; 768/1024 delegate on `fips140=on` |
| `kem/sntrup` | `IND-CCA2` (`DFR = 0`, Cat 1/3/5) | Implicit; `MAL-BIND-K-CT`, `HON-BIND-K-PK` | `sntrup761`, `sntrup1013`, `sntrup1277` |
| `kem/hqc` | `IND-CCA2` (HQC v5.1, Cat 1/3/5, DFR `< 2^-128`..`< 2^-256`) | Implicit; `HON-BIND-K-CT`, `HON-BIND-K-PK` | Provisional until FIPS 207 publishes |
| `kem/frodo` | `IND-CCA2` (plain LWE, ISO/IEC 18033-2, Cat 1/3/5) | Implicit; `MAL-BIND-K-CT`, `HON-BIND-K-PK` | Salted FrodoKEM-640/976/1344 (AES and SHAKE) |
| `kem/mceliece` | `IND-CCA2` (Goppa code, `DFR = 0`, ISO/IEC 18033-2) | Implicit; `MAL-BIND-K-CT` | 348864..8192128 (`f` variants); 128-bit Freivalds PK/SK check |
| `kem/hybrid/xwing` | `IND-CCA2` (ML-KEM-768 + X25519, Cat 3) | Mixed; `MAL-BIND-K-CT`, `HON-BIND-K-PK` | IETF HPKE interop (`0x647A`) |
| `kem/hybrid/mlkemecdh` | `IND-CCA2` (ML-KEM-768/P-256, ML-KEM-1024/P-384) | Mixed; `MAL-BIND-K-CT`, `HON-BIND-K-PK` | IETF HPKE interop (`0x0050`, `0x0051`) |
| `kem/hybrid/openssh` | `IND-CCA2` (`sntrup761x25519-sha512`, Cat 1) | Mixed; `HON-BIND-K-CT`, `HON-BIND-K-PK` | OpenSSH wire compat; no `MAL-BIND-K-CT` |
| `sign/mldsa` | `SUF-CMA`, `BUFF` (FIPS 204, Cat 2/3/5) | Explicit | Pure, `ExternalMu`, HashML-DSA; Go 1.27+ `stdinterop`. `ML-DSA-44` (Cat 2) maps conservatively to `pqc.Category1` in `Parameters.Security()`, since `pqc.Category` models Categories 1, 3, and 5 |
| `sign/slhdsa` | `SUF-CMA`, `BUFF` (FIPS 205, Cat 1/3/5) | Explicit | All 12 SHA2 and SHAKE parameter sets |
| `sign/hybrid/mldsaed25519` | `SUF-CMA`, `BUFF` (RFC 10073, Cat 3) | Explicit, requires both | Cofactorless Ed25519 verification |
| `sign/hybrid/mldsaed448` | `SUF-CMA`, `BUFF` (RFC 10073, Cat 5) | Explicit, requires both | Default composite signer for `authbox` |
| `sign/stateful/lms` | `q`-EUF-CMA (SP 800-208 / RFC 8554, Cat 3/5) | Explicit | Requires `StateStore`; leaf reuse breaks security |
| `sign/stateful/xmss` | `q`-EUF-CMA (SP 800-208 / RFC 8391, Cat 1/5) | Explicit | Requires `StateStore`; leaf reuse breaks security |

`sign/exp/{fndsa,faest,mayo,sdith,uov}` track FIPS 206 and NIST Round 3 `EUF-CMA` signature candidates. All five report `ConstantTime: false` and `StatusExperimental` in `Parameters.Security()`. The audited integer leaves and excluded floating-point paths are listed in the [security policy](../SECURITY.md).

### Boxes and interactive sessions

| Package | Design properties | Wire v3 profiles |
| --- | --- | --- |
| `secretbox` | CMT-4 and OAE2; `1A` is single-shot DAE/MRAE with no IND claim | `11` AEGIS, `12` XAES, `13` XChaCha20, `1A` AES-GCM-SIV-Det-CTX |
| `sealbox` | CMT-4 and OAE2; PSK mode gates decapsulation under a shared secret | `31`, `32` baseline; `33`–`35` opt-in |
| `authbox` | CMT-4 and signed payloads or signed OAE2 chunks | `41`, `43`, `46` ML-DSA-87+Ed448; `42` ML-DSA-87; `44`, `45` SLH-DSA |
| `hpke` | RFC 9180bis `ModeBase`, `ModePSK`, `ExportOnly`; non-committing AEADs | Standard HPKE identifiers, independent of Wire v3 |
| `cascade` | Session commitment, FS, datagram PCS model, deniability; CPace except on `22` | `21`, `22` baseline; `23`–`26` opt-in |

Cascade with AES-GCM transport (`22`, `24`, `26`) does not claim per-record CMT-4. The `AttrSessionCommit` metadata applies to the handshake and ensuing session, while `CommitBits` is zero for the transport. The other Cascade profiles use AEGIS-256-CMT for both.

The eleven opt-in factories are listed in the [wire spec](wire-spec.md#suite-ids). All Cascade profiles and the HQC profiles are provisional. The category and bit strengths in `SuiteSpec.Security` are classifications, not proof conclusions. In particular, the 224-bit classical component on X448/Decaf448 profiles does not become 256-bit by composing it with a Category 5 KEM.

### SLH-DSA stream cost

AuthBox `44` (SHAKE-256s) and `45` (SHA2-256s) use pure FIPS 205 signatures. There is no Ed448 fallback or hybrid signature assurance, and these profiles do not carry the KCI-resistance flag. Their same-algorithm delegation changes which key signs the chunks; it does not shrink the signatures.

A 64 KiB direct stream written in one `Write` buffers the chunk. `Close` signs and emits the final frame. Including the header and final tag, this adds 45,996 bytes on `44` and 46,227 bytes on `45`, before any application framing. For a local measurement of buffering and signing time:

```sh
go test ./authbox -run '^$' -bench '^BenchmarkSLHDSAAuthStream64KiB$' -benchtime=1x
```

Record the timings with the host and Go version. There is no timing threshold for this benchmark.

## Compromise matrices
### Cascaded boxes (`sealbox` and `authbox`)

| Compromised component | Confidentiality | Integrity / Auth | Caveat |
| --- | --- | --- | --- |
| Stage 0 classical curve (CRQC) | Holds (Stage 1 [+ Stage 2]) | Depends on the selected signer or uncompromised PSK | Passive hiding of Stage 1 ciphertext is lost in public-key modes; `sealbox` PSK mode still hides Stage 1 under the PSK |
| Stage 1 PQ KEM | Holds (Stage 0 [+ Stage 2]) | Holds | 3-stage suites retain CRQC confidentiality via Stage 2 |
| Stage 2 PQ KEM (3-stage) | Holds (Stage 0 + Stage 1) | Holds | Degrades to 2-stage CRQC protection |
| Long-term `senderSK` (`authbox`) | Depends on secrecy of the recipient key and KEM stages | Attacker can forge new messages | Rotate `senderSK` immediately |
| Long-term `recipSK` | Past ciphertexts exposed | The signer key is separate; KCI resistance is not claimed for `44`/`45` | One-shot boxes lack FS; use `cascade` if you need FS |
| `PSK` (`sealbox` PSK mode) | Holds (Stage 0 + PQ stages) | Active Stage 0 gating and sender auth lost | Degrades to anonymous `sealbox` |

### `CascadePQS v3` (`cascade`)

See the [CascadePQS spec](cascade-pqs-spec.md) for `sid` binding and peer trust requirements. CPace profiles defer PSK verification until Flight 2 and model resistance to offline guessing with passive and active attackers. The table describes the intended guarantees under those assumptions. An unknown XX peer is not an authorized peer simply because the handshake completed.

| Pattern and flight | Confidentiality | Authentication | Identity hiding |
| --- | --- | --- | --- |
| `ModeXX` F1 | None | None | None |
| `ModeXX` F2 | Ephemeral classical + PQ (+ CPace/PSK) | None yet | Passive-only Responder hiding (active MITM learns `rs`) |
| `ModeXX` F3 (`Block3A` + `Block3B`) | Ephemeral + Responder static (classical + PQ) | `Block3A` authenticates before static PQ decaps; Initiator proves `is` after F4 | Initiator static `is` hidden from active MITM |
| `ModeXX` F4 | Full FS (classical + PQ) | Full PQ Responder auth + implicit PQ Initiator auth | Encrypted under F4 keys |
| `ModeIK` F1 | Classical + PQ to known `rs` (no 0-RTT app payload) | None yet | Initiator static `is` and `PSKHint` encrypted under Stage 0 + PQ stages |
| `ModeIK` F2 | Full FS (classical + PQ + CPace/PSK) | Full PQ Responder auth + implicit PQ Initiator auth | Encrypted under F2 keys |
| Transport (XX or IK) | FS; modeled two-epoch PCS in datagram mode after a fresh KEM ratchet | Explicit mutual PQ auth once Responder opens Initiator's first transport frame | Encrypted; optional `HeaderMask` conceals epoch and sequence fields |

Compromise cases under the CascadePQS v3 model:

| Compromised component | Past sessions | Active and future sessions |
| --- | --- | --- |
| Stage 0 classical curve (CRQC) | Confidentiality holds (PQ stages + FS) | The model retains security via the PQ stages under its compromise assumptions. Do not assume CPace still protects weak PSKs once Decaf448 is broken. |
| Stage 1 PQ KEM | Holds (Stage 0 [+ Stage 2]) | The 3-stage symbolic model retains the Stage 2 contribution (`24`, `25` use HQC-5) |
| Static `Identity` key | Past traffic stays safe (FS) | Attacker can impersonate that peer in new handshakes; KCI resistance blocks impersonating other peers to the victim |
| Ephemeral transport state | Prior `2^18`-packet segments already wiped | A fresh, successful bilateral KEM ratchet can restore both directions once the compromise ends; no PCS in stream mode |
| Weak `PSK` on CPace profiles | Offline guessing blocked by CPace + deferred F2 check | Online attacker gets at most one guess per handshake; P-521 profile `22` has no CPace and requires a PSK of at least 32 high-entropy bytes |

## IPR and upstream specifications

RFC 10073 composite signatures (`sign/hybrid/mldsaed25519` and `sign/hybrid/mldsaed448`) are referenced in IETF IPR disclosure `#4761` (ISARA). This repository is dual-licensed under `MIT OR Apache-2.0`, whose patent grant covers contributor patents rather than third-party claims.

`kem/hqc` tracks HQC Specification v5.1 (reference `v5.1.1`: `HQC-1`, `HQC-3`, `HQC-5` over `GF(2^8)` mod `0x11b`, `alpha = 0x03`, compressed 32-byte `dk_KEM`). Every suite with HQC-5 (`24`, `25`, `34`, `35`, `44`, `45`) is provisional. `kem/frodo` and `kem/mceliece` follow ISO/IEC 18033-2:2006/Amd 2:2026 and have no Wire v3 profile.

## FIPS 140 runtime modes

`NIST()` selects a NIST-oriented profile. It does not confer certification, and Go can delegate a primitive while rejecting the protocol under `GODEBUG=fips140=only`. For example, the box formats supply their own GCM nonces, which Go forbids in strict mode. Conversely, Go doesn't block independent implementations such as AEGIS-256. Check `Security().FIPS` against your policy before selecting a suite. `pqc.FIPSDelegated` describes delegation with `fips140=on`, not a guarantee that every operation works in strict mode.

| Primitive or operation | Default (`fips140=off`) | `GODEBUG=fips140=on` | `GODEBUG=fips140=only` |
| --- | --- | --- | --- |
| ML-KEM-768 and ML-KEM-1024 with seed keys | Cleanroom | `crypto/mlkem` | `crypto/mlkem` |
| ML-KEM-512 | Cleanroom | Cleanroom | Still runs locally |
| Pure ML-DSA with seed keys | Cleanroom | `crypto/mldsa` on Go 1.27+, cleanroom on Go 1.26 | Same as `on` |
| ML-DSA `ExternalMu` and HashML-DSA on Go 1.27+ | Cleanroom | Delegated signing, local verification | Delegated signing, verification rejected |
| P-521, SHA-512, SHA-512/256 and HKDF-SHA-512 | Go standard library | Go FIPS module | Go FIPS module with input restrictions |
| SHA-3 and SHAKE in boxes, HPKE and ML-DSA/Ed25519 seed expansion | Cleanroom | `crypto/sha3` | `crypto/sha3` |
| XAES-256-GCM and XAES-256-GCM-CTX | Standard library AES and GCM | Delegated | Constructors rejected |
| `secretbox.NIST()`, `sealbox.NIST()`, `authbox.NIST()` | Local box formats | Delegated primitives (ML-DSA requires Go 1.27+) | Seal, open and streams rejected |
| `suites.SealBoxConservative()`, `suites.AuthBoxConservative()`, `suites.AuthBoxHybridAES()` | XAES box profiles | AES delegates; X448, HQC and SLH-DSA or Ed448 stay local where used | Seal, open and streams rejected |
| `secretbox.Alternative()` | XChaCha20-Poly1305 | Same as default | Seal, open and streams rejected |
| `cascade.NIST()`, `suites.CascadeConservative()`, `suites.CascadeHybridAES()` | AES-GCM with P-521 or Decaf448 | Delegated AES-GCM, Decaf448 stays local | Handshake constructors rejected |
| `cascade.Default()`, AEGIS-256 and AES-GCM-SIV | Local | Local | Still run, without FIPS approval |
| X-Wing and OpenSSH hybrid KEMs | X25519 hybrid | X25519 hybrid | Key generation and import rejected |
| LMS and XMSS private key storage | AES-GCM key blobs | Delegated AES-GCM | Key generation and opening rejected |
| HPKE base mode with standard NIST suites | Local | `crypto/hpke` | Delegated AES-GCM or `ExportOnly` |
| HPKE with X-Wing or ChaCha20-Poly1305 | Local | Local or delegated | Rejected, including X-Wing key derivation |
| Other local HPKE paths, including PSK mode | Local | Local | Only `ExportOnly` runs |

For example, switching a working HPKE sender from base mode to PSK mode moves AES-GCM out of `crypto/hpke`. Strict mode then rejects the sender even if the key and cipher haven't changed. Delegation requires ML-KEM-768, ML-KEM-1024, ML-KEM-768/P-256 or ML-KEM-1024/P-384 with HKDF-SHA-256/384/512 or SHAKE128/256.

### Where strict mode returns an error

Box keys and Cascade identities can still be generated, serialized and parsed. After basic key and suite checks, an unsupported operation returns `pqc.ErrUnsupportedSuite` before processing packet lengths, headers or tags, reading or writing a stream, or starting a key exchange. HPKE checks for destroyed keys first and rejects unsupported suites before inspecting PSK arguments or ciphertext lengths. LMS and XMSS check the wrapping key length first and leave the `StateStore` untouched on rejection. The LMS and XMSS wrapping restriction does not block public signature verification.

Cascade requires at least 32 bytes of high-entropy PSK material outside CPace. Strict mode applies that minimum even to CPace passwords, covering Go's 14-byte HKDF minimum. A short static PSK returns `pqc.ErrInvalidKey`. If a resolver returns a short PSK where the minimum applies, the server substitutes a random 32-byte PSK and completes Flight 1. The client sees `pqc.ErrOpenFailed` on Flight 2, just as it would for a wrong PSK.

### Key formats and signature verification

Prefer seed-only ML-KEM and ML-DSA keys for strict deployments. Even with delegation enabled, `NewPrivateKeyFromExpanded` decodes locally. Comparing a standard-library seed key with an expanded key using `Equal` can rederive key material with the cleanroom Keccak implementation. `x509key.ParsePKCS8PrivateKey` also makes that comparison for the RFC 9881 and RFC 9935 `both` encodings.

On Go 1.27+, delegated ML-DSA signing rejects expanded-only keys and custom randomness readers. With a supported seed key, `Sign`, `SignMessage` and `SignDeterministic` can sign an external or prehashed representative through `crypto.MLDSAMu`. Go's `crypto/mldsa.Verify` only supports pure ML-DSA. `Verify` and `VerifyDigest` therefore use the local verifier for these other modes with `fips140=on` and return `pqc.ErrUnsupportedSuite` with `fips140=only`. Use pure ML-DSA if the same strict process needs to verify its signatures.
