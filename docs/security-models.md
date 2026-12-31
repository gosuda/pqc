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
3. In 3-stage suites (`X448 -> ML-KEM-1024 -> HQC-5`, `X448 -> sntrup1277 -> HQC-5`, and `X448 -> sntrup761 -> FrodoKEM-976-SHAKE`), Stage 1 folds its shared secret and ciphertext into `ck_1` to derive `(ck_2, k_1, n_1)` and encrypts Stage 2 inside Stage 0's payload.
4. The application payload is encrypted once under the final DEM key, so the envelope stays single-pass and one round trip.

In anonymous `sealbox` and `authbox`, Stage 0 encryption only hides the PQ ciphertext from passive observers. Anyone who holds the recipient's public key can still build a valid Stage 0 ciphertext and trigger PQ decapsulation. Adding a pre-shared key of at least 32 bytes in `sealbox` PSK mode (`SealWithPSK` or `NewWriterWithPSK`) changes that behavior: the PSK enters `ck_0` before Stage 0 runs and is mixed again before the DEM. Forged packets fail the Stage 0 AEAD tag and get dropped before any PQ code runs.

Even if a quantum computer breaks Stage 0 completely, Stage 1 (and Stage 2 in 3-stage suites) still holds because each stage feeds its own fresh shared secret and ciphertext into the chaining key and transcript hash. Breaking confidentiality on `X448 -> ML-KEM-1024 -> HQC-5` requires breaking X448, module lattices, and quasi-cyclic codes simultaneously.

We skipped 256-bit curves (`X25519`, `P-256`, `Ed25519`) and `P-384` in cascaded box defaults. Pairing `ML-KEM-1024` and a 256-bit committing AEAD with a 128-bit classical curve leaves the classical floor weaker than the post-quantum layer, so `sealbox` and `authbox` use `X448` or `P-521` at Stage 0. Those curves remain only in `kem/hybrid/xwing`, `kem/hybrid/mlkemecdh`, `kem/hybrid/openssh`, and `sign/hybrid/mldsaed25519` where external wire formats require them.

## Security notions

Public-key encryption and KEMs follow the BDPR98 implication hierarchy:

```
IND-CCA2 <=> NM-CCA2 => NM-CCA1 => IND-CCA1 => IND-CPA
                         NM-CCA1 => NM-CPA  => IND-CPA
```

`IND-CCA1` and `NM-CPA` are incomparable. Symmetric boxes and envelopes target `IND-CPA + INT-CTXT = IND-CCA3 => NM-CCA2`, so every `IND-CCA2` KEM and `IND-CCA3` box resists adaptive ciphertext malleability. `secretbox.DeterministicKey` (`AES-256-GCM-SIV-Det-CTX`) adds `MRAE`/`DAE` deterministic authenticated encryption, trading semantic security for identical ciphertexts when the same plaintext and AAD are encrypted under the same key.

Every box AEAD (`AEGIS-256-CMT`, `XAES-256-GCM-CTX`, `XChaCha20-Poly1305-CTX`, and `AES-256-GCM-SIV-Det-CTX`) targets `CMT-4` key and context commitment with 128-bit collision resistance over 256-bit tags. Our ProVerif models assume AEAD `CMT-4` collision resistance as an idealized primitive rather than deriving it from block-cipher internals.

KEM binding follows Cremers-Dax-Medinger (`HON-BIND-K-CT`, `HON-BIND-K-PK`, `MAL-BIND-K-CT`, `MAL-BIND-K-PK`). Standalone FIPS 203 ML-KEM and HQC v5.1 give honest-key binding (`HON-BIND-K-CT` and `HON-BIND-K-PK`). `sntrup`, `frodo`, `mceliece`, `xwing`, and `mlkemecdh` also achieve `MAL-BIND-K-CT`, while `mceliece` omits `HON-BIND-K-PK` because its public key doesn't enter the final hash. Hybrid KEMs combining an explicit-reject curve with an implicit-reject PQ KEM have mixed rejection: invalid curve points fail with an error immediately, while bad PQ ciphertexts fall back implicitly.

Stateless signatures (`sign/mldsa`, `sign/slhdsa`, and `sign/hybrid/*`) target `SUF-CMA` and `BUFF`. Stateful LMS and XMSS trees (`sign/stateful/lms`, `sign/stateful/xmss`) provide bounded `q`-EUF-CMA where reusing a single leaf breaks unforgeability completely.

`authbox` encrypts the sender's signature inside the DEM ciphertext over the cascaded transcript hash, recipient `pkHash`, `senderVK`, and plaintext digest. Decryption verifies the cascade and DEM AEAD first and never calls `Verify` on unauthenticated bytes. This gives outsider `IND-CCA2`/`SUF-CMA` and insider `KCI`, `UKS`, and surreptitious-forwarding defense while hiding the signature from passive wire observers. Once decrypted, the inner signature is still a real asymmetric signature, so a recipient who discloses the plaintext and signature can prove origin to a third party. If you want deniable sender authentication instead, use `sealbox` PSK mode or `cascade`.

Streaming in `secretbox`, `sealbox`, and `authbox` implements `OAE2` online authenticated encryption with monotonic frame counters, a required `FrameFinal` terminator that catches truncation and trailing bytes, and automatic epoch rekeying on `XAES-256-GCM-CTX` at `2^23` frames or 16 GiB per epoch. In `authbox`, `StreamWriter.Rekey()` provides unidirectional symmetric forward-secret rekeying, not post-compromise security.

## HPKE vs cascaded boxes

`hpke` implements RFC 9180bis and `draft-ietf-hpke-pq` (`ModeBase`, `ModePSK`, `ExportOnly`) aligned with Go 1.27's `crypto/hpke`. Use it when you need wire interoperability with external HPKE peers or Go's standard library.

We keep `hpke` separate from `sealbox` and `authbox` because standard HPKE AEADs (`AES-128-GCM`, `AES-256-GCM`, `ChaCha20-Poly1305`) are not key-committing, HPKE does not define OAE2 streaming, and HPKE hybrid KEMs transmit PQ ciphertexts in the clear. `sealbox` and `authbox` define a library wire format (`WireVersion = 0x02`) to provide Stage 0 hiding, `CMT-4` commitment, streaming, and 3-stage cascades.

## Packages and suites

Everything ships in one Go module (`gosuda.org/pqc`) with no `init()` registration. Non-baseline suites live in `suites` and are opted into via `registry.Registry`, so binaries importing only `sealbox` or `kem/hybrid/xwing` do not link FrodoKEM, McEliece, stateful hash trees, or experimental signers. Separately, `x509key` provides canonical DER and PEM PKCS#8/SPKI codecs for ML-KEM, ML-DSA, SLH-DSA, X448, Ed448, and RFC 10073 composite keys.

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

`sign/exp/{fndsa,faest,mayo,sdith,uov}` track FIPS 206 and NIST Round 3 `EUF-CMA` signature candidates. All five report `ConstantTime: false` and `StatusExperimental` in `Parameters.Security()`. Their pure-integer secret-bearing leaves in `sign/exp/internal/fndsaint`, `sign/exp/internal/voleith`, and pure-integer helpers across `faest`, `mayo`, `sdith`, and `uov` are checked by Lean 4 (`ExpSigs`), Gobra Shard 3 (`cascade_exp`), Binsec/Rel Shard 3 (`exp`, 15 targets), and `ctaudit objdump` and `declassify`. Floating-point paths in `sign/exp/fndsa` (FFT, NTRU tower keygen, Gaussian `ffSampling`, and Golomb-Rice `compEncode`) and unextracted elimination loops remain outside those proofs and binary constant-time checks (see [SECURITY.md](../SECURITY.md)).

### Boxes and interactive sessions

| Package | Security notion | Notes |
| --- | --- | --- |
| `secretbox` | `IND-CCA3`, `CMT-4`, `OAE2` (`MRAE`/`DAE` on `0x0005`) | `0x0001` AEGIS-256-CMT, `0x0002` XAES-256-GCM-CTX, `0x0003` XChaCha20-CTX, `0x0005` `DeterministicKey` |
| `sealbox` | `IND-CCA3`, `CMT-4`, `OAE2`, deniable PSK gating | Anonymous and PSK modes (`0x0041`, `0x0042` baseline; `0x0043..0x0048` via `suites`) |
| `authbox` | Outsider & insider `IND-CCA3` + `SUF-CMA` + `BUFF` + `KCI`, `CMT-4`, `OAE2` | Inside-bound `ML-DSA-87+Ed448` or `ML-DSA-87` (`0x0081`, `0x0082` baseline; `0x0083..0x0085` via `suites`) |
| `hpke` | RFC 9180bis `IND-CCA3` (`ModeBase`, `ModePSK`, `ExportOnly`) | Non-committing AEADs; delegates standard IDs on `fips140=on` |
| `cascade` | `IND-CCA3`, `FS`, `PCS` (datagram), `KCI`, deniable, `PAKE` (Decaf448), `IND-$` (`HeaderMask`) | Provisional `CascadePQS v2` (`0x0011`, `0x0021` baseline; `0x0012`, `0x0022`, `0x0031`, `0x0032` via `suites`), plus `cascade/cookie` and `cascade/netconn` |

The 13 non-baseline factories in `suites` (`suites.All()`) inherit the security model of their target family (`sealbox`, `authbox`, or `cascade`). Suites containing `HQC-5` and all `cascade` suites are marked provisional; ISO FrodoKEM/McEliece and non-NIST `sntrup1277` `sealbox` suites are final.

## Compromise matrices

### Cascaded boxes (`sealbox` and `authbox`)

| Compromised component | Confidentiality | Integrity / Auth | Caveat |
| --- | --- | --- | --- |
| Stage 0 classical curve (CRQC) | Holds (Stage 1 [+ Stage 2]) | Holds (`authbox` PQ sig or `sealbox` PSK) | Passive hiding of Stage 1 ciphertext is lost in public-key modes; `sealbox` PSK mode still hides Stage 1 under the PSK |
| Stage 1 PQ KEM | Holds (Stage 0 [+ Stage 2]) | Holds | 3-stage suites retain CRQC confidentiality via Stage 2 |
| Stage 2 PQ KEM (3-stage) | Holds (Stage 0 + Stage 1) | Holds | Degrades to 2-stage CRQC protection |
| Long-term `senderSK` (`authbox`) | Holds (ephemeral KEM keys) | Attacker can forge new messages | Rotate `senderSK` immediately |
| Long-term `recipSK` | Past ciphertexts exposed | `authbox` sender auth holds (KCI-resistant) | One-shot boxes lack FS; use `cascade` if you need FS |
| `PSK` (`sealbox` PSK mode) | Holds (Stage 0 + PQ stages) | Active Stage 0 gating and sender auth lost | Degrades to anonymous `sealbox` |

### `CascadePQS v2` (`cascade`)

Full handshake and transport details are in [cascade-pqs-spec.md](cascade-pqs-spec.md). `CascadePQS v2` defers PSK verification until Flight 2 after PQ shared secrets enter the chaining key, and pairs that with CPace-decaf448 on suites `0x0012..0x0032`. Neither a passive observer nor an active MITM can mount an offline dictionary attack against a low-entropy PSK.

| Pattern and flight | Confidentiality | Authentication | Identity hiding |
| --- | --- | --- | --- |
| `ModeXX` F1 | None | None | None |
| `ModeXX` F2 | Ephemeral classical + PQ (+ CPace/PSK) | None yet | Passive-only Responder hiding (active MITM learns `rs`) |
| `ModeXX` F3 (`Block3A` + `Block3B`) | Ephemeral + Responder static (classical + PQ) | `Block3A` authenticates before static PQ decaps; Initiator proves `is` after F4 | Initiator static `is` hidden from active MITM |
| `ModeXX` F4 | Full FS (classical + PQ) | Full PQ Responder auth + implicit PQ Initiator auth | Encrypted under F4 keys |
| `ModeIK` F1 | Classical + PQ to known `rs` (no 0-RTT app payload) | None yet | Initiator static `is` and `PSKHint` encrypted under Stage 0 + PQ stages |
| `ModeIK` F2 | Full FS (classical + PQ + CPace/PSK) | Full PQ Responder auth + implicit PQ Initiator auth | Encrypted under F2 keys |
| Transport (XX or IK) | Full FS; 2-epoch PCS in datagram mode after KEM ratchet | Explicit mutual PQ auth once Responder opens Initiator's first transport frame | Encrypted; optional `HeaderMask` hides epoch/seq (`IND-$`) |

Compromise survival in `CascadePQS v2`:

| Compromised component | Past sessions | Active and future sessions |
| --- | --- | --- |
| Stage 0 classical curve (CRQC) | Confidentiality holds (PQ stages + FS) | Mutual auth, FS, and PCS hold via PQ stages; offline PAKE protection on weak PSKs depends on CPace-decaf448 |
| Stage 1 PQ KEM | Holds (Stage 0 [+ Stage 2]) | 3-stage suites (`0x0031`, `0x0032`) stay quantum-safe via `HQC-5` |
| Static `Identity` key | Past traffic stays safe (FS) | Attacker can impersonate that peer in new handshakes; KCI resistance blocks impersonating other peers to the victim |
| Ephemeral transport state | Prior `2^18`-packet segments already wiped | Datagram mode heals both directions after one bilateral KEM ratchet; no PCS in stream mode |
| Weak `PSK` (CPace suites `0x0012..0x0032`) | Offline guessing blocked by CPace + deferred F2 check | Online attacker gets at most one guess per handshake; no CPace on FIPS `P-521` (`0x0011`), so `PSK` requires at least 32 high-entropy bytes |

## IPR and upstream specifications

RFC 10073 composite signatures (`sign/hybrid/mldsaed25519` and `sign/hybrid/mldsaed448`) are referenced in IETF IPR disclosure `#4761` (ISARA). This repository is dual-licensed under `MIT OR Apache-2.0`, whose patent grant covers contributor patents rather than third-party claims.

`kem/hqc` tracks HQC Specification v5.1 (reference `v5.1.1`: `HQC-1`, `HQC-3`, `HQC-5` over `GF(2^8)` mod `0x11b`, `alpha = 0x03`, compressed 32-byte `dk_KEM`). Every suite that includes `HQC-5` (`0x0031`, `0x0032`, `0x0044`, `0x0045`, `0x0084`, `0x0085`) stays provisional until NIST publishes final FIPS 207. `kem/frodo` and `kem/mceliece` follow ISO/IEC 18033-2:2006/Amd 2:2026 and back the frozen ISO `sealbox` suites `0x0046..0x0048`.

## FIPS 140 runtime modes

A suite named `FIPS()` can delegate its primitives to Go's FIPS module and still fail under `GODEBUG=fips140=only`. For example, the box formats supply their own GCM nonces, which Go forbids in strict mode. Conversely, Go doesn't block independent implementations such as AEGIS-256. Check `Security().FIPS` against your policy before selecting a suite. `pqc.FIPSDelegated` describes delegation with `fips140=on`, not a guarantee that every operation works in strict mode.

| Primitive or operation | Default (`fips140=off`) | `GODEBUG=fips140=on` | `GODEBUG=fips140=only` |
| --- | --- | --- | --- |
| ML-KEM-768 and ML-KEM-1024 with seed keys | Cleanroom | `crypto/mlkem` | `crypto/mlkem` |
| ML-KEM-512 | Cleanroom | Cleanroom | Still runs locally |
| Pure ML-DSA with seed keys | Cleanroom | `crypto/mldsa` on Go 1.27+, cleanroom on Go 1.26 | Same as `on` |
| ML-DSA `ExternalMu` and HashML-DSA on Go 1.27+ | Cleanroom | Delegated signing, local verification | Delegated signing, verification rejected |
| P-521, SHA-512, SHA-512/256 and HKDF-SHA-512 | Go standard library | Go FIPS module | Go FIPS module with input restrictions |
| SHA-3 and SHAKE in boxes, HPKE and ML-DSA/Ed25519 seed expansion | Cleanroom | `crypto/sha3` | `crypto/sha3` |
| XAES-256-GCM and XAES-256-GCM-CTX | Standard library AES and GCM | Delegated | Constructors rejected |
| `secretbox.FIPS()`, `sealbox.FIPS()`, `authbox.FIPS()` | Local box formats | Delegated primitives (ML-DSA requires Go 1.27+) | Seal, open and streams rejected |
| `suites.AuthBoxHybridFIPS()` | Local hybrid | Ed448 stays local | Seal, open and streams rejected |
| `secretbox.XChaCha()` | XChaCha20-Poly1305 | Same as default | Seal, open and streams rejected |
| `cascade.FIPS()` and `suites.CascadeHybridAES()` | AES-GCM with P-521 or Decaf448 | Delegated AES-GCM, Decaf448 stays local | Handshake constructors rejected |
| `cascade.Default()`, AEGIS-256 and AES-GCM-SIV | Local | Local | Still run, without FIPS approval |
| X-Wing and OpenSSH hybrid KEMs | X25519 hybrid | X25519 hybrid | Key generation and import rejected |
| LMS and XMSS private key storage | AES-GCM key blobs | Delegated AES-GCM | Key generation and opening rejected |
| HPKE base mode with standard NIST suites | Local | `crypto/hpke` | Delegated AES-GCM or `ExportOnly` |
| HPKE with X-Wing or ChaCha20-Poly1305 | Local | Local or delegated | Rejected, including X-Wing key derivation |
| Other local HPKE paths, including PSK mode | Local | Local | Only `ExportOnly` runs |

For example, switching a working HPKE sender from base mode to PSK mode moves AES-GCM out of `crypto/hpke`. Strict mode then rejects the sender even if the key and cipher haven't changed. Delegation requires ML-KEM-768, ML-KEM-1024, ML-KEM-768/P-256 or ML-KEM-1024/P-384 with HKDF-SHA-256/384/512 or SHAKE128/256.

### Where strict mode returns an error

Box keys and Cascade identities can still be generated, serialized and parsed. After basic key and suite checks, an unsupported operation returns `pqc.ErrUnsupportedSuite` before processing packet lengths, headers or tags, reading or writing a stream, or starting a key exchange. HPKE checks for destroyed keys first and rejects unsupported suites before inspecting PSK arguments or ciphertext lengths. LMS and XMSS check the wrapping key length first and leave the `StateStore` untouched on rejection. Public signature verification remains available.

Cascade requires at least 32 bytes of high-entropy PSK material outside CPace. Strict mode applies that minimum even to CPace passwords, covering Go's 14-byte HKDF minimum. A short static PSK returns `pqc.ErrInvalidKey`. If a resolver returns a short PSK where the minimum applies, the server substitutes a random 32-byte PSK and completes Flight 1. The client sees `pqc.ErrOpenFailed` on Flight 2, just as it would for a wrong PSK.

### Key formats and signature verification

Prefer seed-only ML-KEM and ML-DSA keys for strict deployments. Even with delegation enabled, `NewPrivateKeyFromExpanded` decodes locally. Comparing a standard-library seed key with an expanded key using `Equal` can rederive key material with the cleanroom Keccak implementation. `x509key.ParsePKCS8PrivateKey` also makes that comparison for the RFC 9881 and RFC 9935 `both` encodings.

On Go 1.27+, delegated ML-DSA signing rejects expanded-only keys and custom randomness readers. With a supported seed key, `Sign`, `SignMessage` and `SignDeterministic` can sign an external or prehashed representative through `crypto.MLDSAMu`. Go's `crypto/mldsa.Verify` only supports pure ML-DSA. `Verify` and `VerifyDigest` therefore use the local verifier for these other modes with `fips140=on` and return `pqc.ErrUnsupportedSuite` with `fips140=only`. Use pure ML-DSA if the same strict process needs to verify its signatures.
