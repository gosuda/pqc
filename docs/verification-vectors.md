# Verification vectors

Run `./scripts/test_official_vectors.sh` with Go 1.27 to reproduce the extended checks. The script downloads 19 NIST files, verifies [their SHA-256 digests](../scripts/official_vectors.sha256) and runs the tests with `pqckat` and `PQC_FULL_KAT=1`. A missing test, skipped case, failed download or digest mismatch fails the job. Never use `pqckat` in a production build.

For offline replay, put the original projections in one directory using the filenames in the digest list. Set `PQC_ACVP_DIR` to that directory when invoking the script. It will verify the files without fetching replacements. Ordinary `go test` uses local fixtures. For example, it exercises four McEliece sets at count 0 and stops the X448 chain at 1,000 iterations.

The source matters when diagnosing a failure. A published case has an upstream expected result, even if the converted fixture stores only its digest. A reference-generated case comes from running an independent implementation. Derived checks add expectations such as implicit rejection. Archive fixtures answer a different question: can this version still read v0.3.0 traffic?

## NIST projections

The final and tr1 projections are published by [ACVP-Server at 3adf0837](https://github.com/usnistgov/ACVP-Server/tree/3adf0837732eab0f801b387692b2db2166687208/gen-val/json-files). Each file is the directory's `internalProjection.json` (`InternalProjection.json` for SLH-DSA tr1 key generation). Counts are records per publication, not unique messages or a validation certificate. The tests use the supplied randomness and distinguish internal signing inputs from public API messages.

| Algorithm | Published cases exercised | Excluded |
| --- | --- | --- |
| ML-KEM | 75 key generation, 165 encapsulation, decapsulation and key checks, 261 more in tr1 | None |
| ML-DSA | 75 key generation, 360 signature generation, 720 more in tr1, 180 verification | None |
| SLH-DSA | 120 key generation, 624 signature generation and 504 verification in each edition | tr1 `-24` sets: 30, 312 and 252 respectively |

For each SLH-DSA edition, verification includes 72 valid and 432 invalid signatures. The [offline 256s subset](../sign/slhdsa/testdata/acvp_256s.json) uses FIPS 205 SigGen IDs 195 and 252 and SigVer IDs 309, 310, 394 and 398. Both SHA2-256s and SHAKE-256s have a nonempty context, a deterministic signature and both verification outcomes.

The six SHA3-256/512 and SHAKE-128/256 projections contain 1,005 complete output checks. For 1,091 more cases the requested length ends mid-byte. The tests compare the whole-byte prefix and omit the final partial byte. The sponge API cannot absorb the remaining 3,862 non-byte-aligned inputs. The tests stream large messages and check every published Monte Carlo checkpoint.

We converted the [CAVP SHA-3](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/sha3/sha-3bytetestvectors.zip) and [SHAKE](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/sha3/shakebytetestvectors.zip) byte-oriented source zip files supply 238 SHA3-256, 174 SHA3-512, 1,564 SHAKE128 and 1,620 SHAKE256 tests. Each algorithm contributes one Monte Carlo chain with 100 checkpoints, counted as one test. `internal/acvptest/testdata/cavp.json.gz` preserves the messages and expected outputs in RSP order within each file. Archive SHA-256 values, respectively:

```
cd07701af2e47f5cc889d642528b4bf11f8b6eb55797c7307a96828ed8d8fc8c
debfebc3157b3ceea002b84ca38476420389a3bf7e97dc5f53ea4689a16de4c7
```

[RFC 9861 Section 5](https://www.rfc-editor.org/rfc/rfc9861#section-5) supplies 31 TurboSHAKE cases converted to compact pattern descriptions, including the last 32 bytes of long outputs. The library does not implement the KT tree modes or SHA3-224/384 in its internal sponge.

## Random bit generators

The [DRBG corpus](../rng/drbg/testdata/cavs-14.3.txt) contains 540 cases from [NIST CAVS 14.3](https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Algorithm-Validation-Program/documents/drbg/drbgtestvectors.zip). The [extractor](../rng/drbg/testdata/extract.sh) checks the archive hash before selecting 15 records per profile and reseed mode. These cases use no personalization or additional input. Passing them checks the generator mechanics, not the quality of an entropy source or the certification of a complete random bit generator.

## KEM submissions

We converted the published response files into smaller fixtures for local use. The package manifests distinguish the existing cleanroom digest from published fixtures. A digest of a large public key checks the bytes without storing another copy of the key.

| Source | Checks |
| --- | --- |
| [Classic McEliece, 20221023](../kem/mceliece/META.yml) | Counts 0 to 9 in ten sets. Replay from the successful delta in the expanded key, compare public and private key digests, import the expanded key and decapsulate the published ciphertext. |
| [Salted FrodoKEM](../kem/frodo/META.yml) | Counts 0 to 99 for AES and SHAKE at 640, 976 and 1344. Replay the submission's harness seed and compare key, ciphertext and shared secret outputs. |
| [NTRU Prime, 20201007](../kem/sntrup/META.yml) | Counts 0 to 99 for sntrup761, 1013 and 1277. Import the expanded keys and decapsulate. The 900 records for nine other sets do not apply. **Derived:** implicit-rejection expectations are not RSP fields. |
| [HQC v5.1.1](../kem/hqc/META.yml) | For each of HQC-1, 3 and 5, check RSP counts 0 to 2 directly and 3 to 99 by seed and SHA-256 of `pk || sk || ct || ss`. **Published:** all 800 Reed-Solomon cases per set from `kats/rs/hqc-*/rs.tv`. The reference and optimized KEM files are duplicates. |

The McEliece submission uses `0x00000000ffffffff` for non-`f` pivots. New keys use that marker. Imported v0.3.0 keys retain their original all-ones marker on export. Upgrade readers first if you exchange raw expanded keys. No Wire v3 suite uses McEliece.

## Hybrid KEMs and HPKE

[SSH NTRU Prime draft 06](../kem/hybrid/openssh/META.yml) publishes the component secrets but not the private keys. The Appendix A test checks the public key and ciphertext layouts and the SHA-512 combiner. [X-Wing draft 11](../kem/hybrid/xwing/META.yml) supplies enough inputs to replay key derivation, deterministic encapsulation and decapsulation for all three Appendix C records.

The [HPKE fixture manifest](../hpke/testdata/META.yml) pins two working-group publications, including draft 05. Each contains 13 records, 130 encryptions and 65 exports. Nine records exercise the KEM, including the [ML-KEM/ECDH combinations](../kem/hybrid/mlkemecdh/META.yml). The four classical records start at the published shared secret.

The converted RFC 9180 corpus also starts at the key schedule. Its 64 Base and PSK records check 12,336 encryptions and 192 exports. The library doesn't implement the RFC's classical DHKEMs, Auth or AuthPSK.

## Signatures and key formats

- [RFC 10073 Appendix E](https://www.rfc-editor.org/rfc/rfc10073#appendix-E): ML-DSA-65 with Ed25519 and ML-DSA-87 with Ed448. The converted fixtures cover both contexts, raw keys, signatures, SubjectPublicKeyInfo and PKCS#8. Other composites are not implemented.
- [RFC 9881](https://www.rfc-editor.org/rfc/rfc9881#appendix-C), [RFC 9935](https://www.rfc-editor.org/rfc/rfc9935#appendix-C) and [RFC 9909](https://www.rfc-editor.org/rfc/rfc9909#appendix-C): the published DER examples cover seven public keys, 19 valid private keys and seven certificates. Tests check the embedded public key and signature, not certificate path validation. The importer rejects the six inconsistent keys and RFC 9935 C.4.1 example 2. The latter passes structural validation but fails the key pair check.
- [LMS and HSS sources](../sign/stateful/lms/META.yml): converting both RFC 8554 Appendix F examples yields four LMS component signatures. Only case 1 uses a supported full HSS hierarchy. RFC 9858 A.1 supplies one raw LMS case after removing one-level HSS framing. A.2 through A.4 use unsupported parameters. Published NIST unit tests supply one more signature and three keys. All 87 ACVP LMS records use unsupported W1 or W2.
- One SHAKE LMS fixture from the Cisco reference and five [XMSS and XMSSMT fixtures](../sign/stateful/xmss/META.yml) were generated with reference implementations. The manifests give reproduction instructions. Nine other XMSS driver profiles are unsupported and seven WOTS+ cases are not XMSS signatures.
### Experimental tracks

The `gosuda.pqc.exp.*` domains differ from the submissions. We converted only the fields that match:

- [FAEST round three](https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/FAEST_round3.zip): the 128f and 128s files share 100 identical key pairs. The test converts `x || k` to `k || x` and checks the AES output against the published public key. The other key layouts differ.
- [Falcon round three](https://csrc.nist.gov/CSRC/media/Projects/post-quantum-cryptography/documents/round-3/submissions/Falcon-Round3.zip): decode and repack all 100 public polynomials at each of 512 and 1024. The local secret format and signing transcript differ.

Both fixtures follow RSP counts 0 through 99. Neither test checks submission signatures. In the [additional signature submissions](https://csrc.nist.gov/projects/pqc-dig-sig/round-3-additional-signatures), MAYO and UOV compact keys use a different expansion from the public seed. Matching byte lengths alone do not give the same verification key. SDitH public key sizes differ at every supported level. Those tracks retain their local regression digests.

## Curves and authenticated encryption

The following tests compare decoded fixtures with published results.

| Source | Coverage |
| --- | --- |
| [RFC 7748](https://www.rfc-editor.org/rfc/rfc7748) | Two X448 cases, key exchange and checkpoints at 1, 1,000 and 1,000,000 iterations. |
| [RFC 8032](https://www.rfc-editor.org/rfc/rfc8032) | Nine Ed448 and two Ed448ph signatures. |
| [RFC 9496 Appendix B](https://www.rfc-editor.org/rfc/rfc9496#appendix-B) | 16 generator multiples, 21 invalid encodings and seven decaf448 derivations. |
| [CPace draft 18](https://www.ietf.org/archive/id/draft-irtf-cfrg-cpace-18.html) and [draft 21](https://www.ietf.org/archive/id/draft-irtf-cfrg-cpace-21.html) | One Decaf448 exchange per edition and three shared scalar multiplication cases. These check group operations, not a Cascade session. |
| [RFC 8452](https://www.rfc-editor.org/rfc/rfc8452) | Two POLYVAL examples, 24 AES-256-GCM-SIV cases and two counter-wrap cases. The 24 AES-128 cases in C.1 use an unsupported key size. |
| [RFC 10032](https://www.rfc-editor.org/rfc/rfc10032) | AES round and AEGIS-256 update, five valid and four invalid AEAD cases. All nine use the 256-bit tag. The API does not accept the nine alternate 128-bit tags. |
| [C2SP XAES-256-GCM](https://c2sp.org/XAES-256-GCM) | Two fixed cases and accumulated checks at 10,000 and 1,000,000 iterations. |

## Wire regressions

The [archive generator](../suites/testdata/generate_wire_test.go) runs against [v0.3.0](https://github.com/gosuda/pqc/tree/00651a31f1de14f63f05686f19f7db3be37def34), not the code under test. The 15 box IDs cover 38 serialized keys and 37 packets. Two packets carry full 64 KiB delegated frames for `0x44` and `0x45`, so fuzz workers don’t need to sign anything at startup. Six Cascade IDs cover 12 keys, 36 XX and IK flights, 24 peer transcript hashes and 18 traffic records. Cascade replay uses the archive's test RNG configuration in a separate process when FIPS mode changes randomness consumption. It does not test FIPS delegation.

These are compatibility checks against a previous release, not external protocol vectors.

## Third-party checks

The 36 Wycheproof suites and CIRCL comparisons run separately from the published-vector job.

Run `GOWORK=off go mod download` and `./scripts/test_interop40.sh interop.json` for the [pinned external implementations](../test/interop40/sources.json). The driver builds OpenSSL and the PQClean C code and uses Bouncy Castle with a JDK. `INTEROP40_CACHE` selects a directory for the downloaded sources. Set `INTEROP40_OFFLINE=1` to require those files without fetching them.

Each record names the key producer, encoding and operation performed by the other implementation. OpenSSL and Bouncy Castle exchange SPKI and PKCS#8 in DER and PEM. The C check uses raw public and expanded private ML-KEM keys. A failed lookup of an OpenSSL algorithm name says nothing about other aliases or codecs. The report separates those probes and untested combinations from the successful operations.

A failed profile may leave test-only reproduction files next to the report. Treat them as private: they include generated private keys. Do not attach them to a public report.
