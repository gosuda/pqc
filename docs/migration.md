# Moving from v0.3.3 to v0.4

Keep your Wire v3 keys. A 34-byte SecretBox key file still contains a two-byte header and 32 bytes of key material. Use `suite.ParseKey(file)` for the file and `suite.ImportKey(raw)` for the 32 bytes alone. Passing one representation to the other decoder is an error.

The Go API changes at compile time. Before you roll out the new reader, check any stored expanded ML-KEM keys. Older releases accepted some inconsistent keys. Also look for code that ignores the result of a stream `Close`.

## Key storage

| Old call | Replacement |
| --- | --- |
| `mlkem.NewPrivateKey(p, seed)` | `p.ImportSeed(seed)` |
| `mlkem.NewPublicKey(p, raw)` | `p.ImportPublicKey(raw)` |
| `mlkem.NewPrivateKeyFromExpanded(p, raw)` | `p.ImportExpandedKey(raw)` |
| `pk.Bytes()` on a raw primitive | `raw, err := pk.ExportRaw()` |
| `sk.Seed()` or `sk.ExpandedBytes()` | `sk.ExportSeed()` or `sk.ExportExpanded()` |
| `sk.MarshalBinary()` on a Box key or Cascade identity | `sk.ExportBinary()` |
| `s.UnmarshalPrivateKey(file)` on a SealBox suite | `s.ParsePrivateKey(file)` |
| `s.UnmarshalSigningKey(file)` on an AuthBox suite | `s.ParseSigningKey(file)` |
| `s.UnmarshalRecipientPrivateKey(file)` on an AuthBox suite | `s.ParseRecipientPrivateKey(file)` |
| `s.UnmarshalIdentity(file)` on a Cascade suite | `s.ParseIdentity(file)` |
| `x509key.ParsePKCS8PrivateKey(der)` | Choose a codec first, e.g. `x509key.MLDSA(mldsa.MLDSA65()).ParsePKCS8(der)` |

Public Box keys still implement `MarshalBinary` and `AppendBinary`. Private keys don't implement either interface. Keep exported secret bytes in protected storage and clear the copy you own when finished. `Destroy` can't erase it for you. PKCS#8 and `PRIVATE KEY` PEM here contain unencrypted private keys.

Allocate the seed buffer using `SeedSize()`. An expanded key needs `ExpandedPrivateKeySize()` bytes. An expanded-only ML-KEM key has no recoverable seed (`pqc.ErrNoSeed`). A delegated key may have a seed but no exportable expanded encoding (`pqc.ErrKeyNotExportable`). Requesting `Both` requires the entire expanded representation. The codec won't silently write a seed-only file instead. See the [runtime policy table](security-models.md#fips-140-runtime-modes).

## Calls that now return errors

Handle all three results of `ss, ct, err := pk.Encapsulate()`. The error catches failures such as invalid keys and provider errors. For ML-KEM a modified ciphertext of the correct length still produces an implicit-rejection secret. Authenticate the message before accepting it.

For an ordinary signature, use `sk.Sign(message)` and `pk.Verify(message, sig)`. A context belongs in `SignWithOptions` and `VerifyContext`. The [digest example](../example_digest_test.go) shows why signing a byte slice that happens to contain a digest is different from calling `SignDigest`. Ed448ph's direct `SignPreHash` still takes the original message.

When a Go API expects a standard interface, use `AsSigner`, `AsEncapsulator` or `AsDecapsulator`. In FIPS mode hybrid KEMs and ML-KEM-512 can’t supply a standard encapsulator. Check for conversion errors or a nil decapsulator before use. The adapter borrows the key. In particular, don't defer `Destroy` in a factory that returns only the signer. Go's `Sign` takes a digest in prehash mode and `SignMessage` takes the message.

The standard signer accepts `nil` or `crypto/rand.Reader`. Wrapping that reader in another reader changes its identity. For explicit randomness, pass an `rng.Provider` to the primitive operation. A provider that fails after filling only part of its buffer returns both its original error and `pqc.ErrEntropyUnavailable` through `errors.Is`. It is never retried against a different source. Default calls made later don't remember the provider.

HPKE follows `crypto/hpke`: `sender.Seal(aad, plaintext)` and `recipient.Open(aad, ciphertext)`. The `Append` forms put `dst` first. Box methods still take the message before AAD.

## Completing a stream

`Close` on a writer emits the final frame. On a reader it reports the authentication state already reached. An `io.ReadFull` that fills your buffer may stop before the final frame. In that case `Close` reports `pqc.ErrStreamIncomplete`. Call `VerifyEnd` first to read and authenticate the remainder, or `Abort` to abandon it. `Complete` can already be true with unread plaintext from the authenticated final frame.

For a whole object, `EncryptTo` and `DecryptTo` leave the caller's files open. `DecryptTo` may have written an authenticated prefix before a later error. `DecryptAndCommit` requires storage that keeps writes private until `Commit` succeeds. `pqcfile.Decrypt` uses a temporary file in the destination directory and refuses to overwrite an existing file by default. A `DurabilityError` means publication succeeded but durable storage wasn't confirmed. Don't blindly repeat the operation.

A stream serializes access to its source or destination. Don’t call `Abort` or `Close` on the same stream from its own I/O callback.

The writer chooses `WriterConfig.ChunkSize`. Readers set `ReaderConfig.MaxChunkSize` independently. AuthBox learns the delegation mode from the stream header. Cascade limits frames with `ReaderConfig.MaxFrameSize` instead.

## Cascade and suite selection

[Pin the peer key](../README.md#connecting-to-a-known-cascade-peer) or provide `VerifyPeer`. A verifier waiting for a remote decision must observe its context: the handshake waits for the callback to return. A missing peer policy is an error. Choose `AnyPeer()` only if accepting unknown peers is intentional. On the client a pin selects IK, while `VerifyPeer` and `AnyPeer` select XX. Even with a pinned client the responder must receive the first authenticated transport frame before it can call `NextPSK()`. Check `session.PeerConfirmed()` on the live session.

For a shared random key use `SharedPSK`, for client resumption use `ResumeWith`, and for CPace passwords use `NewPassword` with `PasswordAuth`. A resolver retains ownership of the `*PSK` it returns. Use `ReadFlightContext` to carry a deadline through the lookup. The [IK exchange](cascade-pqs-spec.md#modeik-1-rtt-2-flights) describes what peers observe on a missing key.

Choose a package default such as `secretbox.Default()` for a single suite. Use `registry.NewDefault()` to look up baseline suites by ID. For optional entries populate a `registry.NewBuilder()` with `AddBaseline()` and your entries, then distribute `Build()` snapshots. A failed batch doesn't register a prefix.

## Stored maturity codes

If you saved numeric `pqc.Status` values, migrate them before reading those records with v0.4. An old `1` read without conversion would silently change a provisional profile to final. Use the version that wrote the metadata to choose the mapping. Reject unknown old codes. These numbers aren't part of Wire v3.

| Status | v0.3 | v0.4 |
| --- | ---: | ---: |
| `StatusUnknown` | not defined | 0 |
| `StatusFinal` | 0 | 1 |
| `StatusProvisional` | 1 | 2 |
| `StatusExperimental` | 2 | 3 |

## Allocation measurements

The comparison uses separate Go callers with the same parameters and ownership on each side. Run `python3 scripts/bench_public.py --legacy --root /path/to/v0.3.3 --out before.json` against an unmodified v0.3.3 source tree. From the new checkout run `python3 scripts/bench_public.py --compare before.json --out after.json`. Each report contains 88 measurements for the 44 original `To` methods. The comparison fails on loss of a zero-allocation path.

On Go 1.27, immediate consumption and copying into a reused buffer both cost 0 B/op for local ML-DSA-65 seed export. Keeping a fresh copy costs 32 B and one allocation. The old `SeedTo` path didn't supply an owned copy. For X448 and Ed448 a retained copy costs 64 B. The direct ECDH, signing and KEM buffer methods keep their overlap contracts. We kept `SealTo`, `AppendSealTo` and `NewWriterTo` because `To` identifies the recipient.

FAEST is the [measured exception](../verify/buffer-contracts.json) to replacing `SeedTo` with `ExportSeed`. With FAEST-128f on Go 1.26 and 1.27, `SeedTo` writes to a reused buffer with zero allocations. Calling `ExportSeed` and copying the result takes 32 B and one allocation. Across the 88 cases, both builds retained all 49 zero-allocation paths from v0.3.3 and added five.

Short 32-byte SecretBox messages, preallocated destination, default AEGIS suite:

| Operation | v0.3.3 ns/op | v0.4 ns/op | B/op in both | allocs/op in both |
| --- | ---: | ---: | ---: | ---: |
| Seal, 214-byte AAD | 1684 | 1760 | 0 | 0 |
| Open, 214-byte AAD | 1495 | 1523 | 0 | 0 |
| Seal, 215-byte AAD | 1739 | 1742 | 512 | 1 |
| Open, 215-byte AAD | 1528 | 1542 | 512 | 1 |

We measured the two adjacent AAD lengths because the authenticated header and length fields leave exactly 214 bytes in the stack buffer. The samples above used Go 1.27. CI records concurrent key use, provider calls and frame processing separately. The destruction benchmark instruments a test build to separate lock wait from time spent wiping the original.
