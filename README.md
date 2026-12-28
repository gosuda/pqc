# GoSuda Post Quantum Library

Post-quantum cryptography for Go (`gosuda.org/pqc`).

Start with one of the high-level box packages (`secretbox`, `sealbox`, `authbox`) unless you need a raw primitive or wire interop with another implementation. Gluing KEMs, transcripts, and AEADs by hand is where most integration mistakes happen.

Everything ships in one Go module, `gosuda.org/pqc`, with only `golang.org/x/sys` and `golang.org/x/crypto` (`chacha20poly1305` only) in `go.mod`. There is no `init()` registration anywhere in the repo, so a binary that only imports `sealbox` or `kem/hybrid/xwing` won't link conservative KEMs, stateful hash signers, or experimental packages. ML-KEM and ML-DSA run cleanroom cores by default so `Destroy()` can wipe private key buffers directly in memory. If you need Go's FIPS 140 module instead, set `GODEBUG=fips140=on` and approved suites will delegate when keys are created.

```go
key, _ := secretbox.GenerateKey()
defer key.Destroy()

ct, _ := key.Seal([]byte("hello"), []byte("header"))
pt, _ := key.Open(ct, []byte("header"))
// pt == []byte("hello")
```

## Install

Requires Go 1.26+. On Go 1.27+, `sign/mldsa/stdinterop` converts keys to and from `crypto/mldsa`.

```sh
go get gosuda.org/pqc
```

## Quick start

Encrypt and sign with `authbox` (`X448 -> ML-KEM-1024`, `AEGIS-256-CMT`, `ML-DSA-87+Ed448`):

```go
package main

import (
	"fmt"

	"gosuda.org/pqc/authbox"
)

func main() {
	sender, err := authbox.GenerateSigningKey()
	if err != nil {
		panic(err)
	}
	defer sender.Destroy()

	recipient, err := authbox.GenerateRecipientKey()
	if err != nil {
		panic(err)
	}
	defer recipient.Destroy()

	ct, err := sender.SealTo(recipient.PublicKey(), []byte("hello"), []byte("meta"))
	if err != nil {
		panic(err)
	}

	pt, err := recipient.OpenFrom(sender.VerifyKey(), ct, []byte("meta"))
	if err != nil {
		panic(err)
	}
	fmt.Println(string(pt))
}
```

## Choosing a box package

| Package | When to use it |
| --- | --- |
| `secretbox` | Shared 32-byte key (includes `DeterministicKey` for nonce-misuse resistance) |
| `sealbox` | Anonymous or PSK-gated public-key encryption (`Seal`, `SealWithPSK`, and streaming) |
| `authbox` | Authenticated signcryption where the recipient verifies sender identity |
| `hpke` | Interop with external RFC 9180bis peers |

Box defaults intentionally skip 256-bit curves. Pairing `ML-KEM-1024` and a 256-bit key-committing AEAD with a 128-bit classical curve leaves the classical side weaker than the PQ side, so `sealbox` and `authbox` cascade `X448` or `P-521` into `ML-KEM-1024` and encrypt the payload once under a key-committing AEAD (`AEGIS-256-CMT` by default; `XAES-256-GCM-CTX` and `XChaCha20-Poly1305-CTX` are also wired in, with `AES-256-GCM-SIV-Det-CTX` for `DeterministicKey`).

## Package layout

Primitives and interop:

- `curve/x448`, `curve/ed448`, `curve/decaf448`, `aead/aegis256`, `aead/xaes256gcm`, `aead/aesgcmsiv`
- `kem/mlkem` (FIPS 203), `sign/mldsa` (FIPS 204), `sign/slhdsa` (FIPS 205)
- `sign/hybrid/mldsaed448`, `sign/hybrid/mldsaed25519`, `kem/hybrid/xwing`, `kem/hybrid/mlkemecdh`, `x509key`, `registry`

Conservative suites (`suites`, `kem/*`, `sign/stateful/*`):

`suites` adds 3-stage Category 5 cascades (`X448 -> ML-KEM-1024 -> HQC-5`, `X448 -> sntrup1277 -> HQC-5`) and ISO/IEC 18033-2 suites over FrodoKEM and Classic McEliece. HQC-5 tracks v5.1 and remains provisional until FIPS 207 is finalized. If your wire format cannot change before then, pick FrodoKEM or McEliece.

Standalone packages include `kem/sntrup`, OpenSSH `kem/hybrid/openssh`, `kem/hqc`, `kem/frodo`, `kem/mceliece`, and stateful `sign/stateful/lms` and `sign/stateful/xmss` backed by crash-safe `FileStateStore` leases.

Interactive sessions and experimental signers:

`cascade` implements `CascadePQS` (see [docs/cascade-pqs-spec.md](docs/cascade-pqs-spec.md)). `sign/exp/*` holds tracking implementations for FIPS 206 (`sign/exp/fndsa`) and NIST Round 3 signature candidates (`faest`, `mayo`, `sdith`, `uov`). The `sign/exp/*` packages are not constant-time.

## Examples

### Opting into a conservative 3-stage suite

Register `suites.All()` in a local `registry.Registry` when a binary needs conservative suites:

```go
package main

import (
	"fmt"
	"log"

	"gosuda.org/pqc"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/suites"
)

func main() {
	reg := registry.NewDefault()
	if err := reg.Add(suites.All()...); err != nil {
		log.Fatal(err)
	}
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024HQC5)
	if !ok {
		log.Fatal("missing HQC-5 suite")
	}

	sk, err := s.GenerateKey()
	if err != nil {
		log.Fatal(err)
	}
	defer sk.Destroy()

	ct, err := sk.PublicKey().Seal([]byte("hello"), nil)
	if err != nil {
		log.Fatal(err)
	}
	pt, err := sk.Open(ct, nil)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(string(pt))
}
```

### Streaming authenticated encryption

`SigningKey.NewWriterTo` and `RecipientPrivateKey.NewReaderFrom` split streams into fixed chunks and verify each chunk's AEAD tag before checking its signature. With `authbox.WithEphemeralDelegate()` enabled, the delegate frame signs a single ephemeral key so later chunks avoid calling the long-term composite signer:

```go
package main

import (
	"bytes"
	"fmt"
	"io"
	"log"

	"gosuda.org/pqc/authbox"
)

func main() {
	sender, err := authbox.GenerateSigningKey()
	if err != nil {
		log.Fatal(err)
	}
	defer sender.Destroy()

	recipient, err := authbox.GenerateRecipientKey()
	if err != nil {
		log.Fatal(err)
	}
	defer recipient.Destroy()

	var buf bytes.Buffer
	w, err := sender.NewWriterTo(&buf, recipient.PublicKey(), []byte("stream"),
		authbox.WithChunkSize(64<<10),
		authbox.WithEphemeralDelegate(),
	)
	if err != nil {
		log.Fatal(err)
	}
	if _, err := w.Write([]byte("hello world\n")); err != nil {
		log.Fatal(err)
	}
	if err := w.Close(); err != nil {
		log.Fatal(err)
	}

	r, err := recipient.NewReaderFrom(&buf, sender.VerifyKey(), []byte("stream"))
	if err != nil {
		log.Fatal(err)
	}
	out, err := io.ReadAll(r)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Print(string(out))
}
```

## Docs

- [Security models](docs/security-models.md): security notions, compromise tables, and `GODEBUG=fips140=on`
- [Wire spec](docs/wire-spec.md): `WireVersion = 0x02` packets, keys, streaming, and stateful key storage
- [CascadePQS spec](docs/cascade-pqs-spec.md): interactive session protocol
- [SECURITY.md](SECURITY.md): hazards, verification TCBs, vulnerability reporting
- [CHANGELOG.md](CHANGELOG.md)

## Development

```sh
make build
make test
make test-purego
make test-race
make ctaudit
```

Run `./scripts/fuzz_parsers.sh` for parser corpus replay and optional bounded fuzzing. The formal targets in `Makefile` verify committed artifacts when external provers aren't installed locally. If you have the full prover toolchain installed, run `./scripts/reproduce_audit.sh --require-external-tools`.

See [CONTRIBUTING.md](CONTRIBUTING.md) for contribution rules and audit gates.

## License

Dual-licensed under `MIT OR Apache-2.0`: [LICENSE-MIT](LICENSE-MIT) and [LICENSE-APACHE](LICENSE-APACHE).
