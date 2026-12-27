# GoSuda Post Quantum Library

Post-quantum cryptography for Go: NIST standards, root X448/Ed448, and key-committing serial cascaded boxes.

`gosuda.org/pqc` provides Go services with finalized NIST primitives alongside high-level boxes (`secretbox`, `sealbox`, `authbox`, `authbox/psk`) so application code doesn't have to glue KEMs, transcripts, and AEADs together manually. We kept non-lattice conservative schemes and experimental drafts in separate Go modules so standard binaries only link what they import.

- **Isolated Go modules**: `gosuda.org/pqc` ships frozen `WireVersion = 0x01` standards, `gosuda.org/pqc/conservative` holds non-lattice KEMs and stateful hash signatures, and `gosuda.org/pqc/exp` stays at `v0` for experimental protocols.
- **Zeroizable cores by default**: ML-KEM and ML-DSA run our cleanroom cores out of the box so `Destroy()` can wipe private key buffers directly. Setting `GODEBUG=fips140=on` switches approved suites over to Go's FIPS 140 module at key-construction time.
- **Small dependency footprint**: the root `go.mod` only pulls `golang.org/x/sys` and `golang.org/x/crypto` (restricted to `chacha20poly1305`), with no mutable package globals outside CPU feature detection.
- **Checked against formal specs**: generated Go SSA kernels, linked Linux ELF assembly leaves, and protocol models are checked against Lean 4 and YAML specs using `tools/pqctv`, ProVerif, and `tools/ctaudit`.

```go
key, _ := secretbox.GenerateKey(secretbox.SuiteAEGIS256CMT())
defer key.Destroy()

ct, _ := secretbox.Seal(key, []byte("batch-04"), []byte("orders"))
pt, _ := secretbox.Open(key, ct, []byte("orders"))
// pt == []byte("batch-04")
```

## Install

Requires Go 1.26 or newer. On Go 1.27+, `sign/mldsa/stdinterop` converts keys to and from stdlib `crypto/mldsa`.

```sh
go get gosuda.org/pqc
```

Add the conservative or experimental modules only if your binary needs them:

```sh
go get gosuda.org/pqc/conservative
go get gosuda.org/pqc/exp
```

## Quick start

Encrypt and sign a payload using `authbox` with `X448 -> ML-KEM-1024`, `AEGIS-256-CMT`, and inside-bound `ML-DSA-87+Ed448`:

```go
package main

import (
	"fmt"

	"gosuda.org/pqc/authbox"
)

func main() {
	suite := authbox.SuiteMLDSA87Ed448X448MLKEM1024()

	sender, err := authbox.GenerateSigningKey(suite)
	if err != nil {
		panic(err)
	}
	defer sender.Destroy()

	recipient, err := authbox.GenerateRecipientKey(suite)
	if err != nil {
		panic(err)
	}
	defer recipient.Destroy()

	aad := []byte("audit-log:2026")
	ct, err := authbox.Seal(sender, recipient.PublicKey(), []byte("snapshot-91"), aad)
	if err != nil {
		panic(err)
	}

	pt, err := authbox.Open(sender.VerifyKey(), recipient, ct, aad)
	if err != nil {
		panic(err)
	}
	fmt.Println(string(pt))
}
```

## Features

### Root module (`gosuda.org/pqc`)

The root module avoids 256-bit curves in its high-level box defaults. `sealbox`, `authbox`, and `authbox/psk` run a serial cascaded header over `X448`, `P-384`, or `P-521` followed by `ML-KEM-1024`, then encrypt the payload once under a key-committing AEAD (`AEGIS-256-CMT`, `XChaCha20-Poly1305-CTX`, `AES-256-GCM-CTX`, or `AES-256-GCM-SIV-CTX`).

Standalone primitives live under `x448`, `ed448` (RFC 8032 Ed448 and Ed448ph), `kem/mlkem` (FIPS 203), `sign/mldsa` (FIPS 204), `sign/slhdsa` (all 12 FIPS 205 sets), and RFC 10073 composite signers (`sign/hybrid/mldsaed448` and `sign/hybrid/mldsaed25519`). We kept `kem/hybrid/xwing`, `kem/hybrid/mlkemecdh`, and `hpke` (RFC 9180bis) for external wire interop. Key serialization lives in `x509key` (strict DER/PEM for RFC 8410, 5958, 9881, and 9935), and `registry` provides explicit suite dispatch with no `init()` side effects.

### Conservative module (`gosuda.org/pqc/conservative`)

If you want hedge coverage against a lattice break or need stateful hash-based signatures, import `gosuda.org/pqc/conservative`. `conservative/suite` adds 3-stage Category 5 cascades (`X448 -> ML-KEM-1024 -> HQC-5` and `X448 -> sntrup1013 -> HQC-5`) alongside ISO/IEC 18033-2 frozen suites built on FrodoKEM and Classic McEliece. HQC-5 suites track HQC Specification v5.1 and remain marked provisional until NIST finalizes FIPS 207; pick a FrodoKEM or McEliece suite if your wire format cannot change before FIPS 207 lands.

The module also exposes standalone `sntrup`, OpenSSH `sntrup761x25519-sha512`, `hqc` (`HQC-1`, `HQC-3`, `HQC-5`), `frodo`, `mceliece` (with a reusable caller-owned `Workspace` and 128-bit Freivalds PK/SK checks), and stateful `lms` and `xmss` tied to crash-safe `FileStateStore` leases.

### Experimental module (`gosuda.org/pqc/exp`)

`gosuda.org/pqc/exp` stays at `v0` permanently and breaks wire formats whenever drafts move. It contains `exp/cascade` (the interactive `CascadePQS` session protocol, specified in [cascade-pqs-spec.md](docs/cascade-pqs-spec.md)) plus tracking implementations for FIPS 206 `fndsa` and NIST Round 3 signature candidates (`faest`, `mayo`, `sdith`, `uov`). The `exp/sign/*` packages are not constant-time.

## Usage

### Picking a high-level API

| Package | When to use it |
| --- | --- |
| `secretbox` | Both peers already share a 32-byte symmetric key (includes `DeterministicKey` for MRAE) |
| `sealbox` | Anonymous sender encrypting to a recipient public key |
| `authbox` | Recipient must verify sender identity (non-repudiable signcryption) |
| `authbox/psk` | Deniable sender authentication with early PSK gating before PQ decapsulation |
| `hpke` | Wire interop with external RFC 9180bis implementations |

### Registering a conservative 3-stage suite

Because nothing registers through `init()`, binaries that want conservative suites add `suite.Suites()` into a local `registry.Registry`:

```go
package main

import (
	"fmt"
	"log"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/suite"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
)

func main() {
	reg := registry.NewTier1()
	if err := reg.Add(suite.Suites()...); err != nil {
		log.Fatal(err)
	}
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024HQC5)
	if !ok {
		log.Fatal("missing HQC-5 suite")
	}

	sk, err := sealbox.GenerateKey(s)
	if err != nil {
		log.Fatal(err)
	}
	defer sk.Destroy()

	ct, err := sealbox.Seal(sk.PublicKey(), []byte("archive-chunk-12"), nil)
	if err != nil {
		log.Fatal(err)
	}
	pt, err := sealbox.Open(sk, ct, nil)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(string(pt))
}
```

### Streaming authenticated encryption

`authbox.NewStreamWriter` and `authbox.NewStreamReader` split large streams into fixed chunks and verify the AEAD tag on each chunk before checking its signature. Turning on `EphemeralDelegate` signs one ephemeral key in the delegate frame so later chunks don't invoke the long-term composite signer:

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
	s := authbox.SuiteMLDSA87Ed448X448MLKEM1024()
	sender, err := authbox.GenerateSigningKey(s)
	if err != nil {
		log.Fatal(err)
	}
	defer sender.Destroy()

	recipient, err := authbox.GenerateRecipientKey(s)
	if err != nil {
		log.Fatal(err)
	}
	defer recipient.Destroy()

	var buf bytes.Buffer
	opts := &authbox.StreamOptions{ChunkSize: 64 << 10, EphemeralDelegate: true}
	w, err := authbox.NewStreamWriter(&buf, sender, recipient.PublicKey(), []byte("/v1/backup"), opts)
	if err != nil {
		log.Fatal(err)
	}
	if _, err := w.Write([]byte("part-a:4500\npart-b:12000\n")); err != nil {
		log.Fatal(err)
	}
	if err := w.Close(); err != nil {
		log.Fatal(err)
	}

	r, err := authbox.NewStreamReader(&buf, sender.VerifyKey(), recipient, []byte("/v1/backup"))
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

### Further reading

- [docs/security-models.md](docs/security-models.md): security notions, KEM randomness-only rules, compromise tables, and `GODEBUG=fips140=on` delegation.
- [docs/wire-spec.md](docs/wire-spec.md): frozen `WireVersion = 0x01` packet, key, STREAM, and stateful persistence formats.
- [docs/cascade-pqs-spec.md](docs/cascade-pqs-spec.md): experimental `CascadePQS` session protocol.
- [SECURITY.md](SECURITY.md): operational hazards, verification TCBs, and vulnerability reporting.
- [CHANGELOG.md](CHANGELOG.md): release notes.

## Development

With Go 1.26+ installed:

```sh
make build
make test
make test-purego
make test-race
make ctaudit
```

The proof targets (`make lean4`, `make pqctv`, `make smt-asm`, `make gobra`, `make cryptoline`, `make binsec`, `make proverif`) verify committed proof artifacts when external solvers aren't installed locally, and `./scripts/fuzz_parsers.sh` runs parser corpus replay and optional bounded fuzzing across all three modules. Run `./scripts/reproduce_audit.sh --require-external-tools` in an environment with the external provers installed to require live proofs across every layer.

### Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Keep `make ctaudit` green, avoid mutable package globals, keep inner loops free of bounds checks, and don't change `META.yml` KAT digests unless the algorithm spec itself changed.

## License

Dual-licensed under `MIT OR Apache-2.0`:

- [LICENSE-MIT](LICENSE-MIT)
- [LICENSE-APACHE](LICENSE-APACHE)
