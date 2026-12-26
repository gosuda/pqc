# GoSuda Post Quantum Library

Post-quantum cryptography for Go: NIST standards, non-lattice conservative hybrids, and key-committing boxes.

`gosuda.org/pqc` gives Go services finalized NIST primitives alongside high-level key-committing boxes (`secretbox`, `sealbox`, `authbox`) so callers don't have to assemble KEM-to-AEAD pipelines by hand. Conservative non-lattice algorithms and experimental drafts stay in separate Go modules so binaries only link what they import.

- **Three Go modules**: `gosuda.org/pqc` ships finalized standards with frozen `WireVersion = 0x01` headers; `gosuda.org/pqc/conservative` holds conservative KEMs and stateful hash signatures; `gosuda.org/pqc/exp` stays at `v0` for experimental Round 3 signatures and PQNoise sessions.
- **Zero conservative symbols in root builds**: `tools/ctaudit` inspects a standalone `xwing` binary with `go tool nm` to confirm no conservative or stateful-signature code gets linked in.
- **Two root runtime dependencies**: `go.mod` only requires `golang.org/x/sys` and `golang.org/x/crypto` (restricted to `chacha20poly1305`), with no mutable package globals outside `internal/cpu`.
- **Post-generation verification**: generated Go SSA kernels and linked Linux ELF assembly leaves are checked against `spec/lean4/` via `tools/pqctv`, Gobra, CryptoLine, `Binsec/Rel`, and `ctaudit` instead of trusting codegen templates.

```go
key, _ := secretbox.GenerateKey(secretbox.SuiteAEGIS256CMT())
defer key.Destroy()

ct, _ := secretbox.Seal(key, []byte("hello"), []byte("aad"))
pt, _ := secretbox.Open(key, ct, []byte("aad"))
// pt == []byte("hello")
```

## Install

Requires Go 1.26 or newer. On Go 1.27, `sign/mldsa/stdinterop` bridges `sign/mldsa` with stdlib `crypto/mldsa`.

```sh
go get gosuda.org/pqc
```

Add the conservative or experimental modules only if your binary needs them:

```sh
go get gosuda.org/pqc/conservative
go get gosuda.org/pqc/exp
```

## Quick start

Encrypt and sign a message using `authbox` (`ML-DSA-65+Ed25519`, `X-Wing`, and `AEGIS-256-CMT`):

```go
package main

import (
	"fmt"

	"gosuda.org/pqc/authbox"
)

func main() {
	suite := authbox.SuiteMLDSA65Ed25519XWing()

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

	ct, err := authbox.Seal(sender, recipient.PublicKey(), []byte("hello"), []byte("v1"))
	if err != nil {
		panic(err)
	}

	pt, err := authbox.Open(sender.VerifyKey(), recipient, ct, []byte("v1"))
	if err != nil {
		panic(err)
	}
	fmt.Println(string(pt))
}
```

## Features

### Root module (`gosuda.org/pqc`)

- KEMs: `kem/mlkem` for FIPS 203 ML-KEM-512/768/1024 (delegating 768 and 1024 to stdlib), `kem/hybrid/xwing`, and `kem/hybrid/mlkemecdh` for P-256 and P-384 hybrids.
- Signatures: `sign/mldsa` (FIPS 204 with `Context`, `ExternalMu`, and HashML-DSA), `sign/slhdsa` (all 12 FIPS 205 SHA2 and SHAKE sets), and IETF LAMPS RFC 10073 composites in `sign/hybrid/mldsaed25519` and `sign/hybrid/mldsaed448`.
- High-level messaging and HPKE: `secretbox` (AEGIS-256-CMT, XChaCha20-Poly1305-CTX, AES-256-GCM-CTX, AES-256-GCM-SIV-CTX), `sealbox`, `authbox` with chained-chunk streaming, `authbox/psk`, and RFC 9180bis `hpke` (delegating to stdlib `crypto/hpke` when `GODEBUG=fips140=on`).
- Key codecs and dispatch: canonical DER/PEM codecs in `x509key` and an explicit non-global `registry.Registry`.

### Conservative module (`gosuda.org/pqc/conservative`)

Callers that want non-lattice diversity or stateful hash signatures can opt into `gosuda.org/pqc/conservative` without pulling large tables into standard services. `conservative/kem/sntruphqc` pairs NTRU Prime, HQC, and X448 (`sntrup761+HQC192Draft2025+X448`, along with `1013` and `1277` sets) so confidentiality holds unless all three hardness families fail. Because FIPS 207 is not final yet, HQC `Draft2025` wire headers carry `FlagProvisionalSpec`. If you need a frozen conservative wire format today, use `conservative/kem/frodohybrid` instead (`Frodo976+X448` or `sntrup761+Frodo976+X448`).

The module also includes standalone `sntrup`, OpenSSH `sntrup761x25519-sha512`, `hqc`, `frodo`, Classic McEliece (`mceliece`), stateful `lms` and `xmss` with crash-safe disk state leases, and `conservative/suite` for wiring these KEMs into `hpke`, `sealbox`, `authbox`, and `registry`.

### Experimental module (`gosuda.org/pqc/exp`)

`gosuda.org/pqc/exp` stays at `v0` permanently and is not meant for production protocols that need wire stability. It provides `exp/session` (interactive PQNoise `PQIK` and `PQXX` with asymmetric KEM ratchets, documented in [session-spec.md](docs/session-spec.md)) and tracking implementations for FIPS 206 `fndsa` and NIST Round 3 signature candidates `faest`, `mayo`, `sdith`, and `uov`.

## Usage

### Picking a high-level API

| Package | When to use it |
| --- | --- |
| `secretbox` | Both peers already hold a shared 32-byte symmetric key |
| `sealbox` | Anonymous sender encrypting to a recipient public KEM key |
| `authbox` | Recipient must verify sender identity (non-repudiable signcryption) |
| `authbox/psk` | Deniable sender authentication using a pre-shared key |
| `hpke` | Direct RFC 9180bis wire interoperability with external implementations |

### Conservative 3-way hybrid and explicit registry

Nothing registers via `init()`. Add `conservative/suite` entries to a local `registry.Registry` only in binaries that want conservative suites:

```go
package main

import (
	"fmt"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/suite"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/sealbox"
)

func main() {
	reg := registry.NewTier1()
	if err := reg.Add(suite.Suites()...); err != nil {
		panic(err)
	}
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxSNTRUP761HQC192Draft2025)
	if !ok {
		panic("suite missing")
	}

	sk, err := sealbox.GenerateKey(s)
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	ct, err := sealbox.Seal(sk.PublicKey(), []byte("secret"), []byte("ctx"))
	if err != nil {
		panic(err)
	}
	pt, err := sealbox.Open(sk, ct, []byte("ctx"))
	if err != nil {
		panic(err)
	}
	fmt.Println(string(pt))
}
```

### Streaming authenticated encryption

`authbox.StreamOptions.NewWriter` and `authbox.NewStreamReader` encrypt fixed-size chunks and check AEAD tags before verifying chunk signatures. Setting `EphemeralDelegate: true` signs one ephemeral ML-DSA key in a delegate frame so each chunk avoids running the long-term composite signer:

```go
package main

import (
	"bytes"
	"fmt"
	"io"

	"gosuda.org/pqc/authbox"
)

func main() {
	s := authbox.SuiteMLDSA65Ed25519XWing()
	sender, err := authbox.GenerateSigningKey(s)
	if err != nil {
		panic(err)
	}
	defer sender.Destroy()

	recipient, err := authbox.GenerateRecipientKey(s)
	if err != nil {
		panic(err)
	}
	defer recipient.Destroy()

	var wire bytes.Buffer
	opts := &authbox.StreamOptions{ChunkSize: 64 << 10, EphemeralDelegate: true}
	w, err := opts.NewWriter(&wire, sender, recipient.PublicKey(), []byte("stream-aad"))
	if err != nil {
		panic(err)
	}
	if _, err := w.Write([]byte("chunk data")); err != nil {
		panic(err)
	}
	if err := w.Close(); err != nil {
		panic(err)
	}

	r, err := authbox.NewStreamReader(&wire, sender.VerifyKey(), recipient, []byte("stream-aad"))
	if err != nil {
		panic(err)
	}
	out, err := io.ReadAll(r)
	if err != nil {
		panic(err)
	}
	fmt.Println(string(out))
}
```

Every public package also has runnable `Example*` tests verified by `go test ./...`.

## Verification and trust boundaries

Proof scope, per-layer TCB assumptions, and operational hazards such as VM snapshot rollbacks on stateful signatures are documented in [SECURITY.md](SECURITY.md).

Run the audit bundle from a clean checkout:

```sh
./scripts/reproduce_audit.sh
```

## Development

With a Go 1.26+ toolchain, you can build all modules reproducibly, run the test matrix, and run the static audit suite:

```sh
make build
make test
make test-purego
make test-race
make ctaudit
```

`make gobra`, `make pqctv`, `make cryptoline`, `make binsec`, and `make lean4` check committed proof artifacts when external provers are absent locally. Run `./scripts/reproduce_audit.sh --require-external-tools` or the `*-ci` Makefile targets in an environment with `lake`, `bitwuzla`, `z3`, `clang`, `gobra`, `cv`, and `binsec` installed to require live solver execution.

### Contributing

Keep `make ctaudit` green, avoid mutable package globals, keep inner loops free of bounds checks, and only change `META.yml` KAT digests when an algorithm specification changes intentionally. Open an issue before allocating new `SuiteID` values or touching frozen `WireVersion = 0x01` headers.

## License

We haven't picked or added a license file yet. Treat the code as all-rights-reserved until `LICENSE` lands in the repository.
