# GoSuda Post Quantum Library

Post-quantum cryptography and hybrid transport boxes for Go (`gosuda.org/pqc`).

For two programs that already share a key, start with `secretbox`. Both sides must supply the same associated data. Here the invoice number is authenticated but doesn’t appear in the ciphertext.

```go
key, err := secretbox.GenerateKey()
if err != nil {
	panic(err)
}
defer key.Destroy()

ct, err := key.Seal([]byte("12000"), []byte("invoice/17"))
if err != nil {
	panic(err)
}
pt, err := key.Open(ct, []byte("invoice/17"))
if err != nil {
	panic(err)
}
println(string(pt))
```

## Install

Requires Go 1.26 or later. The [v0.4 migration guide](docs/migration.md) covers the source changes since v0.3. Wire v3 packets and keys are unchanged. Readers still reject v2.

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

## Features

| Package | When to use it |
| --- | --- |
| `secretbox` | Encrypt messages or streams when both parties already share a key |
| `sealbox` | Anonymous (`Seal`) and PSK-gated (`SealWithPSK`) public-key encryption plus streaming. Wrong PSKs fail before PQ decapsulation. |
| `authbox` | Inside-bound signcryption (`SealTo`/`OpenFrom` with AEAD-first verification) and chunked streams with optional `WriterConfig.EphemeralDelegate` |
| `cascade` | Provisional CascadePQS v3 sessions for datagrams or streams |
| `hpke` | Interop with external RFC 9180bis peers |

Box defaults pair X448 and ML-KEM-1024 with AEGIS-256-CMT. The `NIST()` profiles of `sealbox` and `authbox` use P-521 and XAES-256-GCM-CTX. Check the [runtime restrictions](docs/security-models.md#fips-140-runtime-modes) before choosing one for strict FIPS mode.

Cascade uses CPace-Decaf448 except in `cascade.NIST()`, which uses P-521 and requires high-entropy PSKs. Use `cascade/cookie` for a stateless UDP reachability check or `cascade/netconn` for a stream backed by `net.Conn`.

Opt-in suites add sntrup1277 and three-stage exchanges with HQC-5. HQC-5 tracks v5.1 and remains provisional. `suites.AuthBoxConservative()` and `suites.AuthBoxConservativeAlt()` use standalone SLH-DSA signatures without Ed448. FrodoKEM and Classic McEliece are still available as raw KEMs but have no Wire v3 suite.

Experimental signers under `sign/exp/*` track FIPS 206 (`fndsa`) and NIST Round 3 candidates (`faest`, `mayo`, `sdith`, `uov`). **Do not deploy `sign/exp/*` in production**: all five packages report `ConstantTime: false` and `StatusExperimental`, and `sign/exp/fndsa` runs non-constant-time floating-point FFT and Gaussian sampling.

## Usage

### Connecting to a known Cascade peer

Here both peers know each other’s static keys before connecting. In a service, provision the public keys through a trusted channel.

```go
package main

import (
	"context"
	"fmt"
	"io"
	"net"
	"time"

	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/cascade/netconn"
)

func main() {
	server, err := cascade.GenerateIdentity()
	if err != nil {
		panic(err)
	}
	defer server.Destroy()
	client, err := cascade.GenerateIdentity()
	if err != nil {
		panic(err)
	}
	defer client.Destroy()

	listener, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		panic(err)
	}
	defer listener.Close()
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	done := make(chan error, 1)
	go func() {
		raw, err := listener.Accept()
		if err != nil {
			done <- err
			return
		}
		conn, err := netconn.AcceptContext(ctx, raw, cascade.ServerConfig{
			Identity: server,
			Peer:     cascade.PinnedPeer(client.PublicKey()),
		})
		if err != nil {
			done <- err
			return
		}
		defer conn.Close()
		_, err = conn.Write([]byte("ready"))
		done <- err
	}()

	conn, err := netconn.DialContext(ctx, "tcp", listener.Addr().String(), cascade.ClientConfig{
		Identity: client,
		Peer:     cascade.PinnedPeer(server.PublicKey()),
	})
	if err != nil {
		panic(err)
	}
	defer conn.Close()
	var reply [5]byte
	if _, err := io.ReadFull(conn, reply[:]); err != nil {
		panic(err)
	}
	if err := <-done; err != nil {
		panic(err)
	}
	fmt.Println(string(reply[:]))
}
```

The [CascadePQS spec](docs/cascade-pqs-spec.md) covers client confirmation and resumption.

### Opting into a conservative 3-stage suite
`Builder.AddBaseline()` registers nine suites. This example adds `suites.All()` to select `0x34`, the X448 → ML-KEM-1024 → HQC-5 SealBox profile.

```go
package main

import (
	"fmt"

	"gosuda.org/pqc"
	"gosuda.org/pqc/registry"
	"gosuda.org/pqc/suites"
)

func main() {
	b := registry.NewBuilder()
	if err := b.AddBaseline(); err != nil {
		panic(err)
	}
	if err := b.Add(suites.All()...); err != nil {
		panic(err)
	}
	reg := b.Build()
	s, ok := reg.LookupSealBox(pqc.SuiteSealBoxX448MLKEM1024HQC5)
	if !ok {
		panic("missing HQC-5 suite")
	}

	sk, err := s.GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	ct, err := sk.PublicKey().Seal([]byte("payload"), nil)
	if err != nil {
		panic(err)
	}
	pt, err := sk.Open(ct, nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(string(pt))
}
```

## Packages

Use `pqcfile` for atomic file output. `rng` and `rng/drbg` are optional for applications with their own randomness policy.

Core primitives and interop:
- `curve/x448`, `curve/ed448`, `curve/decaf448`
- `aead/aegis256`, `aead/xaes256gcm`, `aead/aesgcmsiv`
- `kem/mlkem` (FIPS 203), `sign/mldsa` (FIPS 204), `sign/slhdsa` (FIPS 205)
- `kem/hybrid/xwing`, `kem/hybrid/mlkemecdh`, `sign/hybrid/mldsaed448`, `sign/hybrid/mldsaed25519`, `x509key`, `registry`

Conservative suites and stateful signatures:

- `suites`, `kem/sntrup`, `kem/hybrid/openssh`, `kem/hqc` (v5.1), `kem/frodo`, `kem/mceliece`
- `sign/stateful/lms`, `sign/stateful/xmss` backed by crash-safe `FileStateStore` leases

Interactive sessions:

- `cascade`, `cascade/cookie`, `cascade/netconn`

Experimental signers (`ConstantTime: false`):

- `sign/exp/fndsa`, `sign/exp/faest`, `sign/exp/mayo`, `sign/exp/sdith`, `sign/exp/uov`

## Docs

- [Security models](docs/security-models.md): compromise tables and [FIPS 140 runtime restrictions](docs/security-models.md#fips-140-runtime-modes)
- [Wire spec](docs/wire-spec.md): Wire v3 packets and keys, plus independent stateful key storage
- [CascadePQS spec](docs/cascade-pqs-spec.md): interactive session protocol
- [SECURITY.md](SECURITY.md): operational hazards, formal verification TCBs, and vulnerability reporting
- [Release evidence](docs/release-evidence.md): reproducing consumer runs and checking the independent review pin
- [CHANGELOG.md](CHANGELOG.md)

## Development

```sh
make build
make test
make test-purego
make test-race
make ctaudit
```

Run `./scripts/fuzz_parsers.sh` for parser corpus replay and optional bounded fuzzing. The formal targets in `Makefile` check committed proof artifacts when external provers aren't installed locally. With the full prover toolchain on `PATH`, run `./scripts/reproduce_audit.sh --require-external-tools`.

### Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md) for prerequisites, codegen rules, and audit gates.

## License

Dual-licensed under `MIT OR Apache-2.0`: [LICENSE-MIT](LICENSE-MIT) and [LICENSE-APACHE](LICENSE-APACHE).
