# GoSuda Post Quantum Library

Post-quantum cryptography and hybrid transport boxes for Go (`gosuda.org/pqc`).

Start with one of the high-level box packages (`secretbox`, `sealbox`, `authbox`, or `cascade`) unless you need a raw primitive or wire compatibility with another peer. Hand-rolling KEM combiners, transcript hashes, and AEAD nonces is where most integration bugs show up.

Wire v3 rejects v2 packets and serialized box keys. Upgrade peers together and provision v3 keys before writing v3 data. HPKE and stateful signature storage are unchanged.

The default ML-KEM and ML-DSA implementations let `Destroy()` wipe private key buffers directly. See [FIPS 140 runtime modes](docs/security-models.md#fips-140-runtime-modes) before enabling delegation with `GODEBUG=fips140=on`.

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

	ct, err := sender.SealTo(recipient.PublicKey(), []byte("hello"), []byte("meta"))
	if err != nil {
		log.Fatal(err)
	}

	pt, err := recipient.OpenFrom(sender.VerifyKey(), ct, []byte("meta"))
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(string(pt))
}
```

## Features

| Package | When to use it |
| --- | --- |
| `secretbox` | Encrypt messages or streams when both parties already share a key |
| `sealbox` | Anonymous (`Seal`) and PSK-gated (`SealWithPSK`) public-key encryption plus streaming. Wrong PSKs fail before PQ decapsulation. |
| `authbox` | Inside-bound signcryption (`SealTo`/`OpenFrom` with AEAD-first verification) and chunked streams with optional `WithEphemeralDelegate()` |
| `cascade` | Provisional CascadePQS v3 sessions for datagrams or streams |
| `hpke` | Interop with external RFC 9180bis peers |

Box defaults pair X448 and ML-KEM-1024 with AEGIS-256-CMT. The `NIST()` profiles of `sealbox` and `authbox` use P-521 and XAES-256-GCM-CTX. Check the [runtime restrictions](docs/security-models.md#fips-140-runtime-modes) before choosing one for strict FIPS mode.

Cascade uses CPace-Decaf448 except in `cascade.NIST()`, which uses P-521 and requires high-entropy PSKs. Use `cascade/cookie` for a stateless UDP reachability check or `cascade/netconn` for a stream backed by `net.Conn`.

Opt-in suites add sntrup1277 and three-stage exchanges with HQC-5. HQC-5 tracks v5.1 and remains provisional. `suites.AuthBoxConservative()` and `suites.AuthBoxConservativeAlt()` use standalone SLH-DSA signatures without Ed448. FrodoKEM and Classic McEliece are still available as raw KEMs but have no Wire v3 suite.

Experimental signers under `sign/exp/*` track FIPS 206 (`fndsa`) and NIST Round 3 candidates (`faest`, `mayo`, `sdith`, `uov`). **Do not deploy `sign/exp/*` in production**: all five packages report `ConstantTime: false` and `StatusExperimental`, and `sign/exp/fndsa` runs non-constant-time floating-point FFT and Gaussian sampling.

## Usage

### Opting into a conservative 3-stage suite

`registry.NewDefault()` registers nine suites. This example adds `suites.All()` to select `0x34`, the X448 → ML-KEM-1024 → HQC-5 SealBox profile.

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

	ct, err := sk.PublicKey().Seal([]byte("payload"), nil)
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

### Stateless resumption tickets with CascadePQS

After a `PatternXX` handshake and peer confirmation, both peers can export a resumption PSK with `Session.NextPSK()`. A stateless server can seal it with `secretbox.NIST()`, use the client's serialized static public key as AAD, and give the client the result as a `PSKHint` for `PatternIK` resumption. Return `cascade.ErrPSKNotFound` from `PSKResolver` for an invalid ticket. Cascade then substitutes a random 32-byte dummy PSK instead of aborting on the hint.

```go
package main

import (
	"crypto/rand"
	"fmt"
	"log"

	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/secretbox"
)

func main() {
	serverID, err := cascade.GenerateIdentity()
	if err != nil {
		log.Fatal(err)
	}
	defer serverID.Destroy()

	clientID, err := cascade.GenerateIdentity()
	if err != nil {
		log.Fatal(err)
	}
	defer clientID.Destroy()

	ticketKey, err := secretbox.NIST().GenerateKey()
	if err != nil {
		log.Fatal(err)
	}
	defer ticketKey.Destroy()

	// This stands in for the PSK exported by the previous session.
	rawPSK := make([]byte, 32)
	if _, err := rand.Read(rawPSK); err != nil {
		log.Fatal(err)
	}

	clientPK, err := clientID.PublicKey().MarshalBinary()
	if err != nil {
		log.Fatal(err)
	}
	ticket, err := ticketKey.Seal(rawPSK, clientPK)
	if err != nil {
		log.Fatal(err)
	}

	resPSK, err := cascade.NewPSK(rawPSK)
	if err != nil {
		log.Fatal(err)
	}
	defer resPSK.Destroy()

	cli, err := cascade.NewClient(&cascade.Config{
		LocalIdentity: clientID,
		RemoteStatic:  serverID.PublicKey(),
		PSK:           resPSK,
		PSKHint:       ticket,
	})
	if err != nil {
		log.Fatal(err)
	}
	defer cli.Destroy()

	srv, err := cascade.NewServer(&cascade.Config{
		LocalIdentity: serverID,
		RequirePSK:    true,
		PSKResolver: func(remote *cascade.StaticPublicKey, hint []byte) ([]byte, error) {
			pk, err := remote.MarshalBinary()
			if err != nil {
				return nil, cascade.ErrPSKNotFound
			}
			psk, err := ticketKey.Open(hint, pk)
			if err != nil {
				return nil, cascade.ErrPSKNotFound
			}
			return psk, nil
		},
	})
	if err != nil {
		log.Fatal(err)
	}
	defer srv.Destroy()

	// 1-RTT IK handshake (2 flights).
	f1, err := cli.WriteFlight(nil, nil)
	if err != nil {
		log.Fatal(err)
	}
	if _, err := srv.ReadFlight(f1); err != nil {
		log.Fatal(err)
	}
	f2, err := srv.WriteFlight(nil, nil)
	if err != nil {
		log.Fatal(err)
	}
	if _, err := cli.ReadFlight(f2); err != nil {
		log.Fatal(err)
	}

	cliSess, cliInfo, err := cli.Finish()
	if err != nil {
		log.Fatal(err)
	}
	defer cliSess.Destroy()

	srvSess, _, err := srv.Finish()
	if err != nil {
		log.Fatal(err)
	}
	defer srvSess.Destroy()

	pkt, err := cliSess.Seal([]byte("ping"), nil)
	if err != nil {
		log.Fatal(err)
	}
	_, msg, err := srvSess.Open(pkt, nil)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Printf("psk=%v msg=%s\n", cliInfo.UsedPSK, msg)
}
```

## Packages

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
