# GoSuda Post Quantum Library

Post-quantum cryptography and hybrid transport boxes for Go (`gosuda.org/pqc`).

Start with one of the high-level box packages (`secretbox`, `sealbox`, `authbox`, or `cascade`) unless you need a raw primitive or wire compatibility with another peer. Hand-rolling KEM combiners, transcript hashes, and AEAD nonces is where most integration bugs show up.

- **One Go module** (`gosuda.org/pqc`) requiring only `golang.org/x/sys` and `golang.org/x/crypto/chacha20poly1305`, with no `init()` registration anywhere so small binaries never link conservative KEMs, stateful signers, or experimental code.
- **2-byte wire v2 headers** (`WireVersion = 0x02`) covering 23 immutable suites: 9 baseline suites in `registry.NewDefault()`, 13 opt-in suites in `suites.All()` (22 in `registry.Registry`), plus deterministic `0x0005` (`secretbox.DeterministicKey`, kept out of `registry.Registry` so randomized callers cannot select it by accident).
- **Cleanroom ML-KEM and ML-DSA cores** run by default so `Destroy()` wipes private key buffers directly in memory. Set `GODEBUG=fips140=on` to delegate approved suites to Go's FIPS 140 module instead.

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
| `secretbox` | Shared 256-bit key encryption (`AEGIS-256-CMT`, `XAES-256-GCM-CTX`, `XChaCha20-Poly1305-CTX`), OAE2 streams, and `DeterministicKey` for key-wrap or deduplication |
| `sealbox` | Anonymous (`Seal`) and PSK-gated (`SealWithPSK`) public-key encryption plus streaming. Wrong PSKs fail before PQ decapsulation. |
| `authbox` | Inside-bound signcryption (`SealTo`/`OpenFrom` with AEAD-first verification) and chunked streams with optional `WithEphemeralDelegate()` |
| `cascade` | CascadePQS v2 interactive sessions (`PatternXX` 2-RTT, `PatternIK` 1-RTT, `PSKResolver` and `PSKHint`, PQ KEM ratcheting, datagram or OAE2 stream mode) |
| `hpke` | Interop with external RFC 9180bis peers |

Box defaults intentionally skip 256-bit elliptic curves. Pairing `ML-KEM-1024` and a 256-bit key-committing AEAD with a 128-bit classical curve leaves the classical floor well below the post-quantum side. Because of that, `sealbox` and `authbox` cascade `X448` or `P-521` into `ML-KEM-1024` and encrypt the payload once under a CMT-4 AEAD (`AEGIS-256-CMT` by default, or `XAES-256-GCM-CTX` in FIPS suites).

For interactive channels, `cascade` implements CascadePQS v2 over `CPace-decaf448` (or `P-521` in FIPS mode) and `ML-KEM-1024`, with optional Stage 2 PQ KEMs. `cascade/cookie` adds a stateless HMAC-SHA-512 UDP admission guard against spoofed-source floods, and `cascade/netconn` wraps the handshake and OAE2 stream behind `net.Conn`.

Opt-in conservative suites in `suites` add 3-stage Category 5 cascades (`X448 -> ML-KEM-1024 -> HQC-5`, `X448 -> sntrup1277 -> HQC-5`) alongside ISO/IEC 18033-2 FrodoKEM and Classic McEliece suites. HQC-5 tracks v5.1 and stays provisional until NIST finalizes FIPS 207, so stick to FrodoKEM, sntrup, or Classic McEliece if your wire format has to stay frozen before then.

Experimental signers under `sign/exp/*` track FIPS 206 (`fndsa`) and NIST Round 3 candidates (`faest`, `mayo`, `sdith`, `uov`). **Do not deploy `sign/exp/*` in production**: all five packages report `ConstantTime: false` and `StatusExperimental`, and `sign/exp/fndsa` runs non-constant-time floating-point FFT and Gaussian sampling.

## Usage

### Opting into a conservative 3-stage suite

Baseline binaries never link conservative KEMs by default. Add `suites.All()` to a local `registry.Registry` for 3-stage or ISO-conservative suites:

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

After an initial 2-RTT `PatternXX` handshake, both peers export a resumption PSK with `Session.NextPSK()`. A stateless server can seal that secret with `secretbox.FIPS()` using the client's static public key as AAD, hand the ticket to the client as `PSKHint`, and open it inside `PSKResolver` during 1-RTT `PatternIK` resumption. Returning `cascade.ErrPSKNotFound` when ticket decryption fails makes the server substitute a random 32-byte dummy PSK so bad tickets behave like wrong PSKs.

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

	ticketKey, err := secretbox.FIPS().GenerateKey()
	if err != nil {
		log.Fatal(err)
	}
	defer ticketKey.Destroy()

	// Substitute Session.NextPSK() from an earlier XX handshake in real deployments.
	rawPSK := make([]byte, 32)
	_, _ = rand.Read(rawPSK)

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

- `suites` (13 opt-in non-baseline presets), `kem/sntrup`, `kem/hybrid/openssh`, `kem/hqc` (v5.1), `kem/frodo`, `kem/mceliece`
- `sign/stateful/lms`, `sign/stateful/xmss` backed by crash-safe `FileStateStore` leases

Interactive sessions:

- `cascade`, `cascade/cookie`, `cascade/netconn`

Experimental signers (`ConstantTime: false`):

- `sign/exp/fndsa`, `sign/exp/faest`, `sign/exp/mayo`, `sign/exp/sdith`, `sign/exp/uov`

## Docs

- [Security models](docs/security-models.md): compromise tables and [FIPS 140 runtime restrictions](docs/security-models.md#fips-140-runtime-modes)
- [Wire spec](docs/wire-spec.md): `WireVersion = 0x02` packets, keys, and stateful key storage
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
