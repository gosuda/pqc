package main

import (
	"encoding/pem"
	"errors"
	"fmt"
	"os"
	"path/filepath"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
	"gosuda.org/pqc/x509key"
)

type request struct {
	op, algorithm, encoding, dir string
	material                     x509key.PrivateMaterial
	args                         []string
	root                         *os.Root
}

func must[T any](value T, err error) T {
	check(err)
	return value
}

func check(err error) {
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func (r request) read(path string) []byte        { return must(r.root.ReadFile(path)) }
func (r request) write(path string, data []byte) { check(r.root.WriteFile(path, data, 0o600)) }

func (r request) key(name string) string { return filepath.Join(r.dir, "test-only-"+name) }

type publicKey interface {
	comparable
	ExportRaw() ([]byte, error)
}

type keyPair[P publicKey] interface {
	comparable
	PublicKey() P
	Destroy()
}

func emit[P publicKey, S keyPair[P]](r request, c x509key.Codec[P, S], sk S) {
	defer sk.Destroy()
	opts := x509key.PrivateOptions{Material: r.material}
	var secret, public []byte
	if r.encoding == "PEM" {
		secret = must(c.MarshalPrivatePEMWithOptions(sk, opts))
		public = must(c.MarshalPublicPEM(sk.PublicKey()))
	} else {
		secret = must(c.MarshalPKCS8WithOptions(sk, opts))
		public = must(c.MarshalSPKI(sk.PublicKey()))
	}
	defer clear(secret)
	r.write(r.key("private"), secret)
	r.write(r.key("public"), public)
}

func private[P publicKey, S keyPair[P]](r request, c x509key.Codec[P, S]) S {
	data := r.read(r.key("private"))
	defer clear(data)
	if r.encoding == "PEM" {
		return must(c.ParsePrivatePEM(data))
	}
	return must(c.ParsePKCS8(data))
}

func public[P publicKey, S keyPair[P]](r request, c x509key.Codec[P, S], path string) P {
	data := r.read(path)
	if r.encoding == "PEM" {
		return must(c.ParsePublicPEM(data))
	}
	return must(c.ParseSPKI(data))
}

func inspect(r request) {
	data := r.read(r.key("private"))
	defer clear(data)
	der := data
	if r.encoding == "PEM" {
		block, rest := pem.Decode(data)
		if block == nil || block.Type != "PRIVATE KEY" || len(rest) != 0 {
			check(fmt.Errorf("expected one PRIVATE KEY block"))
		}
		der = block.Bytes
		defer clear(der)
	}
	if got := must(x509key.InspectPKCS8(der)).Material; got != r.material {
		check(fmt.Errorf("private key material: got %d, want %d", got, r.material))
	}
}

func kem(r request, p mlkem.Parameters) {
	c := x509key.MLKEM(p)
	switch r.op {
	case "generate":
		sk := must(mlkem.GenerateKey(p))
		if r.encoding != "raw" {
			emit(r, c, sk)
			return
		}
		defer sk.Destroy()
		expanded := must(sk.ExportExpanded())
		defer clear(expanded)
		r.write(r.key("private"), expanded)
		r.write(r.key("public"), must(sk.PublicKey().ExportRaw()))
	case "encapsulate":
		var pk *mlkem.PublicKey
		if r.encoding == "raw" {
			pk = must(p.ImportPublicKey(r.read(r.key("public"))))
		} else {
			pk = public(r, c, r.key("public"))
		}
		ss, ct, err := pk.Encapsulate()
		check(err)
		defer clear(ss)
		r.write(r.args[0], ct)
		r.write(r.args[1], ss)
	case "decapsulate":
		var sk *mlkem.PrivateKey
		if r.encoding == "raw" {
			data := r.read(r.key("private"))
			defer clear(data)
			sk = must(p.ImportExpandedKey(data))
		} else {
			sk = private(r, c)
		}
		defer sk.Destroy()
		ss := must(sk.Decapsulate(r.read(r.args[0])))
		defer clear(ss)
		r.write(r.args[1], ss)
	default:
		check(fmt.Errorf("unknown KEM operation %q", r.op))
	}
}

type verifier interface {
	publicKey
	Verify(message, signature []byte) error
}

type signer[P verifier] interface {
	keyPair[P]
	Sign([]byte) ([]byte, error)
}

func signature[P verifier, S signer[P]](r request, c x509key.Codec[P, S], generate func() (S, error)) error {
	switch r.op {
	case "generate":
		emit(r, c, must(generate()))
	case "sign":
		sk := private(r, c)
		defer sk.Destroy()
		r.write(r.args[1], must(sk.Sign(r.read(r.args[0]))))
	case "verify":
		return public(r, c, r.key("public")).Verify(r.read(r.args[0]), r.read(r.args[1]))
	default:
		return fmt.Errorf("unknown signature operation %q", r.op)
	}
	return nil
}

func agreement(r request) {
	c := x509key.X448()
	switch r.op {
	case "generate":
		emit(r, c, must(x448.GenerateKey()))
	case "agree":
		sk := private(r, c)
		defer sk.Destroy()
		ss := must(sk.ECDH(public(r, c, r.args[0])))
		defer clear(ss)
		r.write(r.args[1], ss)
	default:
		check(fmt.Errorf("unknown agreement operation %q", r.op))
	}
}

func main() {
	err := run()
	if errors.Is(err, pqc.ErrInvalidSignature) {
		os.Exit(3)
	}
	check(err)
}

func run() error {
	materials := map[string]x509key.PrivateMaterial{"fixed": x509key.Canonical, "seed-only": x509key.SeedOnly, "expanded-only": x509key.ExpandedOnly, "both": x509key.Both}
	material, ok := materials[os.Args[4]]
	if !ok {
		check(fmt.Errorf("unknown material %q", os.Args[4]))
	}
	root := must(os.OpenRoot("."))
	defer func() { check(root.Close()) }()
	r := request{os.Args[1], os.Args[2], os.Args[3], os.Args[5], material, os.Args[6:], root}
	if r.op == "inspect" {
		inspect(r)
		return nil
	}
	kemParams := map[string]mlkem.Parameters{"ML-KEM-512": mlkem.MLKEM512(), "ML-KEM-768": mlkem.MLKEM768(), "ML-KEM-1024": mlkem.MLKEM1024()}
	dsaParams := map[string]mldsa.Parameters{"ML-DSA-44": mldsa.MLDSA44(), "ML-DSA-65": mldsa.MLDSA65(), "ML-DSA-87": mldsa.MLDSA87()}
	slhParams := map[string]slhdsa.Parameters{
		"SLH-DSA-SHA2-128s": slhdsa.SLHDSASHA2_128s(), "SLH-DSA-SHA2-128f": slhdsa.SLHDSASHA2_128f(),
		"SLH-DSA-SHA2-192s": slhdsa.SLHDSASHA2_192s(), "SLH-DSA-SHA2-192f": slhdsa.SLHDSASHA2_192f(),
		"SLH-DSA-SHA2-256s": slhdsa.SLHDSASHA2_256s(), "SLH-DSA-SHA2-256f": slhdsa.SLHDSASHA2_256f(),
		"SLH-DSA-SHAKE-128s": slhdsa.SLHDSASHAKE_128s(), "SLH-DSA-SHAKE-128f": slhdsa.SLHDSASHAKE_128f(),
		"SLH-DSA-SHAKE-192s": slhdsa.SLHDSASHAKE_192s(), "SLH-DSA-SHAKE-192f": slhdsa.SLHDSASHAKE_192f(),
		"SLH-DSA-SHAKE-256s": slhdsa.SLHDSASHAKE_256s(), "SLH-DSA-SHAKE-256f": slhdsa.SLHDSASHAKE_256f(),
	}
	if p, ok := kemParams[r.algorithm]; ok {
		kem(r, p)
	} else if p, ok := dsaParams[r.algorithm]; ok {
		return signature(r, x509key.MLDSA(p), func() (*mldsa.PrivateKey, error) { return mldsa.GenerateKey(p) })
	} else if p, ok := slhParams[r.algorithm]; ok {
		return signature(r, x509key.SLHDSA(p), func() (*slhdsa.PrivateKey, error) { return slhdsa.GenerateKey(p) })
	} else if r.algorithm == "Ed448" {
		return signature(r, x509key.Ed448(), ed448.GenerateKey)
	} else if r.algorithm == "X448" {
		agreement(r)
	} else {
		return fmt.Errorf("unknown algorithm %q", r.algorithm)
	}
	return nil
}
