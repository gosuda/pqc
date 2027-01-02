package x509key_test

import (
	"bytes"
	"crypto/x509/pkix"
	"encoding/asn1"
	"encoding/hex"
	"encoding/json"
	"encoding/pem"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/x509key"
)

type exportablePrivate[P testPublic] interface {
	testPrivate[P]
	ExportSeed() ([]byte, error)
	ExportExpanded() ([]byte, error)
	Support(pqc.Operation) pqc.OperationSupport
}

func TestPrivateMaterial(t *testing.T) {
	t.Run("ML-KEM", func(t *testing.T) {
		p := mlkem.MLKEM512()
		if !p.Support(pqc.OpImportSeed).Allowed {
			p = mlkem.MLKEM768()
		}
		sk, err := p.ImportSeed(make([]byte, mlkem.SeedSize))
		if err != nil {
			t.Fatal(err)
		}
		defer sk.Destroy()
		checkPrivateMaterial(t, x509key.MLKEM(p), sk)
	})
	t.Run("ML-DSA", func(t *testing.T) {
		p := mldsa.MLDSA65()
		sk, err := p.ImportSeed(make([]byte, mldsa.SeedSize))
		if err != nil {
			t.Fatal(err)
		}
		defer sk.Destroy()
		checkPrivateMaterial(t, x509key.MLDSA(p), sk)
	})
}

func checkPrivateMaterial[P testPublic, S exportablePrivate[P]](t *testing.T, c x509key.Codec[P, S], sk S) {
	t.Helper()
	seedDER := checkMaterial(t, c, sk, x509key.SeedOnly)
	defer pqc.ClearBytes(seedDER)
	canonical := checkMaterial(t, c, sk, x509key.Canonical)
	defer pqc.ClearBytes(canonical)
	if !bytes.Equal(seedDER, canonical) {
		t.Fatal("canonical DER must prefer the seed")
	}
	if !sk.Support(pqc.OpExportExpanded).Allowed {
		for _, kind := range []x509key.PrivateMaterial{x509key.ExpandedOnly, x509key.Both} {
			checkExportDenied(t, c, sk, deniedMaterial{kind, pqc.ErrKeyNotExportable})
		}
		return
	}
	expanded := checkMaterial(t, c, sk, x509key.ExpandedOnly)
	defer pqc.ClearBytes(expanded)
	checkExpandedOnly(t, c, expanded)
	both := checkMaterial(t, c, sk, x509key.Both)
	defer pqc.ClearBytes(both)
	checkBothRoundTrip(t, c, both, seedDER)
}

func checkMaterial[P testPublic, S exportablePrivate[P]](t *testing.T, c x509key.Codec[P, S], sk S, kind x509key.PrivateMaterial) []byte {
	t.Helper()
	opts := x509key.PrivateOptions{Material: kind}
	der, err := c.MarshalPKCS8WithOptions(sk, opts)
	if err != nil {
		t.Fatal(err)
	}
	want := kind
	if kind == x509key.Canonical {
		want = x509key.SeedOnly
	}
	if got := inspectPrivate(t, der).Material; got != want {
		t.Fatalf("private material %v: got %v", kind, got)
	}
	checkMaterialPEM(t, c, sk, materialPEMCase{opts, der})
	return der
}

type materialPEMCase struct {
	opts x509key.PrivateOptions
	der  []byte
}

func checkMaterialPEM[P testPublic, S exportablePrivate[P]](t *testing.T, c x509key.Codec[P, S], sk S, tc materialPEMCase) {
	t.Helper()
	text, err := c.MarshalPrivatePEMWithOptions(sk, tc.opts)
	if err != nil {
		t.Fatal(err)
	}
	defer pqc.ClearBytes(text)
	blk, rest := pem.Decode(text)
	if blk == nil || len(rest) != 0 || !bytes.Equal(blk.Bytes, tc.der) {
		t.Fatal("DER and PEM options produced different material")
	}
	defer pqc.ClearBytes(blk.Bytes)
	got, err := c.ParsePrivatePEM(text)
	if err != nil {
		t.Fatal(err)
	}
	defer got.Destroy()
	if !got.PublicKey().Equal(sk.PublicKey()) {
		t.Fatal("PEM selected different key material")
	}
}

type deniedMaterial struct {
	kind x509key.PrivateMaterial
	want error
}

func checkExportDenied[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S], sk S, tc deniedMaterial) {
	t.Helper()
	opts := x509key.PrivateOptions{Material: tc.kind}
	if der, err := c.MarshalPKCS8WithOptions(sk, opts); der != nil || !errors.Is(err, tc.want) {
		t.Errorf("DER material %v: %v, want %v and no bytes", tc.kind, err, tc.want)
	}
	if text, err := c.MarshalPrivatePEMWithOptions(sk, opts); text != nil || !errors.Is(err, tc.want) {
		t.Errorf("PEM material %v: %v, want %v and no bytes", tc.kind, err, tc.want)
	}
}

func checkExpandedOnly[P testPublic, S exportablePrivate[P]](t *testing.T, c x509key.Codec[P, S], expanded []byte) {
	t.Helper()
	input := bytes.Clone(expanded)
	sk, err := c.ParsePKCS8(input)
	pqc.ClearBytes(input)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	if seed, err := sk.ExportSeed(); seed != nil || !errors.Is(err, pqc.ErrNoSeed) {
		t.Fatalf("expanded-only ExportSeed: %v", err)
	}
	for _, kind := range []x509key.PrivateMaterial{x509key.SeedOnly, x509key.Both} {
		checkExportDenied(t, c, sk, deniedMaterial{kind, pqc.ErrNoSeed})
	}
	der, err := c.MarshalPKCS8(sk)
	defer pqc.ClearBytes(der)
	if err != nil || !bytes.Equal(der, expanded) {
		t.Fatalf("expanded-only key did not canonically export expanded: %v", err)
	}
}

func checkBothRoundTrip[P testPublic, S exportablePrivate[P]](t *testing.T, c x509key.Codec[P, S], both, seedDER []byte) {
	t.Helper()
	input := bytes.Clone(both)
	sk, err := c.ParsePKCS8(input)
	pqc.ClearBytes(input)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	der, err := c.MarshalPKCS8(sk)
	defer pqc.ClearBytes(der)
	if err != nil || !bytes.Equal(der, seedDER) {
		t.Fatalf("Both lost its seed: %v", err)
	}
	bad := bytes.Clone(both)
	defer pqc.ClearBytes(bad)
	bad[len(bad)-1] ^= 1 // Changes expanded material, not its DER or seed.
	assertParseError(t, c, bad, pqc.ErrInvalidKey)
}

type bothFixture struct {
	Name string
	Seed string
	DK   string
}

func TestRFC9935MLKEMChoiceBoth(t *testing.T) {
	data, err := os.ReadFile("testdata/rfc9935_mlkem_both.json")
	if err != nil {
		t.Fatal(err)
	}
	var fixtures []bothFixture
	if err := json.Unmarshal(data, &fixtures); err != nil || len(fixtures) != 2 {
		t.Fatalf("expected two fixtures: %v", err)
	}
	cases := [...]struct {
		p   mlkem.Parameters
		oid asn1.ObjectIdentifier
	}{{mlkem.MLKEM768(), x509key.OIDMLKEM768()}, {mlkem.MLKEM1024(), x509key.OIDMLKEM1024()}}
	for i, tc := range cases {
		f := fixtures[i]
		if f.Name != tc.p.String() {
			t.Fatalf("fixture %d: %q", i, f.Name)
		}
		t.Run(f.Name, func(t *testing.T) {
			key := bothParts{mustHex(t, f.Seed), mustHex(t, f.DK)}
			checkRFC9935Both(t, tc.p, tc.oid, key)
		})
	}
}

type bothParts struct{ Seed, Expanded []byte }

func checkRFC9935Both(t *testing.T, p mlkem.Parameters, oid asn1.ObjectIdentifier, key bothParts) {
	t.Helper()
	c := x509key.MLKEM(p)
	valid := fixtureBothDER(t, oid, key)
	if want := kemPolicy(p)(x509key.Both); want != nil {
		assertParseError(t, c, valid, want)
		return
	}
	sk, err := c.ParsePKCS8(valid)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	checkEncapDecap(t, sk)
	out, err := c.MarshalPKCS8WithOptions(sk, x509key.PrivateOptions{Material: x509key.Both})
	if err != nil || !bytes.Equal(out, valid) {
		t.Fatalf("Both RFC DER mismatch: %v", err)
	}
	checkBothTampered(t, c, oid, key)
}

func checkBothTampered(t *testing.T, c x509key.Codec[*mlkem.PublicKey, *mlkem.PrivateKey], oid asn1.ObjectIdentifier, key bothParts) {
	t.Helper()
	for _, tailOffset := range []int{1, 40, len(key.Expanded)} {
		bad := bytes.Clone(key.Expanded)
		bad[len(bad)-tailOffset] ^= 1
		assertParseError(t, c, fixtureBothDER(t, oid, bothParts{key.Seed, bad}), pqc.ErrInvalidKey)
	}
	bad := bothParts{key.Seed, key.Expanded[:len(key.Expanded)-1]}
	assertParseError(t, c, fixtureBothDER(t, oid, bad), pqc.ErrInvalidKey)
}

func fixtureBothDER(t *testing.T, oid asn1.ObjectIdentifier, key bothParts) []byte {
	t.Helper()
	inner, err := asn1.Marshal(key)
	if err != nil {
		t.Fatal(err)
	}
	return fixturePKCS8(t, oid, inner)
}

func fixturePKCS8(t *testing.T, oid asn1.ObjectIdentifier, inner []byte) []byte {
	t.Helper()
	der, err := asn1.Marshal(struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
	}{0, pkix.AlgorithmIdentifier{Algorithm: oid}, inner})
	if err != nil {
		t.Fatal(err)
	}
	return der
}

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	raw, err := hex.DecodeString(s)
	if err != nil {
		t.Fatal(err)
	}
	return raw
}
