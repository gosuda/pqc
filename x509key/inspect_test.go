package x509key_test

import (
	"bytes"
	"crypto/x509/pkix"
	"encoding/asn1"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/x509key"
)

func TestCodecRejectsUnknownAndWrongOID(t *testing.T) {
	p := mldsa.MLDSA44()
	sk, err := p.ImportSeed(make([]byte, p.SeedSize()))
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	checkMarshalMismatch(t, sk)
	checkParseMismatch(t, p, mustRaw(t, sk.PublicKey()))
}

func checkMarshalMismatch(t *testing.T, sk *mldsa.PrivateKey) {
	t.Helper()
	wrong := x509key.MLDSA(mldsa.MLDSA65())
	if _, err := wrong.MarshalSPKI(sk.PublicKey()); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Errorf("MarshalSPKI with wrong parameter set: %v", err)
	}
	if _, err := wrong.MarshalPKCS8(sk); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Errorf("MarshalPKCS8 with wrong parameter set: %v", err)
	}
}

func checkParseMismatch(t *testing.T, p mldsa.Parameters, pk []byte) {
	t.Helper()
	c := x509key.MLDSA(p)
	unknown := asn1.ObjectIdentifier{1, 2, 3, 4}
	for _, tc := range []struct {
		oid  asn1.ObjectIdentifier
		want error
	}{{unknown, pqc.ErrUnsupportedKeyFormat}, {x509key.OIDMLDSA65(), pqc.ErrSuiteMismatch}, {x509key.OIDX448(), pqc.ErrSuiteMismatch}} {
		spki := fixtureSPKI(t, tc.oid, pk)
		if _, err := c.ParseSPKI(spki); !errors.Is(err, tc.want) {
			t.Errorf("ParseSPKI OID %s: %v, want %v", tc.oid, err, tc.want)
		}
		assertParseError(t, c, fixturePKCS8(t, tc.oid, make([]byte, 10)), tc.want)
	}
	if _, err := x509key.InspectSPKI(fixtureSPKI(t, unknown, pk)); !errors.Is(err, pqc.ErrUnsupportedKeyFormat) {
		t.Errorf("InspectSPKI unknown OID: %v", err)
	}
	if _, err := x509key.InspectPKCS8(fixturePKCS8(t, unknown, nil)); !errors.Is(err, pqc.ErrUnsupportedKeyFormat) {
		t.Errorf("InspectPKCS8 unknown OID: %v", err)
	}
}

func fixtureSPKI(t *testing.T, oid asn1.ObjectIdentifier, raw []byte) []byte {
	t.Helper()
	out, err := asn1.Marshal(struct {
		Algo pkix.AlgorithmIdentifier
		Key  asn1.BitString
	}{pkix.AlgorithmIdentifier{Algorithm: oid}, asn1.BitString{Bytes: raw, BitLength: len(raw) * 8}})
	if err != nil {
		t.Fatal(err)
	}
	return out
}

func TestInvalidCodecAndBounds(t *testing.T) {
	var zero x509key.Codec[*x448.PublicKey, *x448.PrivateKey]
	checkInvalidCodec(t, zero)
	checkInvalidCodec(t, x509key.MLKEM(mlkem.Parameters{}))
	checkInvalidCodec(t, x509key.MLDSA(mldsa.Parameters{}))

	oversize := bytes.Repeat([]byte{' '}, 1<<16)
	c := x509key.X448()
	for _, parse := range []func([]byte) (*x448.PublicKey, error){c.ParseSPKI, c.ParsePublicPEM} {
		if _, err := parse(oversize); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("oversized public key input: %v", err)
		}
	}
	for _, parse := range []func([]byte) (*x448.PrivateKey, error){c.ParsePKCS8, c.ParsePrivatePEM} {
		if _, err := parse(oversize); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("oversized private key input: %v", err)
		}
	}
}

func checkInvalidCodec[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S]) {
	t.Helper()
	var pk P
	var sk S
	if _, err := c.MarshalSPKI(pk); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("invalid codec MarshalSPKI: %v", err)
	}
	if _, err := c.MarshalPrivatePEM(sk); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("invalid codec MarshalPrivatePEM: %v", err)
	}
	if _, err := c.ParsePKCS8(nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("invalid codec ParsePKCS8: %v", err)
	}
	if _, err := c.ParsePublicPEM(nil); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Errorf("invalid codec ParsePublicPEM: %v", err)
	}
}

func TestPKCS8VersionAndPublicKeyMustAgree(t *testing.T) {
	p := mldsa.MLDSA65()
	seed := make([]byte, p.SeedSize())
	sk, err := p.ImportSeed(seed)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	c := x509key.MLDSA(p)
	info := versionFixture{1, append([]byte{0}, mustRaw(t, sk.PublicKey())...)}
	der := fixtureVersion(t, info, seed)
	metadata := inspectPrivate(t, der)
	if metadata.MLDSA != p || metadata.Material != x509key.SeedOnly || metadata.Version != 1 || !metadata.HasPublicKey {
		t.Fatalf("incorrect version and material metadata: %+v", metadata)
	}
	parsed, err := c.ParsePKCS8(der)
	if err != nil {
		t.Fatal(err)
	}
	defer parsed.Destroy()
	if !sk.Equal(parsed) {
		t.Fatal("v2 with an embedded public key did not import the original key")
	}
	assertParseError(t, c, fixtureVersion(t, versionFixture{0, info.Pub}, seed), pqc.ErrInvalidKey)
	assertParseError(t, c, fixtureVersion(t, versionFixture{1, nil}, seed), pqc.ErrInvalidKey)
	info.Pub[len(info.Pub)-1] ^= 1
	assertParseError(t, c, fixtureVersion(t, info, seed), pqc.ErrInvalidKey)
}

type versionFixture struct {
	Version int
	Pub     []byte
}

func fixtureVersion(t *testing.T, info versionFixture, seed []byte) []byte {
	t.Helper()
	out, err := asn1.Marshal(struct {
		Version int
		Algo    pkix.AlgorithmIdentifier
		Key     []byte
		Pub     []byte `asn1:"tag:1,optional"`
	}{info.Version, pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()}, append([]byte{0x80, 32}, seed...), info.Pub})
	if err != nil {
		t.Fatal(err)
	}
	return out
}

func TestFixedFormatRejectsChoiceOptions(t *testing.T) {
	sk, err := x448.ImportSeed(make([]byte, x448.SeedSize))
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	for _, kind := range []x509key.PrivateMaterial{x509key.SeedOnly, x509key.ExpandedOnly, x509key.Both, 255} {
		checkExportDenied(t, x509key.X448(), sk, deniedMaterial{kind, pqc.ErrUnsupportedKeyFormat})
	}
}
