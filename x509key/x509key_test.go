package x509key_test

import (
	"bytes"
	"crypto/ed25519"
	"crypto/fips140"
	"crypto/rand"
	"crypto/x509/pkix"
	"encoding/asn1"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/curve/ed448"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/slhdsa"
	"gosuda.org/pqc/x509key"
)

func ExampleMarshalPublicKeyPEM() {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	pemBytes, err := x509key.MarshalPublicKeyPEM(sk.PublicKey())
	if err != nil {
		panic(err)
	}
	parsed, err := x509key.ParsePublicKeyPEM(pemBytes)
	if err != nil {
		panic(err)
	}
	fmt.Println(parsed.(*mldsa.PublicKey).Equal(sk.PublicKey()))
	// Output:
	// true
}

func TestAllOIDConstants(t *testing.T) {
	cases := []struct {
		name string
		oid  asn1.ObjectIdentifier
		want string
	}{
		{"X448", x509key.OIDX448(), "1.3.101.111"},
		{"Ed448", x509key.OIDEd448(), "1.3.101.113"},
		{"ML-KEM-512", x509key.OIDMLKEM512(), "2.16.840.1.101.3.4.4.1"},
		{"ML-KEM-768", x509key.OIDMLKEM768(), "2.16.840.1.101.3.4.4.2"},
		{"ML-KEM-1024", x509key.OIDMLKEM1024(), "2.16.840.1.101.3.4.4.3"},
		{"ML-DSA-44", x509key.OIDMLDSA44(), "2.16.840.1.101.3.4.3.17"},
		{"ML-DSA-65", x509key.OIDMLDSA65(), "2.16.840.1.101.3.4.3.18"},
		{"ML-DSA-87", x509key.OIDMLDSA87(), "2.16.840.1.101.3.4.3.19"},
		{"SLH-DSA-SHA2-128s", x509key.OIDSLHDSASHA2128s(), "2.16.840.1.101.3.4.3.20"},
		{"SLH-DSA-SHA2-128f", x509key.OIDSLHDSASHA2128f(), "2.16.840.1.101.3.4.3.21"},
		{"SLH-DSA-SHA2-192s", x509key.OIDSLHDSASHA2192s(), "2.16.840.1.101.3.4.3.22"},
		{"SLH-DSA-SHA2-192f", x509key.OIDSLHDSASHA2192f(), "2.16.840.1.101.3.4.3.23"},
		{"SLH-DSA-SHA2-256s", x509key.OIDSLHDSASHA2256s(), "2.16.840.1.101.3.4.3.24"},
		{"SLH-DSA-SHA2-256f", x509key.OIDSLHDSASHA2256f(), "2.16.840.1.101.3.4.3.25"},
		{"SLH-DSA-SHAKE-128s", x509key.OIDSLHDSASHAKE128s(), "2.16.840.1.101.3.4.3.26"},
		{"SLH-DSA-SHAKE-128f", x509key.OIDSLHDSASHAKE128f(), "2.16.840.1.101.3.4.3.27"},
		{"SLH-DSA-SHAKE-192s", x509key.OIDSLHDSASHAKE192s(), "2.16.840.1.101.3.4.3.28"},
		{"SLH-DSA-SHAKE-192f", x509key.OIDSLHDSASHAKE192f(), "2.16.840.1.101.3.4.3.29"},
		{"SLH-DSA-SHAKE-256s", x509key.OIDSLHDSASHAKE256s(), "2.16.840.1.101.3.4.3.30"},
		{"SLH-DSA-SHAKE-256f", x509key.OIDSLHDSASHAKE256f(), "2.16.840.1.101.3.4.3.31"},
		{"MLDSA65-Ed25519", x509key.OIDMLDSA65Ed25519(), "1.3.6.1.5.5.7.6.48"},
		{"MLDSA87-Ed448", x509key.OIDMLDSA87Ed448(), "1.3.6.1.5.5.7.6.51"},
	}
	for _, tc := range cases {
		if got := tc.oid.String(); got != tc.want {
			t.Errorf("%s OID = %s, want %s", tc.name, got, tc.want)
		}
		if name, ok := x509key.AlgorithmName(tc.oid); !ok || name == "" {
			t.Errorf("AlgorithmName(%s) = (%q, %v), want non-empty true", tc.oid, name, ok)
		}
	}
}

func verifyX448RFC8410RoundTrip(t *testing.T) {
	t.Helper()
	xsk, err := x448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer xsk.Destroy()
	assertSPKIRoundTrip(t, xsk.PublicKey(), func(got any) bool { return got.(*x448.PublicKey).Equal(xsk.PublicKey()) })
	assertPKCS8RoundTrip(t, xsk, func(got any) bool {
		k := got.(*x448.PrivateKey)
		defer k.Destroy()
		return k.Equal(xsk)
	})
	assertPEMRoundTrip(t, xsk.PublicKey(), xsk, [2]func(any) bool{
		func(got any) bool { return got.(*x448.PublicKey).Equal(xsk.PublicKey()) },
		func(got any) bool {
			k := got.(*x448.PrivateKey)
			defer k.Destroy()
			return k.Equal(xsk)
		},
	})
}

func verifyExpandedOnlyChoices(t *testing.T, dsaExpBytes []byte) {
	t.Helper()
	kemParams := mlkem.MLKEM768()
	if fips140.Enabled() {
		kemParams = mlkem.MLKEM512()
	}
	kemSK, _ := mlkem.GenerateKey(kemParams)
	defer kemSK.Destroy()
	kemExpBytes, err := kemSK.ExpandedBytes()
	if err != nil {
		t.Fatalf("mlkem.ExpandedBytes(%s): %v", kemParams, err)
	}
	kemExp, err := mlkem.NewPrivateKeyFromExpanded(kemParams, kemExpBytes)
	if err != nil {
		t.Fatal(err)
	}
	defer kemExp.Destroy()
	assertPKCS8RoundTrip(t, kemExp, func(got any) bool {
		k := got.(*mlkem.PrivateKey)
		defer k.Destroy()
		return k.Equal(kemExp)
	})

	dsaExp, err := mldsa.NewPrivateKeyFromExpanded(mldsa.MLDSA65(), dsaExpBytes)
	if err != nil {
		t.Fatal(err)
	}
	defer dsaExp.Destroy()
	assertPKCS8RoundTrip(t, dsaExp, func(got any) bool {
		k := got.(*mldsa.PrivateKey)
		defer k.Destroy()
		return k.Equal(dsaExp)
	})
}

func verifyRFC9881ChoiceBoth(t *testing.T, dsaSK *mldsa.PrivateKey, dsaSeed, dsaExpBytes []byte) {
	t.Helper()
	bothInner, _ := asn1.Marshal(struct{ S, E []byte }{dsaSeed, dsaExpBytes})
	bothPK8, _ := asn1.Marshal(struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
	}{0, pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()}, bothInner})
	parsedBoth, err := x509key.ParsePKCS8PrivateKey(bothPK8)
	if err != nil || !parsedBoth.(*mldsa.PrivateKey).Equal(dsaSK) {
		t.Fatalf("CHOICE both parse failed: %v", err)
	}
	parsedBoth.(*mldsa.PrivateKey).Destroy()

	badExp := append([]byte(nil), dsaExpBytes...)
	badExp[len(badExp)-1] ^= 0x01
	badBothInner, _ := asn1.Marshal(struct{ S, E []byte }{dsaSeed, badExp})
	badBothPK8, _ := asn1.Marshal(struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
	}{0, pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()}, badBothInner})
	if _, err := x509key.ParsePKCS8PrivateKey(badBothPK8); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("mismatched CHOICE both err = %v, want ErrInvalidKey", err)
	}
}

func verifyRFC5958V1PublicKey(t *testing.T, dsaSK *mldsa.PrivateKey, dsaSeed []byte) {
	t.Helper()
	pubBitStr := append([]byte{0x00}, dsaSK.PublicKey().Bytes()...)
	v1OK, _ := asn1.Marshal(struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
		Pub  []byte `asn1:"tag:1"`
	}{1, pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()}, append([]byte{0x80, 32}, dsaSeed...), pubBitStr})
	parsedV1, err := x509key.ParsePKCS8PrivateKey(v1OK)
	if err != nil || !parsedV1.(*mldsa.PrivateKey).Equal(dsaSK) {
		t.Fatalf("v1 with matching [1] publicKey failed: %v", err)
	}
	parsedV1.(*mldsa.PrivateKey).Destroy()

	badPubBitStr := append([]byte(nil), pubBitStr...)
	badPubBitStr[len(badPubBitStr)-1] ^= 0x01
	v1BadPub, _ := asn1.Marshal(struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
		Pub  []byte `asn1:"tag:1"`
	}{1, pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()}, append([]byte{0x80, 32}, dsaSeed...), badPubBitStr})
	if _, err := x509key.ParsePKCS8PrivateKey(v1BadPub); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("v1 mismatched [1] publicKey err = %v, want ErrInvalidKey", err)
	}
	v0WithPub, _ := asn1.Marshal(struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
		Pub  []byte `asn1:"tag:1"`
	}{0, pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()}, append([]byte{0x80, 32}, dsaSeed...), pubBitStr})
	if _, err := x509key.ParsePKCS8PrivateKey(v0WithPub); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("v0 with [1] publicKey err = %v, want ErrInvalidKey", err)
	}
}

func verifyEd448RFC8410RoundTrip(t *testing.T) {
	t.Helper()
	esk, err := ed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer esk.Destroy()
	assertSPKIRoundTrip(t, esk.PublicKey(), func(got any) bool { return got.(*ed448.PublicKey).Equal(esk.PublicKey()) })
	assertPKCS8RoundTrip(t, esk, func(got any) bool {
		k := got.(*ed448.PrivateKey)
		defer k.Destroy()
		return k.Equal(esk)
	})
	assertPEMRoundTrip(t, esk.PublicKey(), esk, [2]func(any) bool{
		func(got any) bool { return got.(*ed448.PublicKey).Equal(esk.PublicKey()) },
		func(got any) bool {
			k := got.(*ed448.PrivateKey)
			defer k.Destroy()
			return k.Equal(esk)
		},
	})
	// Small-order Ed448 SPKI (identity point) must be rejected.
	var idPt [ed448.PublicKeySize]byte
	idPt[0] = 0x01
	badSPKI, _ := asn1.Marshal(struct {
		Algo pkix.AlgorithmIdentifier
		PK   asn1.BitString
	}{
		Algo: pkix.AlgorithmIdentifier{Algorithm: x509key.OIDEd448()},
		PK:   asn1.BitString{Bytes: idPt[:], BitLength: ed448.PublicKeySize * 8},
	})
	if _, err := x509key.ParsePKIXPublicKey(badSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("small-order Ed448 SPKI err = %v, want ErrInvalidKey", err)
	}
}

func TestX448RFC8410AndRFC5958V1AndRFC9881Choices(t *testing.T) {
	verifyX448RFC8410RoundTrip(t)
	verifyEd448RFC8410RoundTrip(t)
	dsaSK, _ := mldsa.GenerateKey(mldsa.MLDSA65())
	defer dsaSK.Destroy()
	dsaSeed, _ := dsaSK.Seed()
	if dsaExpBytes, err := dsaSK.ExpandedBytes(); err == nil {
		verifyExpandedOnlyChoices(t, dsaExpBytes)
		verifyRFC9881ChoiceBoth(t, dsaSK, dsaSeed, dsaExpBytes)
	} else if !fips140.Enabled() || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("mldsa.ExpandedBytes err = %v", err)
	}
	verifyRFC5958V1PublicKey(t, dsaSK, dsaSeed)
}

func TestMLKEMRoundTripAndStrictDER(t *testing.T) {
	for _, p := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		t.Run(p.String(), func(t *testing.T) {
			verifyMLKEMKey(t, p)
		})
	}
}

type mlkemBothFixture struct {
	Name string `json:"name"`
	Seed string `json:"seed"`
	DK   string `json:"dk"`
}

func mlkemParamsAndOIDByName(name string) (mlkem.Parameters, asn1.ObjectIdentifier, bool) {
	switch name {
	case "ML-KEM-768":
		return mlkem.MLKEM768(), x509key.OIDMLKEM768(), true
	case "ML-KEM-1024":
		return mlkem.MLKEM1024(), x509key.OIDMLKEM1024(), true
	default:
		return mlkem.Parameters{}, nil, false
	}
}

func marshalMLKEMBothPKCS8(t *testing.T, oid asn1.ObjectIdentifier, seed, expanded []byte) []byte {
	t.Helper()
	inner, err := asn1.Marshal(struct{ S, E []byte }{seed, expanded})
	if err != nil {
		t.Fatalf("marshal CHOICE both inner: %v", err)
	}
	pk8, err := asn1.Marshal(struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
	}{0, pkix.AlgorithmIdentifier{Algorithm: oid}, inner})
	if err != nil {
		t.Fatalf("marshal PKCS#8: %v", err)
	}
	return pk8
}

type mlkemBothCase struct {
	params   mlkem.Parameters
	oid      asn1.ObjectIdentifier
	seed     []byte
	expanded []byte
}

func verifyRFC9935MLKEMBothTampered(t *testing.T, tc mlkemBothCase) {
	t.Helper()
	// Tamper z tail (still valid expanded DK, must fail Equal consistency check).
	badZ := append([]byte(nil), tc.expanded...)
	badZ[len(badZ)-1] ^= 0x01
	if _, err := x509key.ParsePKCS8PrivateKey(marshalMLKEMBothPKCS8(t, tc.oid, tc.seed, badZ)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("%s tampered-z CHOICE both err = %v, want ErrInvalidKey", tc.params, err)
	}
	// Tamper H(ek) (invalid expanded DK, must fail expanded parse).
	badHash := append([]byte(nil), tc.expanded...)
	badHash[len(badHash)-40] ^= 0x01
	if _, err := x509key.ParsePKCS8PrivateKey(marshalMLKEMBothPKCS8(t, tc.oid, tc.seed, badHash)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("%s tampered-H(ek) CHOICE both err = %v, want ErrInvalidKey", tc.params, err)
	}
	// Truncated expanded key must fail.
	if _, err := x509key.ParsePKCS8PrivateKey(marshalMLKEMBothPKCS8(t, tc.oid, tc.seed, tc.expanded[:len(tc.expanded)-1])); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("%s truncated CHOICE both err = %v, want ErrInvalidKey", tc.params, err)
	}
}

func verifyRFC9935MLKEMBothCase(t *testing.T, tc mlkemBothCase) {
	t.Helper()
	wantSK, err := mlkem.NewPrivateKey(tc.params, tc.seed)
	if err != nil {
		t.Fatalf("NewPrivateKey(%s): %v", tc.params, err)
	}
	defer wantSK.Destroy()

	bothPK8 := marshalMLKEMBothPKCS8(t, tc.oid, tc.seed, tc.expanded)
	parsedAny, err := x509key.ParsePKCS8PrivateKey(bothPK8)
	if err != nil {
		t.Fatalf("ParsePKCS8PrivateKey(%s CHOICE both): %v", tc.params, err)
	}
	parsed := parsedAny.(*mlkem.PrivateKey)
	defer parsed.Destroy()
	if !parsed.Equal(wantSK) || !wantSK.Equal(parsed) {
		t.Fatalf("%s CHOICE both parsed key != seed key", tc.params)
	}
	ss1, ct := parsed.PublicKey().Encapsulate()
	if ss2, err := parsed.Decapsulate(ct); err != nil || !bytes.Equal(ss1, ss2) {
		t.Fatalf("%s CHOICE both parsed key Decapsulate mismatch: err=%v", tc.params, err)
	}
	verifyRFC9935MLKEMBothTampered(t, tc)
}

func TestRFC9935MLKEMChoiceBoth(t *testing.T) {
	raw, err := os.ReadFile("testdata/rfc9935_mlkem_both.json")
	if err != nil {
		t.Fatalf("read fixture: %v", err)
	}
	var fixtures []mlkemBothFixture
	if err := json.Unmarshal(raw, &fixtures); err != nil {
		t.Fatalf("unmarshal fixture: %v", err)
	}
	if len(fixtures) != 2 {
		t.Fatalf("expected 2 ML-KEM CHOICE both fixtures, got %d", len(fixtures))
	}
	for _, f := range fixtures {
		p, oid, ok := mlkemParamsAndOIDByName(f.Name)
		if !ok {
			t.Fatalf("unknown fixture %q", f.Name)
		}
		seed, err := hex.DecodeString(f.Seed)
		if err != nil {
			t.Fatalf("%s decode seed: %v", f.Name, err)
		}
		dk, err := hex.DecodeString(f.DK)
		if err != nil {
			t.Fatalf("%s decode dk: %v", f.Name, err)
		}
		t.Run(f.Name, func(t *testing.T) {
			verifyRFC9935MLKEMBothCase(t, mlkemBothCase{params: p, oid: oid, seed: seed, expanded: dk})
		})
	}
}

func verifyMLKEMKey(t *testing.T, p mlkem.Parameters) {
	t.Helper()
	sk, err := mlkem.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey(%s): %v", p, err)
	}
	defer sk.Destroy()

	spki := assertSPKIRoundTrip(t, sk.PublicKey(), func(got any) bool { return got.(*mlkem.PublicKey).Equal(sk.PublicKey()) })
	pk8 := assertPKCS8RoundTrip(t, sk, func(got any) bool {
		k := got.(*mlkem.PrivateKey)
		defer k.Destroy()
		return k.Equal(sk)
	})
	if _, err := x509key.ParsePKIXPublicKey(append(append([]byte(nil), spki...), 0x00)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("trailing SPKI byte accepted")
	}
	if _, err := x509key.ParsePKCS8PrivateKey(append(append([]byte(nil), pk8...), 0x00)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("trailing PKCS#8 byte accepted")
	}
}

func assertSPKIRoundTrip(t *testing.T, pub any, eq func(any) bool) []byte {
	t.Helper()
	spki, err := x509key.MarshalPKIXPublicKey(pub)
	if err != nil {
		t.Fatalf("MarshalPKIXPublicKey: %v", err)
	}
	got, err := x509key.ParsePKIXPublicKey(spki)
	if err != nil || !eq(got) {
		t.Fatalf("ParsePKIXPublicKey: %v", err)
	}
	return spki
}

func assertPKCS8RoundTrip(t *testing.T, priv any, eq func(any) bool) []byte {
	t.Helper()
	pk8, err := x509key.MarshalPKCS8PrivateKey(priv)
	if err != nil {
		t.Fatalf("MarshalPKCS8PrivateKey: %v", err)
	}
	got, err := x509key.ParsePKCS8PrivateKey(pk8)
	if err != nil || !eq(got) {
		t.Fatalf("ParsePKCS8PrivateKey: %v", err)
	}
	return pk8
}

func assertPEMRoundTrip(t *testing.T, pub, priv any, eq [2]func(any) bool) {
	t.Helper()
	pkPEM, err := x509key.MarshalPublicKeyPEM(pub)
	if err != nil {
		t.Fatalf("MarshalPublicKeyPEM: %v", err)
	}
	assertPEMPreamblesRejected(t, pkPEM, x509key.ParsePublicKeyPEM)
	gotPK, err := x509key.ParsePublicKeyPEM(pkPEM)
	if err != nil || !eq[0](gotPK) {
		t.Fatalf("ParsePublicKeyPEM: %v", err)
	}
	skPEM, err := x509key.MarshalPrivateKeyPEM(priv)
	if err != nil {
		t.Fatalf("MarshalPrivateKeyPEM: %v", err)
	}
	assertPEMPreamblesRejected(t, skPEM, x509key.ParsePrivateKeyPEM)
	gotSK, err := x509key.ParsePrivateKeyPEM(skPEM)
	if err != nil || !eq[1](gotSK) {
		t.Fatalf("ParsePrivateKeyPEM: %v", err)
	}
}

func assertPEMPreamblesRejected(t *testing.T, validPEM []byte, parse func([]byte) (any, error)) {
	t.Helper()
	badInputs := [][]byte{
		append([]byte("preamble\n"), validPEM...),
		append([]byte("-----BEGIN JUNK\nattacker text\n"), validPEM...),
		append([]byte("-----BEGIN FAKE-----\nattacker text\n"), validPEM...),
		append([]byte("-----BEGIN PUBLIC KEY-----\nHeader: spoofed\n"), validPEM...),
		append([]byte("-----BEGIN PRIVATE KEY-----\n!\n"), validPEM...),
		append(append([]byte(nil), validPEM...), []byte("trailing")...),
	}
	for i, bad := range badInputs {
		if _, err := parse(bad); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("bad PEM[%d] err = %v, want ErrInvalidKey", i, err)
		}
	}
}

func TestMLDSARoundTripAndStrictDERChecks(t *testing.T) {
	for _, p := range []mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
		t.Run(p.String(), func(t *testing.T) {
			verifyMLDSAKey(t, p)
		})
	}
	verifyStrictDERRejections(t)
	verifyInnerSequenceTrailingRejected(t)
}

func verifyMLDSAKey(t *testing.T, p mldsa.Parameters) {
	t.Helper()
	sk, err := mldsa.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey(%s): %v", p, err)
	}
	defer sk.Destroy()

	assertSPKIRoundTrip(t, sk.PublicKey(), func(got any) bool { return got.(*mldsa.PublicKey).Equal(sk.PublicKey()) })
	assertPKCS8RoundTrip(t, sk, func(got any) bool {
		k := got.(*mldsa.PrivateKey)
		defer k.Destroy()
		return k.Equal(sk)
	})
	assertPEMRoundTrip(t, sk.PublicKey(), sk, [2]func(any) bool{
		func(got any) bool { return got.(*mldsa.PublicKey).Equal(sk.PublicKey()) },
		func(got any) bool {
			k := got.(*mldsa.PrivateKey)
			defer k.Destroy()
			return k.Equal(sk)
		},
	})
}

func verifyStrictDERRejections(t *testing.T) {
	t.Helper()
	badNullSPKI, _ := asn1.Marshal(struct {
		Algo pkix.AlgorithmIdentifier
		PK   asn1.BitString
	}{
		Algo: pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65(), Parameters: asn1.NullRawValue},
		PK:   asn1.BitString{Bytes: make([]byte, mldsa.MLDSA65PublicKeySize), BitLength: mldsa.MLDSA65PublicKeySize * 8},
	})
	if _, err := x509key.ParsePKIXPublicKey(badNullSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("explicit NULL params SPKI err = %v, want ErrInvalidKey", err)
	}
	badBitsSPKI, _ := asn1.Marshal(struct {
		Algo pkix.AlgorithmIdentifier
		PK   asn1.BitString
	}{
		Algo: pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()},
		PK:   asn1.BitString{Bytes: make([]byte, mldsa.MLDSA65PublicKeySize), BitLength: mldsa.MLDSA65PublicKeySize*8 - 1},
	})
	if _, err := x509key.ParsePKIXPublicKey(badBitsSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("non-zero unused bits SPKI err = %v, want ErrInvalidKey", err)
	}
	badVerPK8, _ := asn1.Marshal(struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
	}{
		Ver:  2,
		Algo: pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()},
		Key:  append([]byte{0x80, 32}, make([]byte, 32)...),
	})
	if _, err := x509key.ParsePKCS8PrivateKey(badVerPK8); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("version=2 PKCS#8 err = %v, want ErrInvalidKey", err)
	}
}

func verifyInnerSequenceTrailingRejected(t *testing.T) {
	t.Helper()
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	extraSPKI, _ := asn1.Marshal(struct {
		Algo  pkix.AlgorithmIdentifier
		PK    asn1.BitString
		Extra int
	}{
		Algo:  pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()},
		PK:    asn1.BitString{Bytes: sk.PublicKey().Bytes(), BitLength: mldsa.MLDSA65PublicKeySize * 8},
		Extra: 7,
	})
	if _, err := x509key.ParsePKIXPublicKey(extraSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("SPKI with extra inner SEQUENCE element err = %v, want ErrInvalidKey", err)
	}

	seed, err := sk.Seed()
	if err != nil {
		t.Fatalf("Seed: %v", err)
	}
	extraPK8, _ := asn1.Marshal(struct {
		Ver   int
		Algo  pkix.AlgorithmIdentifier
		Key   []byte
		Extra int
	}{
		Ver:   0,
		Algo:  pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()},
		Key:   append([]byte{0x80, 32}, seed...),
		Extra: 9,
	})
	if _, err := x509key.ParsePKCS8PrivateKey(extraPK8); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("PKCS#8 with extra inner SEQUENCE element err = %v, want ErrInvalidKey", err)
	}
}

func TestNilZeroDestroyedAndExpandedOnlyKeys(t *testing.T) {
	badPubs := []any{
		(*x448.PublicKey)(nil), &x448.PublicKey{},
		(*ed448.PublicKey)(nil), &ed448.PublicKey{},
		(*mlkem.PublicKey)(nil), &mlkem.PublicKey{},
		(*mldsa.PublicKey)(nil), &mldsa.PublicKey{},
		(*slhdsa.PublicKey)(nil), &slhdsa.PublicKey{},
		(*mldsaed25519.PublicKey)(nil), &mldsaed25519.PublicKey{},
		(*mldsaed448.PublicKey)(nil), &mldsaed448.PublicKey{},
	}
	for i, k := range badPubs {
		if _, err := x509key.MarshalPKIXPublicKey(k); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("badPubs[%d] MarshalPKIXPublicKey err = %v, want ErrInvalidKey", i, err)
		}
	}
	badPrivs := []any{
		(*x448.PrivateKey)(nil), &x448.PrivateKey{},
		(*ed448.PrivateKey)(nil), &ed448.PrivateKey{},
		(*mlkem.PrivateKey)(nil), &mlkem.PrivateKey{},
		(*mldsa.PrivateKey)(nil), &mldsa.PrivateKey{},
		(*slhdsa.PrivateKey)(nil), &slhdsa.PrivateKey{},
		(*mldsaed25519.PrivateKey)(nil), &mldsaed25519.PrivateKey{},
		(*mldsaed448.PrivateKey)(nil), &mldsaed448.PrivateKey{},
	}
	for i, k := range badPrivs {
		if _, err := x509key.MarshalPKCS8PrivateKey(k); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("badPrivs[%d] MarshalPKCS8PrivateKey err = %v, want ErrInvalidKey", i, err)
		}
	}
	verifyDestroyedAndExpandedOnlyPKCS8(t)
}

func verifyExpandedOnlyMLKEMMarshal(t *testing.T, params mlkem.Parameters) {
	t.Helper()
	sk, err := mlkem.GenerateKey(params)
	if err != nil {
		t.Fatalf("mlkem.GenerateKey(%s): %v", params, err)
	}
	defer sk.Destroy()
	exp, err := sk.ExpandedBytes()
	if err != nil {
		t.Fatalf("mlkem.ExpandedBytes(%s): %v", params, err)
	}
	kemExp, err := mlkem.NewPrivateKeyFromExpanded(params, exp)
	if err != nil {
		t.Fatalf("mlkem.NewPrivateKeyFromExpanded(%s): %v", params, err)
	}
	defer kemExp.Destroy()
	if pk8, err := x509key.MarshalPKCS8PrivateKey(kemExp); err != nil || len(pk8) < params.ExpandedPrivateKeySize() {
		t.Fatalf("expanded-only %s marshal failed: err=%v len=%d", params, err, len(pk8))
	}
}

func verifyDestroyedAndExpandedMLKEM(t *testing.T) {
	t.Helper()
	kemSK, _ := mlkem.GenerateKey(mlkem.MLKEM768())
	if fips140.Enabled() {
		if _, err := kemSK.ExpandedBytes(); !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("mlkem FIPS ExpandedBytes err = %v, want ErrUnsupportedSuite", err)
		}
		verifyExpandedOnlyMLKEMMarshal(t, mlkem.MLKEM512())
	} else {
		verifyExpandedOnlyMLKEMMarshal(t, mlkem.MLKEM768())
	}
	kemSK.Destroy()
	if _, err := x509key.MarshalPKCS8PrivateKey(kemSK); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ML-KEM err = %v, want ErrKeyDestroyed", err)
	}
}

func verifyDestroyedAndExpandedMLDSA(t *testing.T) {
	t.Helper()
	dsaSK, _ := mldsa.GenerateKey(mldsa.MLDSA65())
	if dsaExpBytes, err := dsaSK.ExpandedBytes(); err == nil {
		dsaExp, err := mldsa.NewPrivateKeyFromExpanded(mldsa.MLDSA65(), dsaExpBytes)
		if err != nil {
			t.Fatalf("mldsa.NewPrivateKeyFromExpanded: %v", err)
		}
		defer dsaExp.Destroy()
		if pk8, err := x509key.MarshalPKCS8PrivateKey(dsaExp); err != nil || len(pk8) < mldsa.MLDSA65ExpandedKeySize {
			t.Fatalf("expanded-only ML-DSA marshal failed: err=%v len=%d", err, len(pk8))
		}
	} else if !fips140.Enabled() || !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("mldsa.ExpandedBytes: %v", err)
	}
	dsaSK.Destroy()
	if _, err := x509key.MarshalPKCS8PrivateKey(dsaSK); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ML-DSA err = %v, want ErrKeyDestroyed", err)
	}
}

func verifyDestroyedAndExpandedOnlyPKCS8(t *testing.T) {
	t.Helper()
	verifyDestroyedAndExpandedMLKEM(t)
	verifyDestroyedAndExpandedMLDSA(t)

	c1, _ := mldsaed25519.GenerateKey()
	c1.Destroy()
	if _, err := x509key.MarshalPKCS8PrivateKey(c1); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed mldsaed25519 err = %v, want ErrKeyDestroyed", err)
	}
	c2, _ := mldsaed448.GenerateKey()
	c2.Destroy()
	if _, err := x509key.MarshalPKCS8PrivateKey(c2); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed mldsaed448 err = %v, want ErrKeyDestroyed", err)
	}
	xsk, _ := x448.GenerateKey()
	xsk.Destroy()
	if _, err := x509key.MarshalPKCS8PrivateKey(xsk); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed x448 err = %v, want ErrKeyDestroyed", err)
	}
	esk, _ := ed448.GenerateKey()
	esk.Destroy()
	if _, err := x509key.MarshalPKCS8PrivateKey(esk); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed ed448 err = %v, want ErrKeyDestroyed", err)
	}
}

func TestSLHDSAAndRFC10073Composites(t *testing.T) {
	for _, p := range []slhdsa.Parameters{
		slhdsa.SLHDSASHA2_128f(),
		slhdsa.SLHDSASHAKE_128f(),
		slhdsa.SLHDSASHA2_192f(),
		slhdsa.SLHDSASHAKE_256f(),
	} {
		t.Run(p.String(), func(t *testing.T) {
			verifySLHDSAKey(t, p)
		})
	}
	verifyRFC10073MLDSAEd25519(t)
	verifyRFC10073MLDSAEd448(t)
}

func verifySLHDSAKey(t *testing.T, p slhdsa.Parameters) {
	t.Helper()
	sk, err := slhdsa.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey(%s): %v", p, err)
	}
	defer sk.Destroy()

	assertSPKIRoundTrip(t, sk.PublicKey(), func(got any) bool { return got.(*slhdsa.PublicKey).Equal(sk.PublicKey()) })
	assertPKCS8RoundTrip(t, sk, func(got any) bool {
		k := got.(*slhdsa.PrivateKey)
		defer k.Destroy()
		return k.Equal(sk)
	})
}

func unpackPKCS8Inner(t *testing.T, pk8 []byte, wantOID asn1.ObjectIdentifier, wantLen int) []byte {
	t.Helper()
	var rawPK8 struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
	}
	if _, err := asn1.Unmarshal(pk8, &rawPK8); err != nil {
		t.Fatalf("unmarshal composite pk8: %v", err)
	}
	if !rawPK8.Algo.Algorithm.Equal(wantOID) || len(rawPK8.Key) != wantLen {
		t.Fatalf("RFC 10073 PKCS#8 OID=%v len=%d, want %v and %d", rawPK8.Algo.Algorithm, len(rawPK8.Key), wantOID, wantLen)
	}
	return rawPK8.Key
}

func verifyRFC10073MLDSAEd25519(t *testing.T) {
	t.Helper()
	c1, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatalf("mldsaed25519 GenerateKey: %v", err)
	}
	defer c1.Destroy()
	assertSPKIRoundTrip(t, c1.PublicKey(), func(got any) bool { return got.(*mldsaed25519.PublicKey).Equal(c1.PublicKey()) })
	pk8 := assertPKCS8RoundTrip(t, c1, func(got any) bool {
		k := got.(*mldsaed25519.PrivateKey)
		defer k.Destroy()
		return k.Equal(c1)
	})
	inner := unpackPKCS8Inner(t, pk8, x509key.OIDMLDSA65Ed25519(), 64)
	pqSK, err := mldsa.NewPrivateKey(mldsa.MLDSA65(), inner[:32])
	if err != nil {
		t.Fatalf("mldsa component key: %v", err)
	}
	defer pqSK.Destroy()
	edSK := ed25519.NewKeyFromSeed(inner[32:])
	wantPK := append(pqSK.PublicKey().Bytes(), edSK.Public().(ed25519.PublicKey)...)
	if !bytes.Equal(wantPK, c1.PublicKey().Bytes()) {
		t.Fatalf("RFC 10073 component seeds did not reproduce composite public key")
	}
	parsedAny, _ := x509key.ParsePKCS8PrivateKey(pk8)
	parsed := parsedAny.(*mldsaed25519.PrivateKey)
	defer parsed.Destroy()
	sig, err := parsed.SignMessage(rand.Reader, []byte("rfc10073"), nil)
	if err != nil || mldsaed25519.Verify(c1.PublicKey(), []byte("rfc10073"), sig, nil) != nil {
		t.Fatalf("Sign/Verify after PKCS#8 parse: %v", err)
	}
}

func verifyRFC10073MLDSAEd448(t *testing.T) {
	t.Helper()
	c2, err := mldsaed448.GenerateKey()
	if err != nil {
		t.Fatalf("mldsaed448 GenerateKey: %v", err)
	}
	defer c2.Destroy()
	assertPEMRoundTrip(t, c2.PublicKey(), c2, [2]func(any) bool{
		func(got any) bool { return got.(*mldsaed448.PublicKey).Equal(c2.PublicKey()) },
		func(got any) bool {
			k := got.(*mldsaed448.PrivateKey)
			defer k.Destroy()
			return k.Equal(c2)
		},
	})
	pk8, err := x509key.MarshalPKCS8PrivateKey(c2)
	if err != nil {
		t.Fatalf("MarshalPKCS8PrivateKey: %v", err)
	}
	inner := unpackPKCS8Inner(t, pk8, x509key.OIDMLDSA87Ed448(), 89)
	pqSK, err := mldsa.NewPrivateKey(mldsa.MLDSA87(), inner[:32])
	if err != nil {
		t.Fatalf("mldsa87 component key: %v", err)
	}
	defer pqSK.Destroy()
	if !bytes.Equal(pqSK.PublicKey().Bytes(), c2.PublicKey().Bytes()[:mldsa.MLDSA87PublicKeySize]) {
		t.Fatalf("RFC 10073 MLDSA87 component seed mismatch")
	}
	parsedAny, _ := x509key.ParsePKCS8PrivateKey(pk8)
	parsed := parsedAny.(*mldsaed448.PrivateKey)
	defer parsed.Destroy()
	sig, err := parsed.SignMessage(rand.Reader, []byte("rfc10073-ed448"), nil)
	if err != nil || mldsaed448.Verify(c2.PublicKey(), []byte("rfc10073-ed448"), sig, nil) != nil {
		t.Fatalf("Sign/Verify after PKCS#8 parse: %v", err)
	}
	verifyComposite448InvalidSPKIRejected(t, c2.PublicKey().Bytes())
}

func compositeInvalidEd448Suffixes(validEd []byte) [7][ed448.PublicKeySize]byte {
	var out [7][ed448.PublicKeySize]byte
	// 0: (0, 1) identity, 1: (0, p-1) order 2, 2: (+1, 0) order 4, 3: (-1, 0) order 4.
	out[0][0] = 0x01
	for i := range 56 {
		out[1][i] = 0xFF
		out[4][i] = 0xFF
	}
	out[1][0] = 0xFE
	out[1][28] = 0xFE
	out[2][56] = 0x80
	// 4: y == p, 5: x == 0 with sign bit 1, 6: non-zero low bits in byte 56.
	out[4][28] = 0xFE
	out[5][0] = 0x01
	out[5][56] = 0x80
	copy(out[6][:], validEd)
	out[6][56] |= 0x01
	return out
}

func verifyComposite448InvalidSPKIRejected(t *testing.T, basePK []byte) {
	t.Helper()
	for i, badEd := range compositeInvalidEd448Suffixes(basePK[mldsa.MLDSA87PublicKeySize:]) {
		raw := append([]byte(nil), basePK...)
		copy(raw[mldsa.MLDSA87PublicKeySize:], badEd[:])
		badSPKI, _ := asn1.Marshal(struct {
			Algo pkix.AlgorithmIdentifier
			PK   asn1.BitString
		}{
			Algo: pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA87Ed448()},
			PK:   asn1.BitString{Bytes: raw, BitLength: len(raw) * 8},
		})
		if _, err := x509key.ParsePKIXPublicKey(badSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("composite Ed448 bad SPKI[%d] err = %v, want ErrInvalidKey", i, err)
		}
	}
}
