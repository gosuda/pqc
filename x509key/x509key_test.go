package x509key_test

import (
	"bytes"
	"crypto"
	"crypto/ed25519"
	"crypto/x509/pkix"
	"encoding/asn1"
	"errors"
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

type testPublic interface {
	comparable
	ExportRaw() ([]byte, error)
	Equal(crypto.PublicKey) bool
}

type testPrivate[P testPublic] interface {
	comparable
	PublicKey() P
	Destroy()
	Equal(crypto.PrivateKey) bool
}

func TestRFC8410(t *testing.T) {
	xsk, err := x448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer xsk.Destroy()
	checkCodec(t, x509key.X448(), xsk)
	esk, err := ed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer esk.Destroy()
	checkCodec(t, x509key.Ed448(), esk)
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
	if _, err := x509key.Ed448().ParseSPKI(badSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("small-order Ed448 SPKI err = %v, want ErrInvalidKey", err)
	}
}

func TestMLKEMRoundTripAndStrictDER(t *testing.T) {
	for _, p := range []mlkem.Parameters{mlkem.MLKEM512(), mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		t.Run(p.String(), func(t *testing.T) {
			sk, err := mlkem.GenerateKey(p)
			if err != nil && errors.Is(err, p.Support(pqc.OpGenerateKey).Reason) {
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			defer sk.Destroy()
			checkCodec(t, x509key.MLKEM(p), sk)
		})
	}
}

func TestMLDSARoundTripAndStrictDERChecks(t *testing.T) {
	for _, p := range []mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
		t.Run(p.String(), func(t *testing.T) {
			sk, err := mldsa.GenerateKey(p)
			if err != nil {
				t.Fatal(err)
			}
			defer sk.Destroy()
			checkCodec(t, x509key.MLDSA(p), sk)
		})
	}
	verifyStrictDERRejections(t)
	verifyInnerSequenceTrailingRejected(t)
}

func checkCodec[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S], sk S) {
	t.Helper()
	checkSPKI(t, c, sk.PublicKey())
	checkPKCS8(t, c, sk)
	checkPEM(t, c, sk)
}

func checkSPKI[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S], pk P) {
	t.Helper()
	der, err := c.MarshalSPKI(pk)
	if err != nil {
		t.Fatal(err)
	}
	parsed, err := c.ParseSPKI(der)
	if err != nil || !parsed.Equal(pk) {
		t.Fatalf("SPKI round trip: %v", err)
	}
	if _, err := c.ParseSPKI(append(der, 0)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("trailing SPKI byte: %v", err)
	}
}

func checkPKCS8[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S], sk S) {
	t.Helper()
	der, err := c.MarshalPKCS8(sk)
	if err != nil {
		t.Fatal(err)
	}
	parsed, err := c.ParsePKCS8(der)
	if err != nil {
		t.Fatal(err)
	}
	defer parsed.Destroy()
	if _, err := c.ParsePKCS8(append(der, 0)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("trailing PKCS#8 byte: %v", err)
	}
	pqc.ClearBytes(der)
	if !parsed.Equal(sk) {
		t.Fatal("parsed private key did not survive clearing DER")
	}
}

func checkPEM[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S], sk S) {
	t.Helper()
	public, err := c.MarshalPublicPEM(sk.PublicKey())
	if err != nil {
		t.Fatal(err)
	}
	private, err := c.MarshalPrivatePEM(sk)
	if err != nil {
		t.Fatal(err)
	}
	defer pqc.ClearBytes(private)
	for _, lf := range [][]byte{[]byte("\n"), []byte("\r\n")} {
		pk, err := c.ParsePublicPEM(pemLineEndings(public, lf))
		if err != nil || !pk.Equal(sk.PublicKey()) {
			t.Fatalf("public PEM round trip: %v", err)
		}
		pemBytes := pemLineEndings(private, lf)
		psk, err := c.ParsePrivatePEM(pemBytes)
		pqc.ClearBytes(pemBytes)
		if err != nil {
			t.Fatal(err)
		}
		ok := psk.Equal(sk)
		psk.Destroy()
		if !ok {
			t.Fatal("parsed private key did not survive clearing PEM")
		}
	}
	checkBadPEM(t, public, c.ParsePublicPEM)
	checkBadPEM(t, private, c.ParsePrivatePEM)
}

func pemLineEndings(body, lf []byte) []byte {
	return bytes.ReplaceAll(append(append([]byte(" \t\n"), body...), '\t'), []byte{'\n'}, lf)
}

func checkBadPEM[K any](t *testing.T, good []byte, parse func([]byte) (K, error)) {
	t.Helper()
	_, body, _ := bytes.Cut(good, []byte{'\n'})
	begin := good[:len(good)-len(body)]
	badInputs := [][]byte{
		append([]byte("preamble\n"), good...),
		append([]byte("-----BEGIN JUNK\nattacker text\n"), good...),
		append([]byte("-----BEGIN FAKE-----\nattacker text\n"), good...),
		append(append([]byte(nil), good...), good...),
		append(append([]byte(nil), good...), []byte("trailing")...),
		append(append(bytes.Clone(begin), []byte("Header: forbidden\n\n")...), body...),
		append(append(bytes.Clone(begin), []byte("!\n")...), body...),
		bytes.ReplaceAll(good, []byte{'\n'}, []byte{'\r'}),
	}
	for i, bad := range badInputs {
		if _, err := parse(bad); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("bad PEM[%d]: %v", i, err)
		}
		pqc.ClearBytes(bad)
	}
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
	if _, err := x509key.MLDSA(mldsa.MLDSA65()).ParseSPKI(badNullSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("explicit NULL params SPKI err = %v, want ErrInvalidKey", err)
	}
	badBitsSPKI, _ := asn1.Marshal(struct {
		Algo pkix.AlgorithmIdentifier
		PK   asn1.BitString
	}{
		Algo: pkix.AlgorithmIdentifier{Algorithm: x509key.OIDMLDSA65()},
		PK:   asn1.BitString{Bytes: make([]byte, mldsa.MLDSA65PublicKeySize), BitLength: mldsa.MLDSA65PublicKeySize*8 - 1},
	})
	if _, err := x509key.MLDSA(mldsa.MLDSA65()).ParseSPKI(badBitsSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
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
	if _, err := x509key.MLDSA(mldsa.MLDSA65()).ParsePKCS8(badVerPK8); !errors.Is(err, pqc.ErrInvalidKey) {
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
		PK:    asn1.BitString{Bytes: mustRaw(t, sk.PublicKey()), BitLength: mldsa.MLDSA65PublicKeySize * 8},
		Extra: 7,
	})
	if _, err := x509key.MLDSA(mldsa.MLDSA65()).ParseSPKI(extraSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("SPKI with extra inner SEQUENCE element err = %v, want ErrInvalidKey", err)
	}

	seed, err := sk.ExportSeed()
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
	if _, err := x509key.MLDSA(mldsa.MLDSA65()).ParsePKCS8(extraPK8); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("PKCS#8 with extra inner SEQUENCE element err = %v, want ErrInvalidKey", err)
	}
}

func TestInvalidAndDestroyedKeys(t *testing.T) {
	checkInvalidKey(t, x509key.X448(), &x448.PublicKey{}, &x448.PrivateKey{})
	checkInvalidKey(t, x509key.Ed448(), &ed448.PublicKey{}, &ed448.PrivateKey{})
	checkInvalidKey(t, x509key.MLKEM(mlkem.MLKEM512()), &mlkem.PublicKey{}, &mlkem.PrivateKey{})
	checkInvalidKey(t, x509key.MLDSA(mldsa.MLDSA65()), &mldsa.PublicKey{}, &mldsa.PrivateKey{})
	checkInvalidKey(t, x509key.SLHDSA(slhdsa.SLHDSASHA2_128f()), &slhdsa.PublicKey{}, &slhdsa.PrivateKey{})
	checkInvalidKey(t, x509key.MLDSA65Ed25519(), &mldsaed25519.PublicKey{}, &mldsaed25519.PrivateKey{})
	checkInvalidKey(t, x509key.MLDSA87Ed448(), &mldsaed448.PublicKey{}, &mldsaed448.PrivateKey{})
	checkDestroyedKey(t, x509key.X448(), x448.GenerateKey)
	checkDestroyedKey(t, x509key.Ed448(), ed448.GenerateKey)
	checkDestroyedKey(t, x509key.MLKEM(mlkem.MLKEM768()), func() (*mlkem.PrivateKey, error) {
		return mlkem.GenerateKey(mlkem.MLKEM768())
	})
	checkDestroyedKey(t, x509key.MLDSA(mldsa.MLDSA65()), func() (*mldsa.PrivateKey, error) {
		return mldsa.GenerateKey(mldsa.MLDSA65())
	})
	checkDestroyedKey(t, x509key.MLDSA65Ed25519(), mldsaed25519.GenerateKey)
	checkDestroyedKey(t, x509key.MLDSA87Ed448(), mldsaed448.GenerateKey)
}

func checkInvalidKey[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S], pk P, sk S) {
	t.Helper()
	var nilPK P
	var nilSK S
	for _, p := range []P{nilPK, pk} {
		if _, err := c.MarshalSPKI(p); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("%T invalid public key: %v", p, err)
		}
	}
	for _, s := range []S{nilSK, sk} {
		if _, err := c.MarshalPKCS8(s); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Errorf("%T invalid private key: %v", s, err)
		}
	}
}

func checkDestroyedKey[P testPublic, S testPrivate[P]](t *testing.T, c x509key.Codec[P, S], makeKey func() (S, error)) {
	t.Helper()
	sk, err := makeKey()
	if err != nil {
		t.Fatal(err)
	}
	sk.Destroy()
	if _, err := c.MarshalPKCS8(sk); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Errorf("%T destroyed private key: %v", sk, err)
	}
}

func mustRaw[P testPublic](t *testing.T, pk P) []byte {
	t.Helper()
	raw, err := pk.ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	return raw
}

func unpackPKCS8Inner(t *testing.T, der []byte, wantOID asn1.ObjectIdentifier, wantLen int) []byte {
	t.Helper()
	var rawPK8 struct {
		Ver  int
		Algo pkix.AlgorithmIdentifier
		Key  []byte
	}
	if _, err := asn1.Unmarshal(der, &rawPK8); err != nil {
		t.Fatalf("unmarshal PKCS#8: %v", err)
	}
	if !rawPK8.Algo.Algorithm.Equal(wantOID) || len(rawPK8.Key) != wantLen {
		t.Fatalf("OID=%v len=%d, want %v and %d", rawPK8.Algo.Algorithm, len(rawPK8.Key), wantOID, wantLen)
	}
	return rawPK8.Key
}

func TestCompositeComponentSeeds(t *testing.T) {
	verifyRFC10073MLDSAEd25519(t)
	verifyRFC10073MLDSAEd448(t)
}

func verifyRFC10073MLDSAEd25519(t *testing.T) {
	t.Helper()
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	c := x509key.MLDSA65Ed25519()
	checkCodec(t, c, sk)
	der, err := c.MarshalPKCS8(sk)
	if err != nil {
		t.Fatal(err)
	}
	defer pqc.ClearBytes(der)
	inner := unpackPKCS8Inner(t, der, x509key.OIDMLDSA65Ed25519(), 64)
	pqSK, err := mldsa.MLDSA65().ImportSeed(inner[:32])
	if err != nil {
		t.Fatal(err)
	}
	defer pqSK.Destroy()
	edSK := ed25519.NewKeyFromSeed(inner[32:])
	wantPK := append(mustRaw(t, pqSK.PublicKey()), edSK.Public().(ed25519.PublicKey)...)
	if !bytes.Equal(wantPK, mustRaw(t, sk.PublicKey())) {
		t.Fatal("RFC 10073 component seeds did not reproduce composite public key")
	}
	checkExportedSigner(t, c, der, sk.PublicKey())
}

func verifyRFC10073MLDSAEd448(t *testing.T) {
	t.Helper()
	sk, err := mldsaed448.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	c := x509key.MLDSA87Ed448()
	checkCodec(t, c, sk)
	der, err := c.MarshalPKCS8(sk)
	if err != nil {
		t.Fatal(err)
	}
	defer pqc.ClearBytes(der)
	inner := unpackPKCS8Inner(t, der, x509key.OIDMLDSA87Ed448(), 89)
	pqSK, err := mldsa.MLDSA87().ImportSeed(inner[:32])
	if err != nil {
		t.Fatal(err)
	}
	defer pqSK.Destroy()
	raw := mustRaw(t, sk.PublicKey())
	if !bytes.Equal(mustRaw(t, pqSK.PublicKey()), raw[:mldsa.MLDSA87PublicKeySize]) {
		t.Fatal("RFC 10073 MLDSA87 component seed mismatch")
	}
	checkExportedSigner(t, c, der, sk.PublicKey())
	verifyComposite448InvalidSPKIRejected(t, raw)
}

func checkExportedSigner[P interface {
	testPublic
	Verify([]byte, []byte) error
}, S interface {
	testPrivate[P]
	Sign([]byte) ([]byte, error)
}](t *testing.T, c x509key.Codec[P, S], der []byte, pk P) {
	t.Helper()
	sk, err := c.ParsePKCS8(der)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	msg := []byte("rfc10073")
	sig, err := sk.Sign(msg)
	if err != nil || pk.Verify(msg, sig) != nil {
		t.Fatalf("Sign/Verify after PKCS#8 parse: %v", err)
	}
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
		if _, err := x509key.MLDSA87Ed448().ParseSPKI(badSPKI); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("composite Ed448 bad SPKI[%d] err = %v, want ErrInvalidKey", i, err)
		}
	}
}
