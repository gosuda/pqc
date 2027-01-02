package x509key_test

import (
	"bytes"
	"crypto"
	"crypto/sha256"
	"encoding/asn1"
	"errors"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/slhdsa"
	"gosuda.org/pqc/x509key"
)

func TestRFC9909PublicKeyOIDs(t *testing.T) {
	cases := []struct {
		p  slhdsa.Parameters
		ph pqc.PreHash
	}{
		{slhdsa.SLHDSASHA2_128s(), pqc.PreHashSHA256},
		{slhdsa.SLHDSASHA2_128f(), pqc.PreHashSHA256},
		{slhdsa.SLHDSASHA2_192s(), pqc.PreHashSHA512},
		{slhdsa.SLHDSASHA2_192f(), pqc.PreHashSHA512},
		{slhdsa.SLHDSASHA2_256s(), pqc.PreHashSHA512},
		{slhdsa.SLHDSASHA2_256f(), pqc.PreHashSHA512},
		{slhdsa.SLHDSASHAKE_128s(), pqc.PreHashSHAKE128},
		{slhdsa.SLHDSASHAKE_128f(), pqc.PreHashSHAKE128},
		{slhdsa.SLHDSASHAKE_192s(), pqc.PreHashSHAKE256},
		{slhdsa.SLHDSASHAKE_192f(), pqc.PreHashSHAKE256},
		{slhdsa.SLHDSASHAKE_256s(), pqc.PreHashSHAKE256},
		{slhdsa.SLHDSASHAKE_256f(), pqc.PreHashSHAKE256},
	}
	for i, tc := range cases {
		t.Run(tc.p.String(), func(t *testing.T) {
			checkSLHOID(t, bindSLH(t, tc.p, pqc.PreHashNone), 20+i)
			checkSLHOID(t, bindSLH(t, tc.p, tc.ph), 35+i)
		})
	}
}

func checkSLHOID(t *testing.T, p slhdsa.Parameters, id int) {
	t.Helper()
	oid := asn1.ObjectIdentifier{2, 16, 840, 1, 101, 3, 4, 3, id}
	der := fixtureSPKI(t, oid, make([]byte, p.PublicKeySize()))
	info, err := x509key.InspectSPKI(der)
	if err != nil || info.SLHDSA != p || !info.OID.Equal(oid) {
		t.Fatalf("RFC 9909 OID %s: got %+v, %v", oid, info, err)
	}
	c := x509key.SLHDSA(p)
	pk, err := c.ParseSPKI(der)
	if err != nil || pk.Parameters() != p {
		t.Fatalf("RFC 9909 OID %s: wrong parameters or error %v", oid, err)
	}
	got, err := c.MarshalSPKI(pk)
	if err != nil || !bytes.Equal(got, der) {
		t.Fatalf("RFC 9909 OID %s: not reproduced: %v", oid, err)
	}
}

func bindSLH(t *testing.T, p slhdsa.Parameters, ph pqc.PreHash) slhdsa.Parameters {
	t.Helper()
	bound, err := p.WithPreHash(ph)
	if err != nil {
		t.Fatal(err)
	}
	return bound
}

func TestSLHDSAPrivateKeys(t *testing.T) {
	for _, p := range []slhdsa.Parameters{
		bindSLH(t, slhdsa.SLHDSASHA2_128f(), pqc.PreHashNone),
		bindSLH(t, slhdsa.SLHDSASHAKE_128f(), pqc.PreHashSHAKE128),
		bindSLH(t, slhdsa.SLHDSASHA2_192f(), pqc.PreHashSHA512),
		bindSLH(t, slhdsa.SLHDSASHAKE_256f(), pqc.PreHashSHAKE256),
	} {
		t.Run(p.String(), func(t *testing.T) {
			sk := importSLHSeed(t, p)
			defer sk.Destroy()
			checkCodec(t, x509key.SLHDSA(p), sk)
		})
	}
}

func importSLHSeed(t *testing.T, p slhdsa.Parameters) *slhdsa.PrivateKey {
	t.Helper()
	sk, err := p.ImportSeed(make([]byte, p.SeedSize()))
	if err != nil {
		t.Fatal(err)
	}
	return sk
}

func TestSLHDSAPKCS8PreservesSigningMode(t *testing.T) {
	base := slhdsa.SLHDSASHA2_128f()
	hashed := bindSLH(t, base, pqc.PreHashSHA256)
	c := x509key.SLHDSA(hashed)
	sk := importSLHSeed(t, hashed)
	defer sk.Destroy()
	der, err := c.MarshalPKCS8(sk)
	if err != nil {
		t.Fatal(err)
	}
	defer pqc.ClearBytes(der)
	if info := inspectPrivate(t, der); info.SLHDSA != hashed || info.Material != x509key.Canonical {
		t.Fatalf("wrong SLH-DSA metadata: %+v", info)
	}
	parsed, err := c.ParsePKCS8(der)
	if err != nil {
		t.Fatal(err)
	}
	defer parsed.Destroy()
	checkParsedSLHSignature(t, parsed)
	assertParseError(t, x509key.SLHDSA(base), der, pqc.ErrSuiteMismatch)
	if _, err := x509key.SLHDSA(base).MarshalPKCS8(parsed); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("pure codec relabeled a hash-bound key: %v", err)
	}
}

func checkParsedSLHSignature(t *testing.T, sk *slhdsa.PrivateKey) {
	t.Helper()
	msg := []byte("firmware manifest")
	signer := sk.AsSigner()
	sig, err := signer.SignMessage(nil, msg, nil)
	if err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(msg)
	digest, err := pqc.NewDigest(pqc.PreHashSHA256, sum[:])
	if err != nil {
		t.Fatal(err)
	}
	if err := sk.PublicKey().VerifyDigest(digest, sig); err != nil {
		t.Fatalf("PKCS#8 hash-mode key signed in the wrong mode: %v", err)
	}
	if _, err := signer.SignMessage(nil, msg, crypto.Hash(0)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("adapter changed the encoded mode: %v", err)
	}
}

func TestSLHDSAPureAndUnsupportedPreHash(t *testing.T) {
	base := slhdsa.SLHDSASHA2_128f()
	p := bindSLH(t, base, pqc.PreHashSHA512)
	c := x509key.SLHDSA(p)
	pk, err := p.ImportPublicKey(make([]byte, p.PublicKeySize()))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := c.MarshalSPKI(pk); !errors.Is(err, pqc.ErrUnsupportedKeyFormat) {
		t.Fatalf("RFC 9909 does not assign SHA512 in SHA2-128: %v", err)
	}
	if _, err := c.ParseSPKI(nil); !errors.Is(err, pqc.ErrUnsupportedKeyFormat) {
		t.Fatalf("no OID available for codec: %v", err)
	}
	checkPureSLH(t, base)
}

func checkPureSLH(t *testing.T, p slhdsa.Parameters) {
	t.Helper()
	c := x509key.SLHDSA(p)
	sk := importSLHSeed(t, p)
	defer sk.Destroy()
	der, err := c.MarshalPKCS8(sk)
	if err != nil {
		t.Fatal(err)
	}
	defer pqc.ClearBytes(der)
	parsed, err := c.ParsePKCS8(der)
	if err != nil {
		t.Fatal(err)
	}
	defer parsed.Destroy()
	if ph, bound := parsed.Parameters().SignatureMode(); !bound || ph != pqc.PreHashNone {
		t.Fatalf("pure key did not retain its binding: %v, %v", ph, bound)
	}
	if _, err := parsed.AsSigner().SignMessage(nil, []byte("manifest"), crypto.SHA256); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("pure OID became hash-capable through adapter: %v", err)
	}
	checkExportDenied(t, c, parsed, deniedMaterial{x509key.ExpandedOnly, pqc.ErrUnsupportedKeyFormat})
}
