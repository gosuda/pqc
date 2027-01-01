//go:build go1.27

package x509key_test

import (
	"bytes"
	stdmldsa "crypto/mldsa"
	"crypto/x509"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/x509key"
)

func TestMLDSAStdlibX509InteropGo127(t *testing.T) {
	for _, p := range []mldsa.Parameters{mldsa.MLDSA44(), mldsa.MLDSA65(), mldsa.MLDSA87()} {
		t.Run(p.String(), func(t *testing.T) {
			verifyMLDSAStdlibX509(t, p)
		})
	}
}

func verifyMLDSAStdlibX509(t *testing.T, p mldsa.Parameters) {
	t.Helper()
	sk, err := mldsa.GenerateKey(p)
	if err != nil {
		t.Fatalf("GenerateKey(%s): %v", p, err)
	}
	defer sk.Destroy()

	c := x509key.MLDSA(p)
	spki, err := c.MarshalSPKI(sk.PublicKey())
	if err != nil {
		t.Fatalf("MarshalSPKI: %v", err)
	}
	pk8, err := c.MarshalPKCS8(sk)
	if err != nil {
		t.Fatalf("MarshalPKCS8: %v", err)
	}
	defer pqc.ClearBytes(pk8)
	stdSPKI, stdPK8 := stdlibX509RoundTrip(t, spki, pk8)
	defer pqc.ClearBytes(stdPK8)
	checkStdlibSignatures(t, sk, c, exchangedDER{stdSPKI, stdPK8})
}

type exchangedDER struct{ spki, pkcs8 []byte }

func stdlibX509RoundTrip(t *testing.T, spki, pk8 []byte) ([]byte, []byte) {
	t.Helper()
	stdPub, err := x509.ParsePKIXPublicKey(spki)
	if err != nil {
		t.Fatalf("stdlib ParsePKIXPublicKey: %v", err)
	}
	stdSPKI, err := x509.MarshalPKIXPublicKey(stdPub)
	if err != nil || !bytes.Equal(stdSPKI, spki) {
		t.Fatalf("SPKI DER mismatch vs Go 1.27 stdlib crypto/x509")
	}
	stdPriv, err := x509.ParsePKCS8PrivateKey(pk8)
	if err != nil {
		t.Fatalf("stdlib ParsePKCS8PrivateKey: %v", err)
	}
	stdPK8, err := x509.MarshalPKCS8PrivateKey(stdPriv)
	if err != nil || !bytes.Equal(stdPK8, pk8) {
		t.Fatalf("PKCS#8 DER mismatch vs Go 1.27 stdlib crypto/x509")
	}
	return stdSPKI, stdPK8
}

func checkStdlibSignatures(t *testing.T, sk *mldsa.PrivateKey, c x509key.Codec[*mldsa.PublicKey, *mldsa.PrivateKey], der exchangedDER) {
	t.Helper()
	msg := []byte("standard library key exchange")
	stdPublic, err := x509.ParsePKIXPublicKey(der.spki)
	if err != nil {
		t.Fatal(err)
	}
	pqSig, err := sk.Sign(msg)
	if err != nil || stdmldsa.Verify(stdPublic.(*stdmldsa.PublicKey), msg, pqSig, nil) != nil {
		t.Fatalf("Go rejected an exchanged PQC key's signature: %v", err)
	}
	stdPrivate, err := x509.ParsePKCS8PrivateKey(der.pkcs8)
	if err != nil {
		t.Fatal(err)
	}
	stdSig, err := stdPrivate.(*stdmldsa.PrivateKey).Sign(nil, msg, nil)
	if err != nil {
		t.Fatal(err)
	}
	parsed, err := c.ParseSPKI(der.spki)
	if err != nil {
		t.Fatal(err)
	}
	if err := parsed.Verify(msg, stdSig); err != nil {
		t.Fatalf("exchanged Go key did not verify: %v", err)
	}
	checkStdlibPrivateKey(t, sk, c, der.pkcs8)
}

func checkStdlibPrivateKey(t *testing.T, sk *mldsa.PrivateKey, c x509key.Codec[*mldsa.PublicKey, *mldsa.PrivateKey], der []byte) {
	t.Helper()
	recovered, err := c.ParsePKCS8(der)
	if err != nil {
		t.Fatal(err)
	}
	defer recovered.Destroy()
	if !recovered.Equal(sk) {
		t.Fatal("exchanged Go PKCS#8 did not reproduce the private key")
	}
}
