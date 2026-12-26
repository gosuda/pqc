//go:build go1.27

package x509key_test

import (
	"bytes"
	"crypto/x509"
	"testing"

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

	spki, err := x509key.MarshalPKIXPublicKey(sk.PublicKey())
	if err != nil {
		t.Fatalf("MarshalPKIXPublicKey: %v", err)
	}
	pk8, err := x509key.MarshalPKCS8PrivateKey(sk)
	if err != nil {
		t.Fatalf("MarshalPKCS8PrivateKey: %v", err)
	}
	assertStdlibX509RoundTrip(t, spki, pk8)
}

func assertStdlibX509RoundTrip(t *testing.T, spki, pk8 []byte) {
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
}
