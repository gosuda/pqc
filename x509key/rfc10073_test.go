package x509key_test

import (
	"bytes"
	"encoding/json"
	"os"
	"testing"

	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/x509key"
)

// RFC 10073 Appendix E. The SPKI is taken directly from the x5c certificate,
// and PKCS#8 from sk_pkcs8.
func TestRFC10073PublishedDER(t *testing.T) {
	for _, name := range []string{"ed25519", "ed448"} {
		t.Run(name, func(t *testing.T) { checkPublishedDER(t, name) })
	}
}

func checkPublishedDER(t *testing.T, name string) {
	t.Helper()
	raw, err := os.ReadFile("testdata/rfc10073_" + name + ".json")
	if err != nil {
		t.Fatal(err)
	}
	var tc struct{ SPKI, PKCS8 []byte }
	if err := json.Unmarshal(raw, &tc); err != nil {
		t.Fatal(err)
	}
	public, err := x509key.ParsePKIXPublicKey(tc.SPKI)
	if err != nil {
		t.Fatal(err)
	}
	private, err := x509key.ParsePKCS8PrivateKey(tc.PKCS8)
	if err != nil {
		t.Fatal(err)
	}
	checkPublishedKeyPair(t, public, private)
	if der, err := x509key.MarshalPKIXPublicKey(public); err != nil || !bytes.Equal(der, tc.SPKI) {
		t.Fatalf("SPKI encoding mismatch: %v", err)
	}
	if der, err := x509key.MarshalPKCS8PrivateKey(private); err != nil || !bytes.Equal(der, tc.PKCS8) {
		t.Fatalf("PKCS#8 encoding mismatch: %v", err)
	}
}

func checkPublishedKeyPair(t *testing.T, public, private any) {
	t.Helper()
	var matches bool
	switch sk := private.(type) {
	case *mldsaed448.PrivateKey:
		t.Cleanup(sk.Destroy)
		matches = sk.PublicKey().Equal(public)
	case *mldsaed25519.PrivateKey:
		t.Cleanup(sk.Destroy)
		matches = sk.PublicKey().Equal(public)
	default:
		t.Fatalf("unexpected private key type %T", private)
	}
	if !matches {
		t.Fatal("RFC public and private key mismatch")
	}
}
