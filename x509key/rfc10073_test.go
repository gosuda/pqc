package x509key_test

import (
	"bytes"
	"encoding/json"
	"os"
	"testing"

	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/x509key"
)

// RFC 10073 Appendix E, id-MLDSA87-Ed448-SHAKE256. The SPKI is taken
// directly from the x5c certificate, and PKCS#8 from sk_pkcs8.
func TestRFC10073PublishedDER(t *testing.T) {
	raw, err := os.ReadFile("testdata/rfc10073_ed448.json")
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
	sk, ok := private.(*mldsaed448.PrivateKey)
	if !ok {
		t.Fatalf("unexpected private key type %T", private)
	}
	t.Cleanup(sk.Destroy)
	if !sk.PublicKey().Equal(public) {
		t.Fatal("RFC public and private key mismatch")
	}
}
