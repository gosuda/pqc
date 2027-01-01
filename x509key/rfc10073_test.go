package x509key_test

import (
	"bytes"
	"encoding/json"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/x509key"
)

// RFC 10073 Appendix E. The SPKI is taken directly from the x5c certificate,
// and PKCS#8 from sk_pkcs8.
func TestRFC10073PublishedDER(t *testing.T) {
	t.Run("ed25519", func(t *testing.T) { checkPublishedDER(t, "ed25519", x509key.MLDSA65Ed25519()) })
	t.Run("ed448", func(t *testing.T) { checkPublishedDER(t, "ed448", x509key.MLDSA87Ed448()) })
}

func checkPublishedDER[P testPublic, S testPrivate[P]](t *testing.T, name string, c x509key.Codec[P, S]) {
	t.Helper()
	tc := readCompositeFixture(t, name)
	spki := bytes.Clone(tc.SPKI)
	public, err := c.ParseSPKI(spki)
	clear(spki)
	if err != nil {
		t.Fatal(err)
	}
	input := bytes.Clone(tc.PKCS8)
	private, err := c.ParsePKCS8(input)
	pqc.ClearBytes(input)
	if err != nil {
		t.Fatal(err)
	}
	defer private.Destroy()
	if !private.PublicKey().Equal(public) {
		t.Fatal("RFC public and private key mismatch")
	}
	if der, err := c.MarshalSPKI(public); err != nil || !bytes.Equal(der, tc.SPKI) {
		t.Fatalf("SPKI encoding mismatch: %v", err)
	}
	der, err := c.MarshalPKCS8(private)
	defer pqc.ClearBytes(der)
	if err != nil || !bytes.Equal(der, tc.PKCS8) {
		t.Fatalf("PKCS#8 encoding mismatch: %v", err)
	}
}

func readCompositeFixture(t *testing.T, name string) struct{ SPKI, PKCS8 []byte } {
	t.Helper()
	raw, err := os.ReadFile("testdata/rfc10073_" + name + ".json")
	if err != nil {
		t.Fatal(err)
	}
	var tc struct{ SPKI, PKCS8 []byte }
	if err := json.Unmarshal(raw, &tc); err != nil {
		t.Fatal(err)
	}
	return tc
}
