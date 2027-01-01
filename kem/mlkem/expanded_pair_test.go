package mlkem

import (
	"bytes"
	"crypto/fips140"
	"encoding/asn1"
	"encoding/json"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/secretmem"
)

func BenchmarkExpandedPair(b *testing.B) {
	p := MLKEM768()
	if !p.Support(pqc.OpImportExpandedKey).Allowed {
		b.Skip("backend does not accept expanded keys")
	}
	sk, err := GenerateKey(p)
	if err != nil {
		b.Fatal(err)
	}
	defer sk.Destroy()
	dk, err := sk.ExportExpanded()
	if err != nil {
		b.Fatal(err)
	}
	defer pqc.ClearBytes(dk)
	spec := paramTable[p.id]
	if !validateExpandedDK(spec, dk) {
		b.Fatal("invalid key encoding")
	}
	for b.Loop() {
		var ok bool
		secretmem.Do(func() { ok = checkExpandedPair(spec, dk) })
		if !ok {
			b.Fatal("pairwise check failed")
		}
	}
}

func TestRFC9935ExpandedPairwiseImport(t *testing.T) {
	good, bad := rfc9935ExpandedControls(t)
	p := MLKEM512()
	spec := paramTable[p.id]
	if !validateExpandedDK(spec, good) || !validateExpandedDK(spec, bad) {
		t.Fatal("both RFC controls must pass structural validation")
	}
	end := spec.dkPKELen + spec.pkSize
	if !bytes.Equal(good[spec.dkPKELen:end], bad[spec.dkPKELen:end]) {
		t.Fatal("RFC controls must have the same encapsulation key")
	}
	if fips140.Enforced() {
		for _, dk := range [][]byte{good, bad} {
			checkExpandedImportRejection(t, p, dk, pqc.ErrPolicyViolation)
		}
		return
	}
	checkExpandedImportRejection(t, p, bad, pqc.ErrInvalidKey)
	checkRFC9935ExpandedRoundTrip(t, p, good)
}

func checkRFC9935ExpandedRoundTrip(t *testing.T, p Parameters, good []byte) {
	t.Helper()
	sk, err := p.ImportExpandedKey(good)
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	clear(good)
	ss, ct, err := sk.PublicKey().Encapsulate()
	if err != nil {
		t.Fatal(err)
	}
	if got, err := sk.Decapsulate(ct); err != nil || !bytes.Equal(got, ss) {
		t.Fatalf("positive control failed after its source buffer was wiped: %v", err)
	}
}

func checkExpandedImportRejection(t *testing.T, p Parameters, dk []byte, want error) {
	t.Helper()
	sk, err := p.ImportExpandedKey(dk)
	if sk != nil {
		sk.Destroy()
	}
	if sk != nil || !errors.Is(err, want) {
		t.Fatalf("ImportExpandedKey: %v, want %v and no key", err, want)
	}
}

func rfc9935ExpandedControls(t *testing.T) ([]byte, []byte) {
	t.Helper()
	data, err := os.ReadFile("../../x509key/testdata/rfc_examples.json")
	if err != nil {
		t.Fatal(err)
	}
	var examples []struct {
		RFC           int
		Keys, Invalid [][]byte
	}
	if err := json.Unmarshal(data, &examples); err != nil {
		t.Fatal(err)
	}
	for _, ex := range examples {
		if ex.RFC == 9935 && len(ex.Invalid) == 4 && len(ex.Keys) == 3 {
			return rfc9935ExpandedBytes(t, ex.Keys[1]), rfc9935ExpandedBytes(t, ex.Invalid[1])
		}
	}
	t.Fatal("missing RFC 9935 C.4.1 #2 or its positive control")
	return nil, nil
}

func rfc9935ExpandedBytes(t *testing.T, der []byte) []byte {
	t.Helper()
	var outer struct {
		Version    int
		Algorithm  asn1.RawValue
		PrivateKey []byte
	}
	if rest, err := asn1.Unmarshal(der, &outer); err != nil || len(rest) != 0 {
		t.Fatalf("invalid outer RFC fixture: %v", err)
	}
	var expanded []byte
	if rest, err := asn1.Unmarshal(outer.PrivateKey, &expanded); err != nil || len(rest) != 0 || len(expanded) != MLKEM512ExpandedKeySize {
		t.Fatalf("invalid expanded RFC fixture: %v", err)
	}
	return expanded
}
