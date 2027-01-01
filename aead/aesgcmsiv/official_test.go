package aesgcmsiv

import (
	"bytes"
	"crypto/aes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"slices"
	"testing"

	"gosuda.org/pqc"
)

func TestOfficialRFC8452POLYVAL(t *testing.T) {
	x1 := [16]byte(mustHex(t, "4f4f95668c83dfb6401762bb2d01a262"))
	x2 := [16]byte(mustHex(t, "d1a24ddd2721d006bbe45f20d3c9f362"))
	pv := polyvalState{h: [16]byte(mustHex(t, "25629347589242761d31f826ba4b757b"))}
	pv.updateBlock(&x1)
	pv.updateBlock(&x2)
	if want := [16]byte(mustHex(t, "f7a3b47b846119fae5b7866cf5e5b77e")); pv.s != want {
		t.Fatalf("POLYVAL = %x, want %x", pv.s, want)
	}

	// Appendix A also computes the GHASH example using POLYVAL with reversed
	// input and output bytes and the published, transformed POLYVAL key.
	slices.Reverse(x1[:])
	slices.Reverse(x2[:])
	pv = polyvalState{h: [16]byte(mustHex(t, "f6ea96744df0633aec8424b18e26c54a"))}
	pv.updateBlock(&x1)
	pv.updateBlock(&x2)
	slices.Reverse(pv.s[:])
	if want := [16]byte(mustHex(t, "bd9b3997046731fb96251b91f9c99d7a")); pv.s != want {
		t.Fatalf("reversed POLYVAL = %x, want %x", pv.s, want)
	}
	t.Log("RFC 8452 Appendix A: 2 POLYVAL cases")
}

type rfc8452Vector struct {
	ID, Key, Nonce, AAD, PT, CT, AuthKey, EncKey string
}

func TestOfficialRFC8452AES256(t *testing.T) {
	raw, err := os.ReadFile("testdata/rfc8452-aes256.json")
	if err != nil {
		t.Fatal(err)
	}
	var vectors []rfc8452Vector
	if err := json.Unmarshal(raw, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) != 26 {
		t.Fatalf("got %d AES-256-GCM-SIV vectors, want 26", len(vectors))
	}
	for i, tc := range vectors {
		wantID := fmt.Sprintf("C.2/%02d", i+1)
		if i >= 24 {
			wantID = fmt.Sprintf("C.3/%02d", i-23)
		}
		if tc.ID != wantID {
			t.Fatalf("fixture ID = %q, want %q", tc.ID, wantID)
		}
		t.Run(tc.ID, func(t *testing.T) {
			checkRFC8452Subkeys(t, tc)
			checkAES256Vector(t, tc)
		})
	}
	t.Log("RFC 8452: 24 Appendix C.2 cases and 2 Appendix C.3 cases")
}

func checkRFC8452Subkeys(t *testing.T, tc rfc8452Vector) {
	t.Helper()
	key := [KeySize]byte(mustHex(t, tc.Key))
	nonce := [NonceSize]byte(mustHex(t, tc.Nonce))
	base, err := aes.NewCipher(key[:])
	if err != nil {
		t.Fatal(err)
	}
	var auth [16]byte
	var enc [KeySize]byte
	if err := deriveSubKeys(base, &nonce, &auth, &enc); err != nil {
		t.Fatal(err)
	}
	if want := [16]byte(mustHex(t, tc.AuthKey)); auth != want {
		t.Fatalf("record authentication key = %x, want %x", auth, want)
	}
	if want := [KeySize]byte(mustHex(t, tc.EncKey)); enc != want {
		t.Fatalf("record encryption key = %x, want %x", enc, want)
	}
}

func checkAES256Vector(t *testing.T, tc rfc8452Vector) {
	t.Helper()
	key := [KeySize]byte(mustHex(t, tc.Key))
	nonce := [NonceSize]byte(mustHex(t, tc.Nonce))
	aad, pt, ct := mustHex(t, tc.AAD), mustHex(t, tc.PT), mustHex(t, tc.CT)
	c := NewCipher(&key)
	defer c.Clear()
	if got, err := c.Seal(nil, &nonce, pt, aad); err != nil || !bytes.Equal(got, ct) {
		t.Fatalf("Seal = (%x, %v), want %x", got, err, ct)
	}
	if got, err := c.Open(nil, &nonce, ct, aad); err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("Open = (%x, %v), want %x", got, err, pt)
	}
	reject := func(label string, ad []byte) {
		t.Helper()
		out := make([]byte, 2, 2+len(pt))
		out[0], out[1] = 0xaa, 0xbb
		if got, err := c.Open(out, &nonce, ct, ad); !errors.Is(err, pqc.ErrOpenFailed) || len(got) > len(out) {
			t.Fatalf("tampered %s: got %d bytes and %v, want no plaintext and ErrOpenFailed", label, len(got), err)
		}
		for i, b := range out[2:cap(out)] {
			if b != 0 {
				t.Fatalf("tampered %s leaked byte %#x at index %d", label, b, i)
			}
		}
	}
	reject("AAD", append(aad, 1))
	nonce[0] ^= 1
	reject("nonce", aad)
	nonce[0] ^= 1
	ct[len(ct)-1] ^= 1
	reject("tag", aad)
}
