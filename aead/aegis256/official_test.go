package aegis256

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"testing"

	"gosuda.org/pqc"
)

type rfc10032Vector struct {
	ID                          int
	Reject                      bool
	Key, Nonce, AD, PT, CT, Tag string
}

func TestOfficialRFC10032AEGIS256(t *testing.T) {
	raw, err := os.ReadFile("testdata/rfc10032-aegis256.json")
	if err != nil {
		t.Fatal(err)
	}
	var vectors []rfc10032Vector
	if err := json.Unmarshal(raw, &vectors); err != nil {
		t.Fatal(err)
	}
	if len(vectors) != 9 {
		t.Fatalf("got %d AEGIS-256 cases, want 9", len(vectors))
	}
	for i, tc := range vectors {
		if tc.ID != i+1 || tc.Reject != (i >= 5) {
			t.Fatalf("unexpected record or rejection at position %d", i+1)
		}
		t.Run(fmt.Sprint(tc.ID), func(t *testing.T) { checkRFC10032AEGIS256(t, tc) })
	}
	t.Log("RFC 10032 Appendix A.3: 5 successful and 4 rejected AEAD cases (256-bit tags)")
}

func checkRFC10032AEGIS256(t *testing.T, tc rfc10032Vector) {
	t.Helper()
	key := [KeySize]byte(decodeHex(t, tc.Key))
	nonce := [NonceSize]byte(decodeHex(t, tc.Nonce))
	ad := decodeHex(t, tc.AD)
	ciphertext := decodeHex(t, tc.CT+tc.Tag)
	c := NewCipher(&key)
	defer c.Clear()
	got, err := c.OpenRaw256(nil, &nonce, ciphertext, ad)
	if tc.Reject {
		if !errors.Is(err, pqc.ErrOpenFailed) || got != nil {
			t.Fatalf("rejected OpenRaw256 = (%x, %v), want no plaintext and ErrOpenFailed", got, err)
		}
		return
	}
	pt := decodeHex(t, tc.PT)
	if err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("OpenRaw256 = (%x, %v), want %x", got, err, pt)
	}
	if got, err := c.SealRaw256(nil, &nonce, pt, ad); err != nil || !bytes.Equal(got, ciphertext) {
		t.Fatalf("SealRaw256 = (%x, %v), want %x", got, err, ciphertext)
	}
}

func TestOfficialRFC10032AESRound(t *testing.T) {
	in := [16]byte(decodeHex(t, "000102030405060708090a0b0c0d0e0f"))
	rk := [16]byte(decodeHex(t, "101112131415161718191a1b1c1d1e1f"))
	want := [16]byte(decodeHex(t, "7a7b4e5638782546a8c0477a3b813f43"))
	if got := AESRound(in, rk); got != want {
		t.Fatalf("AESRound = %x, want %x", got, want)
	}
	if got := aesRoundBitslice(in, rk); got != want {
		t.Fatalf("bitsliced AESRound = %x, want %x", got, want)
	}
	t.Log("RFC 10032 Appendix A.1: 1 AESRound case")
}

func TestOfficialRFC10032AEGIS256Update(t *testing.T) {
	in := [...]string{
		"1fa1207ed76c86f2c4bb40e8b395b43e", "b44c375e6c1e1978db64bcd12e9e332f",
		"0dab84bfa9f0226432ff630f233d4e5b", "d7ef65c9b93e8ee60c75161407b066e7",
		"a760bb3da073fbd92bdc24734b1f56fb", "a828a18d6a964497ac6e7e53c5f55c73",
	}
	out := [...]string{
		"e6bc643bae82dfa3d991b1b323839dcd", "648578232ba0f2f0a3677f617dc052c3",
		"ea788e0e572044a46059212dd007a789", "2f1498ae19b80da13fba698f088a8590",
		"a54c2ee95e8c2a2c3dae2ec743ae6b86", "a3240fceb68e32d5d114df1b5363ab67",
	}
	var initial, want state
	for i := range in {
		initial[i] = [16]byte(decodeHex(t, in[i]))
		want[i] = [16]byte(decodeHex(t, out[i]))
	}
	m := [16]byte(decodeHex(t, "b165617ed04ab738afb2612c6d18a1ec"))
	got := initial
	got.update(m)
	if got != want {
		t.Fatalf("state update = %x, want %x", got, want)
	}
	got = initial
	aegisUpdateBitslice(&got, m)
	if got != want {
		t.Fatalf("bitsliced state update = %x, want %x", got, want)
	}
	t.Log("RFC 10032 Appendix A.3.1: 1 state update case")
}
