package aegis256

import (
	"bytes"
	"encoding/hex"
	"errors"
	"sync"
	"testing"

	"gosuda.org/pqc"
)

func decodeHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("invalid hex %q: %v", s, err)
	}
	return b
}

// Standard FIPS 197 AES SubBytes lookup table used strictly as a test oracle.
var fips197SBox = [256]byte{
	0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
	0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
	0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
	0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
	0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
	0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
	0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
	0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
	0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
	0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
	0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
	0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
	0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
	0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
	0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
	0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
}

func TestBitslicedSBoxExhaustiveAndFIPS197Round1(t *testing.T) {
	// Verify every single one of the 256 AES S-box inputs across all 16 byte lanes.
	for blk := range 16 {
		var in [16]byte
		for lane := range 16 {
			in[lane] = byte(blk*16 + lane)
		}
		got := aesSBoxBitsliced(in)
		for lane := range 16 {
			if got[lane] != fips197SBox[in[lane]] {
				t.Fatalf("SBox(%#02x) = %#02x, want %#02x", in[lane], got[lane], fips197SBox[in[lane]])
			}
		}
	}

	// FIPS 197 Appendix B Round 1.
	var stateIn, rk1, want [16]byte
	copy(stateIn[:], decodeHex(t, "193de3bea0f4e22b9ac68d2ae9f84808"))
	copy(rk1[:], decodeHex(t, "a0fafe1788542cb123a339392a6c7605"))
	copy(want[:], decodeHex(t, "a49c7ff2689f352b6b5bea43026a5049"))
	if got := AESRound(stateIn, rk1); got != want {
		t.Fatalf("FIPS 197 Round 1 mismatch: got %x, want %x", got, want)
	}
}

func TestRFC10032Vectors(t *testing.T) {
	tests := []struct {
		name      string
		keyHex    string
		nonceHex  string
		adHex     string
		ptHex     string
		ctHex     string
		tag256Hex string
	}{
		{
			name:      "RFC10032-Vector1",
			keyHex:    "1001000000000000000000000000000000000000000000000000000000000000",
			nonceHex:  "1000020000000000000000000000000000000000000000000000000000000000",
			adHex:     "",
			ptHex:     "00000000000000000000000000000000",
			ctHex:     "754fc3d8c973246dcc6d741412a4b236",
			tag256Hex: "1181a1d18091082bf0266f66297d167d2e68b845f61a3b0527d31fc7b7b89f13",
		},
		{
			name:      "RFC10032-Vector2-Empty",
			keyHex:    "1001000000000000000000000000000000000000000000000000000000000000",
			nonceHex:  "1000020000000000000000000000000000000000000000000000000000000000",
			adHex:     "",
			ptHex:     "",
			ctHex:     "",
			tag256Hex: "6a348c930adbd654896e1666aad67de989ea75ebaa2b82fb588977b1ffec864a",
		},
		{
			name:      "RFC10032-Vector3",
			keyHex:    "1001000000000000000000000000000000000000000000000000000000000000",
			nonceHex:  "1000020000000000000000000000000000000000000000000000000000000000",
			adHex:     "0001020304050607",
			ptHex:     "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
			ctHex:     "f373079ed84b2709faee373584585d60accd191db310ef5d8b11833df9dec711",
			tag256Hex: "b7d28d0c3c0ebd409fd22b44160503073a547412da0854bfb9723020dab8da1a",
		},
		{
			name:      "RFC10032-Vector4-PartialBlock",
			keyHex:    "1001000000000000000000000000000000000000000000000000000000000000",
			nonceHex:  "1000020000000000000000000000000000000000000000000000000000000000",
			adHex:     "0001020304050607",
			ptHex:     "000102030405060708090a0b0c0d",
			ctHex:     "f373079ed84b2709faee37358458",
			tag256Hex: "8c1cc703c81281bee3f6d9966e14948b4a175b2efbdc31e61a98b4465235c2d9",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			var key [KeySize]byte
			var nonce [NonceSize]byte
			copy(key[:], decodeHex(t, tc.keyHex))
			copy(nonce[:], decodeHex(t, tc.nonceHex))
			ad := decodeHex(t, tc.adHex)
			pt := decodeHex(t, tc.ptHex)
			wantCT := decodeHex(t, tc.ctHex)
			wantTag256 := decodeHex(t, tc.tag256Hex)

			c := NewCipher(&key)
			defer c.Clear()

			got256, err := c.SealRaw256(nil, &nonce, pt, ad)
			if err != nil {
				t.Fatalf("SealRaw256 failed: %v", err)
			}
			if !bytes.Equal(got256[:len(pt)], wantCT) {
				t.Fatalf("ct mismatch:\ngot  %x\nwant %x", got256[:len(pt)], wantCT)
			}
			if !bytes.Equal(got256[len(pt):], wantTag256) {
				t.Fatalf("tag256 mismatch:\ngot  %x\nwant %x", got256[len(pt):], wantTag256)
			}
			dec, err := c.OpenRaw256(nil, &nonce, got256, ad)
			if err != nil || !bytes.Equal(dec, pt) {
				t.Fatalf("OpenRaw256 failed: (%x, %v)", dec, err)
			}
		})
	}
}

func verifyCMTLen(t *testing.T, c *Cipher, nonce *[NonceSize]byte, n int) {
	t.Helper()
	ad := []byte("header-binding-aad")
	pt := make([]byte, n)
	for i := range pt {
		pt[i] = byte(i*13 + 7)
	}
	ct, err := c.SealCMT(nil, nonce, pt, ad)
	if err != nil {
		t.Fatalf("SealCMT len=%d failed: %v", n, err)
	}
	got, err := c.OpenCMT(nil, nonce, ct, ad)
	if err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("OpenCMT len=%d failed: %v", n, err)
	}
	if _, err := c.OpenCMT(nil, nonce, ct, []byte("wrong-aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered AD len=%d: got %v", n, err)
	}
	badTag := append([]byte(nil), ct...)
	badTag[len(badTag)-1] ^= 0x01
	if _, err := c.OpenCMT(nil, nonce, badTag, ad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered tag len=%d: got %v", n, err)
	}
	if n > 0 {
		badCT := append([]byte(nil), ct...)
		badCT[0] ^= 0x80
		if _, err := c.OpenCMT(nil, nonce, badCT, ad); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("tampered ct len=%d: got %v", n, err)
		}
	}
}

func TestCMTRoundTripAndTamper(t *testing.T) {
	var key [KeySize]byte
	var nonce [NonceSize]byte
	for i := range key {
		key[i] = byte(i + 1)
		nonce[i] = byte(0x80 + i)
	}
	c := NewCipher(&key)
	defer c.Clear()
	for _, n := range []int{0, 1, 15, 16, 17, 31, 32, 65} {
		verifyCMTLen(t, &c, &nonce, n)
	}
}

func TestCMTShortAndOverlap(t *testing.T) {
	var key [KeySize]byte
	var nonce [NonceSize]byte
	c := NewCipher(&key)
	defer c.Clear()
	ad := []byte("header-binding-aad")

	if _, err := c.OpenCMT(nil, &nonce, make([]byte, 31), ad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("short ct: got %v, want ErrOpenFailed", err)
	}
	buf := make([]byte, 128)
	if _, err := c.SealRaw256(buf[1:1], &nonce, buf[:32], ad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("inexact overlap SealRaw256 err = %v, want ErrInvalidInput", err)
	}
	ct, err := c.SealRaw256(nil, &nonce, buf[:32], ad)
	if err != nil {
		t.Fatalf("SealRaw256: %v", err)
	}
	copy(buf, ct)
	if _, err := c.OpenRaw256(buf[1:1], &nonce, buf[:len(ct)], ad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("inexact overlap OpenRaw256 err = %v, want ErrInvalidInput", err)
	}
}

func assertAEGISMetadata(t *testing.T, rawA, cmtA pqc.AEAD) {
	t.Helper()
	if rawA.NonceSize() != NonceSize || rawA.Overhead() != TagSize256 {
		t.Fatalf("unexpected raw AEAD sizes: %d / %d", rawA.NonceSize(), rawA.Overhead())
	}
	if rawA.Security() != Security() || rawA.Security().Has(pqc.AttrCMT4) || rawA.Security().CommitBits != 0 {
		t.Fatalf("unexpected raw Security: %+v", rawA.Security())
	}
	if cmtA.Security() != SecurityCMT() || !cmtA.Security().Has(pqc.AttrCMT4) || cmtA.Security().CommitBits != 128 {
		t.Fatalf("unexpected CMT Security: %+v", cmtA.Security())
	}
}

type aegisDestroyCase struct {
	nonce []byte
	pt    []byte
	ct    []byte
	ad    []byte
}

func assertAEGISDestroyBehavior(t *testing.T, a pqc.AEAD, tc aegisDestroyCase) {
	t.Helper()
	var wg sync.WaitGroup
	wg.Go(func() { _, _ = a.Open(nil, tc.nonce, tc.ct, tc.ad) })
	wg.Go(func() { a.Destroy(); a.Destroy() })
	wg.Wait()

	if _, err := a.Open(nil, tc.nonce, tc.ct, tc.ad); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Open err = %v, want ErrKeyDestroyed", err)
	}
	defer func() {
		if recover() == nil {
			t.Fatal("destroyed Seal did not panic")
		}
	}()
	_ = a.Seal(nil, tc.nonce, tc.pt, tc.ad)
}

func assertAEGISRoundTrip(t *testing.T, label string, a pqc.AEAD, tc aegisDestroyCase) {
	t.Helper()
	if got, err := a.Open(nil, tc.nonce, tc.ct, tc.ad); err != nil || !bytes.Equal(got, tc.pt) {
		t.Fatalf("%s Open failed: %v", label, err)
	}
}

func TestPublicAEADInvalidKeys(t *testing.T) {
	if _, err := New(make([]byte, KeySize-1)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("New short key err = %v, want ErrInvalidKey", err)
	}
	if _, err := NewCMT(make([]byte, KeySize+1)); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("NewCMT long key err = %v, want ErrInvalidKey", err)
	}
}

func TestPublicAEADAndSecurity(t *testing.T) {
	key := make([]byte, KeySize)
	nonce := make([]byte, NonceSize)
	for i := range key {
		key[i] = byte(i + 3)
		nonce[i] = byte(i + 9)
	}

	rawA, err := New(key)
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	cmtA, err := NewCMT(key)
	if err != nil {
		t.Fatalf("NewCMT: %v", err)
	}
	defer cmtA.Destroy()
	assertAEGISMetadata(t, rawA, cmtA)

	pt := []byte("public-aead-message")
	ad := []byte("aad")
	ctRaw := rawA.Seal(nil, nonce, pt, ad)
	ctCMT := cmtA.Seal(nil, nonce, pt, ad)
	if bytes.Equal(ctRaw, ctCMT) {
		t.Fatal("raw AEGIS-256 and AEGIS-256-CMT tags must differ")
	}
	rawCase := aegisDestroyCase{nonce: nonce, pt: pt, ct: ctRaw, ad: ad}
	assertAEGISRoundTrip(t, "raw", rawA, rawCase)
	assertAEGISRoundTrip(t, "CMT", cmtA, aegisDestroyCase{nonce: nonce, pt: pt, ct: ctCMT, ad: ad})
	if _, err := rawA.Open(nil, nonce[:NonceSize-1], ctRaw, ad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("bad nonce Open err = %v, want ErrInvalidInput", err)
	}
	assertAEGISDestroyBehavior(t, rawA, rawCase)
}

func assertCipherOpsErr(t *testing.T, label string, c *Cipher, want error) {
	t.Helper()
	var nonce [NonceSize]byte
	pt := []byte("state-check")
	ad := []byte("ad")
	ct := make([]byte, len(pt)+TagSize256)
	if _, err := c.SealRaw256(nil, &nonce, pt, ad); !errors.Is(err, want) {
		t.Fatalf("%s SealRaw256 err = %v, want %v", label, err, want)
	}
	if _, err := c.OpenRaw256(nil, &nonce, ct, ad); !errors.Is(err, want) {
		t.Fatalf("%s OpenRaw256 err = %v, want %v", label, err, want)
	}
	if _, err := c.SealCMT(nil, &nonce, pt, ad); !errors.Is(err, want) {
		t.Fatalf("%s SealCMT err = %v, want %v", label, err, want)
	}
	if _, err := c.OpenCMT(nil, &nonce, ct, ad); !errors.Is(err, want) {
		t.Fatalf("%s OpenCMT err = %v, want %v", label, err, want)
	}
}

func TestCipherLifecycleAndZeroKey(t *testing.T) {
	var nilCipher *Cipher
	nilCipher.Clear()
	assertCipherOpsErr(t, "nil", nilCipher, pqc.ErrInvalidKey)

	var zeroCipher Cipher
	assertCipherOpsErr(t, "zero-value", &zeroCipher, pqc.ErrInvalidKey)

	nilKeyCipher := NewCipher(nil)
	assertCipherOpsErr(t, "NewCipher(nil)", &nilKeyCipher, pqc.ErrInvalidKey)

	badState := Cipher{state: 99}
	assertCipherOpsErr(t, "invalid-state", &badState, pqc.ErrInvalidKey)

	// Legitimate all-zero KAT key via NewCipher(&zeroKey) must succeed.
	var zeroKey [KeySize]byte
	var nonce [NonceSize]byte
	c := NewCipher(&zeroKey)
	pt := []byte("all-zero-kat-key")
	ad := []byte("aad")
	rawCT, err := c.SealRaw256(nil, &nonce, pt, ad)
	if err != nil {
		t.Fatalf("all-zero key SealRaw256: %v", err)
	}
	if got, err := c.OpenRaw256(nil, &nonce, rawCT, ad); err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("all-zero key OpenRaw256: %v", err)
	}
	cmtCT, err := c.SealCMT(nil, &nonce, pt, ad)
	if err != nil {
		t.Fatalf("all-zero key SealCMT: %v", err)
	}
	if got, err := c.OpenCMT(nil, &nonce, cmtCT, ad); err != nil || !bytes.Equal(got, pt) {
		t.Fatalf("all-zero key OpenCMT: %v", err)
	}

	c.Clear()
	c.Clear()
	assertCipherOpsErr(t, "post-Clear", &c, pqc.ErrKeyDestroyed)
}

func assertAEGISSealOverlapRejected(t *testing.T, c *Cipher, buf []byte, pt []byte) {
	t.Helper()
	nonce := (*[NonceSize]byte)(buf[:NonceSize])
	ad := buf[64:80]
	if _, err := c.SealRaw256(buf[:0], nonce, pt, []byte("ok")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SealRaw256 dst/nonce overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := c.SealRaw256(buf[:0], nonce, nil, []byte("ok")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SealRaw256 empty-pt dst/nonce overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := c.SealRaw256(buf[60:60], nonce, pt, ad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SealRaw256 dst/ad overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := c.SealRaw256(buf[60:60], nonce, nil, ad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SealRaw256 empty-pt dst/ad overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := c.SealCMT(buf[:0], nonce, pt, []byte("ok")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("SealCMT dst/nonce overlap err = %v, want ErrInvalidInput", err)
	}
}

func assertAEGISOpenOverlapRejected(t *testing.T, c *Cipher, buf []byte, pt []byte) {
	t.Helper()
	nonce := (*[NonceSize]byte)(buf[:NonceSize])
	ad := buf[64:80]
	ct, err := c.SealRaw256(nil, nonce, pt, ad)
	if err != nil {
		t.Fatalf("SealRaw256: %v", err)
	}
	if _, err := c.OpenRaw256(buf[:0], nonce, ct, ad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("OpenRaw256 dst/nonce overlap err = %v, want ErrInvalidInput", err)
	}
	if _, err := c.OpenRaw256(buf[60:60], nonce, ct, ad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("OpenRaw256 dst/ad overlap err = %v, want ErrInvalidInput", err)
	}
	cmtCT, err := c.SealCMT(nil, nonce, pt, ad)
	if err != nil {
		t.Fatalf("SealCMT: %v", err)
	}
	if _, err := c.OpenCMT(buf[:0], nonce, cmtCT, ad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("OpenCMT dst/nonce overlap err = %v, want ErrInvalidInput", err)
	}
}

func TestDstNonceAndADOverlapRejected(t *testing.T) {
	var key [KeySize]byte
	key[0] = 0x42
	c := NewCipher(&key)
	defer c.Clear()

	var buf [160]byte
	buf[0] = 0x07
	buf[64] = 0x11
	pt := []byte("overlap-check-payload")

	assertAEGISSealOverlapRejected(t, &c, buf[:], pt)
	assertAEGISOpenOverlapRejected(t, &c, buf[:], pt)
}

func TestCMTZeroAlloc(t *testing.T) {
	var key [KeySize]byte
	var nonce [NonceSize]byte
	var pt [64]byte
	var ct [64 + TagSize256]byte
	var out [64]byte
	ad := []byte("zero-alloc-aad")
	c := NewCipher(&key)
	defer c.Clear()

	if allocs := testing.AllocsPerRun(50, func() {
		sealed, _ := c.SealCMT(ct[:0], &nonce, pt[:], ad)
		_, _ = c.OpenCMT(out[:0], &nonce, sealed, ad)
	}); allocs != 0 {
		t.Fatalf("SealCMT/OpenCMT allocs = %v, want 0", allocs)
	}
}
