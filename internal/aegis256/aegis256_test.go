package aegis256

import (
	"bytes"
	"encoding/hex"
	"errors"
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
		tag128Hex string
		tag256Hex string
	}{
		{
			name:      "RFC10032-Vector1",
			keyHex:    "1001000000000000000000000000000000000000000000000000000000000000",
			nonceHex:  "1000020000000000000000000000000000000000000000000000000000000000",
			adHex:     "",
			ptHex:     "00000000000000000000000000000000",
			ctHex:     "754fc3d8c973246dcc6d741412a4b236",
			tag128Hex: "3fe91994768b332ed7f570a19ec5896e",
			tag256Hex: "1181a1d18091082bf0266f66297d167d2e68b845f61a3b0527d31fc7b7b89f13",
		},
		{
			name:      "RFC10032-Vector2-Empty",
			keyHex:    "1001000000000000000000000000000000000000000000000000000000000000",
			nonceHex:  "1000020000000000000000000000000000000000000000000000000000000000",
			adHex:     "",
			ptHex:     "",
			ctHex:     "",
			tag128Hex: "e3def978a0f054afd1e761d7553afba3",
			tag256Hex: "6a348c930adbd654896e1666aad67de989ea75ebaa2b82fb588977b1ffec864a",
		},
		{
			name:      "RFC10032-Vector3",
			keyHex:    "1001000000000000000000000000000000000000000000000000000000000000",
			nonceHex:  "1000020000000000000000000000000000000000000000000000000000000000",
			adHex:     "0001020304050607",
			ptHex:     "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
			ctHex:     "f373079ed84b2709faee373584585d60accd191db310ef5d8b11833df9dec711",
			tag128Hex: "8d86f91ee606e9ff26a01b64ccbdd91d",
			tag256Hex: "b7d28d0c3c0ebd409fd22b44160503073a547412da0854bfb9723020dab8da1a",
		},
		{
			name:      "RFC10032-Vector4-PartialBlock",
			keyHex:    "1001000000000000000000000000000000000000000000000000000000000000",
			nonceHex:  "1000020000000000000000000000000000000000000000000000000000000000",
			adHex:     "0001020304050607",
			ptHex:     "000102030405060708090a0b0c0d",
			ctHex:     "f373079ed84b2709faee37358458",
			tag128Hex: "c60b9c2d33ceb058f96e6dd03c215652",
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
			wantTag128 := decodeHex(t, tc.tag128Hex)
			wantTag256 := decodeHex(t, tc.tag256Hex)

			c := New(&key)
			defer c.Clear()

			got256 := c.SealRaw256(nil, &nonce, pt, ad)
			if !bytes.Equal(got256[:len(pt)], wantCT) {
				t.Fatalf("ct mismatch:\ngot  %x\nwant %x", got256[:len(pt)], wantCT)
			}
			if !bytes.Equal(got256[len(pt):], wantTag256) {
				t.Fatalf("tag256 mismatch:\ngot  %x\nwant %x", got256[len(pt):], wantTag256)
			}
			got128 := c.SealRaw128(nil, &nonce, pt, ad)
			if !bytes.Equal(got128[len(pt):], wantTag128) {
				t.Fatalf("tag128 mismatch:\ngot  %x\nwant %x", got128[len(pt):], wantTag128)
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
	ct := c.SealCMT(nil, nonce, pt, ad)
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
	c := New(&key)
	defer c.Clear()
	for _, n := range []int{0, 1, 15, 16, 17, 31, 32, 65} {
		verifyCMTLen(t, &c, &nonce, n)
	}
}

func TestCMTShortAndOverlap(t *testing.T) {
	var key [KeySize]byte
	var nonce [NonceSize]byte
	c := New(&key)
	defer c.Clear()
	ad := []byte("header-binding-aad")

	if _, err := c.OpenCMT(nil, &nonce, make([]byte, 31), ad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("short ct: got %v, want ErrOpenFailed", err)
	}
	buf := make([]byte, 128)
	defer func() {
		if recover() == nil {
			t.Fatal("inexact overlap did not panic")
		}
	}()
	_ = c.SealRaw256(buf[1:1], &nonce, buf[:32], ad)
}

func TestCMTZeroAlloc(t *testing.T) {
	var key [KeySize]byte
	var nonce [NonceSize]byte
	var pt [64]byte
	var ct [64 + TagSize256]byte
	var out [64]byte
	ad := []byte("zero-alloc-aad")
	c := New(&key)
	defer c.Clear()

	if allocs := testing.AllocsPerRun(50, func() {
		sealed := c.SealCMT(ct[:0], &nonce, pt[:], ad)
		_, _ = c.OpenCMT(out[:0], &nonce, sealed, ad)
	}); allocs != 0 {
		t.Fatalf("SealCMT/OpenCMT allocs = %v, want 0", allocs)
	}
}
