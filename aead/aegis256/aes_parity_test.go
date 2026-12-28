package aegis256

import "testing"

func TestAEGIS256HardwareVsBitsliceParity(t *testing.T) {
	var st, rk, m [16]byte
	var sArch, sBit state
	for r := range 128 {
		for i := range 16 {
			st[i] = byte(r*37 + i*13 + 7)
			rk[i] = byte(r*53 + i*29 + 11)
			m[i] = byte(r*71 + i*19 + 3)
		}
		got := aesRoundArch(st, rk)
		want := aesRoundBitslice(st, rk)
		if got != want {
			t.Fatalf("round %d aesRoundArch != aesRoundBitslice:\ngot  %x\nwant %x", r, got, want)
		}
		for j := range 6 {
			for i := range 16 {
				v := byte(r*41 + j*23 + i*17 + 5)
				sArch[j][i] = v
				sBit[j][i] = v
			}
		}
		aegisUpdateArch(&sArch, m)
		aegisUpdateBitslice(&sBit, m)
		if sArch != sBit {
			t.Fatalf("round %d aegisUpdateArch != aegisUpdateBitslice", r)
		}
	}
}

func BenchmarkAEGIS256Seal1KiB(b *testing.B) {
	var key [KeySize]byte
	var nonce [NonceSize]byte
	c := NewCipher(&key)
	defer c.Clear()
	pt := make([]byte, 1024)
	ad := []byte("benchmark-ad")
	dst := make([]byte, 0, len(pt)+TagSize256)
	b.SetBytes(int64(len(pt)))
	b.ResetTimer()
	for range b.N {
		var err error
		dst, err = c.SealRaw256(dst[:0], &nonce, pt, ad)
		if err != nil {
			b.Fatal(err)
		}
	}
}
