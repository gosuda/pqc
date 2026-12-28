package xaes256gcm

import (
	"crypto/aes"
	"testing"

	"gosuda.org/pqc/internal/subtleext"
)

//go:noinline
func binsecXAESCMACSubkey(out *[2][aes.BlockSize]byte, k1, l *[aes.BlockSize]byte, n1 *[gcmNonceSize]byte) {
	cmacDeriveK1(k1, l)
	xaesPrepareKDFBlocks(&out[0], &out[1], k1, n1)
}

//go:noinline
func binsecXAESCTXTagEq(a, b *[CTXTagSize]byte) uint8 {
	var diff uint8
	for i := range 16 {
		diff |= a[i] ^ b[i]
	}
	eq16 := subtleext.IsZeroU8(diff)
	eq32 := subtleext.Equal32((*[32]byte)(a[16:48]), (*[32]byte)(b[16:48]))
	return eq16 & eq32
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var out [2][aes.BlockSize]byte
	var k1, l [aes.BlockSize]byte
	var n1 [gcmNonceSize]byte
	var a, b [CTXTagSize]byte
	binsecXAESCMACSubkey(&out, &k1, &l, &n1)
	if eq := binsecXAESCTXTagEq(&a, &b); eq != 1 {
		t.Fatalf("binsecXAESCTXTagEq(equal) = %d, want 1", eq)
	}
	b[47] = 1
	if eq := binsecXAESCTXTagEq(&a, &b); eq != 0 {
		t.Fatalf("binsecXAESCTXTagEq(diff) = %d, want 0", eq)
	}
}
