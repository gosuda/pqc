package xaes256gcm

import (
	"crypto/aes"
	"testing"
)

//go:noinline
func binsecXAESCMACSubkey(out *[2][aes.BlockSize]byte, k1, l *[aes.BlockSize]byte, n1 *[gcmNonceSize]byte) {
	cmacDeriveK1(k1, l)
	xaesPrepareKDFBlocks(&out[0], &out[1], k1, n1)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var out [2][aes.BlockSize]byte
	var k1, l [aes.BlockSize]byte
	var n1 [gcmNonceSize]byte
	binsecXAESCMACSubkey(&out, &k1, &l, &n1)
}
