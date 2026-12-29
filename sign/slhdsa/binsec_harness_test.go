package slhdsa

import "testing"

//go:noinline
func binsecSLHDSABase2B(out *[14]uint32, md *[21]byte) {
	base2b(out[:], md[:], 12, 14)
}

//go:noinline
func binsecSLHDSAADRSCompress(out *[adrsCompressedSize]byte, a *[adrsSize]byte, treePtr *uint64, kpPtr *uint32) {
	adrsSetLayerBytes(a, 0)
	adrsSetTreeBytes(a, *treePtr)
	adrsSetTypeAndClearBytes(a, adrsWOTSHash)
	adrsSetKeyPairBytes(a, *kpPtr)
	*out = adrsCompressBytes(a)
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var indices [14]uint32
	var md [21]byte
	md[0] = 0xAB
	md[1] = 0xCD
	binsecSLHDSABase2B(&indices, &md)
	if indices[0] != 0xABC {
		t.Fatalf("binsecSLHDSABase2B indices[0] = %#x, want 0xabc", indices[0])
	}
	var out [adrsCompressedSize]byte
	var a [adrsSize]byte
	tree := uint64(0x0102030405060708)
	kp := uint32(0x11223344)
	binsecSLHDSAADRSCompress(&out, &a, &tree, &kp)
	if out[1] != 0x01 || out[10] != 0x11 {
		t.Fatalf("binsecSLHDSAADRSCompress unexpected output: %x", out)
	}
}
