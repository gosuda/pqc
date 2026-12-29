package frodo

import "testing"

//go:noinline
func binsecFrodoFOSelect(dst, a, b *[32]byte, okPtr *uint8) {
	frodoFOSelect(dst[:], a[:], b[:], *okPtr&1)
}

//go:noinline
func binsecFrodoSampleCDT(out *[3]uint16, raw *[2]byte) {
	sampleNoise(FrodoKEM640AES(), out[0:1], raw[:])
	sampleNoise(FrodoKEM976AES(), out[1:2], raw[:])
	sampleNoise(FrodoKEM1344AES(), out[2:3], raw[:])
}

func TestBinsecHarnessSymbolsReachable(t *testing.T) {
	var dst, a, b [32]byte
	var ok uint8
	var out [3]uint16
	var raw [2]byte
	binsecFrodoFOSelect(&dst, &a, &b, &ok)
	binsecFrodoSampleCDT(&out, &raw)
}
