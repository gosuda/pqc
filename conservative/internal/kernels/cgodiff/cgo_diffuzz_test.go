//go:build cgo && diffuzz

package cgodiff

import (
	"crypto/sha3"
	"encoding/binary"
	"testing"

	"gosuda.org/pqc/conservative/internal/kernels"
)

// TestDiffAll14Phase2KernelsVsCHarness cross-checks all 14 conservative Phase 2
// internal/kernels functions against verify/c_harness/phase2_scalar.c under C23+UBSan.
func TestDiffAll14Phase2KernelsVsCHarness(t *testing.T) {
	for x := -32768; x <= 32767; x++ {
		if kernels.F3Freeze(int16(x)) != cF3Freeze(int16(x)) {
			t.Fatalf("F3Freeze(%d) divergence", x)
		}
	}
	for a := range 256 {
		for b := range 256 {
			if kernels.HQCGFMul(uint8(a), uint8(b)) != cHQCGFMul(uint8(a), uint8(b)) {
				t.Fatalf("HQCGFMul(%d,%d) divergence", a, b)
			}
		}
	}

	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.diffuzz.cgo.phase2.v1"))
	var buf [64]byte
	for i := range 10000 {
		_, _ = xof.Read(buf[:])
		checkPhase2CRound(t, i, buf[:])
	}
	checkPhase2CGF2Xor(t, xof)
}

func checkPhase2CRound(t *testing.T, i int, buf []byte) {
	t.Helper()
	a32 := int32(binary.LittleEndian.Uint32(buf[0:4])) % 33554433
	if kernels.FqFreeze4591(a32) != cFqFreeze4591(a32) ||
		kernels.FqFreeze7177(a32) != cFqFreeze7177(a32) ||
		kernels.FqFreeze7879(a32) != cFqFreeze7879(a32) {
		t.Fatalf("round %d FqFreeze(%d) divergence", i, a32)
	}

	delta := int32(int16(binary.LittleEndian.Uint16(buf[4:6]))) % 4097
	g0 := int16(binary.LittleEndian.Uint16(buf[6:8])) % 4097
	if kernels.DivStepInner(delta, g0) != cDivStepInner(delta, g0) {
		t.Fatalf("round %d DivStepInner(%d,%d) divergence", i, delta, g0)
	}

	x24 := binary.LittleEndian.Uint32(buf[8:12]) & 0xFFFFFF
	if kernels.HQCBarrettReduce17669(x24) != cHQCBarrett17669(x24) ||
		kernels.HQCBarrettReduce35851(x24) != cHQCBarrett35851(x24) ||
		kernels.HQCBarrettReduce57637(x24) != cHQCBarrett57637(x24) {
		t.Fatalf("round %d HQCBarrettReduce(%d) divergence", i, x24)
	}

	ra := int16(binary.LittleEndian.Uint16(buf[12:14])) % 16384
	rb := int16(binary.LittleEndian.Uint16(buf[14:16])) % 16384
	if kernels.HQCRMHadamardStep(ra, rb) != cHQCRMHadamardStep(ra, rb) {
		t.Fatalf("round %d HQCRMHadamardStep(%d,%d) divergence", i, ra, rb)
	}

	cand := uint32(binary.LittleEndian.Uint16(buf[16:18]))
	existing := uint32(binary.LittleEndian.Uint16(buf[18:20]))
	if i&3 == 0 {
		existing = cand
	}
	found := uint32(buf[20] & 1)
	if kernels.HQCCTDupCheckStep(cand, existing, found) != cHQCCTDupCheckStep(cand, existing, found) {
		t.Fatalf("round %d HQCCTDupCheckStep divergence", i)
	}

	u16 := func(off int) uint16 { return binary.LittleEndian.Uint16(buf[off : off+2]) }
	gotMAC := kernels.FrodoMAC4x8Lane(u16(22), u16(24), u16(26), u16(28), u16(30), u16(32), u16(34), u16(36), u16(38))
	wantMAC := cFrodoMAC4x8Lane(u16(22), u16(24), u16(26), u16(28), u16(30), u16(32), u16(34), u16(36), u16(38))
	if gotMAC != wantMAC {
		t.Fatalf("round %d FrodoMAC4x8Lane divergence", i)
	}

	lo := binary.LittleEndian.Uint64(buf[40:48])
	hi := binary.LittleEndian.Uint64(buf[48:56]) & ((uint64(1) << 55) - 1)
	cin := binary.LittleEndian.Uint64(buf[56:64]) & ((uint64(1) << 62) - 1)
	if kernels.X448CarryStep(lo, hi, cin) != cX448CarryStep(lo, hi, cin) {
		t.Fatalf("round %d X448CarryStep divergence", i)
	}
}

func checkPhase2CGF2Xor(t *testing.T, xof *sha3.SHAKE) {
	t.Helper()
	var raw [128]byte
	for i := range 1000 {
		_, _ = xof.Read(raw[:])
		var gd, cd, src [8]uint64
		for lane := range 8 {
			gd[lane] = binary.LittleEndian.Uint64(raw[lane*8 : lane*8+8])
			src[lane] = binary.LittleEndian.Uint64(raw[64+lane*8 : 64+lane*8+8])
		}
		cd = gd
		kernels.GF2XorBlock8(&gd, &src)
		cGF2XorBlock8(&cd, &src)
		if gd != cd {
			t.Fatalf("round %d GF2XorBlock8 divergence", i)
		}
	}
}
