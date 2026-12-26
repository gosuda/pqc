//go:build cgo && diffuzz

package diffuzz

import (
	"crypto/sha3"
	"encoding/binary"
	"testing"

	"gosuda.org/pqc/internal/kernels"
)

// TestDiffAll24KernelsVsCHarness cross-checks all 24 Go internal/kernels functions
// against every C symbol in verify/c_harness/mlkem_scalar.c under CGO.
func TestDiffAll24KernelsVsCHarness(t *testing.T) {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.diffuzz.cgo.all24.v1"))
	var buf [64]byte
	for i := range 10000 {
		_, _ = xof.Read(buf[:])
		checkKEMCHarnessRound(t, i, buf[:])
		checkDSACHarnessRound(t, i, buf[:])
	}
	checkArrayCHarnessRounds(t, xof)
}

func checkKEMCHarnessRound(t *testing.T, i int, buf []byte) {
	t.Helper()
	a32 := int32(binary.LittleEndian.Uint32(buf[0:4]))
	a16 := int16(binary.LittleEndian.Uint16(buf[4:6]))
	xKem := uint16(binary.LittleEndian.Uint16(buf[6:8]) % 3329)
	xKem2 := uint16(binary.LittleEndian.Uint16(buf[8:10]) % 3329)
	kemIn := int32(int64(a32) % 109084672)

	if kernels.MontgomeryReduce(kemIn) != cMontgomeryReduce(kemIn) {
		t.Fatalf("round %d MontgomeryReduce(%d)", i, kemIn)
	}
	if kernels.BarrettReduce(a16) != cBarrettReduce(a16) {
		t.Fatalf("round %d BarrettReduce(%d)", i, a16)
	}
	if kernels.MLKEMCanonicalize(a16) != cMLKEMCanonicalize(a16) {
		t.Fatalf("round %d MLKEMCanonicalize(%d)", i, a16)
	}
	if kernels.MLKEMPack12Pair(xKem, xKem2) != cMLKEMPack12Pair(xKem, xKem2) {
		t.Fatalf("round %d MLKEMPack12Pair(%d,%d)", i, xKem, xKem2)
	}
	if kernels.Compress1(xKem) != cCompress1(xKem) || kernels.Decompress1(buf[10]&1) != cDecompress1(buf[10]&1) {
		t.Fatalf("round %d Compress1/Decompress1", i)
	}
	if kernels.Compress4(xKem) != cCompress4(xKem) || kernels.Decompress4(buf[10]&15) != cDecompress4(buf[10]&15) {
		t.Fatalf("round %d Compress4/Decompress4", i)
	}
	if kernels.Compress5(xKem) != cCompress5(xKem) || kernels.Decompress5(buf[10]&31) != cDecompress5(buf[10]&31) {
		t.Fatalf("round %d Compress5/Decompress5", i)
	}
	y10 := binary.LittleEndian.Uint16(buf[12:14]) & 1023
	y11 := binary.LittleEndian.Uint16(buf[14:16]) & 2047
	if kernels.Compress10(xKem) != cCompress10(xKem) || kernels.Decompress10(y10) != cDecompress10(y10) {
		t.Fatalf("round %d Compress10/Decompress10", i)
	}
	if kernels.Compress11(xKem) != cCompress11(xKem) || kernels.Decompress11(y11) != cDecompress11(y11) {
		t.Fatalf("round %d Compress11/Decompress11", i)
	}
}

func checkDSACHarnessRound(t *testing.T, i int, buf []byte) {
	t.Helper()
	a32 := int32(binary.LittleEndian.Uint32(buf[16:20]))
	a64 := int64(binary.LittleEndian.Uint64(buf[20:28])) % 17996808470921216
	rDsa := binary.LittleEndian.Uint32(buf[28:32]) % 8380417
	hint := buf[32] & 1

	if kernels.MLDSAMontgomeryReduce(a64) != cMLDSAMontgomeryReduce(a64) {
		t.Fatalf("round %d MLDSAMontgomeryReduce(%d)", i, a64)
	}
	if a32 <= 2143289343 {
		if kernels.MLDSAReduce32(a32) != cMLDSAReduce32(a32) {
			t.Fatalf("round %d MLDSAReduce32(%d)", i, a32)
		}
		if kernels.MLDSAFreeze(a32) != cMLDSAFreeze(a32) {
			t.Fatalf("round %d MLDSAFreeze(%d)", i, a32)
		}
	}
	if kernels.MLDSAPower2RoundPacked(rDsa) != cMLDSAPower2RoundPacked(rDsa) {
		t.Fatalf("round %d MLDSAPower2RoundPacked(%d)", i, rDsa)
	}
	if kernels.MLDSADecompose95232Packed(rDsa) != cMLDSADecompose95232Packed(rDsa) {
		t.Fatalf("round %d MLDSADecompose95232Packed(%d)", i, rDsa)
	}
	if kernels.MLDSADecompose261888Packed(rDsa) != cMLDSADecompose261888Packed(rDsa) {
		t.Fatalf("round %d MLDSADecompose261888Packed(%d)", i, rDsa)
	}
	if kernels.MLDSAUseHint95232(hint, rDsa) != cMLDSAUseHint95232(hint, rDsa) {
		t.Fatalf("round %d MLDSAUseHint95232(%d,%d)", i, hint, rDsa)
	}
	if kernels.MLDSAUseHint261888(hint, rDsa) != cMLDSAUseHint261888(hint, rDsa) {
		t.Fatalf("round %d MLDSAUseHint261888(%d,%d)", i, hint, rDsa)
	}
}

func checkArrayCHarnessRounds(t *testing.T, xof *sha3.SHAKE) {
	t.Helper()
	var raw [264]byte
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
			t.Fatalf("round %d GF2XorBlock8 mismatch", i)
		}

		var gk, ck [25]uint64
		for lane := range 25 {
			gk[lane] = binary.LittleEndian.Uint64(raw[lane*8 : lane*8+8])
		}
		ck = gk
		rc := binary.LittleEndian.Uint64(raw[200:208])
		kernels.KeccakF1600Round(&gk, rc)
		cKeccakF1600Round(&ck, rc)
		if gk != ck {
			t.Fatalf("round %d KeccakF1600Round mismatch", i)
		}
	}
}
