//go:build cryptoline_harness

package main

import (
	"os"

	"gosuda.org/pqc/internal/kernels"
)

// Linked Linux ELF verification harness for Layer 3 CryptoLine disassembly lifting.
// References every verified scalar and SIMD/assembly leaf kernel in internal/kernels so the
// Go linker preserves all target symbols for linux/{amd64,arm64} objdump lifting.
func main() {
	var seed uint64 = 0x9e3779b97f4a7c15
	for _, arg := range os.Args {
		for i := range len(arg) {
			seed = seed*1315423911 ^ uint64(arg[i])
		}
	}

	var acc uint64
	acc ^= uint64(int64(kernels.MontgomeryReduce(int32(seed&0x00FFFFFF))) & 0xFFFF)
	acc ^= uint64(int64(kernels.BarrettReduce(int16(seed&0x7FFF))) & 0xFFFF)
	acc ^= uint64(kernels.MLKEMCanonicalize(int16(seed & 0x7FFF)))
	acc ^= uint64(kernels.MLKEMPack12Pair(uint16(seed%3329), uint16((seed>>16)%3329)))
	acc ^= uint64(kernels.Compress1(uint16(seed % 3329)))
	acc ^= uint64(kernels.Decompress1(uint8(seed & 1)))
	acc ^= uint64(kernels.Compress4(uint16(seed % 3329)))
	acc ^= uint64(kernels.Decompress4(uint8(seed & 15)))
	acc ^= uint64(kernels.Compress5(uint16(seed % 3329)))
	acc ^= uint64(kernels.Decompress5(uint8(seed & 31)))
	acc ^= uint64(kernels.Compress10(uint16(seed % 3329)))
	acc ^= uint64(kernels.Decompress10(uint16(seed & 1023)))
	acc ^= uint64(kernels.Compress11(uint16(seed % 3329)))
	acc ^= uint64(kernels.Decompress11(uint16(seed & 2047)))

	acc ^= uint64(int64(kernels.MLDSAMontgomeryReduce(int64(seed&0x0000FFFFFFFFFFFF))) & 0xFFFFFFFF)
	acc ^= uint64(int64(kernels.MLDSAReduce32(int32(seed&0x3FFFFFFF))) & 0xFFFFFFFF)
	acc ^= uint64(kernels.MLDSAFreeze(int32(seed & 0x3FFFFFFF)))
	acc ^= kernels.MLDSAPower2RoundPacked(uint32(seed % 8380417))
	acc ^= kernels.MLDSADecompose95232Packed(uint32(seed % 8380417))
	acc ^= kernels.MLDSADecompose261888Packed(uint32(seed % 8380417))
	acc ^= uint64(kernels.MLDSAUseHint95232(uint8(seed&1), uint32(seed%8380417)))
	acc ^= uint64(kernels.MLDSAUseHint261888(uint8(seed&1), uint32(seed%8380417)))

	var gfDst, gfSrc [8]uint64
	gfDst[0], gfSrc[0] = seed, acc
	kernels.GF2XorBlock8(&gfDst, &gfSrc)
	acc ^= gfDst[0]

	acc ^= kernels.X448CarryStep(seed, acc&0x007FFFFFFFFFFFFF, (seed>>3)&0x3FFFFFFFFFFFFFFF)

	acc ^= uint64(int64(kernels.F3Freeze(int16(seed&0x7FFF))) & 0xFFFF)
	acc ^= uint64(int64(kernels.FqFreeze4591(int32(seed&0x00FFFFFF))) & 0xFFFF)
	acc ^= uint64(int64(kernels.FqFreeze7177(int32(seed&0x00FFFFFF))) & 0xFFFF)
	acc ^= uint64(int64(kernels.FqFreeze7879(int32(seed&0x00FFFFFF))) & 0xFFFF)
	acc ^= uint64(kernels.DivStepInner(int32(seed&0xFFF), int16(seed&0xFFF)))
	acc ^= uint64(kernels.HQCGFMul(uint8(seed&0xFF), uint8((seed>>8)&0xFF)))
	acc ^= uint64(kernels.HQCBarrettReduce17669(uint32(seed & 0xFFFFFF)))
	acc ^= uint64(kernels.HQCBarrettReduce35851(uint32(seed & 0xFFFFFF)))
	acc ^= uint64(kernels.HQCBarrettReduce57637(uint32(seed & 0xFFFFFF)))
	acc ^= uint64(kernels.HQCRMHadamardStep(int16(seed&0x3FFF), int16((seed>>16)&0x3FFF)))
	acc ^= uint64(kernels.HQCCTDupCheckStep(uint32(seed&0xFFFF), uint32((seed>>16)&0xFFFF), uint32(seed&1)))
	acc ^= uint64(kernels.FrodoMAC4x8Lane(
		uint16(seed), uint16(seed>>1), uint16(seed>>2), uint16(seed>>3), uint16(seed>>4),
		uint16(seed>>5), uint16(seed>>6), uint16(seed>>7), uint16(seed>>8),
	))

	acc ^= uint64(int64(kernels.SNTRUPFqReduce64_4591(int64(seed&0x7FFFFFFF))) & 0xFFFF)
	acc ^= uint64(int64(kernels.SNTRUPFqReduce64_7177(int64(seed&0x7FFFFFFF))) & 0xFFFF)
	acc ^= uint64(int64(kernels.SNTRUPFqReduce64_7879(int64(seed&0x7FFFFFFF))) & 0xFFFF)
	acc ^= kernels.SNTRUPNTTMontMul(seed&0x3FFFFFEE00000000, acc&0x3FFFFFEE00000000)
	acc ^= kernels.SNTRUPNTTReduce2P(seed & 0x7FFFFFDC00000001)
	acc ^= kernels.SNTRUPNTTSub2P(seed&0x3FFFFFEE00000000, acc&0x3FFFFFEE00000000)
	acc ^= kernels.SNTRUPNTTCanon(seed & 0x7FFFFFDC00000001)
	acc ^= kernels.SNTRUPNTTFromI16(int16(seed & 0x7FFF))
	acc ^= uint64(kernels.SNTRUPNTTToI64(seed & 0x7FFFFFDC00000001))
	acc ^= kernels.SNTRUPR3LinCombPos(seed, ^seed, acc, ^acc, seed>>1, ^(seed >> 1), acc>>1, ^(acc >> 1))
	acc ^= kernels.SNTRUPR3LinCombNeg(seed, ^seed, acc, ^acc, seed>>1, ^(seed >> 1), acc>>1, ^(acc >> 1))

	var sntDst [16]int32
	var sntA [16]int16
	sntDst[0], sntA[0] = int32(seed&0xFFF), int16(acc&0xFFF)
	kernels.SNTRUPPolyMulAcc16(&sntDst, &sntA, int16(seed&0xFFF))
	acc ^= uint64(int64(sntDst[0]))

	var kemA, kemB, kemC [256]int16
	kemA[0], kemB[0] = int16(seed%3329), int16(acc%3329)
	kernels.MLKEMNTT(&kemA)
	kernels.MLKEMBaseMulAccum(&kemC, &kemA, &kemB)
	kernels.MLKEMINTT(&kemC)
	acc ^= uint64(int64(kemC[0]) & 0xFFFF)

	var dsaA, dsaB, dsaC [256]int32
	dsaA[0], dsaB[0] = int32(seed%8380417), int32(acc%8380417)
	kernels.MLDSANTT(&dsaA)
	kernels.MLDSAPointwiseMontAccum(&dsaC, &dsaA, &dsaB)
	for i := range 256 {
		dsaC[i] = kernels.MLDSAReduce32(dsaC[i])
	}
	kernels.MLDSAINTT(&dsaC)
	acc ^= uint64(int64(dsaC[0]) & 0xFFFFFFFF)

	if acc == 0xdeadbeefcafebabe {
		os.Exit(1)
	}
}
