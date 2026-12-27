//go:build cryptoline_harness

package main

import (
	"os"

	"gosuda.org/pqc/internal/kernels"
)

// Linked Linux ELF verification harness for Layer 3 CryptoLine disassembly lifting (root module).
// References every root verified leaf kernel so the Go linker preserves all target symbols.
// Phase 2 conservative leaves live in the isolated gosuda.org/pqc/conservative module and are
// compiled into separate linux/{amd64,arm64} ELF binaries by verify/cryptoline/phase2_lifter.py
// so the root module maintains zero dependency edges to conservative/.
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
