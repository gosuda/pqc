//go:build cgo && diffuzz

package diffuzz

/*
#cgo CFLAGS: -std=c23 -O0 -fsanitize=undefined -Wall -Wextra
#cgo LDFLAGS: -fsanitize=undefined
#include "../../verify/c_harness/mlkem_scalar.c"
*/
import "C"

func cMontgomeryReduce(a int32) int16            { return int16(C.mlkem_c_montgomery_reduce(C.int32_t(a))) }
func cBarrettReduce(a int16) int16               { return int16(C.mlkem_c_barrett_reduce(C.int16_t(a))) }
func cMLKEMCanonicalize(a int16) uint16          { return uint16(C.mlkem_c_canonicalize(C.int16_t(a))) }
func cMLKEMPack12Pair(t0, t1 uint16) uint32      { return uint32(C.mlkem_c_pack12_pair(C.uint16_t(t0), C.uint16_t(t1))) }
func cCompress1(x uint16) uint8                  { return uint8(C.mlkem_c_compress1(C.uint16_t(x))) }
func cDecompress1(y uint8) uint16                { return uint16(C.mlkem_c_decompress1(C.uint8_t(y))) }
func cCompress4(x uint16) uint8                  { return uint8(C.mlkem_c_compress4(C.uint16_t(x))) }
func cDecompress4(y uint8) uint16                { return uint16(C.mlkem_c_decompress4(C.uint8_t(y))) }
func cCompress5(x uint16) uint8                  { return uint8(C.mlkem_c_compress5(C.uint16_t(x))) }
func cDecompress5(y uint8) uint16                { return uint16(C.mlkem_c_decompress5(C.uint8_t(y))) }
func cCompress10(x uint16) uint16                { return uint16(C.mlkem_c_compress10(C.uint16_t(x))) }
func cDecompress10(y uint16) uint16              { return uint16(C.mlkem_c_decompress10(C.uint16_t(y))) }
func cCompress11(x uint16) uint16                { return uint16(C.mlkem_c_compress11(C.uint16_t(x))) }
func cDecompress11(y uint16) uint16              { return uint16(C.mlkem_c_decompress11(C.uint16_t(y))) }
func cMLDSAMontgomeryReduce(a int64) int32       { return int32(C.mldsa_c_montgomery_reduce(C.int64_t(a))) }
func cMLDSAReduce32(a int32) int32               { return int32(C.mldsa_c_reduce32(C.int32_t(a))) }
func cMLDSAFreeze(a int32) uint32                { return uint32(C.mldsa_c_freeze(C.int32_t(a))) }
func cMLDSAPower2RoundPacked(a uint32) uint64    { return uint64(C.mldsa_c_power2round_packed(C.uint32_t(a))) }
func cMLDSADecompose95232Packed(r uint32) uint64 { return uint64(C.mldsa_c_decompose95232_packed(C.uint32_t(r))) }
func cMLDSADecompose261888Packed(r uint32) uint64 {
	return uint64(C.mldsa_c_decompose261888_packed(C.uint32_t(r)))
}
func cMLDSAUseHint95232(h uint8, r uint32) uint32  { return uint32(C.mldsa_c_usehint95232(C.uint8_t(h), C.uint32_t(r))) }
func cMLDSAUseHint261888(h uint8, r uint32) uint32 { return uint32(C.mldsa_c_usehint261888(C.uint8_t(h), C.uint32_t(r))) }

func cGF2XorBlock8(dst, src *[8]uint64) {
	var cd, cs [8]C.uint64_t
	for i := range 8 {
		cd[i] = C.uint64_t(dst[i])
		cs[i] = C.uint64_t(src[i])
	}
	C.gf2_c_xor_block8(&cd[0], &cs[0])
	for i := range 8 {
		dst[i] = uint64(cd[i])
	}
}

func cKeccakF1600Round(a *[25]uint64, rc uint64) {
	var ca [25]C.uint64_t
	for i := range 25 {
		ca[i] = C.uint64_t(a[i])
	}
	C.keccak_c_f1600_round(&ca[0], C.uint64_t(rc))
	for i := range 25 {
		a[i] = uint64(ca[i])
	}
}
