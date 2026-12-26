//go:build cgo && diffuzz

package cgodiff

/*
#cgo CFLAGS: -std=c23 -O0 -fsanitize=undefined -Wall -Wextra
#cgo LDFLAGS: -fsanitize=undefined
#include "../../../../verify/c_harness/phase2_scalar.c"
*/
import "C"

func cF3Freeze(a int16) int16            { return int16(C.p2_c_f3_freeze(C.int16_t(a))) }
func cFqFreeze4591(a int32) int16        { return int16(C.p2_c_fq_freeze_4591(C.int32_t(a))) }
func cFqFreeze7177(a int32) int16        { return int16(C.p2_c_fq_freeze_7177(C.int32_t(a))) }
func cFqFreeze7879(a int32) int16        { return int16(C.p2_c_fq_freeze_7879(C.int32_t(a))) }
func cDivStepInner(d int32, g int16) uint32 {
	return uint32(C.p2_c_divstep_inner(C.int32_t(d), C.int16_t(g)))
}
func cHQCGFMul(a, b uint8) uint8       { return uint8(C.p2_c_hqc_gf_mul(C.uint8_t(a), C.uint8_t(b))) }
func cHQCBarrett17669(x uint32) uint16 { return uint16(C.p2_c_hqc_barrett_17669(C.uint32_t(x))) }
func cHQCBarrett35851(x uint32) uint16 { return uint16(C.p2_c_hqc_barrett_35851(C.uint32_t(x))) }
func cHQCBarrett57637(x uint32) uint16 { return uint16(C.p2_c_hqc_barrett_57637(C.uint32_t(x))) }
func cHQCRMHadamardStep(a, b int16) uint32 {
	return uint32(C.p2_c_hqc_rm_hadamard_step(C.int16_t(a), C.int16_t(b)))
}
func cHQCCTDupCheckStep(cand, existing, found uint32) uint32 {
	return uint32(C.p2_c_hqc_ct_dup_check_step(C.uint32_t(cand), C.uint32_t(existing), C.uint32_t(found)))
}
func cFrodoMAC4x8Lane(sum, a0, b0, a1, b1, a2, b2, a3, b3 uint16) uint16 {
	return uint16(C.p2_c_frodo_mac_4x8_lane(
		C.uint16_t(sum), C.uint16_t(a0), C.uint16_t(b0), C.uint16_t(a1), C.uint16_t(b1),
		C.uint16_t(a2), C.uint16_t(b2), C.uint16_t(a3), C.uint16_t(b3),
	))
}
func cX448CarryStep(lo, hi, cin uint64) uint64 {
	return uint64(C.p2_c_x448_carry_step(C.uint64_t(lo), C.uint64_t(hi), C.uint64_t(cin)))
}
func cGF2XorBlock8(dst, src *[8]uint64) {
	var cd, cs [8]C.uint64_t
	for i := range 8 {
		cd[i] = C.uint64_t(dst[i])
		cs[i] = C.uint64_t(src[i])
	}
	C.p2_c_gf2_xor_block8(&cd[0], &cs[0])
	for i := range 8 {
		dst[i] = uint64(cd[i])
	}
}
