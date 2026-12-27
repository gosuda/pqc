package verify

import (
	"fmt"
	"go/constant"

	"golang.org/x/tools/go/ssa"
)

func constUint64AsInt64(v ssa.Value) (int64, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil {
		return 0, false
	}
	u, exact := constant.Uint64Val(c.Value)
	if !exact {
		return 0, false
	}
	return int64(u), true //nolint:gosec // bit-exact uint64 constant transport
}

func checkMLKEMPack12PairOracle(eval scalarEvalFunc) error {
	samples := [][2]int64{
		{0, 0}, {1, 0}, {0, 1}, {255, 256}, {1664, 1665}, {3328, 3328}, {3328, 0}, {0, 3328}, {1234, 2345},
	}
	for _, s := range samples {
		got, err := eval(s[0], s[1])
		if err != nil {
			return err
		}
		want := (s[0] & 0xFFF) | ((s[1] & 0xFFF) << 12)
		if got != want {
			return fmt.Errorf("MLKEMPack12Pair(%d,%d) = %#x, want %#x", s[0], s[1], got, want)
		}
	}
	return nil
}

var phase3ScalarOracles = map[string]func(scalarEvalFunc) error{
	"X448CSwapLimb":         checkU64SwapOracle,
	"X448ClampLow":          checkX448ClampLowOracle,
	"X448ClampHigh":         checkX448ClampHighOracle,
	"Ed448FeCMovLimb":       checkEd448FeCMovOracle,
	"Ed448WindowSelectMask": checkEd448WindowSelectOracle,
	"AEGISXTime":            checkAEGISXTimeOracle,
	"PolyvalMulStepLo":      func(e scalarEvalFunc) error { return checkPolyvalStepOracle(e, false) },
	"PolyvalMulStepHi":      func(e scalarEvalFunc) error { return checkPolyvalStepOracle(e, true) },
	"McElieceGFMul12":       func(e scalarEvalFunc) error { return checkMcElieceGFMulOracle(e, 12, 0x1009) },
	"McElieceGFMul13":       func(e scalarEvalFunc) error { return checkMcElieceGFMulOracle(e, 13, 0x201B) },
	"McElieceBenesSwapStep": checkU64SwapOracle,
	"McElieceBMSelectMask":  checkMcElieceBMSelectOracle,
}

func evalPhase3ScalarOracle(name string, eval scalarEvalFunc) (bool, error) {
	fn, ok := phase3ScalarOracles[name]
	if !ok {
		return false, nil
	}
	return true, fn(eval)
}

func checkU64SwapOracle(eval scalarEvalFunc) error {
	cases := [][3]uint64{
		{0, 0, 0},
		{0, 0, 1},
		{0x1122334455667788, 0x99aabbccddeeff00, 0},
		{0x1122334455667788, 0x99aabbccddeeff00, 1},
		{0xFFFFFFFFFFFFFFFF, 0x0000000000000001, 0},
		{0xFFFFFFFFFFFFFFFF, 0x0000000000000001, 1},
	}
	for _, c := range cases {
		got, err := eval(int64(c[0]), int64(c[1]), int64(c[2])) //nolint:gosec // bit-exact unsigned operand transport
		if err != nil {
			return err
		}
		want := c[0]
		if c[2] == 1 {
			want = c[1]
		}
		if uint64(got) != want { //nolint:gosec // bit-exact unsigned comparison
			return fmt.Errorf("swap(%#x,%#x,%d) = %#x, want %#x", c[0], c[1], c[2], uint64(got), want) //nolint:gosec // bit-exact diagnostic
		}
	}
	return nil
}

func checkX448ClampLowOracle(eval scalarEvalFunc) error {
	for x := range int64(256) {
		got, err := eval(x)
		if err != nil {
			return err
		}
		if got != (x & 0xFC) {
			return fmt.Errorf("X448ClampLow(%#x) = %#x, want %#x", x, got, x&0xFC)
		}
	}
	return nil
}

func checkX448ClampHighOracle(eval scalarEvalFunc) error {
	for x := range int64(256) {
		got, err := eval(x)
		if err != nil {
			return err
		}
		if got != (x | 0x80) {
			return fmt.Errorf("X448ClampHigh(%#x) = %#x, want %#x", x, got, x|0x80)
		}
	}
	return nil
}

func checkEd448FeCMovOracle(eval scalarEvalFunc) error {
	cases := [][3]uint64{
		{0, 0, 0},
		{0x00ffffffffffffff, 0x123456789abcdef0, 0},
		{0x00ffffffffffffff, 0x123456789abcdef0, 1},
		{0xFFFFFFFFFFFFFFFF, 0, 0},
		{0xFFFFFFFFFFFFFFFF, 0, 1},
	}
	for _, c := range cases {
		got, err := eval(int64(c[0]), int64(c[1]), int64(c[2])) //nolint:gosec // bit-exact unsigned operand transport
		if err != nil {
			return err
		}
		want := c[0]
		if c[2] == 1 {
			want = c[1]
		}
		if uint64(got) != want { //nolint:gosec // bit-exact unsigned comparison
			return fmt.Errorf("Ed448FeCMovLimb(%#x,%#x,%d) = %#x, want %#x", c[0], c[1], c[2], uint64(got), want) //nolint:gosec // bit-exact diagnostic
		}
	}
	return nil
}

func checkEd448WindowSelectOracle(eval scalarEvalFunc) error {
	for nib := range int64(16) {
		for idx := range int64(16) {
			got, err := eval(nib, idx)
			if err != nil {
				return err
			}
			var want uint64
			if nib == idx {
				want = ^uint64(0)
			}
			if uint64(got) != want { //nolint:gosec // bit-exact unsigned comparison
				return fmt.Errorf("Ed448WindowSelectMask(%d,%d) = %#x, want %#x", nib, idx, uint64(got), want) //nolint:gosec // bit-exact diagnostic
			}
		}
	}
	return nil
}

func checkAEGISXTimeOracle(eval scalarEvalFunc) error {
	for x := range int64(256) {
		got, err := eval(x)
		if err != nil {
			return err
		}
		want := (x << 1) & 0xFF
		if x&0x80 != 0 {
			want ^= 0x1B
		}
		if got != want {
			return fmt.Errorf("AEGISXTime(%#x) = %#x, want %#x", x, got, want)
		}
	}
	return nil
}

func checkPolyvalStepOracle(eval scalarEvalFunc, isHi bool) error {
	cases := [][5]uint64{
		{0, 0, 0, 0, 0},
		{1, 0, 0, 0, 0},
		{0, 1, 0, 0, 0},
		{0x123456789abcdef1, 0xfedcba9876543211, 0x0f0f0f0f0f0f0f0f, 0xf0f0f0f0f0f0f0f0, 0},
		{0x123456789abcdef1, 0xfedcba9876543211, 0x0f0f0f0f0f0f0f0f, 0xf0f0f0f0f0f0f0f0, 1},
		{0xffffffffffffffff, 0xffffffffffffffff, 0x8000000000000001, 0x0000000000000001, 1},
	}
	for _, c := range cases {
		got, err := eval(int64(c[0]), int64(c[1]), int64(c[2]), int64(c[3]), int64(c[4])) //nolint:gosec // bit-exact unsigned operand transport
		if err != nil {
			return err
		}
		tlo, thi := c[0], c[1]
		if c[4]&1 != 0 {
			tlo ^= c[2]
			thi ^= c[3]
		}
		want := (tlo >> 1) | (thi << 63)
		if isHi {
			want = thi >> 1
			if tlo&1 != 0 {
				want ^= 0xE100000000000000
			}
		}
		if uint64(got) != want { //nolint:gosec // bit-exact unsigned comparison
			return fmt.Errorf("PolyvalMulStep(hi=%v) = %#x, want %#x", isHi, uint64(got), want) //nolint:gosec // bit-exact diagnostic
		}
	}
	return nil
}

func mcGFMulRef(a, b uint16, m int, poly uint32) uint16 {
	var prod uint32
	for i := range m {
		if (b>>i)&1 != 0 {
			prod ^= uint32(a) << i
		}
	}
	for bit := 2*m - 2; bit >= m; bit-- {
		if (prod>>bit)&1 != 0 {
			prod ^= poly << (bit - m)
		}
	}
	return uint16(prod & 0xFFFF)
}

func checkMcElieceGFMulOracle(eval scalarEvalFunc, m int, poly uint32) error {
	maxV := uint16((1 << m) - 1)
	msb := uint16(1 << (m - 1))
	samples := [][2]uint16{
		{0, 0},
		{1, 0},
		{0, 1},
		{1, 1},
		{msb, 2},
		{2, msb},
		{msb, msb},
		{0x0537, 0x0CA9},
		{maxV, maxV},
		{maxV, 2},
	}
	for _, s := range samples {
		a, b := s[0]&maxV, s[1]&maxV
		got, err := eval(int64(a), int64(b))
		if err != nil {
			return err
		}
		want := mcGFMulRef(a, b, m, poly)
		if got != int64(want) {
			return fmt.Errorf("McElieceGFMul%d(%#x,%#x) = %#x, want %#x", m, a, b, got, want)
		}
	}
	return nil
}

func checkMcElieceBMSelectOracle(eval scalarEvalFunc) error {
	cases := [][4]uint32{
		{0, 0, 0, 0},
		{0, 10, 20, 0},
		{1, 0, 0, 0xFFFFFFFF},
		{1, 4, 4, 0xFFFFFFFF},
		{1, 5, 4, 0},
		{8191, 0, 65535, 0xFFFFFFFF},
		{8191, 65535, 65535, 0xFFFFFFFF},
		{8191, 65535, 0, 0},
	}
	for _, c := range cases {
		got, err := eval(int64(c[0]), int64(c[1]), int64(c[2]))
		if err != nil {
			return err
		}
		if uint32(got) != c[3] { //nolint:gosec // bit-exact uint32 mask comparison
			return fmt.Errorf("McElieceBMSelectMask(%d,%d,%d) = %#x, want %#x", c[0], c[1], c[2], uint32(got), c[3]) //nolint:gosec // bit-exact diagnostic
		}
	}
	return nil
}

const phase3CHarnessDriverSrc = `
#include <stdint.h>

extern uint64_t p3_c_x448_cswap_limb(uint64_t a, uint64_t b, uint64_t swap);
extern uint8_t p3_c_x448_clamp_low(uint8_t b0);
extern uint8_t p3_c_x448_clamp_high(uint8_t b55);
extern uint64_t p3_c_ed448_fe_cmov_limb(uint64_t dst, uint64_t src, uint64_t cond);
extern uint64_t p3_c_ed448_window_select_mask(uint8_t nibble, uint8_t idx);
extern uint8_t p3_c_aegis_xtime(uint8_t b);
extern uint64_t p3_c_polyval_mul_step_lo(uint64_t zlo, uint64_t zhi, uint64_t alo, uint64_t ahi, uint64_t bit);
extern uint64_t p3_c_polyval_mul_step_hi(uint64_t zlo, uint64_t zhi, uint64_t alo, uint64_t ahi, uint64_t bit);
extern uint16_t p3_c_mceliece_gf_mul12(uint16_t a, uint16_t b);
extern uint16_t p3_c_mceliece_gf_mul13(uint16_t a, uint16_t b);
extern uint64_t p3_c_mceliece_benes_swap_step(uint64_t a, uint64_t b, uint64_t cond);
extern uint32_t p3_c_mceliece_bm_select_mask(uint32_t discrepancy, uint32_t twoL, uint32_t n);

int main(void) {
    if (p3_c_x448_cswap_limb(0x11ULL, 0x22ULL, 0ULL) != 0x11ULL) return 1;
    if (p3_c_x448_cswap_limb(0x11ULL, 0x22ULL, 1ULL) != 0x22ULL) return 2;
    if (p3_c_x448_clamp_low(0xFFU) != 0xFCU || p3_c_x448_clamp_high(0x05U) != 0x85U) return 3;
    if (p3_c_ed448_fe_cmov_limb(0xAAULL, 0xBBULL, 0ULL) != 0xAAULL) return 4;
    if (p3_c_ed448_fe_cmov_limb(0xAAULL, 0xBBULL, 1ULL) != 0xBBULL) return 5;
    if (p3_c_ed448_window_select_mask(7U, 7U) != 0xFFFFFFFFFFFFFFFFULL) return 6;
    if (p3_c_ed448_window_select_mask(7U, 8U) != 0ULL) return 7;
    if (p3_c_aegis_xtime(0x57U) != 0xAEU || p3_c_aegis_xtime(0x80U) != 0x1BU) return 8;
    if (p3_c_polyval_mul_step_lo(1ULL, 0ULL, 0ULL, 0ULL, 0ULL) != 0ULL) return 9;
    if (p3_c_polyval_mul_step_hi(1ULL, 0ULL, 0ULL, 0ULL, 0ULL) != 0xE100000000000000ULL) return 10;
    if (p3_c_mceliece_gf_mul12(0x0800U, 0x0002U) != 0x0009U) return 11;
    if (p3_c_mceliece_gf_mul13(0x1000U, 0x0002U) != 0x001BU) return 12;
    if (p3_c_mceliece_benes_swap_step(0x1234ULL, 0x5678ULL, 1ULL) != 0x5678ULL) return 13;
    if (p3_c_mceliece_bm_select_mask(5U, 4U, 4U) != 0xFFFFFFFFU) return 14;
    if (p3_c_mceliece_bm_select_mask(5U, 6U, 4U) != 0U) return 15;
    return 0;
}
`
