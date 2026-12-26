package verify

import "fmt"

var phase2ScalarOracles = map[string]func(scalarEvalFunc) error{
	"F3Freeze":              checkF3FreezeOracle,
	"FqFreeze4591":          func(e scalarEvalFunc) error { return checkFqFreezeOracle(e, 4591) },
	"FqFreeze7177":          func(e scalarEvalFunc) error { return checkFqFreezeOracle(e, 7177) },
	"FqFreeze7879":          func(e scalarEvalFunc) error { return checkFqFreezeOracle(e, 7879) },
	"DivStepInner":          checkDivStepInnerOracle,
	"HQCGFMul":              checkHQCGFMulOracle,
	"HQCBarrettReduce17669": func(e scalarEvalFunc) error { return checkHQCBarrettOracle(e, 17669) },
	"HQCBarrettReduce35851": func(e scalarEvalFunc) error { return checkHQCBarrettOracle(e, 35851) },
	"HQCBarrettReduce57637": func(e scalarEvalFunc) error { return checkHQCBarrettOracle(e, 57637) },
	"HQCRMHadamardStep":     checkHQCRMHadamardOracle,
	"HQCCTDupCheckStep":     checkHQCCTDupOracle,
	"FrodoMAC4x8Lane":       checkFrodoMACOracle,
	"X448CarryStep":         checkX448CarryOracle,
}

func evalPhase2ScalarOracle(name string, eval scalarEvalFunc) (bool, error) {
	fn, ok := phase2ScalarOracles[name]
	if !ok {
		return false, nil
	}
	return true, fn(eval)
}

func checkF3FreezeOracle(eval scalarEvalFunc) error {
	for _, x := range []int64{-32768, -32767, -100, -3, -2, -1, 0, 1, 2, 3, 100, 32766, 32767} {
		r, err := eval(x)
		if err != nil {
			return err
		}
		if r < -1 || r > 1 || (x-r)%3 != 0 {
			return fmt.Errorf("F3Freeze(%d) = %d", x, r)
		}
	}
	return nil
}

func checkFqFreezeOracle(eval scalarEvalFunc, q int64) error {
	half := (q - 1) / 2
	samples := []int64{-33554432, -q*q - 1, -q, -half - 1, -half, -1, 0, 1, half, half + 1, q, q*q + 1, 33554432}
	for _, a := range samples {
		r, err := eval(a)
		if err != nil {
			return err
		}
		if r < -half || r > half || (a-r)%q != 0 {
			return fmt.Errorf("FqFreeze%d(%d) = %d", q, a, r)
		}
	}
	return nil
}

func checkDivStepInnerOracle(eval scalarEvalFunc) error {
	for _, d := range []int64{-4096, -1, 0, 1, 2, 4096} {
		for _, g0 := range []int64{-4096, -1, 0, 1, 4096} {
			got, err := eval(d, g0)
			if err != nil {
				return err
			}
			swap := int64(0)
			dNew := d + 1
			if d > 0 && g0 != 0 {
				swap = 1
				dNew = 1 - d
			}
			want := (swap << 31) | int64(uint16(dNew)) //nolint:gosec // exact bit-packing oracle
			if got != want {
				return fmt.Errorf("DivStepInner(%d,%d) = %#x, want %#x", d, g0, got, want)
			}
		}
	}
	return nil
}

func gf256MulRef(a, b int64) uint8 {
	var prod uint16
	for i := range 8 {
		if (b>>i)&1 != 0 {
			prod ^= uint16(a&0xFF) << i
		}
	}
	for bit := 14; bit >= 8; bit-- {
		if (prod>>bit)&1 != 0 {
			prod ^= uint16(0x11b) << (bit - 8)
		}
	}
	return uint8(prod & 0xFF)
}

func checkHQCGFMulOracle(eval scalarEvalFunc) error {
	samples := [][2]int64{{0, 0}, {1, 0}, {0, 1}, {1, 1}, {2, 0x80}, {0x53, 0xca}, {0xff, 0xff}, {0x1d, 0x8e}}
	for _, s := range samples {
		got, err := eval(s[0], s[1])
		if err != nil {
			return err
		}
		want := gf256MulRef(s[0], s[1])
		if got != int64(want) {
			return fmt.Errorf("HQCGFMul(%#x,%#x) = %#x, want %#x", s[0], s[1], got, want)
		}
	}
	return nil
}

func checkHQCBarrettOracle(eval scalarEvalFunc, n int64) error {
	for _, x := range []int64{0, 1, n - 1, n, n + 1, 2*n - 1, 2 * n, 1234567, 16777214, 16777215} {
		got, err := eval(x)
		if err != nil {
			return err
		}
		if got != x%n {
			return fmt.Errorf("HQCBarrettReduce%d(%d) = %d, want %d", n, x, got, x%n)
		}
	}
	return nil
}

func checkHQCRMHadamardOracle(eval scalarEvalFunc) error {
	for _, p := range [][2]int64{{0, 0}, {1, 1}, {-16383, 16383}, {16383, 16383}, {-16383, -16383}, {1234, -567}} {
		got, err := eval(p[0], p[1])
		if err != nil {
			return err
		}
		want := (int64(uint16(p[0]+p[1])) << 16) | int64(uint16(p[0]-p[1])) //nolint:gosec // exact bit-packing oracle
		if got != want {
			return fmt.Errorf("HQCRMHadamardStep(%d,%d) = %#x, want %#x", p[0], p[1], got, want)
		}
	}
	return nil
}

func checkHQCCTDupOracle(eval scalarEvalFunc) error {
	cases := [][4]int64{
		{0, 0, 0, 1},
		{0, 1, 0, 0},
		{0, 1, 1, 1},
		{65535, 65535, 0, 1},
		{42, 43, 0, 0},
		{42, 42, 1, 1},
	}
	for _, c := range cases {
		got, err := eval(c[0], c[1], c[2])
		if err != nil {
			return err
		}
		if got != c[3] {
			return fmt.Errorf("HQCCTDupCheckStep(%d,%d,%d) = %d, want %d", c[0], c[1], c[2], got, c[3])
		}
	}
	return nil
}

func checkFrodoMACOracle(eval scalarEvalFunc) error {
	cases := [][9]int64{
		{0, 0, 0, 0, 0, 0, 0, 0, 0},
		{10, 2, 3, 4, 5, 6, 7, 8, 9},
		{65535, 65535, 65535, 1, 1, 2, 3, 4, 5},
	}
	for _, c := range cases {
		got, err := eval(c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7], c[8])
		if err != nil {
			return err
		}
		want := uint16(c[0]) + uint16(c[1])*uint16(c[2]) + uint16(c[3])*uint16(c[4]) + uint16(c[5])*uint16(c[6]) + uint16(c[7])*uint16(c[8]) //nolint:gosec // modulo 2^16 Frodo MAC
		if got != int64(want) {
			return fmt.Errorf("FrodoMAC4x8Lane = %d, want %d", got, want)
		}
	}
	return nil
}

func checkX448CarryOracle(eval scalarEvalFunc) error {
	cases := [][3]uint64{
		{0, 0, 0},
		{0, 1, 0},
		{0x00ffffffffffffff, 0, 1},
		{0x7fffffffffffffff, 0x123456, 0x3fffffffffffffff},
		{0x8000000000000000, 0x123456, 0x3fffffffffffffff},
		{0xffffffffffffffff, 36028797018963967, 4611686018427387903},
	}
	for _, c := range cases {
		got, err := eval(int64(c[0]), int64(c[1]), int64(c[2])) //nolint:gosec // bit-exact unsigned uint64 operand pattern
		if err != nil {
			return err
		}
		sumLo := c[0] + c[2]
		var c64 uint64
		if sumLo < c[0] {
			c64 = 1
		}
		want := (sumLo >> 56) | ((c[1] + c64) << 8)
		gotU := uint64(got) //nolint:gosec // bit-exact unsigned comparison
		if gotU != want {
			return fmt.Errorf("X448CarryStep(%#x,%#x,%#x) = %#x, want %#x", c[0], c[1], c[2], gotU, want)
		}
	}
	return nil
}

const phase2CHarnessDriverSrc = `
#include <stdint.h>

extern int16_t p2_c_f3_freeze(int16_t a);
extern int16_t p2_c_fq_freeze_4591(int32_t a);
extern int16_t p2_c_fq_freeze_7177(int32_t a);
extern int16_t p2_c_fq_freeze_7879(int32_t a);
extern uint32_t p2_c_divstep_inner(int32_t delta, int16_t g0);
extern uint8_t p2_c_hqc_gf_mul(uint8_t a, uint8_t b);
extern uint16_t p2_c_hqc_barrett_17669(uint32_t x);
extern uint16_t p2_c_hqc_barrett_35851(uint32_t x);
extern uint16_t p2_c_hqc_barrett_57637(uint32_t x);
extern uint32_t p2_c_hqc_rm_hadamard_step(int16_t a, int16_t b);
extern uint32_t p2_c_hqc_ct_dup_check_step(uint32_t cand, uint32_t existing, uint32_t found);
extern uint16_t p2_c_frodo_mac_4x8_lane(uint16_t acc, uint16_t a0, uint16_t b0, uint16_t a1, uint16_t b1, uint16_t a2, uint16_t b2, uint16_t a3, uint16_t b3);
extern uint64_t p2_c_x448_carry_step(uint64_t lo, uint64_t hi, uint64_t carryIn);
extern void p2_c_gf2_xor_block8(uint64_t dst[8], const uint64_t src[8]);

int main(void) {
    for (int32_t x = -32768; x <= 32767; x++) {
        int16_t r = p2_c_f3_freeze((int16_t)x);
        if (r < -1 || r > 1 || ((x - r) % 3) != 0) return 1;
    }
    if (p2_c_fq_freeze_4591(4591) != 0 || p2_c_fq_freeze_7177(-7178) != -1 || p2_c_fq_freeze_7879(7880) != 1) return 2;
    if (p2_c_divstep_inner(1, 1) != (1U << 31)) return 3;
    if (p2_c_hqc_gf_mul(0x53U, 0xcaU) != p2_c_hqc_gf_mul(0xcaU, 0x53U) || p2_c_hqc_gf_mul(0x80U, 0x02U) != 0x1bU) return 4;
    if (p2_c_hqc_barrett_17669(17669U) != 0U || p2_c_hqc_barrett_35851(35850U) != 35850U || p2_c_hqc_barrett_57637(57638U) != 1U) return 5;
    if (p2_c_hqc_rm_hadamard_step(10, 3) != ((13U << 16) | 7U)) return 6;
    if (p2_c_hqc_ct_dup_check_step(42U, 42U, 0U) != 1U || p2_c_hqc_ct_dup_check_step(42U, 43U, 0U) != 0U) return 7;
    if (p2_c_frodo_mac_4x8_lane(1U, 2U, 3U, 4U, 5U, 6U, 7U, 8U, 9U) != 141U) return 8;
    if (p2_c_x448_carry_step(0ULL, 1ULL, 0ULL) != 256ULL) return 9;
    uint64_t d[8] = {1,2,3,4,5,6,7,8}, s[8] = {8,7,6,5,4,3,2,1};
    p2_c_gf2_xor_block8(d, s);
    for (int i = 0; i < 8; i++) {
        if (d[i] != ((uint64_t)(i+1) ^ (uint64_t)(8-i))) return 10;
    }
    return 0;
}
`
