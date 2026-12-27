package verify

import (
	"fmt"
	"go/constant"
	"math/big"

	"golang.org/x/tools/go/ssa"
)

const (
	sntrupNTTP     uint64 = 0x3fffffee00000001
	sntrupNTTTwoP  uint64 = 0x7fffffdc00000002
	sntrupNTTFourP uint64 = 0xffffffb800000004
	sntrupNTTHalfP uint64 = 0x1ffffff700000001
	sntrupNTTPInv  uint64 = 0xc000001200000001
	sntrupNTTR2    uint64 = 0x0005afbfffffaf10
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
	"SNTRUPFqReduce64_4591": func(e scalarEvalFunc) error { return checkSNTRUPFqReduce64Oracle(e, 4591, 38000000000) },
	"SNTRUPFqReduce64_7177": func(e scalarEvalFunc) error { return checkSNTRUPFqReduce64Oracle(e, 7177, 55000000000) },
	"SNTRUPFqReduce64_7879": func(e scalarEvalFunc) error { return checkSNTRUPFqReduce64Oracle(e, 7879, 60000000000) },
	"SNTRUPNTTMontMul":      checkSNTRUPNTTMontMulOracle,
	"SNTRUPNTTReduce2P":     checkSNTRUPNTTReduce2POracle,
	"SNTRUPNTTSub2P":        checkSNTRUPNTTSub2POracle,
	"SNTRUPNTTCanon":        checkSNTRUPNTTCanonOracle,
	"SNTRUPNTTFromI16":      checkSNTRUPNTTFromI16Oracle,
	"SNTRUPNTTToI64":        checkSNTRUPNTTToI64Oracle,
	"SNTRUPR3LinCombPos":    func(e scalarEvalFunc) error { return checkSNTRUPR3LinCombOracle(e, false) },
	"SNTRUPR3LinCombNeg":    func(e scalarEvalFunc) error { return checkSNTRUPR3LinCombOracle(e, true) },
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

func checkSNTRUPFqReduce64Oracle(eval scalarEvalFunc, q, maxAbs int64) error {
	half := (q - 1) / 2
	samples := []int64{
		-maxAbs, -maxAbs + 1, -q * q * 1000, -q*q - 1, -q * q,
		-q - 1, -q, -half - 1, -half, -1, 0, 1,
		half, half + 1, q, q + 1, q * q, q*q + 1, q * q * 1000,
		maxAbs - 1, maxAbs,
	}
	for _, v := range samples {
		r, err := eval(v)
		if err != nil {
			return err
		}
		if r < -half || r > half || (v-r)%q != 0 {
			return fmt.Errorf("SNTRUPFqReduce64_%d(%d) = %d violates [-%d,%d] mod %d", q, v, r, half, half, q)
		}
	}
	return nil
}

func sntrupNTTMontMulRef(a, b uint64) uint64 {
	p := new(big.Int).SetUint64(sntrupNTTP)
	pInv := new(big.Int).SetUint64(sntrupNTTPInv)
	two64 := new(big.Int).Lsh(big.NewInt(1), 64)
	prod := new(big.Int).Mul(new(big.Int).SetUint64(a), new(big.Int).SetUint64(b))
	lo := new(big.Int).Mod(prod, two64)
	m := new(big.Int).Mod(new(big.Int).Mul(lo, pInv), two64)
	diff := new(big.Int).Sub(prod, new(big.Int).Mul(m, p))
	t := new(big.Int).Rsh(diff, 64)
	return new(big.Int).Mod(new(big.Int).Add(t, p), two64).Uint64()
}

func checkSNTRUPNTTMontMulOracle(eval scalarEvalFunc) error {
	cases := [][2]uint64{
		{0, 0},
		{0, 1},
		{1, 1},
		{1, sntrupNTTR2},
		{sntrupNTTP - 1, sntrupNTTP - 1},
		{sntrupNTTTwoP - 1, sntrupNTTTwoP - 1},
		{sntrupNTTFourP - 1, sntrupNTTP - 1},
		{^uint64(0), ^uint64(0)},
		{0x123456789abcdef0, 0xfedcba9876543210},
	}
	for _, c := range cases {
		got, err := eval(int64(c[0]), int64(c[1])) //nolint:gosec // bit-exact uint64 transport
		if err != nil {
			return err
		}
		want := sntrupNTTMontMulRef(c[0], c[1])
		if uint64(got) != want { //nolint:gosec // bit-exact uint64 comparison
			return fmt.Errorf("SNTRUPNTTMontMul(%#x,%#x) = %#x, want %#x", c[0], c[1], uint64(got), want) //nolint:gosec // diagnostic
		}
	}
	return checkSNTRUPNTTMontR2Identity(eval)
}

func checkSNTRUPNTTMontR2Identity(eval scalarEvalFunc) error {
	for _, x := range []uint64{0, 1, 2, 4591, 7879, sntrupNTTHalfP, sntrupNTTP - 1, sntrupNTTTwoP - 1} {
		mx, err := eval(int64(x), int64(sntrupNTTR2)) //nolint:gosec // bit-exact uint64 transport
		if err != nil {
			return err
		}
		back, err := eval(mx, 1)
		if err != nil {
			return err
		}
		got := uint64(back) //nolint:gosec // bit-exact uint64 comparison
		if got >= sntrupNTTTwoP || got%sntrupNTTP != x%sntrupNTTP {
			return fmt.Errorf("SNTRUPNTTMontMul R^2 roundtrip(%#x) = %#x", x, got)
		}
	}
	return nil
}

func checkSNTRUPNTTReduce2POracle(eval scalarEvalFunc) error {
	samples := []uint64{0, 1, sntrupNTTP, sntrupNTTTwoP - 1, sntrupNTTTwoP, sntrupNTTTwoP + 1, sntrupNTTFourP - 1}
	for _, s := range samples {
		got, err := eval(int64(s)) //nolint:gosec // bit-exact uint64 transport
		if err != nil {
			return err
		}
		want := s
		if s >= sntrupNTTTwoP {
			want = s - sntrupNTTTwoP
		}
		if uint64(got) != want { //nolint:gosec // bit-exact uint64 comparison
			return fmt.Errorf("SNTRUPNTTReduce2P(%#x) = %#x, want %#x", s, uint64(got), want) //nolint:gosec // diagnostic
		}
	}
	return nil
}

func checkSNTRUPNTTSub2POracle(eval scalarEvalFunc) error {
	cases := [][2]uint64{
		{0, 0},
		{0, 1},
		{1, 0},
		{0, sntrupNTTTwoP - 1},
		{sntrupNTTTwoP - 1, 0},
		{sntrupNTTTwoP - 1, sntrupNTTTwoP - 1},
		{sntrupNTTP, sntrupNTTP - 1},
		{sntrupNTTP - 1, sntrupNTTP},
	}
	for _, c := range cases {
		got, err := eval(int64(c[0]), int64(c[1])) //nolint:gosec // bit-exact uint64 transport
		if err != nil {
			return err
		}
		want := c[0] - c[1]
		if c[0] < c[1] {
			want = c[0] + sntrupNTTTwoP - c[1]
		}
		if uint64(got) != want { //nolint:gosec // bit-exact uint64 comparison
			return fmt.Errorf("SNTRUPNTTSub2P(%#x,%#x) = %#x, want %#x", c[0], c[1], uint64(got), want) //nolint:gosec // diagnostic
		}
	}
	return nil
}

func checkSNTRUPNTTCanonOracle(eval scalarEvalFunc) error {
	samples := []uint64{0, 1, sntrupNTTHalfP, sntrupNTTP - 1, sntrupNTTP, sntrupNTTP + 1, sntrupNTTTwoP - 1}
	for _, v := range samples {
		got, err := eval(int64(v)) //nolint:gosec // bit-exact uint64 transport
		if err != nil {
			return err
		}
		want := v
		if v >= sntrupNTTP {
			want = v - sntrupNTTP
		}
		if uint64(got) != want { //nolint:gosec // bit-exact uint64 comparison
			return fmt.Errorf("SNTRUPNTTCanon(%#x) = %#x, want %#x", v, uint64(got), want) //nolint:gosec // diagnostic
		}
	}
	return nil
}

func checkSNTRUPNTTFromI16Oracle(eval scalarEvalFunc) error {
	samples := []int64{-32768, -32767, -7879, -4591, -1, 0, 1, 4591, 7879, 32766, 32767}
	for _, v := range samples {
		got, err := eval(v)
		if err != nil {
			return err
		}
		var want uint64
		if v >= 0 {
			want = uint64(v)
		} else {
			want = sntrupNTTP - uint64(-v)
		}
		if uint64(got) != want { //nolint:gosec // bit-exact uint64 comparison
			return fmt.Errorf("SNTRUPNTTFromI16(%d) = %#x, want %#x", v, uint64(got), want) //nolint:gosec // diagnostic
		}
	}
	return nil
}

func checkSNTRUPNTTToI64Oracle(eval scalarEvalFunc) error {
	samples := []uint64{
		0, 1, sntrupNTTHalfP - 1, sntrupNTTHalfP,
		sntrupNTTP - 1, sntrupNTTP, sntrupNTTP + 1,
		sntrupNTTP + sntrupNTTHalfP - 1, sntrupNTTP + sntrupNTTHalfP,
		sntrupNTTTwoP - 1,
	}
	for _, x := range samples {
		got, err := eval(int64(x)) //nolint:gosec // bit-exact uint64 transport
		if err != nil {
			return err
		}
		xc := x % sntrupNTTP
		want := int64(xc)
		if xc >= sntrupNTTHalfP {
			want = int64(xc) - int64(sntrupNTTP)
		}
		if got != want {
			return fmt.Errorf("SNTRUPNTTToI64(%#x) = %d, want %d", x, got, want)
		}
	}
	return nil
}

func gf3Bits(d int) (p, m uint64) {
	if d == 1 {
		return 1, 0
	}
	if d == -1 {
		return 0, 1
	}
	return 0, 0
}

func gf3Centered(v int) int {
	r := ((v % 3) + 3) % 3
	if r == 2 {
		return -1
	}
	return r
}

func checkSNTRUPR3LinCombOracle(eval scalarEvalFunc, isNeg bool) error {
	var packed [8]uint64
	var wantPacked uint64
	for idx := range 81 {
		vals := [4]int{(idx % 3) - 1, ((idx / 3) % 3) - 1, ((idx / 9) % 3) - 1, ((idx / 27) % 3) - 1}
		if err := checkOneGF3Tuple(eval, isNeg, vals); err != nil {
			return err
		}
		if idx < 64 {
			wantPacked |= packGF3Lane(&packed, uint(idx), vals, isNeg) << uint(idx)
		}
	}
	got, err := eval(
		int64(packed[0]), int64(packed[1]), int64(packed[2]), int64(packed[3]), //nolint:gosec // bit-exact uint64 transport
		int64(packed[4]), int64(packed[5]), int64(packed[6]), int64(packed[7]), //nolint:gosec // bit-exact uint64 transport
	)
	if err != nil {
		return err
	}
	if uint64(got) != wantPacked { //nolint:gosec // bit-exact uint64 comparison
		return fmt.Errorf("SNTRUPR3LinComb(neg=%v) packed = %#x, want %#x", isNeg, uint64(got), wantPacked) //nolint:gosec // diagnostic
	}
	return nil
}

func checkOneGF3Tuple(eval scalarEvalFunc, isNeg bool, vals [4]int) error {
	gp, gm := gf3Bits(vals[0])
	fp, fm := gf3Bits(vals[1])
	fp0, fm0 := gf3Bits(vals[2])
	gp0, gm0 := gf3Bits(vals[3])
	got, err := eval(int64(gp), int64(gm), int64(fp), int64(fm), int64(fp0), int64(fm0), int64(gp0), int64(gm0)) //nolint:gosec // bit-exact 0/1 bits
	if err != nil {
		return err
	}
	wantP, wantM := gf3Bits(gf3Centered(vals[0]*vals[2] - vals[1]*vals[3]))
	want := wantP
	if isNeg {
		want = wantM
	}
	if uint64(got) != want { //nolint:gosec // bit-exact 0/1 comparison
		return fmt.Errorf("SNTRUPR3LinComb(neg=%v, %v) = %d, want %d", isNeg, vals, got, want)
	}
	return nil
}

func packGF3Lane(packed *[8]uint64, lane uint, vals [4]int, isNeg bool) uint64 {
	gp, gm := gf3Bits(vals[0])
	fp, fm := gf3Bits(vals[1])
	fp0, fm0 := gf3Bits(vals[2])
	gp0, gm0 := gf3Bits(vals[3])
	bits8 := [8]uint64{gp, gm, fp, fm, fp0, fm0, gp0, gm0}
	for i, b := range bits8 {
		packed[i] |= b << lane
	}
	wantP, wantM := gf3Bits(gf3Centered(vals[0]*vals[2] - vals[1]*vals[3]))
	if isNeg {
		return wantM
	}
	return wantP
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
extern int16_t p3_c_sntrup_fq_reduce64_4591(int64_t v);
extern int16_t p3_c_sntrup_fq_reduce64_7177(int64_t v);
extern int16_t p3_c_sntrup_fq_reduce64_7879(int64_t v);
extern uint64_t p3_c_sntrup_ntt_mont_mul(uint64_t a, uint64_t b);
extern uint64_t p3_c_sntrup_ntt_reduce2p(uint64_t s);
extern uint64_t p3_c_sntrup_ntt_sub2p(uint64_t u, uint64_t v);
extern uint64_t p3_c_sntrup_ntt_canon(uint64_t v);
extern uint64_t p3_c_sntrup_ntt_from_i16(int16_t v);
extern int64_t p3_c_sntrup_ntt_to_i64(uint64_t x);
extern uint64_t p3_c_sntrup_r3_lincomb_pos(uint64_t gp, uint64_t gm, uint64_t fp, uint64_t fm, uint64_t fp0, uint64_t fm0, uint64_t gp0, uint64_t gm0);
extern uint64_t p3_c_sntrup_r3_lincomb_neg(uint64_t gp, uint64_t gm, uint64_t fp, uint64_t fm, uint64_t fp0, uint64_t fm0, uint64_t gp0, uint64_t gm0);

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
    if (p3_c_sntrup_fq_reduce64_4591(38000000000LL) != -824 || p3_c_sntrup_fq_reduce64_4591(-38000000000LL) != 824) return 16;
    if (p3_c_sntrup_fq_reduce64_7177(55000000000LL) != 687 || p3_c_sntrup_fq_reduce64_7177(-55000000000LL) != -687) return 17;
    if (p3_c_sntrup_fq_reduce64_7879(60000000000LL) != -3220 || p3_c_sntrup_fq_reduce64_7879(-60000000000LL) != 3220) return 18;
    const uint64_t nttP = 0x3fffffee00000001ULL;
    const uint64_t nttTwoP = 0x7fffffdc00000002ULL;
    const uint64_t nttHalfP = 0x1ffffff700000001ULL;
    const uint64_t nttR2 = 0x0005afbfffffaf10ULL;
    uint64_t mx = p3_c_sntrup_ntt_mont_mul(12345ULL, nttR2);
    if (p3_c_sntrup_ntt_canon(p3_c_sntrup_ntt_mont_mul(mx, 1ULL)) != 12345ULL) return 19;
    if (p3_c_sntrup_ntt_reduce2p(nttTwoP + 5ULL) != 5ULL || p3_c_sntrup_ntt_reduce2p(5ULL) != 5ULL) return 20;
    if (p3_c_sntrup_ntt_sub2p(3ULL, 5ULL) != (nttTwoP - 2ULL) || p3_c_sntrup_ntt_sub2p(5ULL, 3ULL) != 2ULL) return 21;
    if (p3_c_sntrup_ntt_canon(nttP) != 0ULL || p3_c_sntrup_ntt_canon(nttTwoP - 1ULL) != (nttP - 1ULL)) return 22;
    if (p3_c_sntrup_ntt_from_i16((int16_t)-32768) != (nttP - 32768ULL) || p3_c_sntrup_ntt_from_i16(32767) != 32767ULL) return 23;
    if (p3_c_sntrup_ntt_to_i64(nttHalfP - 1ULL) != (int64_t)(nttHalfP - 1ULL)) return 24;
    if (p3_c_sntrup_ntt_to_i64(nttHalfP) != -((int64_t)(nttHalfP - 1ULL))) return 25;
    if (p3_c_sntrup_r3_lincomb_pos(1ULL, 0ULL, 0ULL, 1ULL, 1ULL, 0ULL, 1ULL, 0ULL) != 0ULL) return 26;
    if (p3_c_sntrup_r3_lincomb_neg(1ULL, 0ULL, 0ULL, 1ULL, 1ULL, 0ULL, 1ULL, 0ULL) != 1ULL) return 27;
    return 0;
}
`
