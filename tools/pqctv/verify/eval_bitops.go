package verify

import "fmt"

var rootBitopsOracles = map[string]func(scalarEvalFunc) error{
	"SubtleIsZeroU8":          checkSubtleIsZeroU8Oracle,
	"SubtleIsNonZeroU32":      checkSubtleIsNonZeroU32Oracle,
	"SubtleSelectMaskU8":      checkSubtleSelectMaskU8Oracle,
	"SubtleSelectMaskU32":     checkSubtleSelectMaskU32Oracle,
	"SubtleSelectI16":         checkSubtleSelectI16Oracle,
	"SubtleSelectI32":         checkSubtleSelectI32Oracle,
	"ConsSubtleIsZeroU8":      checkSubtleIsZeroU8Oracle,
	"ConsSubtleIsNonZeroU32":  checkSubtleIsNonZeroU32Oracle,
	"ConsSubtleIsNonZeroU64":  checkConsSubtleIsNonZeroU64Oracle,
	"ConsSubtleSelectMaskU8":  checkSubtleSelectMaskU8Oracle,
	"ConsSubtleSelectMaskU16": checkConsSubtleSelectMaskU16Oracle,
	"ConsSubtleSelectMaskU32": checkSubtleSelectMaskU32Oracle,
	"ConsSubtleSelectI16":     checkSubtleSelectI16Oracle,
	"ConsSubtleSelectI32":     checkSubtleSelectI32Oracle,
	"ConsSubtleToI16":         checkConsSubtleToI16Oracle,
	"ConsSubtleToI8":          checkConsSubtleToI8Oracle,
	"ExpSubtleIsZeroU8":       checkSubtleIsZeroU8Oracle,
	"ExpSubtleIsNonZeroU8":    checkExpSubtleIsNonZeroU8Oracle,
	"ExpSubtleIsNonZeroU32":   checkSubtleIsNonZeroU32Oracle,
	"ExpSubtleSelectMaskU8":   checkSubtleSelectMaskU8Oracle,
	"ExpSubtleSelectMaskU16":  checkConsSubtleSelectMaskU16Oracle,
	"ExpSubtleSelectMaskU32":  checkSubtleSelectMaskU32Oracle,
	"ExpSubtleSelectU8":       checkExpSubtleSelectU8Oracle,
	"ExpSubtleSelectU16":      checkExpSubtleSelectU16Oracle,
	"ExpSubtleSelectI16":      checkSubtleSelectI16Oracle,
	"ExpSubtleSelectI32":      checkSubtleSelectI32Oracle,
	"ExpSubtleEqMaskU8":       checkExpSubtleEqMaskU8Oracle,
	"ExpSubtleEqMaskU16":      checkExpSubtleEqMaskU16Oracle,
	"MLKEMExtractBitU32":      checkMLKEMExtractBitOracle,
	"MLKEMUnpack4Pair":        checkUnpack4OrNibblesOracle,
	"MLKEMUnpack10PairLo":     checkUnpack10PairLoOracle,
	"MLKEMUnpack10PairHi":     checkUnpack10PairHiOracle,
	"MLKEMUnpack11Pair0":      checkMLKEMUnpack11Pair0Oracle,
	"MLKEMUnpack11Pair1":      checkMLKEMUnpack11Pair1Oracle,
	"MLKEMUnpack11Pair2":      checkMLKEMUnpack11Pair2Oracle,
	"MLKEMUnpack11Pair3":      checkMLKEMUnpack11Pair3Oracle,
	"MLKEMUnpack5Pair0":       checkMLKEMUnpack5Pair0Oracle,
	"MLKEMUnpack5Pair1":       checkMLKEMUnpack5Pair1Oracle,
	"MLKEMUnpack5Pair2":       checkMLKEMUnpack5Pair2Oracle,
	"MLKEMUnpack5Pair3":       checkMLKEMUnpack5Pair3Oracle,
	"MLDSALowBitU64":          checkMLDSALowBitU64Oracle,
	"MLDSAUnpackNibbles":      checkUnpack4OrNibblesOracle,
	"MLDSAUnpackT1PairLo":     checkUnpack10PairLoOracle,
	"MLDSAUnpackT1PairHi":     checkUnpack10PairHiOracle,
	"MLDSAUnpack13Pair0":      checkMLDSAUnpack13Pair0Oracle,
	"MLDSAUnpack13Pair1":      checkMLDSAUnpack13Pair1Oracle,
	"MLDSAUnpack13Pair2":      checkMLDSAUnpack13Pair2Oracle,
	"MLDSAUnpack13Pair3":      checkMLDSAUnpack13Pair3Oracle,
	"MLDSAUnpackEta2Pair0":    checkMLDSAUnpackEta2Pair0Oracle,
	"MLDSAUnpackEta2Pair1":    checkMLDSAUnpackEta2Pair1Oracle,
	"MLDSAUnpackEta2Pair2":    checkMLDSAUnpackEta2Pair2Oracle,
	"MLDSAUnpackEta2Pair3":    checkMLDSAUnpackEta2Pair3Oracle,
	"MLDSAUnpackZ18Lane0":     checkMLDSAUnpackZ18Lane0Oracle,
	"MLDSAUnpackZ18Lane1":     checkMLDSAUnpackZ18Lane1Oracle,
	"MLDSAUnpackZ18Lane2":     checkMLDSAUnpackZ18Lane2Oracle,
	"MLDSAUnpackZ18Lane3":     checkMLDSAUnpackZ18Lane3Oracle,
	"MLDSAUnpackZ20Lane0":     checkMLDSAUnpackZ20Lane0Oracle,
	"MLDSAUnpackZ20Lane1":     checkMLDSAUnpackZ20Lane1Oracle,
}

func evalRootBitopsScalarOracle(name string, eval scalarEvalFunc) (bool, error) {
	fn, ok := rootBitopsOracles[name]
	if !ok {
		return false, nil
	}
	return true, fn(eval)
}

func checkSubtleIsZeroU8Oracle(eval scalarEvalFunc) error {
	for v := range int64(256) {
		want := int64(0)
		if v == 0 {
			want = 1
		}
		got, err := eval(v)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("SubtleIsZeroU8(%d) = %d, want %d", v, got, want)
		}
	}
	return nil
}

func checkSubtleIsNonZeroU32Oracle(eval scalarEvalFunc) error {
	for _, v := range []int64{0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF} {
		want := int64(1)
		if v == 0 {
			want = 0
		}
		got, err := eval(v)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("SubtleIsNonZeroU32(%#x) = %d, want %d", v, got, want)
		}
	}
	return nil
}

func checkSubtleSelectMaskU8Oracle(eval scalarEvalFunc) error {
	for v := range int64(256) {
		want := int64(0xFF)
		if v == 0 {
			want = 0
		}
		got, err := eval(v)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("SubtleSelectMaskU8(%d) = %#x, want %#x", v, got, want)
		}
	}
	return nil
}

func checkSubtleSelectMaskU32Oracle(eval scalarEvalFunc) error {
	for _, v := range []int64{0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF} {
		want := int64(0xFFFFFFFF)
		if v == 0 {
			want = 0
		}
		got, err := eval(v)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("SubtleSelectMaskU32(%#x) = %#x, want %#x", v, got, want)
		}
	}
	return nil
}

func checkSubtleSelectI16Oracle(eval scalarEvalFunc) error {
	return checkSelectScalarOracle(eval, "SubtleSelectI16",
		[]int64{0, 1, 2, 0x8000, 0xFFFF},
		[][2]int64{{-32768, 32767}, {0, -1}, {1234, -5678}},
	)
}

func checkSubtleSelectI32Oracle(eval scalarEvalFunc) error {
	return checkSelectScalarOracle(eval, "SubtleSelectI32",
		[]int64{0, 1, 2, 0x80000000, 0xFFFFFFFF},
		[][2]int64{{-2147483648, 2147483647}, {0, -1}, {999999, -888888}},
	)
}

func checkConsSubtleIsNonZeroU64Oracle(eval scalarEvalFunc) error {
	for _, v := range []int64{0, 1, 2, 0x7FFFFFFF, -1, -9223372036854775808} {
		want := int64(1)
		if v == 0 {
			want = 0
		}
		got, err := eval(v)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("ConsSubtleIsNonZeroU64(%d) = %d, want %d", v, got, want)
		}
	}
	return nil
}

func checkConsSubtleSelectMaskU16Oracle(eval scalarEvalFunc) error {
	for _, v := range []int64{0, 1, 2, 0x7FFF, 0x8000, 0xFFFF} {
		want := int64(0xFFFF)
		if v == 0 {
			want = 0
		}
		got, err := eval(v)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("ConsSubtleSelectMaskU16(%#x) = %#x, want %#x", v, got, want)
		}
	}
	return nil
}

func checkConsSubtleToI16Oracle(eval scalarEvalFunc) error {
	for _, u := range []int64{0, 1, 0x7FFF, 0x8000, 0xFFFF} {
		want := int64(int16(uint16(u))) //nolint:gosec // exact two's complement cast
		got, err := eval(u)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("ConsSubtleToI16(%#x) = %d, want %d", u, got, want)
		}
	}
	return nil
}

func checkConsSubtleToI8Oracle(eval scalarEvalFunc) error {
	for u := range int64(256) {
		want := int64(int8(uint8(u)))
		got, err := eval(u)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("ConsSubtleToI8(%#x) = %d, want %d", u, got, want)
		}
	}
	return nil
}

func checkExpSubtleIsNonZeroU8Oracle(eval scalarEvalFunc) error {
	for v := range int64(256) {
		want := int64(1)
		if v == 0 {
			want = 0
		}
		got, err := eval(v)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("ExpSubtleIsNonZeroU8(%d) = %d, want %d", v, got, want)
		}
	}
	return nil
}

func checkExpSubtleSelectU8Oracle(eval scalarEvalFunc) error {
	return checkSelectScalarOracle(eval, "ExpSubtleSelectU8",
		[]int64{0, 1, 2, 0x80, 0xFF},
		[][2]int64{{0, 0xFF}, {0xA5, 0x5A}, {1, 2}},
	)
}

func checkExpSubtleSelectU16Oracle(eval scalarEvalFunc) error {
	return checkSelectScalarOracle(eval, "ExpSubtleSelectU16",
		[]int64{0, 1, 2, 0x8000, 0xFFFF},
		[][2]int64{{0, 0xFFFF}, {0x1234, 0xABCD}, {1, 2}},
	)
}

func checkExpSubtleEqMaskU8Oracle(eval scalarEvalFunc) error {
	return checkEqMaskScalarOracle(eval, "ExpSubtleEqMaskU8", 0xFF,
		[]int64{0, 1, 2, 0x7F, 0x80, 0xA5, 0xFF})
}

func checkExpSubtleEqMaskU16Oracle(eval scalarEvalFunc) error {
	return checkEqMaskScalarOracle(eval, "ExpSubtleEqMaskU16", 0xFFFF,
		[]int64{0, 1, 2, 0x00FF, 0x0100, 0x7FFF, 0x8000, 0xBEEF, 0xFFFF})
}

func checkEqMaskScalarOracle(eval scalarEvalFunc, name string, allOnes int64, vals []int64) error {
	for _, a := range vals {
		for _, b := range vals {
			want := int64(0)
			if a == b {
				want = allOnes
			}
			got, err := eval(a, b)
			if err != nil {
				return err
			}
			if got != want {
				return fmt.Errorf("%s(%#x, %#x) = %#x, want %#x", name, a, b, got, want)
			}
		}
	}
	return nil
}

func checkSelectScalarOracle(eval scalarEvalFunc, name string, conds []int64, pairs [][2]int64) error {
	for _, cond := range conds {
		for _, pair := range pairs {
			want := pair[0]
			if cond == 0 {
				want = pair[1]
			}
			got, err := eval(cond, pair[0], pair[1])
			if err != nil {
				return err
			}
			if got != want {
				return fmt.Errorf("%s(%#x, %d, %d) = %d, want %d", name, cond, pair[0], pair[1], got, want)
			}
		}
	}
	return nil
}

func checkMLKEMExtractBitOracle(eval scalarEvalFunc) error {
	for _, b := range []int64{0, 1, 0x55, 0xAA, 0xA5, 0xFF} {
		for j := range int64(8) {
			want := (b >> uint(j)) & 1
			got, err := eval(b, j)
			if err != nil {
				return err
			}
			if got != want {
				return fmt.Errorf("MLKEMExtractBitU32(%#x, %d) = %d, want %d", b, j, got, want)
			}
		}
	}
	return nil
}

func checkUnpack4OrNibblesOracle(eval scalarEvalFunc) error {
	for b := range int64(256) {
		want := (b & 0x0F) | ((b >> 4) << 8)
		got, err := eval(b)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("unpack4/nibbles(%#x) = %#x, want %#x", b, got, want)
		}
	}
	return nil
}

var bitopsSamples3 = [][3]int64{
	{0, 0, 0},
	{0xFF, 0xFF, 0xFF},
	{0x12, 0x34, 0x56},
	{0xA5, 0x5A, 0xC3},
}

var bitopsSamples4 = [][4]int64{
	{0, 0, 0, 0},
	{0xFF, 0xFF, 0xFF, 0xFF},
	{0x13, 0x27, 0x3B, 0x4F},
	{0xB3, 0xC7, 0xDB, 0xEF},
}

var bitopsSamples2 = [][2]int64{
	{0, 0},
	{0xFF, 0xFF},
	{0x12, 0x34},
	{0xD5, 0x9E},
}

func checkUnpack10PairLoOracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		want := ((s[0] | (s[1] << 8)) & 1023) | ((((s[1] >> 2) | (s[2] << 6)) & 1023) << 16)
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("unpack10PairLo(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkUnpack10PairHiOracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		want := (((s[0] >> 4) | (s[1] << 4)) & 1023) | ((((s[1] >> 6) | (s[2] << 2)) & 1023) << 16)
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("unpack10PairHi(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLKEMUnpack11Pair0Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		want := ((s[0] | (s[1] << 8)) & 2047) | ((((s[1] >> 3) | (s[2] << 5)) & 2047) << 16)
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLKEMUnpack11Pair0(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLKEMUnpack11Pair1Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples4 {
		c2 := ((s[0] >> 6) | (s[1] << 2) | (s[2] << 10)) & 2047
		c3 := ((s[2] >> 1) | (s[3] << 7)) & 2047
		want := c2 | (c3 << 16)
		got, err := eval(s[0], s[1], s[2], s[3])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLKEMUnpack11Pair1(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLKEMUnpack11Pair2Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples4 {
		c4 := ((s[0] >> 4) | (s[1] << 4)) & 2047
		c5 := ((s[1] >> 7) | (s[2] << 1) | (s[3] << 9)) & 2047
		want := c4 | (c5 << 16)
		got, err := eval(s[0], s[1], s[2], s[3])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLKEMUnpack11Pair2(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLKEMUnpack11Pair3Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		c6 := ((s[0] >> 2) | (s[1] << 6)) & 2047
		c7 := ((s[1] >> 5) | (s[2] << 3)) & 2047
		want := c6 | (c7 << 16)
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLKEMUnpack11Pair3(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLKEMUnpack5Pair0Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples2 {
		want := (s[0] & 31) | ((((s[0] >> 5) | (s[1] << 3)) & 31) << 8)
		got, err := eval(s[0], s[1])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLKEMUnpack5Pair0(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLKEMUnpack5Pair1Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples2 {
		want := ((s[0] >> 2) & 31) | ((((s[0] >> 7) | (s[1] << 1)) & 31) << 8)
		got, err := eval(s[0], s[1])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLKEMUnpack5Pair1(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLKEMUnpack5Pair2Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples2 {
		want := (((s[0] >> 4) | (s[1] << 4)) & 31) | (((s[1] >> 1) & 31) << 8)
		got, err := eval(s[0], s[1])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLKEMUnpack5Pair2(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLKEMUnpack5Pair3Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples2 {
		want := (((s[0] >> 6) | (s[1] << 2)) & 31) | ((s[1] >> 3) << 8)
		got, err := eval(s[0], s[1])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLKEMUnpack5Pair3(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSALowBitU64Oracle(eval scalarEvalFunc) error {
	for _, x := range []int64{0, 1, 2, 3, -2, -1} {
		got, err := eval(x)
		if err != nil {
			return err
		}
		if got != (x & 1) {
			return fmt.Errorf("MLDSALowBitU64(%d) = %d, want %d", x, got, x&1)
		}
	}
	return nil
}

func checkMLDSAUnpack13Pair0Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples4 {
		t0 := (s[0] | (s[1] << 8)) & 0x1FFF
		t1 := ((s[1] >> 5) | (s[2] << 3) | (s[3] << 11)) & 0x1FFF
		want := t0 | (t1 << 16)
		got, err := eval(s[0], s[1], s[2], s[3])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpack13Pair0(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpack13Pair1Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples4 {
		t2 := ((s[0] >> 2) | (s[1] << 6)) & 0x1FFF
		t3 := ((s[1] >> 7) | (s[2] << 1) | (s[3] << 9)) & 0x1FFF
		want := t2 | (t3 << 16)
		got, err := eval(s[0], s[1], s[2], s[3])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpack13Pair1(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpack13Pair2Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples4 {
		t4 := ((s[0] >> 4) | (s[1] << 4) | (s[2] << 12)) & 0x1FFF
		t5 := ((s[2] >> 1) | (s[3] << 7)) & 0x1FFF
		want := t4 | (t5 << 16)
		got, err := eval(s[0], s[1], s[2], s[3])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpack13Pair2(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpack13Pair3Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples4 {
		t6 := ((s[0] >> 6) | (s[1] << 2) | (s[2] << 10)) & 0x1FFF
		t7 := ((s[2] >> 3) | (s[3] << 5)) & 0x1FFF
		want := t6 | (t7 << 16)
		got, err := eval(s[0], s[1], s[2], s[3])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpack13Pair3(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackEta2Pair0Oracle(eval scalarEvalFunc) error {
	for _, b := range []int64{0, 0xFF, 0xD5, 0x9E, 0x73} {
		want := (b & 7) | (((b >> 3) & 7) << 8)
		got, err := eval(b)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackEta2Pair0(%#x) = %#x, want %#x", b, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackEta2Pair1Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples2 {
		want := (((s[0] >> 6) | (s[1] << 2)) & 7) | (((s[1] >> 1) & 7) << 8)
		got, err := eval(s[0], s[1])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackEta2Pair1(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackEta2Pair2Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples2 {
		want := ((s[0] >> 4) & 7) | ((((s[0] >> 7) | (s[1] << 1)) & 7) << 8)
		got, err := eval(s[0], s[1])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackEta2Pair2(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackEta2Pair3Oracle(eval scalarEvalFunc) error {
	for _, b := range []int64{0, 0xFF, 0xD5, 0x9E, 0x73} {
		want := ((b >> 2) & 7) | (((b >> 5) & 7) << 8)
		got, err := eval(b)
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackEta2Pair3(%#x) = %#x, want %#x", b, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackZ18Lane0Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		want := (s[0] | (s[1] << 8) | (s[2] << 16)) & 0x3FFFF
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackZ18Lane0(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackZ18Lane1Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		want := ((s[0] >> 2) | (s[1] << 6) | (s[2] << 14)) & 0x3FFFF
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackZ18Lane1(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackZ18Lane2Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		want := ((s[0] >> 4) | (s[1] << 4) | (s[2] << 12)) & 0x3FFFF
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackZ18Lane2(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackZ18Lane3Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		want := ((s[0] >> 6) | (s[1] << 2) | (s[2] << 10)) & 0x3FFFF
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackZ18Lane3(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackZ20Lane0Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		want := (s[0] | (s[1] << 8) | (s[2] << 16)) & 0xFFFFF
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackZ20Lane0(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}

func checkMLDSAUnpackZ20Lane1Oracle(eval scalarEvalFunc) error {
	for _, s := range bitopsSamples3 {
		want := ((s[0] >> 4) | (s[1] << 4) | (s[2] << 12)) & 0xFFFFF
		got, err := eval(s[0], s[1], s[2])
		if err != nil {
			return err
		}
		if got != want {
			return fmt.Errorf("MLDSAUnpackZ20Lane1(%v) = %#x, want %#x", s, got, want)
		}
	}
	return nil
}
