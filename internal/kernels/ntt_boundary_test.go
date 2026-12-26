package kernels

import "testing"

func TestArchNTTBitExactParityAcrossContractBounds(t *testing.T) {
	checkMLKEMNTTParity(t)
	checkMLKEMINTTParity(t)
	checkMLKEMBaseMulParity(t)
	checkMLDSANTTParity(t)
	checkMLDSAINTTParity(t)
	checkMLDSAPointwiseParity(t)
}

func checkMLKEMNTTParity(t *testing.T) {
	t.Helper()
	cases := [][256]int16{
		fillI16(-3328, 3328),
		fillI16(3328, -3328),
		fillI16(-3328, -3328),
		fillI16(3328, 3328),
		fillI16Pattern(-3328, 3328),
	}
	for idx, tc := range cases {
		got, want := tc, tc
		mlkemNTTArch(&got)
		mlkemNTTPureGo(&want)
		if got != want {
			t.Fatalf("MLKEMNTT case %d: arch != purego", idx)
		}
	}
}

func checkMLKEMINTTParity(t *testing.T) {
	t.Helper()
	cases := [][256]int16{
		fillI16(-16383, 16383),
		fillI16(16383, -16383),
		fillI16(-16383, -16383),
		fillI16(16383, 16383),
		fillI16PairSwap(-16383, 16383),
		fillI16Pattern(-16383, 16383),
	}
	for idx, tc := range cases {
		got, want := tc, tc
		mlkemINTTArch(&got)
		mlkemINTTPureGo(&want)
		if got != want {
			t.Fatalf("MLKEMINTT case %d: arch != purego", idx)
		}
	}
}

func checkMLKEMBaseMulParity(t *testing.T) {
	t.Helper()
	a := fillI16Pattern(-4095, 4095)
	b := fillI16Pattern(-3328, 3328)
	for i := range 256 {
		b[i] = -b[(i*7+13)&255]
	}
	accCases := [][256]int16{
		{},
		fillI16(-16383, 16383),
		fillI16(16383, 16383),
		fillI16(-16383, -16383),
		fillI16Pattern(-16383, 16383),
	}
	for idx, acc0 := range accCases {
		got, want := acc0, acc0
		mlkemBaseMulAccumArch(&got, &a, &b)
		mlkemBaseMulAccumPureGo(&want, &a, &b)
		if got != want {
			t.Fatalf("MLKEMBaseMulAccum case %d: arch != purego", idx)
		}
	}
}

func checkMLDSANTTParity(t *testing.T) {
	t.Helper()
	cases := [][256]int32{
		fillI32(-8380416, 8380416),
		fillI32(8380416, -8380416),
		fillI32(-8380416, -8380416),
		fillI32(8380416, 8380416),
		fillI32Pattern(-8380416, 8380416),
	}
	for idx, tc := range cases {
		got, want := tc, tc
		mldsaNTTArch(&got)
		mldsaNTTPureGo(&want)
		if got != want {
			t.Fatalf("MLDSANTT case %d: arch != purego", idx)
		}
	}
}

func checkMLDSAINTTParity(t *testing.T) {
	t.Helper()
	cases := [][256]int32{
		fillI32(-6283009, 6283009),
		fillI32(6283009, -6283009),
		fillI32(-6283009, -6283009),
		fillI32(6283009, 6283009),
		fillI32Pattern(-6283009, 6283009),
	}
	for idx, tc := range cases {
		got, want := tc, tc
		mldsaINTTArch(&got)
		mldsaINTTPureGo(&want)
		if got != want {
			t.Fatalf("MLDSAINTT case %d: arch != purego", idx)
		}
	}
}

func checkMLDSAPointwiseParity(t *testing.T) {
	t.Helper()
	a := fillI32Pattern(-75423753, 75423753)
	b := fillI32Pattern(-75423753, 75423753)
	for i := range 256 {
		b[i] = -b[(i*11+5)&255]
	}
	dstCases := [][256]int32{
		{},
		fillI32(-2139095040, 2139095040),
		fillI32(2139095040, 2139095040),
		fillI32(-2139095040, -2139095040),
	}
	for idx, dst0 := range dstCases {
		got, want := dst0, dst0
		mldsaPointwiseMontAccumArch(&got, &a, &b)
		mldsaPointwiseMontAccumPureGo(&want, &a, &b)
		if got != want {
			t.Fatalf("MLDSAPointwiseMontAccum case %d: arch != purego", idx)
		}
	}
}

func fillI16(even, odd int16) [256]int16 {
	var out [256]int16
	for i := range 256 {
		if i&1 == 0 {
			out[i] = even
		} else {
			out[i] = odd
		}
	}
	return out
}

func fillI16PairSwap(a, b int16) [256]int16 {
	var out [256]int16
	for i := range 256 {
		if (i/2)&1 == 0 {
			out[i] = a
		} else {
			out[i] = b
		}
	}
	return out
}

func fillI16Pattern(lo, hi int16) [256]int16 {
	var out [256]int16
	span := int32(hi) - int32(lo) + 1
	var s uint32 = 0x12345678
	for i := range 256 {
		s = s*1664525 + 1013904223
		out[i] = int16(int32(lo) + int32(s%uint32(span)))
	}
	return out
}

func fillI32(even, odd int32) [256]int32 {
	var out [256]int32
	for i := range 256 {
		if i&1 == 0 {
			out[i] = even
		} else {
			out[i] = odd
		}
	}
	return out
}

func fillI32Pattern(lo, hi int32) [256]int32 {
	var out [256]int32
	span := int64(hi) - int64(lo) + 1
	var s uint64 = 0x9e3779b97f4a7c15
	for i := range 256 {
		s = s*6364136223846793005 + 1442695040888963407
		out[i] = int32(int64(lo) + int64(s%uint64(span)))
	}
	return out
}
