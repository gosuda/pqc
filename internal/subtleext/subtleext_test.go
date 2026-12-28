package subtleext

import (
	"bytes"
	"testing"
)

func TestIsZeroAndNonZeroExhaustive(t *testing.T) {
	for i := range 256 {
		v := uint8(i)
		wantZero := uint8(0)
		wantNonZero := uint8(1)
		if i == 0 {
			wantZero = 1
			wantNonZero = 0
		}
		if got := IsZeroU8(v); got != wantZero {
			t.Fatalf("IsZeroU8(%d) = %d, want %d", i, got, wantZero)
		}
		if got := IsNonZeroU8(v); got != wantNonZero {
			t.Fatalf("IsNonZeroU8(%d) = %d, want %d", i, got, wantNonZero)
		}
	}
	for _, tc := range []struct {
		in   uint32
		want uint8
	}{
		{0, 0},
		{1, 1},
		{2, 1},
		{0x7FFFFFFF, 1},
		{0x80000000, 1},
		{0xFFFFFFFF, 1},
	} {
		if got := IsNonZeroU32(tc.in); got != tc.want {
			t.Fatalf("IsNonZeroU32(%#x) = %d, want %d", tc.in, got, tc.want)
		}
	}
	for _, tc := range []struct {
		in   uint64
		want uint8
	}{
		{0, 0},
		{1, 1},
		{0x7FFFFFFFFFFFFFFF, 1},
		{1 << 63, 1},
		{^uint64(0), 1},
	} {
		if got := IsNonZeroU64(tc.in); got != tc.want {
			t.Fatalf("IsNonZeroU64(%#x) = %d, want %d", tc.in, got, tc.want)
		}
	}
}

func TestSelectMasks(t *testing.T) {
	for _, tc := range []struct {
		in   uint8
		want uint8
	}{{0, 0x00}, {1, 0xFF}, {2, 0xFF}, {0x80, 0xFF}, {255, 0xFF}} {
		if got := SelectMaskU8(tc.in); got != tc.want {
			t.Fatalf("SelectMaskU8(%d) = %#x, want %#x", tc.in, got, tc.want)
		}
	}
	for _, tc := range []struct {
		in   uint16
		want uint16
	}{{0, 0x0000}, {1, 0xFFFF}, {3, 0xFFFF}, {0x8000, 0xFFFF}, {0xFFFF, 0xFFFF}} {
		if got := SelectMaskU16(tc.in); got != tc.want {
			t.Fatalf("SelectMaskU16(%d) = %#x, want %#x", tc.in, got, tc.want)
		}
	}
	for _, tc := range []struct {
		in   uint32
		want uint32
	}{{0, 0}, {1, 0xFFFFFFFF}, {42, 0xFFFFFFFF}, {0x80000000, 0xFFFFFFFF}, {0xFFFFFFFF, 0xFFFFFFFF}} {
		if got := SelectMaskU32(tc.in); got != tc.want {
			t.Fatalf("SelectMaskU32(%d) = %#x, want %#x", tc.in, got, tc.want)
		}
	}
}

func TestSelectValues(t *testing.T) {
	for _, tc := range []struct {
		cond, a, b, want uint8
	}{
		{0, 0xA5, 0x5A, 0x5A},
		{1, 0xA5, 0x5A, 0xA5},
		{0x80, 0xA5, 0x5A, 0xA5},
	} {
		if got := SelectU8(tc.cond, tc.a, tc.b); got != tc.want {
			t.Fatalf("SelectU8(%d) = %#x, want %#x", tc.cond, got, tc.want)
		}
	}
	for _, tc := range []struct {
		cond, a, b, want uint16
	}{
		{0, 0x1234, 0xABCD, 0xABCD},
		{1, 0x1234, 0xABCD, 0x1234},
		{0x8000, 0x1234, 0xABCD, 0x1234},
	} {
		if got := SelectU16(tc.cond, tc.a, tc.b); got != tc.want {
			t.Fatalf("SelectU16(%d) = %#x, want %#x", tc.cond, got, tc.want)
		}
	}
	for _, tc := range []struct {
		cond       uint16
		a, b, want int16
	}{
		{0, -1234, 5678, 5678},
		{1, -1234, 5678, -1234},
		{7, -1234, 5678, -1234},
	} {
		if got := SelectI16(tc.cond, tc.a, tc.b); got != tc.want {
			t.Fatalf("SelectI16(%d) = %d, want %d", tc.cond, got, tc.want)
		}
	}
	for _, tc := range []struct {
		cond       uint32
		a, b, want int32
	}{
		{0, -999999, 777777, 777777},
		{1, -999999, 777777, -999999},
		{99, -999999, 777777, -999999},
	} {
		if got := SelectI32(tc.cond, tc.a, tc.b); got != tc.want {
			t.Fatalf("SelectI32(%d) = %d, want %d", tc.cond, got, tc.want)
		}
	}
}

func TestEqMask(t *testing.T) {
	for _, tc := range []struct {
		a, b, want uint8
	}{
		{0x42, 0x42, 0xFF},
		{0x00, 0x00, 0xFF},
		{0x42, 0x43, 0x00},
		{0x00, 0x80, 0x00},
	} {
		if got := EqMaskU8(tc.a, tc.b); got != tc.want {
			t.Fatalf("EqMaskU8(%#x, %#x) = %#x, want %#x", tc.a, tc.b, got, tc.want)
		}
	}
	for _, tc := range []struct {
		a, b, want uint16
	}{
		{0xBEEF, 0xBEEF, 0xFFFF},
		{0x0000, 0x0000, 0xFFFF},
		{0xBEEF, 0xCAFE, 0x0000},
		{0x0000, 0x8000, 0x0000},
	} {
		if got := EqMaskU16(tc.a, tc.b); got != tc.want {
			t.Fatalf("EqMaskU16(%#x, %#x) = %#x, want %#x", tc.a, tc.b, got, tc.want)
		}
	}
}

func TestToSignedConversions(t *testing.T) {
	for i := range 256 {
		u := uint8(i)
		want := int8(u)
		if got := ToI8(u); got != want {
			t.Fatalf("ToI8(%#x) = %d, want %d", u, got, want)
		}
	}
	for _, u := range []uint16{0x0000, 0x0001, 0x7FFE, 0x7FFF, 0x8000, 0x8001, 0xFFFE, 0xFFFF} {
		want := int16(u)
		if got := ToI16(u); got != want {
			t.Fatalf("ToI16(%#x) = %d, want %d", u, got, want)
		}
	}
}

func TestCopyAndEqual32(t *testing.T) {
	var dst32, src32 [32]byte
	for i := range src32 {
		dst32[i] = byte(i)
		src32[i] = byte(0xA0 + i)
	}
	orig32 := dst32
	Copy32(0, &dst32, &src32)
	if dst32 != orig32 {
		t.Fatal("Copy32(0) modified dst")
	}
	Copy32(5, &dst32, &src32)
	if dst32 != src32 || Equal32(&dst32, &src32) != 1 {
		t.Fatal("Copy32(non-zero) or Equal32 equal failed")
	}
	dst32[31] ^= 1
	if Equal32(&dst32, &src32) != 0 {
		t.Fatal("Equal32 unequal failed")
	}
}

func TestCopyAndEqual56(t *testing.T) {
	var a56, b56 [56]byte
	if IsZero56(&a56) != 1 {
		t.Fatal("IsZero56 zero failed")
	}
	b56[55] = 0x80
	if IsZero56(&b56) != 0 {
		t.Fatal("IsZero56 non-zero failed")
	}
	Copy56(0, &a56, &b56)
	if IsZero56(&a56) != 1 {
		t.Fatal("Copy56(0) modified dst")
	}
	Copy56(3, &a56, &b56)
	if Equal56(&a56, &b56) != 1 {
		t.Fatal("Copy56/Equal56 failed")
	}
	a56[0] ^= 1
	if Equal56(&a56, &b56) != 0 {
		t.Fatal("Equal56 unequal failed")
	}
}

func TestCopySliceAndEqualBytes(t *testing.T) {
	dst := []byte{1, 2, 3, 4}
	src := []byte{9, 8}
	CopySlice(0, dst, src)
	if !bytes.Equal(dst, []byte{1, 2, 3, 4}) {
		t.Fatalf("CopySlice(0) modified dst: %v", dst)
	}
	CopySlice(1, dst, src)
	if !bytes.Equal(dst, []byte{9, 8, 3, 4}) {
		t.Fatalf("CopySlice(1) shorter src mismatch: %v", dst)
	}
	shortDst := []byte{1, 2}
	longSrc := []byte{7, 6, 5, 4}
	CopySlice(2, shortDst, longSrc)
	if !bytes.Equal(shortDst, []byte{7, 6}) {
		t.Fatalf("CopySlice(2) longer src mismatch: %v", shortDst)
	}
	if EqualBytes(dst[:2], src) != 1 || EqualBytes(nil, nil) != 1 {
		t.Fatal("EqualBytes equal failed")
	}
	if EqualBytes(dst, src) != 0 || EqualBytes([]byte{9, 7}, src) != 0 {
		t.Fatal("EqualBytes unequal or length mismatch failed")
	}
}

func TestClearAndDeclassify(t *testing.T) {
	Clear32(nil)
	Clear56(nil)

	b := []byte{1, 2, 3, 4}
	ClearBytes(b)
	a32 := [32]byte{1, 2, 3}
	Clear32(&a32)
	a56 := [56]byte{0: 4, 55: 9}
	Clear56(&a56)
	u64 := []uint64{1, 2}
	ClearU64(u64)
	i8 := []int8{-1, 2}
	ClearI8(i8)
	i16 := []int16{-3, 4}
	ClearI16(i16)
	u16 := []uint16{5, 6}
	ClearU16(u16)
	u32 := []uint32{7, 8}
	ClearU32(u32)
	i32 := []int32{-9, 10}
	ClearI32(i32)
	s32 := [][32]byte{{1, 2}}
	Clear32Slice(s32)

	nonzero := int(b[0]) | int(b[3]) | int(a32[0]) | int(a56[0]) | int(a56[55]) |
		int(u64[0]) | int(u64[1]) | int(i8[0]) | int(i8[1]) |
		int(i16[0]) | int(i16[1]) | int(u16[0]) | int(u16[1]) |
		int(u32[0]) | int(u32[1]) | int(i32[0]) | int(i32[1]) |
		int(s32[0][0]) | int(s32[0][1])
	if nonzero != 0 {
		t.Fatal("Clear* failed to zeroize all elements")
	}
	if !DeclassifyBool(true, "test") || DeclassifyBool(false, "test") {
		t.Fatal("DeclassifyBool mismatch")
	}
}
