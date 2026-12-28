package subtleext

import (
	"bytes"
	"testing"
)

func TestScalarZeroAndMaskOps(t *testing.T) {
	if IsZeroU8(0) != 1 || IsZeroU8(1) != 0 || IsZeroU8(0x80) != 0 {
		t.Fatal("IsZeroU8 mismatch")
	}
	if IsNonZeroU32(0) != 0 || IsNonZeroU32(0x80000000) != 1 {
		t.Fatal("IsNonZeroU32 mismatch")
	}
	if IsNonZeroU64(0) != 0 || IsNonZeroU64(1<<63) != 1 {
		t.Fatal("IsNonZeroU64 mismatch")
	}
}

func TestScalarSelectMasks(t *testing.T) {
	if SelectMaskU8(0) != 0 || SelectMaskU8(5) != 0xFF {
		t.Fatal("SelectMaskU8 mismatch")
	}
	if SelectMaskU16(0) != 0 || SelectMaskU16(3) != 0xFFFF {
		t.Fatal("SelectMaskU16 mismatch")
	}
	if SelectMaskU32(0) != 0 || SelectMaskU32(7) != 0xFFFFFFFF {
		t.Fatal("SelectMaskU32 mismatch")
	}
}

func TestScalarSelectAndSignConv(t *testing.T) {
	if SelectI16(0, -10, 20) != 20 || SelectI16(1, -10, 20) != -10 {
		t.Fatal("SelectI16 mismatch")
	}
	if SelectI32(0, -100, 200) != 200 || SelectI32(2, -100, 200) != -100 {
		t.Fatal("SelectI32 mismatch")
	}
	if ToI16(0x7FFF) != 32767 || ToI16(0x8000) != -32768 {
		t.Fatal("ToI16 mismatch")
	}
	if ToI8(0x7F) != 127 || ToI8(0x80) != -128 {
		t.Fatal("ToI8 mismatch")
	}
}

func TestCTArrayOps(t *testing.T) {
	var a32, b32 [32]byte
	for i := range 32 {
		a32[i] = byte(i + 1)
		b32[i] = byte(0xF0 - i)
	}
	dst32 := a32
	Copy32(0, &dst32, &b32)
	if Equal32(&dst32, &a32) != 1 || Equal32(&dst32, &b32) != 0 {
		t.Fatal("Copy32(0) / Equal32 mismatch")
	}
	Copy32(1, &dst32, &b32)
	if Equal32(&dst32, &b32) != 1 {
		t.Fatal("Copy32(1) mismatch")
	}
}

func TestCT56AndSliceOps(t *testing.T) {
	var a56, b56, z56 [56]byte
	a56[0], b56[55] = 0xAA, 0x55
	dst56 := a56
	Copy56(0, &dst56, &b56)
	if Equal56(&dst56, &a56) != 1 || IsZero56(&dst56) != 0 || IsZero56(&z56) != 1 {
		t.Fatal("Copy56 / Equal56 / IsZero56 mismatch")
	}
	Copy56(1, &dst56, &b56)
	if Equal56(&dst56, &b56) != 1 {
		t.Fatal("Copy56(1) mismatch")
	}
	ds := []byte{1, 2, 3, 4}
	ss := []byte{9, 8}
	CopySlice(1, ds, ss)
	if !bytes.Equal(ds, []byte{9, 8, 3, 4}) || EqualBytes(ds[:2], ss) != 1 || EqualBytes(ds, ss) != 0 {
		t.Fatalf("CopySlice / EqualBytes mismatch: %v", ds)
	}
}

func TestZeroizeAndDeclassify(t *testing.T) {
	b := []byte{1, 2, 3}
	ClearBytes(b)
	var a32 [32]byte
	a32[0] = 7
	Clear32(&a32)
	var a56 [56]byte
	a56[55] = 9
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
	s32 := [][32]byte{{1}}
	Clear32Slice(s32)
	nonzero := int(b[0]) | int(a32[0]) | int(a56[55]) | int(u64[0]) | int(i8[0]) |
		int(i16[0]) | int(u16[0]) | int(u32[0]) | int(s32[0][0])
	if nonzero != 0 {
		t.Fatal("Clear* failed to zeroize")
	}
	if !DeclassifyBool(true, "test") || DeclassifyBool(false, "test") {
		t.Fatal("DeclassifyBool mismatch")
	}
}
