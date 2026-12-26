package subtleext

import "testing"

func TestSelectMasks(t *testing.T) {
	for _, tc := range []struct {
		in   uint8
		want uint8
	}{{0, 0x00}, {1, 0xFF}, {2, 0xFF}, {255, 0xFF}} {
		if got := SelectMaskU8(tc.in); got != tc.want {
			t.Fatalf("SelectMaskU8(%d) = %#x, want %#x", tc.in, got, tc.want)
		}
	}
	for _, tc := range []struct {
		in   uint32
		want uint32
	}{{0, 0}, {1, 0xFFFFFFFF}, {42, 0xFFFFFFFF}} {
		if got := SelectMaskU32(tc.in); got != tc.want {
			t.Fatalf("SelectMaskU32(%d) = %#x, want %#x", tc.in, got, tc.want)
		}
	}
}

func TestSelectInts(t *testing.T) {
	if SelectI16(0, -1234, 5678) != 5678 || SelectI16(1, -1234, 5678) != -1234 || SelectI16(7, -1234, 5678) != -1234 {
		t.Fatal("SelectI16 failed")
	}
	if SelectI32(0, -999999, 777777) != 777777 || SelectI32(1, -999999, 777777) != -999999 || SelectI32(99, -999999, 777777) != -999999 {
		t.Fatal("SelectI32 failed")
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
}

func TestClearAndDeclassify(t *testing.T) {
	buf := []byte{1, 2, 3, 4}
	ClearBytes(buf)
	for i, v := range buf {
		if v != 0 {
			t.Fatalf("ClearBytes left buf[%d]=%d", i, v)
		}
	}
	dst32 := [32]byte{1, 2, 3}
	Clear32(&dst32)
	for i, v := range dst32 {
		if v != 0 {
			t.Fatalf("Clear32 left dst32[%d]=%d", i, v)
		}
	}
	if !DeclassifyBool(true, "test") || DeclassifyBool(false, "test") {
		t.Fatal("DeclassifyBool mismatch")
	}
}

func TestIsZeroU8Exhaustive(t *testing.T) {
	for i := range 256 {
		want := uint8(0)
		if i == 0 {
			want = 1
		}
		if got := IsZeroU8(uint8(i)); got != want {
			t.Fatalf("IsZeroU8(%d) = %d, want %d", i, got, want)
		}
	}
}

func TestIsNonZeroU32(t *testing.T) {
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
}
