package mldsa

// Layer 1 Gobra-subset FIPS 204 bit-packing helpers (classic loops, zero clear() builtins, zero BCE).

const (
	polyT1Bytes = 320
	polyT0Bytes = 416
)

type poly = [256]int32

// nopanic:allow-internal-bce
func packT1(dst []byte, a *poly) {
	if len(dst) < polyT1Bytes {
		panic("mldsa: short packT1 buffer")
	}
	for i := 0; i < 64; {
		c0, c1, c2, c3 := uint32(a[4*i]), uint32(a[4*i+1]), uint32(a[4*i+2]), uint32(a[4*i+3]) //nolint:gosec // 10-bit unsigned t1
		off := 5 * i
		dst[off] = byte(c0 & 0xFF)
		dst[off+1] = byte(((c0 >> 8) | (c1 << 2)) & 0xFF)
		dst[off+2] = byte(((c1 >> 6) | (c2 << 4)) & 0xFF)
		dst[off+3] = byte(((c2 >> 4) | (c3 << 6)) & 0xFF)
		dst[off+4] = byte((c3 >> 2) & 0xFF)
		i++
	}
}

// nopanic:allow-internal-bce
func unpackT1(dst *poly, src []byte) {
	if len(src) < polyT1Bytes {
		panic("mldsa: short unpackT1 buffer")
	}
	for i := 0; i < 64; {
		off := 5 * i
		b0, b1, b2, b3, b4 := uint32(src[off]), uint32(src[off+1]), uint32(src[off+2]), uint32(src[off+3]), uint32(src[off+4])
		dst[4*i] = int32((b0 | (b1 << 8)) & 0x3FF)
		dst[4*i+1] = int32(((b1 >> 2) | (b2 << 6)) & 0x3FF)
		dst[4*i+2] = int32(((b2 >> 4) | (b3 << 4)) & 0x3FF)
		dst[4*i+3] = int32(((b3 >> 6) | (b4 << 2)) & 0x3FF)
		i++
	}
}

// nopanic:allow-internal-bce
func packT0(dst []byte, a *poly) {
	if len(dst) < polyT0Bytes {
		panic("mldsa: short packT0 buffer")
	}
	const half int32 = 1 << 12
	for i := 0; i < 32; {
		var t [8]uint32
		for j := 0; j < 8; {
			t[j] = uint32(half - a[8*i+j]) //nolint:gosec // t0 in (-2^12, 2^12] => half-t0 in [0, 2^13-1]
			j++
		}
		pack13Block(dst[13*i:13*i+13], &t)
		i++
	}
}

// nopanic:allow-internal-bce
func pack13Block(dst []byte, t *[8]uint32) {
	if len(dst) < 13 {
		panic("mldsa: short pack13Block buffer")
	}
	dst[0] = byte(t[0] & 0xFF)
	dst[1] = byte(((t[0] >> 8) | (t[1] << 5)) & 0xFF)
	dst[2] = byte((t[1] >> 3) & 0xFF)
	dst[3] = byte(((t[1] >> 11) | (t[2] << 2)) & 0xFF)
	dst[4] = byte(((t[2] >> 6) | (t[3] << 7)) & 0xFF)
	dst[5] = byte((t[3] >> 1) & 0xFF)
	dst[6] = byte(((t[3] >> 9) | (t[4] << 4)) & 0xFF)
	dst[7] = byte((t[4] >> 4) & 0xFF)
	dst[8] = byte(((t[4] >> 12) | (t[5] << 1)) & 0xFF)
	dst[9] = byte(((t[5] >> 7) | (t[6] << 6)) & 0xFF)
	dst[10] = byte((t[6] >> 2) & 0xFF)
	dst[11] = byte(((t[6] >> 10) | (t[7] << 3)) & 0xFF)
	dst[12] = byte((t[7] >> 5) & 0xFF)
}

// nopanic:allow-internal-bce
func unpackT0(dst *poly, src []byte) {
	if len(src) < polyT0Bytes {
		panic("mldsa: short unpackT0 buffer")
	}
	const half int32 = 1 << 12
	for i := 0; i < 32; {
		var t [8]uint32
		unpack13Block(&t, src[13*i:13*i+13])
		for j := 0; j < 8; {
			dst[8*i+j] = half - int32(t[j]) //nolint:gosec // 13-bit value
			j++
		}
		i++
	}
}

// nopanic:allow-internal-bce
func unpack13Block(t *[8]uint32, b []byte) {
	if len(b) < 13 {
		panic("mldsa: short unpack13Block buffer")
	}
	t[0] = (uint32(b[0]) | uint32(b[1])<<8) & 0x1FFF
	t[1] = ((uint32(b[1]) >> 5) | uint32(b[2])<<3 | uint32(b[3])<<11) & 0x1FFF
	t[2] = ((uint32(b[3]) >> 2) | uint32(b[4])<<6) & 0x1FFF
	t[3] = ((uint32(b[4]) >> 7) | uint32(b[5])<<1 | uint32(b[6])<<9) & 0x1FFF
	t[4] = ((uint32(b[6]) >> 4) | uint32(b[7])<<4 | uint32(b[8])<<12) & 0x1FFF
	t[5] = ((uint32(b[8]) >> 1) | uint32(b[9])<<7) & 0x1FFF
	t[6] = ((uint32(b[9]) >> 6) | uint32(b[10])<<2 | uint32(b[11])<<10) & 0x1FFF
	t[7] = ((uint32(b[11]) >> 3) | uint32(b[12])<<5) & 0x1FFF
}

// nopanic:allow-internal-bce
func packEta(dst []byte, a *poly, eta int32) {
	if eta == 4 {
		if len(dst) < 128 {
			panic("mldsa: short packEta4 buffer")
		}
		for i := 0; i < 128; {
			t0 := byte(eta - a[2*i])   //nolint:gosec // [0, 8]
			t1 := byte(eta - a[2*i+1]) //nolint:gosec // [0, 8]
			dst[i] = t0 | (t1 << 4)
			i++
		}
		return
	}
	if len(dst) < 96 {
		panic("mldsa: short packEta2 buffer")
	}
	for i := 0; i < 32; {
		var t [8]byte
		for j := 0; j < 8; {
			t[j] = byte(eta - a[8*i+j]) //nolint:gosec // [0, 4]
			j++
		}
		off := 3 * i
		dst[off] = t[0] | (t[1] << 3) | (t[2] << 6)
		dst[off+1] = (t[2] >> 2) | (t[3] << 1) | (t[4] << 4) | (t[5] << 7)
		dst[off+2] = (t[5] >> 1) | (t[6] << 2) | (t[7] << 5)
		i++
	}
}

func unpackEta(dst *poly, src []byte, eta int32) bool {
	if eta == 4 {
		return unpackEta4(dst, src)
	}
	return unpackEta2(dst, src)
}

func unpackEta4(dst *poly, src []byte) bool {
	if len(src) < 128 {
		return false
	}
	for i := 0; i < 128; {
		b := src[i]
		t0, t1 := int32(b&0x0F), int32(b>>4)
		if t0 > 8 || t1 > 8 {
			return false
		}
		dst[2*i] = 4 - t0
		dst[2*i+1] = 4 - t1
		i++
	}
	return true
}

func unpackEta2(dst *poly, src []byte) bool {
	if len(src) < 96 {
		return false
	}
	for i := 0; i < 32; {
		b := src[3*i : 3*i+3]
		t := [8]int32{
			int32(b[0] & 7),
			int32((b[0] >> 3) & 7),
			int32(((b[0] >> 6) | (b[1] << 2)) & 7),
			int32((b[1] >> 1) & 7),
			int32((b[1] >> 4) & 7),
			int32(((b[1] >> 7) | (b[2] << 1)) & 7),
			int32((b[2] >> 2) & 7),
			int32((b[2] >> 5) & 7),
		}
		for j := 0; j < 8; {
			if t[j] > 4 {
				return false
			}
			dst[8*i+j] = 2 - t[j]
			j++
		}
		i++
	}
	return true
}

func packZ(dst []byte, a *poly, gamma1 int32) {
	if gamma1 == 1<<17 {
		packZ18(dst, a)
		return
	}
	packZ20(dst, a)
}

// nopanic:allow-internal-bce
func packZ18(dst []byte, a *poly) {
	if len(dst) < 576 {
		panic("mldsa: short packZ18 buffer")
	}
	const g1 int32 = 1 << 17
	for i := 0; i < 64; {
		t0 := uint32(g1 - a[4*i])   //nolint:gosec // 18-bit unsigned
		t1 := uint32(g1 - a[4*i+1]) //nolint:gosec // 18-bit unsigned
		t2 := uint32(g1 - a[4*i+2]) //nolint:gosec // 18-bit unsigned
		t3 := uint32(g1 - a[4*i+3]) //nolint:gosec // 18-bit unsigned
		off := 9 * i
		dst[off] = byte(t0 & 0xFF)
		dst[off+1] = byte((t0 >> 8) & 0xFF)
		dst[off+2] = byte(((t0 >> 16) | (t1 << 2)) & 0xFF)
		dst[off+3] = byte((t1 >> 6) & 0xFF)
		dst[off+4] = byte(((t1 >> 14) | (t2 << 4)) & 0xFF)
		dst[off+5] = byte((t2 >> 4) & 0xFF)
		dst[off+6] = byte(((t2 >> 12) | (t3 << 6)) & 0xFF)
		dst[off+7] = byte((t3 >> 2) & 0xFF)
		dst[off+8] = byte((t3 >> 10) & 0xFF)
		i++
	}
}

// nopanic:allow-internal-bce
func packZ20(dst []byte, a *poly) {
	if len(dst) < 640 {
		panic("mldsa: short packZ20 buffer")
	}
	const g1 int32 = 1 << 19
	for i := 0; i < 128; {
		t0 := uint32(g1 - a[2*i])   //nolint:gosec // 20-bit unsigned
		t1 := uint32(g1 - a[2*i+1]) //nolint:gosec // 20-bit unsigned
		off := 5 * i
		dst[off] = byte(t0 & 0xFF)
		dst[off+1] = byte((t0 >> 8) & 0xFF)
		dst[off+2] = byte(((t0 >> 16) | (t1 << 4)) & 0xFF)
		dst[off+3] = byte((t1 >> 4) & 0xFF)
		dst[off+4] = byte((t1 >> 12) & 0xFF)
		i++
	}
}

func unpackZ(dst *poly, src []byte, gamma1 int32) {
	if gamma1 == 1<<17 {
		unpackZ18(dst, src)
		return
	}
	unpackZ20(dst, src)
}

// nopanic:allow-internal-bce
func unpackZ18(dst *poly, src []byte) {
	if len(src) < 576 {
		panic("mldsa: short unpackZ18 buffer")
	}
	const g1 int32 = 1 << 17
	for i := 0; i < 64; {
		b := src[9*i : 9*i+9]
		t0 := (uint32(b[0]) | uint32(b[1])<<8 | uint32(b[2])<<16) & 0x3FFFF
		t1 := ((uint32(b[2]) >> 2) | uint32(b[3])<<6 | uint32(b[4])<<14) & 0x3FFFF
		t2 := ((uint32(b[4]) >> 4) | uint32(b[5])<<4 | uint32(b[6])<<12) & 0x3FFFF
		t3 := ((uint32(b[6]) >> 6) | uint32(b[7])<<2 | uint32(b[8])<<10) & 0x3FFFF
		dst[4*i] = g1 - int32(t0)
		dst[4*i+1] = g1 - int32(t1)
		dst[4*i+2] = g1 - int32(t2)
		dst[4*i+3] = g1 - int32(t3)
		i++
	}
}

// nopanic:allow-internal-bce
func unpackZ20(dst *poly, src []byte) {
	if len(src) < 640 {
		panic("mldsa: short unpackZ20 buffer")
	}
	const g1 int32 = 1 << 19
	for i := 0; i < 128; {
		b := src[5*i : 5*i+5]
		t0 := (uint32(b[0]) | uint32(b[1])<<8 | uint32(b[2])<<16) & 0xFFFFF
		t1 := ((uint32(b[2]) >> 4) | uint32(b[3])<<4 | uint32(b[4])<<12) & 0xFFFFF
		dst[2*i] = g1 - int32(t0)
		dst[2*i+1] = g1 - int32(t1)
		i++
	}
}

// nopanic:allow-internal-bce
func packW1(dst []byte, a *[256]uint32, gamma2 int32) {
	if gamma2 == 95232 {
		if len(dst) < 192 {
			panic("mldsa: short packW1 buffer")
		}
		for i := 0; i < 64; {
			c0, c1, c2, c3 := byte(a[4*i]&0x3F), byte(a[4*i+1]&0x3F), byte(a[4*i+2]&0x3F), byte(a[4*i+3]&0x3F)
			off := 3 * i
			dst[off] = c0 | (c1 << 6)
			dst[off+1] = (c1 >> 2) | (c2 << 4)
			dst[off+2] = (c2 >> 4) | (c3 << 2)
			i++
		}
		return
	}
	if len(dst) < 128 {
		panic("mldsa: short packW1 buffer")
	}
	for i := 0; i < 128; {
		dst[i] = byte(a[2*i]&0x0F) | (byte(a[2*i+1]&0x0F) << 4)
		i++
	}
}

func validHintBounds(k, omega, bufLen int) bool {
	return k >= 0 && k <= maxK && omega >= 0 && omega <= 128 && bufLen >= omega+k
}

func packPolyHints(dst []byte, h *[256]uint8, idx, omega int) int {
	for j := 0; j < 256; {
		if h[j] != 0 && idx >= 0 && idx < omega && idx < len(dst) {
			dst[idx] = byte(j)
			idx++
		}
		j++
	}
	return idx
}

// nopanic:allow-internal-bce
func packHints(dst []byte, h *[maxK][256]uint8, k, omega int) {
	if !validHintBounds(k, omega, len(dst)) || omega > len(dst) {
		panic("mldsa: invalid packHints bounds")
	}
	for i := 0; i < omega+k && i < len(dst); {
		dst[i] = 0
		i++
	}
	tail := dst[omega:]
	idx := 0
	for i := 0; i < k && i < len(tail) && i < maxK; {
		idx = packPolyHints(dst, &h[i], idx, omega)
		tail[i] = byte(idx) //nolint:gosec // idx <= omega <= 128
		i++
	}
}

func unpackPolyHintStep(dst *[256]uint8, src []byte, span [3]uint16) bool {
	idx, end, omega := int(span[0]), int(span[1]), int(span[2])
	if idx < 0 || end < idx || end > omega || end > len(src) {
		return false
	}
	return unpackPolyHintSlice(dst, src[idx:end])
}

// unpackHints strictly enforces FIPS 204 Algorithm 21: monotonic counts <= omega,
// strictly increasing indices per polynomial, and zero trailing padding bytes.
func unpackHints(h *[maxK][256]uint8, src []byte, k, omega int) bool {
	if !validHintBounds(k, omega, len(src)) || len(src) != omega+k {
		return false
	}
	tail := sliceRange(src, omega, len(src))
	idx := 0
	for i := 0; i < k && i < len(tail) && i < maxK; {
		end := int(tail[i])
		if !unpackPolyHintStep(&h[i], src, [3]uint16{uint16(idx), uint16(end), uint16(omega)}) { //nolint:gosec // <= 255
			return false
		}
		idx = end
		i++
	}
	return idx >= 0 && idx <= omega && allZeroBytes(sliceRange(src, idx, omega))
}

func unpackPolyHintSlice(dst *[256]uint8, indices []byte) bool {
	for j := 0; j < len(indices); {
		pos := indices[j]
		if j > 0 && pos <= indices[j-1] {
			return false
		}
		dst[pos] = 1
		j++
	}
	return true
}

func allZeroBytes(b []byte) bool {
	for i := 0; i < len(b); {
		if b[i] != 0 {
			return false
		}
		i++
	}
	return true
}
