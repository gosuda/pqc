package kernels

// MLKEMQ is the FIPS 203 ML-KEM prime modulus.
const MLKEMQ int16 = 3329

var mlkemZetas = [128]int16{
	-1044, -758, -359, -1517, 1493, 1422, 287, 202,
	-171, 622, 1577, 182, 962, -1202, -1474, 1468,
	573, -1325, 264, 383, -829, 1458, -1602, -130,
	-681, 1017, 732, 608, -1542, 411, -205, -1571,
	1223, 652, -552, 1015, -1293, 1491, -282, -1544,
	516, -8, -320, -666, -1618, -1162, 126, 1469,
	-853, -90, -271, 830, 107, -1421, -247, -951,
	-398, 961, -1508, -725, 448, -1065, 677, -1275,
	-1103, 430, 555, 843, -1251, 871, 1550, 105,
	422, 587, 177, -235, -291, -460, 1574, 1653,
	-246, 778, 1159, -147, -777, 1483, -602, 1119,
	-1590, 644, -872, 349, 418, 329, -156, -75,
	817, 1097, 603, 610, 1322, -1285, -1465, 384,
	-1215, -136, 1218, -1335, -874, 220, -1187, -1659,
	-1185, -1530, -1278, 794, -1510, -854, -870, 478,
	-108, -308, 996, 991, 958, -1460, 1522, 1628,
}

//ct:strict
//go:noinline
func mlkemNTTLayer128(f *[256]int16) {
	z := int32(mlkemZetas[1])
	for j := range 128 { // ct:public-loop
		t := MontgomeryReduce(z * int32(f[j+128]))
		f[j+128] = f[j] - t
		f[j] += t
	}
}

//ct:strict
//go:noinline
func mlkemNTTLayer64(f *[256]int16) {
	for b := range 2 { // ct:public-loop
		z := int32(mlkemZetas[(2+b)&127])
		base := b * 128
		for j := range 64 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 64) & 255
			t := MontgomeryReduce(z * int32(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mlkemNTTLayer32(f *[256]int16) {
	for b := range 4 { // ct:public-loop
		z := int32(mlkemZetas[(4+b)&127])
		base := b * 64
		for j := range 32 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 32) & 255
			t := MontgomeryReduce(z * int32(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mlkemNTTLayer16(f *[256]int16) {
	for b := range 8 { // ct:public-loop
		z := int32(mlkemZetas[(8+b)&127])
		base := b * 32
		for j := range 16 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 16) & 255
			t := MontgomeryReduce(z * int32(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mlkemNTTLayer8(f *[256]int16) {
	for b := range 16 { // ct:public-loop
		z := int32(mlkemZetas[(16+b)&127])
		base := b * 16
		for j := range 8 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 8) & 255
			t := MontgomeryReduce(z * int32(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mlkemNTTLayer4(f *[256]int16) {
	for b := range 32 { // ct:public-loop
		z := int32(mlkemZetas[(32+b)&127])
		base := b * 8
		for j := range 4 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 4) & 255
			t := MontgomeryReduce(z * int32(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mlkemNTTLayer2(f *[256]int16) {
	for b := range 64 { // ct:public-loop
		z := int32(mlkemZetas[(64+b)&127])
		base := b * 4
		for j := range 2 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 2) & 255
			t := MontgomeryReduce(z * int32(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

// MLKEMNTT computes the in-place FIPS 203 forward NTT with final Barrett reduction.
//
//ct:strict
//go:noinline
func MLKEMNTT(f *[256]int16) {
	mlkemNTTArch(f)
}

//ct:strict
//go:noinline
func mlkemNTTPureGo(f *[256]int16) {
	mlkemNTTLayer128(f)
	mlkemNTTLayer64(f)
	mlkemNTTLayer32(f)
	mlkemNTTLayer16(f)
	mlkemNTTLayer8(f)
	mlkemNTTLayer4(f)
	mlkemNTTLayer2(f)
	for i := range 256 { // ct:public-loop
		f[i] = BarrettReduce(f[i])
	}
}

//ct:strict
//go:noinline
func mlkemINTTLayer2(f *[256]int16) {
	for b := range 64 { // ct:public-loop
		z := int32(mlkemZetas[(127-b)&127])
		base := b * 4
		for j := range 2 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 2) & 255
			t := f[i0]
			f[i0] = BarrettReduce(t + f[i1])
			f[i1] = MontgomeryReduce(z * (int32(f[i1]) - int32(t)))
		}
	}
}

//ct:strict
//go:noinline
func mlkemINTTLayer4(f *[256]int16) {
	for b := range 32 { // ct:public-loop
		z := int32(mlkemZetas[(63-b)&127])
		base := b * 8
		for j := range 4 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 4) & 255
			t := f[i0]
			f[i0] = BarrettReduce(t + f[i1])
			f[i1] = MontgomeryReduce(z * (int32(f[i1]) - int32(t)))
		}
	}
}

//ct:strict
//go:noinline
func mlkemINTTLayer8(f *[256]int16) {
	for b := range 16 { // ct:public-loop
		z := int32(mlkemZetas[(31-b)&127])
		base := b * 16
		for j := range 8 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 8) & 255
			t := f[i0]
			f[i0] = BarrettReduce(t + f[i1])
			f[i1] = MontgomeryReduce(z * (int32(f[i1]) - int32(t)))
		}
	}
}

//ct:strict
//go:noinline
func mlkemINTTLayer16(f *[256]int16) {
	for b := range 8 { // ct:public-loop
		z := int32(mlkemZetas[(15-b)&127])
		base := b * 32
		for j := range 16 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 16) & 255
			t := f[i0]
			f[i0] = BarrettReduce(t + f[i1])
			f[i1] = MontgomeryReduce(z * (int32(f[i1]) - int32(t)))
		}
	}
}

//ct:strict
//go:noinline
func mlkemINTTLayer32(f *[256]int16) {
	for b := range 4 { // ct:public-loop
		z := int32(mlkemZetas[(7-b)&127])
		base := b * 64
		for j := range 32 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 32) & 255
			t := f[i0]
			f[i0] = BarrettReduce(t + f[i1])
			f[i1] = MontgomeryReduce(z * (int32(f[i1]) - int32(t)))
		}
	}
}

//ct:strict
//go:noinline
func mlkemINTTLayer64(f *[256]int16) {
	for b := range 2 { // ct:public-loop
		z := int32(mlkemZetas[(3-b)&127])
		base := b * 128
		for j := range 64 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 64) & 255
			t := f[i0]
			f[i0] = BarrettReduce(t + f[i1])
			f[i1] = MontgomeryReduce(z * (int32(f[i1]) - int32(t)))
		}
	}
}

//ct:strict
//go:noinline
func mlkemINTTLayer128(f *[256]int16) {
	z := int32(mlkemZetas[1])
	for j := range 128 { // ct:public-loop
		t := f[j]
		f[j] = BarrettReduce(t + f[j+128])
		f[j+128] = MontgomeryReduce(z * (int32(f[j+128]) - int32(t)))
	}
}

// MLKEMINTT computes the in-place FIPS 203 inverse NTT multiplied by the Montgomery factor R (2^16 mod q).
// Precondition: every input coefficient f[i] satisfies -16383 <= f[i] <= 16383, guaranteeing
// overflow-free int16 Gentleman-Sande sums/differences and bit-exact parity across all backends.
//
//ct:strict
//go:noinline
func MLKEMINTT(f *[256]int16) {
	mlkemINTTArch(f)
}

//ct:strict
//go:noinline
func mlkemINTTPureGo(f *[256]int16) {
	const fMont int32 = 1441 // 128^-1 * 2^32 mod 3329
	mlkemINTTLayer2(f)
	mlkemINTTLayer4(f)
	mlkemINTTLayer8(f)
	mlkemINTTLayer16(f)
	mlkemINTTLayer32(f)
	mlkemINTTLayer64(f)
	mlkemINTTLayer128(f)
	for i := range 256 { // ct:public-loop
		f[i] = MontgomeryReduce(fMont * int32(f[i]))
	}
}

// MLKEMBaseMulAccum accumulates the degree-2 NTT multiplication a * b * R^-1 into acc in Z_q[X]/(X^2 - zeta).
// Precondition: -16383 <= acc[i] <= 16383, -4095 <= a[i] <= 4095, and -3328 <= b[i] <= 3328 for all i.
//
//ct:strict
//go:noinline
func MLKEMBaseMulAccum(acc, a, b *[256]int16) {
	mlkemBaseMulAccumArch(acc, a, b)
}

//ct:strict
//go:noinline
func mlkemBaseMulAccumPureGo(acc, a, b *[256]int16) {
	for i := range 64 { // ct:public-loop
		z := int32(mlkemZetas[(64+i)&127])
		j0 := (4 * i) & 255
		j1 := (4*i + 1) & 255
		j2 := (4*i + 2) & 255
		j3 := (4*i + 3) & 255

		r0 := MontgomeryReduce(int32(a[j1]) * int32(b[j1]))
		r0 = MontgomeryReduce(int32(r0) * z)
		r0 += MontgomeryReduce(int32(a[j0]) * int32(b[j0]))
		r1 := MontgomeryReduce(int32(a[j0])*int32(b[j1])) + MontgomeryReduce(int32(a[j1])*int32(b[j0]))
		acc[j0] = BarrettReduce(acc[j0] + r0)
		acc[j1] = BarrettReduce(acc[j1] + r1)

		r2 := MontgomeryReduce(int32(a[j3]) * int32(b[j3]))
		r2 = MontgomeryReduce(int32(r2) * (-z))
		r2 += MontgomeryReduce(int32(a[j2]) * int32(b[j2]))
		r3 := MontgomeryReduce(int32(a[j2])*int32(b[j3])) + MontgomeryReduce(int32(a[j3])*int32(b[j2]))
		acc[j2] = BarrettReduce(acc[j2] + r2)
		acc[j3] = BarrettReduce(acc[j3] + r3)
	}
}

// MLKEMToMont converts every coefficient in f to Montgomery domain (multiplies by 2^16 mod q).
//
//ct:strict
//go:noinline
func MLKEMToMont(f *[256]int16) {
	const r2ModQ int32 = 1353 // 2^32 mod 3329
	for i := range 256 {      // ct:public-loop
		f[i] = MontgomeryReduce(int32(f[i]) * r2ModQ)
	}
}

// MLKEMPolyEncode12 encodes 256 canonical ML-KEM coefficients into 384 bytes (FIPS 203 ByteEncode_12).
//
//ct:strict
//go:noinline
func MLKEMPolyEncode12(dst *[384]byte, a *[256]int16) {
	for i := range 128 { // ct:public-loop
		t0 := MLKEMCanonicalize(a[(2*i)&255])
		t1 := MLKEMCanonicalize(a[(2*i+1)&255])
		packed := MLKEMPack12Pair(t0, t1)
		off := 3 * i
		dst[off] = byte(packed & 0xFF)
		dst[off+1] = byte((packed >> 8) & 0xFF)
		dst[off+2] = byte((packed >> 16) & 0xFF)
	}
}

// MLKEMPolyDecode12 decodes 384 bytes into 256 ML-KEM coefficients (FIPS 203 ByteDecode_12).
// Returns 1 if all 256 decoded 12-bit values are strictly less than 3329, and 0 otherwise, in constant time.
//
//ct:strict
//go:noinline
func MLKEMPolyDecode12(dst *[256]int16, src *[384]byte) uint8 {
	var invalid uint32
	for i := range 128 { // ct:public-loop
		off := 3 * i
		b0 := uint16(src[off])
		b1 := uint16(src[off+1])
		b2 := uint16(src[off+2])
		t0 := b0 | ((b1 & 0x0F) << 8)
		t1 := (b1 >> 4) | (b2 << 4)
		// If t >= 3329 then (3328 - int32(t)) has sign bit 1.
		invalid |= uint32(int32(3328)-int32(t0)) >> 31 //nolint:gosec // constant-time sign-bit extract
		invalid |= uint32(int32(3328)-int32(t1)) >> 31 //nolint:gosec // constant-time sign-bit extract
		dst[(2*i)&255] = int16(t0)                     //nolint:gosec // 12-bit value fits in int16
		dst[(2*i+1)&255] = int16(t1)                   //nolint:gosec // 12-bit value fits in int16
	}
	return uint8((1 ^ (invalid & 1)) & 1)
}
