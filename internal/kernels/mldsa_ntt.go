package kernels

// MLDSAQ is the FIPS 204 ML-DSA prime modulus.
const MLDSAQ int32 = 8380417

var mldsaZetas = [256]int32{
	0, 25847, -2608894, -518909, 237124, -777960, -876248, 466468,
	1826347, 2353451, -359251, -2091905, 3119733, -2884855, 3111497, 2680103,
	2725464, 1024112, -1079900, 3585928, -549488, -1119584, 2619752, -2108549,
	-2118186, -3859737, -1399561, -3277672, 1757237, -19422, 4010497, 280005,
	2706023, 95776, 3077325, 3530437, -1661693, -3592148, -2537516, 3915439,
	-3861115, -3043716, 3574422, -2867647, 3539968, -300467, 2348700, -539299,
	-1699267, -1643818, 3505694, -3821735, 3507263, -2140649, -1600420, 3699596,
	811944, 531354, 954230, 3881043, 3900724, -2556880, 2071892, -2797779,
	-3930395, -1528703, -3677745, -3041255, -1452451, 3475950, 2176455, -1585221,
	-1257611, 1939314, -4083598, -1000202, -3190144, -3157330, -3632928, 126922,
	3412210, -983419, 2147896, 2715295, -2967645, -3693493, -411027, -2477047,
	-671102, -1228525, -22981, -1308169, -381987, 1349076, 1852771, -1430430,
	-3343383, 264944, 508951, 3097992, 44288, -1100098, 904516, 3958618,
	-3724342, -8578, 1653064, -3249728, 2389356, -210977, 759969, -1316856,
	189548, -3553272, 3159746, -1851402, -2409325, -177440, 1315589, 1341330,
	1285669, -1584928, -812732, -1439742, -3019102, -3881060, -3628969, 3839961,
	2091667, 3407706, 2316500, 3817976, -3342478, 2244091, -2446433, -3562462,
	266997, 2434439, -1235728, 3513181, -3520352, -3759364, -1197226, -3193378,
	900702, 1859098, 909542, 819034, 495491, -1613174, -43260, -522500,
	-655327, -3122442, 2031748, 3207046, -3556995, -525098, -768622, -3595838,
	342297, 286988, -2437823, 4108315, 3437287, -3342277, 1735879, 203044,
	2842341, 2691481, -2590150, 1265009, 4055324, 1247620, 2486353, 1595974,
	-3767016, 1250494, 2635921, -3548272, -2994039, 1869119, 1903435, -1050970,
	-1333058, 1237275, -3318210, -1430225, -451100, 1312455, 3306115, -1962642,
	-1279661, 1917081, -2546312, -1374803, 1500165, 777191, 2235880, 3406031,
	-542412, -2831860, -1671176, -1846953, -2584293, -3724270, 594136, -3776993,
	-2013608, 2432395, 2454455, -164721, 1957272, 3369112, 185531, -1207385,
	-3183426, 162844, 1616392, 3014001, 810149, 1652634, -3694233, -1799107,
	-3038916, 3523897, 3866901, 269760, 2213111, -975884, 1717735, 472078,
	-426683, 1723600, -1803090, 1910376, -1667432, -1104333, -260646, -3833893,
	-2939036, -2235985, -420899, -2286327, 183443, -976891, 1612842, -3545687,
	-554416, 3919660, -48306, -1362209, 3937738, 1400424, -846154, 1976782,
}

//ct:strict
//go:noinline
func mldsaNTTLayer128(f *[256]int32) {
	z := int64(mldsaZetas[1])
	for j := range 128 { // ct:public-loop
		t := MLDSAMontgomeryReduce(z * int64(f[j+128]))
		f[j+128] = f[j] - t
		f[j] += t
	}
}

//ct:strict
//go:noinline
func mldsaNTTLayer64(f *[256]int32) {
	for b := range 2 { // ct:public-loop
		z := int64(mldsaZetas[(2+b)&255])
		base := b * 128
		for j := range 64 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 64) & 255
			t := MLDSAMontgomeryReduce(z * int64(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mldsaNTTLayer32(f *[256]int32) {
	for b := range 4 { // ct:public-loop
		z := int64(mldsaZetas[(4+b)&255])
		base := b * 64
		for j := range 32 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 32) & 255
			t := MLDSAMontgomeryReduce(z * int64(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mldsaNTTLayer16(f *[256]int32) {
	for b := range 8 { // ct:public-loop
		z := int64(mldsaZetas[(8+b)&255])
		base := b * 32
		for j := range 16 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 16) & 255
			t := MLDSAMontgomeryReduce(z * int64(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mldsaNTTLayer8(f *[256]int32) {
	for b := range 16 { // ct:public-loop
		z := int64(mldsaZetas[(16+b)&255])
		base := b * 16
		for j := range 8 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 8) & 255
			t := MLDSAMontgomeryReduce(z * int64(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mldsaNTTLayer4(f *[256]int32) {
	for b := range 32 { // ct:public-loop
		z := int64(mldsaZetas[(32+b)&255])
		base := b * 8
		for j := range 4 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 4) & 255
			t := MLDSAMontgomeryReduce(z * int64(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mldsaNTTLayer2(f *[256]int32) {
	for b := range 64 { // ct:public-loop
		z := int64(mldsaZetas[(64+b)&255])
		base := b * 4
		for j := range 2 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 2) & 255
			t := MLDSAMontgomeryReduce(z * int64(f[i1]))
			f[i1] = f[i0] - t
			f[i0] += t
		}
	}
}

//ct:strict
//go:noinline
func mldsaNTTLayer1(f *[256]int32) {
	for b := range 128 { // ct:public-loop
		z := int64(mldsaZetas[(128+b)&255])
		i0 := (2 * b) & 255
		i1 := (2*b + 1) & 255
		t := MLDSAMontgomeryReduce(z * int64(f[i1]))
		f[i1] = f[i0] - t
		f[i0] += t
	}
}

// MLDSANTT computes the in-place FIPS 204 forward NTT.
//
//ct:strict
//go:noinline
func MLDSANTT(f *[256]int32) {
	mldsaNTTArch(f)
}

//ct:strict
//go:noinline
func mldsaNTTPureGo(f *[256]int32) {
	mldsaNTTLayer128(f)
	mldsaNTTLayer64(f)
	mldsaNTTLayer32(f)
	mldsaNTTLayer16(f)
	mldsaNTTLayer8(f)
	mldsaNTTLayer4(f)
	mldsaNTTLayer2(f)
	mldsaNTTLayer1(f)
}

//ct:strict
//go:noinline
func mldsaINTTLayer1(f *[256]int32) {
	for b := range 128 { // ct:public-loop
		z := -int64(mldsaZetas[(255-b)&255])
		i0 := (2 * b) & 255
		i1 := (2*b + 1) & 255
		t := f[i0]
		f[i0] = t + f[i1]
		f[i1] = MLDSAMontgomeryReduce(z * int64(t-f[i1]))
	}
}

//ct:strict
//go:noinline
func mldsaINTTLayer2(f *[256]int32) {
	for b := range 64 { // ct:public-loop
		z := -int64(mldsaZetas[(127-b)&255])
		base := b * 4
		for j := range 2 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 2) & 255
			t := f[i0]
			f[i0] = t + f[i1]
			f[i1] = MLDSAMontgomeryReduce(z * int64(t-f[i1]))
		}
	}
}

//ct:strict
//go:noinline
func mldsaINTTLayer4(f *[256]int32) {
	for b := range 32 { // ct:public-loop
		z := -int64(mldsaZetas[(63-b)&255])
		base := b * 8
		for j := range 4 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 4) & 255
			t := f[i0]
			f[i0] = t + f[i1]
			f[i1] = MLDSAMontgomeryReduce(z * int64(t-f[i1]))
		}
	}
}

//ct:strict
//go:noinline
func mldsaINTTLayer8(f *[256]int32) {
	for b := range 16 { // ct:public-loop
		z := -int64(mldsaZetas[(31-b)&255])
		base := b * 16
		for j := range 8 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 8) & 255
			t := f[i0]
			f[i0] = t + f[i1]
			f[i1] = MLDSAMontgomeryReduce(z * int64(t-f[i1]))
		}
	}
}

//ct:strict
//go:noinline
func mldsaINTTLayer16(f *[256]int32) {
	for b := range 8 { // ct:public-loop
		z := -int64(mldsaZetas[(15-b)&255])
		base := b * 32
		for j := range 16 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 16) & 255
			t := f[i0]
			f[i0] = t + f[i1]
			f[i1] = MLDSAMontgomeryReduce(z * int64(t-f[i1]))
		}
	}
}

//ct:strict
//go:noinline
func mldsaINTTLayer32(f *[256]int32) {
	for b := range 4 { // ct:public-loop
		z := -int64(mldsaZetas[(7-b)&255])
		base := b * 64
		for j := range 32 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 32) & 255
			t := f[i0]
			f[i0] = t + f[i1]
			f[i1] = MLDSAMontgomeryReduce(z * int64(t-f[i1]))
		}
	}
}

//ct:strict
//go:noinline
func mldsaINTTLayer64(f *[256]int32) {
	for b := range 2 { // ct:public-loop
		z := -int64(mldsaZetas[(3-b)&255])
		base := b * 128
		for j := range 64 { // ct:public-loop
			i0 := (base + j) & 255
			i1 := (base + j + 64) & 255
			t := f[i0]
			f[i0] = t + f[i1]
			f[i1] = MLDSAMontgomeryReduce(z * int64(t-f[i1]))
		}
	}
}

//ct:strict
//go:noinline
func mldsaINTTLayer128(f *[256]int32) {
	z := -int64(mldsaZetas[1])
	for j := range 128 { // ct:public-loop
		t := f[j]
		f[j] = t + f[j+128]
		f[j+128] = MLDSAMontgomeryReduce(z * int64(t-f[j+128]))
	}
}

// MLDSAINTT computes the in-place FIPS 204 inverse NTT multiplied by the Montgomery factor R (2^32 mod q).
//
// Precondition: |f[i]| <= 6283009 for all i in [0, 256). Callers accumulating multiple
// pointwise Montgomery products must reduce with MLDSAReduce32 before calling MLDSAINTT
// so the 8 unreduced doubling layers remain strictly within int32 (256 * 6283009 < 2^31).
//
//ct:strict
//go:noinline
func MLDSAINTT(f *[256]int32) {
	mldsaINTTArch(f)
}

//ct:strict
//go:noinline
func mldsaINTTPureGo(f *[256]int32) {
	const fMont int64 = 41978 // 256^-1 * 2^64 mod 8380417
	mldsaINTTLayer1(f)
	mldsaINTTLayer2(f)
	mldsaINTTLayer4(f)
	mldsaINTTLayer8(f)
	mldsaINTTLayer16(f)
	mldsaINTTLayer32(f)
	mldsaINTTLayer64(f)
	mldsaINTTLayer128(f)
	for i := range 256 { // ct:public-loop
		f[i] = MLDSAMontgomeryReduce(fMont * int64(f[i]))
	}
}

// MLDSAPointwiseMontAccum sets dst[i] += MLDSAMontgomeryReduce(int64(a[i]) * int64(b[i])).
// Precondition: dst[i] in [-2139095040, 2139095040] and a[i], b[i] in [-75423753, 75423753] (9*q).
// Postcondition: old(dst[i]) - 8380417 < dst[i] < old(dst[i]) + 8380417 with no int32 overflow.
//
//ct:strict
//go:noinline
func MLDSAPointwiseMontAccum(dst, a, b *[256]int32) {
	mldsaPointwiseMontAccumArch(dst, a, b)
}

//ct:strict
//go:noinline
func mldsaPointwiseMontAccumPureGo(dst, a, b *[256]int32) {
	for i := range 256 { // ct:public-loop
		dst[i] += MLDSAMontgomeryReduce(int64(a[i]) * int64(b[i]))
	}
}

// MLDSAPower2Round computes FIPS 204 Power2Round for canonical a in [0, q-1]
// via the pqcgen/pqctv-verified MLDSAPower2RoundPacked kernel.
//
//ct:strict
//go:noinline
func MLDSAPower2Round(a uint32) (a1 uint32, a0 int32) {
	p := MLDSAPower2RoundPacked(a)
	return uint32(p >> 32), int32(uint32(p)) //nolint:gosec // packed (a1, int32(a0))
}

// MLDSADecompose95232 computes FIPS 204 Decompose for gamma2 = (q-1)/88 = 95232 (ML-DSA-44)
// via the pqcgen/pqctv-verified MLDSADecompose95232Packed kernel.
//
//ct:strict
//go:noinline
func MLDSADecompose95232(r uint32) (r1 uint32, r0 int32) {
	p := MLDSADecompose95232Packed(r)
	return uint32(p >> 32), int32(uint32(p)) //nolint:gosec // packed (r1, int32(r0))
}

// MLDSADecompose261888 computes FIPS 204 Decompose for gamma2 = (q-1)/32 = 261888 (ML-DSA-65/87)
// via the pqcgen/pqctv-verified MLDSADecompose261888Packed kernel.
//
//ct:strict
//go:noinline
func MLDSADecompose261888(r uint32) (r1 uint32, r0 int32) {
	p := MLDSADecompose261888Packed(r)
	return uint32(p >> 32), int32(uint32(p)) //nolint:gosec // packed (r1, int32(r0))
}
