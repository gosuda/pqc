// Package fndsaint implements constant-time, hardware-division-free mod-12289
// integer arithmetic, negacyclic NTT transforms, and signature norm verification
// for FN-DSA (N = 512 and N = 1024).
package fndsaint

import "gosuda.org/pqc/internal/subtleext"

const (
	// barrettMulQ = floor(2^32 / 12289) = 349496.
	// For all u in [0, 2^32 + 6813], q = (u * barrettMulQ) >> 32 satisfies
	// 0 <= u - q*Q < 2*Q, requiring a single conditional subtraction of Q.
	barrettMulQ uint64 = 349496

	// modQOffset = 174749 * 12289 = 2147490461 > 2^31.
	// Adding modQOffset maps every int32 into [6813, 4294974108] without changing mod Q.
	modQOffset int64 = 174749 * Q
)

// condSubQ32 reduces r in [0, 2*Q - 1] to [0, Q - 1] in constant time.
func condSubQ32(r uint32) uint16 {
	d := r - Q
	mask := subtleext.SelectMaskU32(d >> 31)
	return uint16(d + (Q & mask)) //nolint:gosec // result is in [0, Q-1]
}

// ReduceU32 reduces any uint32 x modulo Q = 12289 in constant time without hardware division.
func ReduceU32(x uint32) uint16 {
	q := (uint64(x) * barrettMulQ) >> 32
	r := uint32(uint64(x) - q*Q) //nolint:gosec // r is in [0, 2*Q-1]
	return condSubQ32(r)
}

// ReduceU16 reduces any uint16 v modulo Q = 12289 in constant time without hardware division.
func ReduceU16(v uint16) uint16 {
	return ReduceU32(uint32(v))
}

// ModQ reduces any int32 x to its canonical representative in [0, Q - 1] in constant time.
func ModQ(x int32) uint16 {
	u := uint64(int64(x) + modQOffset) //nolint:gosec // strictly in [6813, 4294974108]
	q := (u * barrettMulQ) >> 32
	r := uint32(u - q*Q) //nolint:gosec // r is in [0, 2*Q-1]
	return condSubQ32(r)
}

// ModAdd computes (a + b) mod Q in constant time for canonical inputs a, b in [0, Q - 1].
func ModAdd(a, b uint16) uint16 {
	return condSubQ32(uint32(a) + uint32(b))
}

// ModSub computes (a - b) mod Q in constant time for canonical inputs a, b in [0, Q - 1].
func ModSub(a, b uint16) uint16 {
	d := uint32(a) - uint32(b)
	mask := subtleext.SelectMaskU32(d >> 31)
	return uint16(d + (Q & mask)) //nolint:gosec // result is in [0, Q-1]
}

// ModMul computes (a * b) mod Q in constant time without hardware division.
func ModMul(a, b uint16) uint16 {
	return ReduceU32(uint32(a) * uint32(b))
}

// ModInvMask computes a^(Q-2) mod Q in constant time and returns nonzero == 1 iff a != 0.
func ModInvMask(a uint16) (inv uint16, nonzero uint8) {
	// Q - 2 = 12287 = 0x2FFF (14 bits, public constant exponent).
	const exp = uint32(Q - 2)
	res := uint16(1)
	base := a
	for bit := range 14 {
		prod := ModMul(res, base)
		sel := uint16((exp >> bit) & 1)
		res = subtleext.SelectU16(sel, prod, res)
		base = ModMul(base, base)
	}
	nz := subtleext.IsNonZeroU32(uint32(a))
	return subtleext.SelectU16(uint16(nz), res, 0), nz
}

func bitRev(x int, logn uint8) int {
	r := 0
	for range logn {
		r = (r << 1) | (x & 1)
		x >>= 1
	}
	return r
}

func psiForN(n int) (psi, invPsi, invN uint16) {
	if n == nttDeg512 {
		return 49, 1254, 12265
	}
	return 7, 8778, 12277
}

type nttStage struct {
	n    int32
	m    int32
	t    int32
	logn uint8
}

func nttForwardStage(a, pows []uint16, st nttStage) bool {
	n, m, t := int(st.n), int(st.m), int(st.t)
	if !NTTStageSpan(n, m, t) {
		return false
	}
	for i := range m {
		j1, j2, okB := NTTButterflyBounds(n, m, t, i)
		rootIdx, okR := NTTRootIndexValid(n, m, i)
		if !okB || !okR {
			return false
		}
		s := pows[bitRev(rootIdx, st.logn)]
		for j := j1; j < j2; j++ {
			u := a[j]
			v := ModMul(a[j+t], s)
			a[j] = ModAdd(u, v)
			a[j+t] = ModSub(u, v)
		}
	}
	return true
}

// NTTForward computes the negacyclic NTT of a (length 2^logn) mod Q = 12289 in-place.
func NTTForward(a []uint16, logn uint8) {
	n, ok := DegreeForLogN(logn)
	if !ok || !ValidNTTInput(logn, len(a)) {
		return
	}
	psi, _, _ := psiForN(n)
	var powsBuf [nttDeg1024]uint16
	pows := powsBuf[:n]
	pows[0] = 1
	for i := 1; i < n; i++ {
		pows[i] = ModMul(pows[i-1], psi)
	}
	t := n
	for m := 1; m < n; m <<= 1 {
		t >>= 1
		if !nttForwardStage(a, pows, nttStage{n: int32(n), m: int32(m), t: int32(t), logn: logn}) { //nolint:gosec // n, m, t in [1, 1024]
			return
		}
	}
}

func nttInverseStage(a, invPows []uint16, st nttStage) bool {
	n, m, t := int(st.n), int(st.m), int(st.t)
	if !NTTStageSpan(n, m, t) {
		return false
	}
	for i := range m {
		j1, j2, okB := NTTButterflyBounds(n, m, t, i)
		rootIdx, okR := NTTRootIndexValid(n, m, i)
		if !okB || !okR {
			return false
		}
		s := invPows[bitRev(rootIdx, st.logn)]
		for j := j1; j < j2; j++ {
			u := a[j]
			v := a[j+t]
			a[j] = ModAdd(u, v)
			a[j+t] = ModMul(ModSub(u, v), s)
		}
	}
	return true
}

// NTTInverse computes the inverse negacyclic NTT of a (length 2^logn) mod Q = 12289 in-place.
func NTTInverse(a []uint16, logn uint8) {
	n, ok := DegreeForLogN(logn)
	if !ok || !ValidNTTInput(logn, len(a)) {
		return
	}
	_, invPsi, invN := psiForN(n)
	var invPowsBuf [nttDeg1024]uint16
	invPows := invPowsBuf[:n]
	invPows[0] = 1
	for i := 1; i < n; i++ {
		invPows[i] = ModMul(invPows[i-1], invPsi)
	}
	t := 1
	for m := n; m > 1; m >>= 1 {
		if !nttInverseStage(a, invPows, nttStage{n: int32(n), m: int32(m >> 1), t: int32(t), logn: logn}) { //nolint:gosec // n, m, t in [1, 1024]
			return
		}
		t <<= 1
	}
	for i := range n {
		a[i] = ModMul(a[i], invN)
	}
}

// ComputePublicH computes h = g * f^{-1} mod (Q, x^n + 1) in constant time without early exit.
func ComputePublicH(f, g []int8, logn uint8) ([]uint16, bool) {
	n, ok := DegreeForLogN(logn)
	if !ok || len(f) != n || len(g) != n {
		return nil, false
	}
	fNTT := make([]uint16, n)
	gNTT := make([]uint16, n)
	defer subtleext.ClearU16(fNTT)
	defer subtleext.ClearU16(gNTT)

	for i := range n {
		fNTT[i] = ModQ(int32(f[i]))
		gNTT[i] = ModQ(int32(g[i]))
	}
	NTTForward(fNTT, logn)
	NTTForward(gNTT, logn)

	hNTT := make([]uint16, n)
	allOK := uint8(1)
	for i := range n {
		invF, nz := ModInvMask(fNTT[i])
		allOK &= nz
		hNTT[i] = ModMul(gNTT[i], invF)
	}
	NTTInverse(hNTT, logn)
	if !subtleext.DeclassifyBool(allOK != 0, "fndsa-keygen-f-invertible") { // pqc:declassify=fndsa_keygen_f_invertible
		subtleext.ClearU16(hNTT)
		return nil, false
	}
	return hNTT, true
}

// PolyMulModQ computes a * b mod (Q, x^n + 1) for length-n canonical polynomials.
func PolyMulModQ(a, b []uint16, logn uint8) []uint16 {
	n, ok := DegreeForLogN(logn)
	if !ok || !CheckCanonicalCoeffs(a, logn) || !CheckCanonicalCoeffs(b, logn) {
		return nil
	}
	aNTT := make([]uint16, n)
	bNTT := make([]uint16, n)
	copy(aNTT, a)
	copy(bNTT, b)
	NTTForward(aNTT, logn)
	NTTForward(bNTT, logn)
	for i := range n {
		aNTT[i] = ModMul(aNTT[i], bNTT[i])
	}
	NTTInverse(aNTT, logn)
	subtleext.ClearU16(bNTT)
	return aNTT
}

// centeredDiffModQ computes the centered representative of (c - prod) mod Q in [-QHalf, QHalf]
// for canonical inputs c, prod in [0, Q - 1] in constant time without branches.
func centeredDiffModQ(c, prod uint16) int32 {
	u := ModSub(c, prod)
	gt := (uint32(QHalf) - uint32(u)) >> 31
	return subtleext.SelectI32(gt, int32(u)-Q, int32(u))
}

// VerifyNormBound verifies ||(c - prod mod Q, s2)||^2 <= beta2 without hardware division.
func VerifyNormBound(c, prod []uint16, s2 []int16, beta2 uint64) bool {
	if !ValidNormInputs(len(c), len(prod), len(s2)) {
		return false
	}
	n := len(s2)
	var s1Buf [nttDeg1024]int32
	s1 := s1Buf[:n]
	for i := range n {
		s1[i] = centeredDiffModQ(c[i], prod[i])
	}
	normSq, ok := AccumulateNormBound(s1, s2)
	return ok && normSq <= beta2
}
