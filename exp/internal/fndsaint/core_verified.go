package fndsaint

// Layer 1 Gobra-subset cleanroom pure-integer mod-12289 NTT and norm-bound core
// for FN-DSA (N = 512, 1024). Free of imports, locks, syscalls, clear(), range
// loops, heap allocations, floating-point types, and hardware division.

const (
	// Q is the FN-DSA prime modulus 12289 = 3*2^12 + 1.
	Q = 12289
	// QHalf is floor(Q / 2) = 6144 for centered modular representatives.
	QHalf = 6144

	nttLogN512  uint8 = 9
	nttLogN1024 uint8 = 10
	nttDeg512         = 512
	nttDeg1024        = 1024

	// MaxCenteredSq is QHalf^2 = 6144^2 = 37748736.
	MaxCenteredSq uint64 = 37748736
	// MaxInt16Sq is 32768^2 = 1073741824.
	MaxInt16Sq uint64 = 1073741824
	// MaxTermNormSq is the per-coordinate upper bound on v1^2 + v2^2.
	MaxTermNormSq uint64 = MaxCenteredSq + MaxInt16Sq
	// MaxTotalNormSq is the worst-case sum across n = 1024 coordinates.
	MaxTotalNormSq uint64 = uint64(nttDeg1024) * MaxTermNormSq
)

// ValidLogN reports whether logn selects FN-DSA-512 (9) or FN-DSA-1024 (10).
/*@
pure
decreases
@*/
func ValidLogN(logn uint8) bool {
	return logn == nttLogN512 || logn == nttLogN1024
}

// ValidNTTInput reports whether aLen matches the degree 2^logn for a valid logn.
/*@
pure
decreases
@*/
func ValidNTTInput(logn uint8, aLen int) bool {
	return (logn == nttLogN512 && aLen == nttDeg512) || (logn == nttLogN1024 && aLen == nttDeg1024)
}

// ValidNormInputs reports whether c, prod, and s2 share a valid FN-DSA degree length.
/*@
pure
decreases
@*/
func ValidNormInputs(cLen, prodLen, s2Len int) bool {
	return (s2Len == nttDeg512 || s2Len == nttDeg1024) && cLen == s2Len && prodLen == s2Len
}

// CenteredModQBound reports whether diff lies in [-QHalf, QHalf].
/*@
pure
decreases
@*/
func CenteredModQBound(diff int32) bool {
	return -QHalf <= diff && diff <= QHalf
}

// DegreeForLogN returns the polynomial degree 512 or 1024 for a valid logn.
/*@
requires true
ensures  ok == ValidLogN(logn)
ensures  logn == nttLogN512 ==> (ok && n == nttDeg512)
ensures  logn == nttLogN1024 ==> (ok && n == nttDeg1024)
ensures  !ok ==> n == 0
@*/
func DegreeForLogN(logn uint8) (n int, ok bool) {
	if logn == nttLogN512 {
		return nttDeg512, true
	}
	if logn == nttLogN1024 {
		return nttDeg1024, true
	}
	return 0, false
}

// NTTStageSpan validates the butterfly stage invariant 2*m*t == n for FN-DSA NTTs.
/*@
requires true
ensures  ok == ((n == nttDeg512 || n == nttDeg1024) && 1 <= m && m <= n/2 && 1 <= t && t <= n/2 && 2*m*t == n)
ensures  ok ==> 1 <= m && m <= n/2 && 1 <= t && t <= n/2
@*/
func NTTStageSpan(n, m, t int) (ok bool) {
	if (n != nttDeg512 && n != nttDeg1024) || m < 1 || m > n/2 || t < 1 || t > n/2 {
		return false
	}
	return 2*m*t == n
}

// NTTButterflyBounds computes and proves in-bounds butterfly endpoints [j1, j2) and [j1+t, j2+t).
/*@
requires true
ensures  !((n == nttDeg512 || n == nttDeg1024) && 1 <= m && m < n && 1 <= t && t < n && 2*m*t == n && 0 <= i && i < m) ==> !ok
ensures  ok ==> ((n == nttDeg512 || n == nttDeg1024) && 1 <= m && m < n && 1 <= t && t < n && 2*m*t == n && 0 <= i && i < m)
ensures  ok ==> 0 <= j1 && j1 == 2*i*t && j2 == j1 + t && j1 < j2 && j2 + t <= n
ensures  !ok ==> j1 == 0 && j2 == 0
@*/
func NTTButterflyBounds(n, m, t, i int) (j1, j2 int, ok bool) {
	if !NTTStageSpan(n, m, t) || i < 0 || i >= m {
		return 0, 0, false
	}
	j1 = 2 * i * t
	j2 = j1 + t
	if j1 < 0 || j2 <= j1 || j2+t > n {
		return 0, 0, false
	}
	return j1, j2, true
}

// NTTRootIndexValid checks that the twiddle table index m + i lies strictly within [1, n).
/*@
requires true
ensures  ok == ((n == nttDeg512 || n == nttDeg1024) && 1 <= m && m <= n/2 && 0 <= i && i < m)
ensures  ok ==> idx == m + i && 1 <= idx && idx < n
ensures  !ok ==> idx == 0
@*/
func NTTRootIndexValid(n, m, i int) (idx int, ok bool) {
	if (n != nttDeg512 && n != nttDeg1024) || m < 1 || m > n/2 || i < 0 || i >= m {
		return 0, false
	}
	idx = m + i
	if idx < 1 || idx >= n {
		return 0, false
	}
	return idx, true
}

// CheckCanonicalCoeffs verifies that a has valid NTT length and every coefficient is < Q.
/*@
requires forall k int :: 0 <= k && k < len(a) ==> acc(&a[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(a) ==> acc(&a[k], 1/4)
ensures  ok ==> ValidNTTInput(logn, len(a))
ensures  ok ==> forall k int :: 0 <= k && k < len(a) ==> 0 <= a[k] && a[k] < Q
@*/
func CheckCanonicalCoeffs(a []uint16, logn uint8) (ok bool) {
	if !ValidNTTInput(logn, len(a)) {
		return false
	}
	n := len(a)
	//@ invariant 0 <= i && i <= n && n == len(a) && ValidNTTInput(logn, n)
	//@ invariant forall k int :: 0 <= k && k < n ==> acc(&a[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < i ==> 0 <= a[k] && a[k] < Q
	for i := 0; i < n; {
		if int(a[i]) < 0 || a[i] >= Q {
			return false
		}
		i++
	}
	return true
}

// NormTermBound computes v1^2 + v2^2 with proven overflow-free upper bound MaxTermNormSq.
/*@
requires true
ensures  !CenteredModQBound(v1) ==> !ok
ensures  ok ==> CenteredModQBound(v1) && term <= MaxTermNormSq
ensures  !ok ==> term == 0
@*/
func NormTermBound(v1 int32, v2 int16) (term uint64, ok bool) {
	v2i := int64(v2)
	if !CenteredModQBound(v1) || v2i < -32768 || v2i > 32767 {
		return uint64(0), false
	}
	v1i := int64(v1)
	sq1 := v1i * v1i
	sq2 := v2i * v2i
	if sq1 < 0 || sq1 > int64(MaxCenteredSq) || sq2 < 0 || sq2 > int64(MaxInt16Sq) {
		return uint64(0), false
	}
	return uint64(sq1) + uint64(sq2), true
}

// AccumulateNormBound sums v1[i]^2 + v2[i]^2 across a valid FN-DSA vector without uint64 overflow.
/*@
requires forall k int :: 0 <= k && k < len(s1) ==> acc(&s1[k], 1/4)
requires forall k int :: 0 <= k && k < len(s2) ==> acc(&s2[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(s1) ==> acc(&s1[k], 1/4)
ensures  forall k int :: 0 <= k && k < len(s2) ==> acc(&s2[k], 1/4)
ensures  ok ==> (len(s2) == nttDeg512 || len(s2) == nttDeg1024) && len(s1) == len(s2)
ensures  ok ==> normSq <= uint64(len(s2))*MaxTermNormSq && normSq <= MaxTotalNormSq
ensures  !ok ==> normSq == 0
@*/
func AccumulateNormBound(s1 []int32, s2 []int16) (normSq uint64, ok bool) {
	n := len(s2)
	if (n != nttDeg512 && n != nttDeg1024) || len(s1) != n {
		return uint64(0), false
	}
	var sum uint64
	//@ invariant 0 <= i && i <= n && (n == nttDeg512 || n == nttDeg1024) && len(s1) == n && len(s2) == n
	//@ invariant sum <= uint64(i)*MaxTermNormSq
	//@ invariant forall k int :: 0 <= k && k < n ==> acc(&s1[k], 1/4)
	//@ invariant forall k int :: 0 <= k && k < n ==> acc(&s2[k], 1/4)
	for i := 0; i < n; {
		term, termOK := NormTermBound(s1[i], s2[i])
		if !termOK {
			return uint64(0), false
		}
		sum += term
		i++
	}
	return sum, true
}
