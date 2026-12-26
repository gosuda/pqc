package fndsa

import (
	"crypto/sha3"
	"encoding/binary"
	"math"
	"math/cmplx"
)

// negacyclicRoots returns the n/2 roots of x^n + 1 in the upper half-plane ordered
// recursively so that roots[2*k] = +w and roots[2*k+1] = -w with w^2 = roots_{n/2}[k].
func negacyclicRoots(n int) []complex128 {
	if n == 2 {
		return []complex128{1i}
	}
	prev := negacyclicRoots(n / 2)
	cur := make([]complex128, n/2)
	for k, s := range prev {
		w := cmplx.Sqrt(s)
		cur[2*k] = w
		cur[2*k+1] = -w
	}
	return cur
}

// fftReal transforms real polynomial a (len n >= 2, power of 2) into its n/2 complex evaluations.
func fftReal(a []float64) []complex128 {
	n := len(a)
	if n == 2 {
		return []complex128{complex(a[0], a[1])}
	}
	even := make([]float64, n/2)
	odd := make([]float64, n/2)
	for i := range n / 2 {
		even[i] = a[2*i]
		odd[i] = a[2*i+1]
	}
	f0 := fftReal(even)
	f1 := fftReal(odd)
	return mergeFFT(f0, f1)
}

// ifftReal transforms n/2 complex evaluations back into real polynomial coefficients (len n).
func ifftReal(f []complex128) []float64 {
	if len(f) == 1 {
		return []float64{real(f[0]), imag(f[0])}
	}
	f0, f1 := splitFFT(f)
	even := ifftReal(f0)
	odd := ifftReal(f1)
	out := make([]float64, 2*len(even))
	for i := range even {
		out[2*i] = even[i]
		out[2*i+1] = odd[i]
	}
	return out
}

// splitFFT decomposes f in FFT(C[x]/(x^n + 1)) (len n/2 >= 2) into (f0, f1) of len n/4.
func splitFFT(f []complex128) (f0, f1 []complex128) {
	half := len(f)
	n := 2 * half
	roots := negacyclicRoots(n)
	f0 = make([]complex128, half/2)
	f1 = make([]complex128, half/2)
	for k := range half / 2 {
		a := f[2*k]
		b := f[2*k+1]
		w := roots[2*k]
		f0[k] = 0.5 * (a + b)
		f1[k] = 0.5 * (a - b) * cmplx.Conj(w)
	}
	return f0, f1
}

// mergeFFT combines (f0, f1) (each len m >= 1) into f of len 2*m.
func mergeFFT(f0, f1 []complex128) []complex128 {
	m := len(f0)
	n := 4 * m
	roots := negacyclicRoots(n)
	out := make([]complex128, 2*m)
	for k := range m {
		w := roots[2*k]
		a := f0[k]
		b := w * f1[k]
		out[2*k] = a + b
		out[2*k+1] = a - b
	}
	return out
}

func fftAdd(a, b []complex128) []complex128 {
	n := min(len(a), len(b))
	out := make([]complex128, n)
	for i := 0; i < n && i < len(a) && i < len(b); i++ {
		out[i] = a[i] + b[i]
	}
	return out
}

func fftSub(a, b []complex128) []complex128 {
	n := min(len(a), len(b))
	out := make([]complex128, n)
	for i := 0; i < n && i < len(a) && i < len(b); i++ {
		out[i] = a[i] - b[i]
	}
	return out
}

func fftMul(a, b []complex128) []complex128 {
	n := min(len(a), len(b))
	out := make([]complex128, n)
	for i := 0; i < n && i < len(a) && i < len(b); i++ {
		out[i] = a[i] * b[i]
	}
	return out
}

func fftAdj(a []complex128) []complex128 {
	out := make([]complex128, len(a))
	for i := range a {
		out[i] = cmplx.Conj(a[i])
	}
	return out
}

func fftDiv(a, b []complex128) []complex128 {
	n := min(len(a), len(b))
	out := make([]complex128, n)
	for i := 0; i < n && i < len(a) && i < len(b); i++ {
		out[i] = a[i] / b[i]
	}
	return out
}

func fftNormSq(a []complex128) []complex128 {
	out := make([]complex128, len(a))
	for i := range a {
		r, im := real(a[i]), imag(a[i])
		out[i] = complex(r*r+im*im, 0)
	}
	return out
}

// ldlTree is the binary LDL* decomposition tree used by Falcon ffSampling.
type ldlTree struct {
	leaf  bool
	sigma float64      // leaf standard deviation sigma / sqrt(d)
	l10   []complex128 // internal node off-diagonal L10 in FFT domain
	left  *ldlTree
	right *ldlTree
}

type gramMat struct {
	g00 []complex128
	g01 []complex128
	g11 []complex128
}

type basisFFT struct {
	b00 []complex128
	b01 []complex128
	b10 []complex128
	b11 []complex128
}

func buildBasisFFT(f, g, bigF, bigG []int8) basisFFT {
	n := len(f)
	toFloat := func(src []int8, neg bool) []float64 {
		out := make([]float64, n)
		for i, v := range src {
			if neg {
				out[i] = -float64(v)
			} else {
				out[i] = float64(v)
			}
		}
		return out
	}
	return basisFFT{
		b00: fftReal(toFloat(g, false)),
		b01: fftReal(toFloat(f, true)),
		b10: fftReal(toFloat(bigG, false)),
		b11: fftReal(toFloat(bigF, true)),
	}
}

// buildLDLTree builds the Falcon ffLDL tree for B = [[g, -f], [G, -F]] and target sigma.
func buildLDLTree(b basisFFT, sigma float64) *ldlTree {
	g00 := fftAdd(fftNormSq(b.b00), fftNormSq(b.b01))
	g01 := fftAdd(fftMul(b.b00, fftAdj(b.b10)), fftMul(b.b01, fftAdj(b.b11)))
	g11 := fftAdd(fftNormSq(b.b10), fftNormSq(b.b11))
	return ffLDL(gramMat{g00: g00, g01: g01, g11: g11}, sigma)
}

func ffLDL(gm gramMat, sigma float64) *ldlTree {
	d00 := gm.g00
	l10 := fftDiv(fftAdj(gm.g01), d00)
	d11 := fftSub(gm.g11, fftMul(fftNormSq(l10), d00))
	if len(d00) == 1 {
		// Base case n = 2: split into two scalar leaves (real parts of d00 and d11).
		return &ldlTree{
			l10:   l10,
			left:  &ldlTree{leaf: true, sigma: sigma / math.Sqrt(real(d00[0]))},
			right: &ldlTree{leaf: true, sigma: sigma / math.Sqrt(real(d11[0]))},
		}
	}
	d00E, d00O := splitFFT(d00)
	d11E, d11O := splitFFT(d11)
	g0 := gramMat{g00: d00E, g01: d00O, g11: d00E}
	g1 := gramMat{g00: d11E, g01: d11O, g11: d11E}
	return &ldlTree{
		l10:   l10,
		left:  ffLDL(g0, sigma),
		right: ffLDL(g1, sigma),
	}
}

type samplerRNG struct {
	xof *sha3.SHAKE
}

func (r *samplerRNG) uniformFloat() float64 {
	var buf [8]byte
	_, _ = r.xof.Read(buf[:])
	v := binary.LittleEndian.Uint64(buf[:]) >> 11 // 53-bit mantissa
	return float64(v) / float64(uint64(1)<<53)
}

func (r *samplerRNG) randInt(bound int) int {
	var buf [8]byte
	_, _ = r.xof.Read(buf[:])
	return int(binary.LittleEndian.Uint64(buf[:]) % uint64(bound)) //nolint:gosec // bound > 0
}

// sampleZ draws an integer from D_{Z, mu, sigma} via rejection sampling over [floor(mu)-R, floor(mu)+R].
// Using R >= 14*sigma bounds tail truncation below exp(-98) < 2^-141 (safe for NIST Level 5).
func (r *samplerRNG) sampleZ(mu, sigma float64) float64 {
	center := math.Floor(mu + 0.5)
	radius := max(int(math.Ceil(14.0*sigma)), 10)
	width := 2*radius + 1
	invTwoSig2 := 1.0 / (2.0 * sigma * sigma)
	for {
		z := center + float64(r.randInt(width)-radius)
		diff := z - mu
		prob := math.Exp(-diff * diff * invTwoSig2)
		if r.uniformFloat() < prob {
			return z
		}
	}
}

// ffSampling recursively samples (z0, z1) in the FFT domain close to (t0, t1).
func ffSampling(t0, t1 []complex128, tree *ldlTree, rng *samplerRNG) (z0, z1 []complex128) {
	if len(t0) == 1 && tree.left.leaf && tree.right.leaf {
		// Base degree n = 2: d00 and d11 are real scalars, so the two coordinates of t1
		// (and subsequently t0p) are independent discrete Gaussians with std dev tree.*.sigma.
		z1a := rng.sampleZ(real(t1[0]), tree.right.sigma)
		z1b := rng.sampleZ(imag(t1[0]), tree.right.sigma)
		z1 = []complex128{complex(z1a, z1b)}
		t0p := fftAdd(t0, fftMul(fftSub(t1, z1), tree.l10))
		z0a := rng.sampleZ(real(t0p[0]), tree.left.sigma)
		z0b := rng.sampleZ(imag(t0p[0]), tree.left.sigma)
		z0 = []complex128{complex(z0a, z0b)}
		return z0, z1
	}
	t1e, t1o := splitFFT(t1)
	z1e, z1o := ffSampling(t1e, t1o, tree.right, rng)
	z1 = mergeFFT(z1e, z1o)

	t0p := fftAdd(t0, fftMul(fftSub(t1, z1), tree.l10))
	t0e, t0o := splitFFT(t0p)
	z0e, z0o := ffSampling(t0e, t0o, tree.left, rng)
	z0 = mergeFFT(z0e, z0o)
	return z0, z1
}
