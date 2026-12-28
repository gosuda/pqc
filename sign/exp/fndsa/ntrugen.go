package fndsa

import (
	"crypto/sha3"
	"math"
	"math/big"
	"runtime"

	"gosuda.org/pqc/sign/exp/internal/fndsaint"
)

// sampleGaussianPoly draws n small integer coefficients centered at 0 with std dev sigma.
func sampleGaussianPoly(xof *sha3.SHAKE, n int, sigma float64) []int8 {
	rng := &samplerRNG{xof: xof}
	out := make([]int8, n)
	for i := range n {
		v := min(max(int(rng.sampleZ(0, sigma)), -127), 127)
		out[i] = int8(v)
	}
	return out
}

// checkOrthoNorm verifies the Falcon keygen Gram-Schmidt norm bound max(||(g,-f)||^2, ||ortho||^2) <= (1.17)^2 * q.
func checkOrthoNorm(f, g []int8) bool {
	n := len(f)
	ff := make([]float64, n)
	gf := make([]float64, n)
	var sqNorm float64
	for i := range n {
		ff[i] = float64(f[i])
		gf[i] = float64(g[i])
		sqNorm += ff[i]*ff[i] + gf[i]*gf[i]
	}
	limit := 1.17 * 1.17 * float64(fndsaint.Q)
	if sqNorm > limit {
		return false
	}
	fHat := fftReal(ff)
	gHat := fftReal(gf)
	denom := fftAdd(fftNormSq(fHat), fftNormSq(gHat))
	var orthoSum float64
	for i := range denom {
		d := real(denom[i])
		if d < 1e-6 {
			return false
		}
		// Parseval: ||(q*f*/denom, q*g*/denom)||^2 = (2/n) * sum_{k=0}^{n/2-1} q^2 / denom[k].
		orthoSum += (float64(fndsaint.Q) * float64(fndsaint.Q)) / d
	}
	orthoNorm := (2.0 / float64(n)) * orthoSum
	return orthoNorm <= limit
}

// bigPolyMul computes a * b mod (x^n + 1) in Z[x]/(x^n + 1) using exact big.Int arithmetic.
// For n >= 32, uses word-aligned Kronecker substitution over math/big.Int.Mul.
func bigPolyMul(a, b []*big.Int) []*big.Int {
	n := len(a)
	if n < 32 {
		return bigPolyMulSchoolbook(a, b)
	}
	return bigPolyMulKronecker(a, b)
}

func bigPolyMulSchoolbook(a, b []*big.Int) []*big.Int {
	n := len(a)
	res := make([]*big.Int, n)
	for i := range n {
		res[i] = new(big.Int)
	}
	prod := new(big.Int)
	for i := range n {
		if a[i].Sign() == 0 {
			continue
		}
		for j := range n {
			if b[j].Sign() == 0 {
				continue
			}
			prod.Mul(a[i], b[j])
			idx := i + j
			if idx < n {
				res[idx].Add(res[idx], prod)
			} else {
				res[idx-n].Sub(res[idx-n], prod)
			}
		}
	}
	return res
}

// bigPolyMulKronecker packs non-negative/negative parts into 2 big.Ints (a = aPos - aNeg,
// b = bPos - bNeg) with word-aligned stride so math/big Karatsuba computes exact convolutions fast.
func bigPolyMulKronecker(a, b []*big.Int) []*big.Int {
	n := len(a)
	bitsA := bigPolyMaxBits(a)
	bitsB := bigPolyMaxBits(b)
	if bitsA == 0 || bitsB == 0 {
		res := make([]*big.Int, n)
		for i := range n {
			res[i] = new(big.Int)
		}
		return res
	}
	// Each unsigned product coefficient < n * 2^(bitsA + bitsB) < 2^(bitsA + bitsB + 12).
	strideBytes := (bitsA + bitsB + 16 + 7) / 8
	aPos, aNeg := packSignSplit(a, strideBytes)
	bPos, bNeg := packSignSplit(b, strideBytes)

	// (aPos - aNeg) * (bPos - bNeg) = (aPos*bPos + aNeg*bNeg) - (aPos*bNeg + aNeg*bPos).
	posProd := new(big.Int).Add(new(big.Int).Mul(aPos, bPos), new(big.Int).Mul(aNeg, bNeg))
	negProd := new(big.Int).Add(new(big.Int).Mul(aPos, bNeg), new(big.Int).Mul(aNeg, bPos))

	posC := unpackUnsignedPoly(posProd, 2*n-1, strideBytes)
	negC := unpackUnsignedPoly(negProd, 2*n-1, strideBytes)
	res := make([]*big.Int, n)
	for i := range n {
		res[i] = new(big.Int).Sub(posC[i], negC[i])
		if i+n < 2*n-1 {
			res[i].Sub(res[i], posC[i+n])
			res[i].Add(res[i], negC[i+n])
		}
	}
	return res
}

func packSignSplit(p []*big.Int, strideBytes int) (pos, neg *big.Int) {
	n := len(p)
	total := n * strideBytes
	posBuf := make([]byte, total)
	negBuf := make([]byte, total)
	for i, c := range p {
		if c.Sign() == 0 {
			continue
		}
		// Big-endian buffer: coefficient i sits at [total - (i+1)*strideBytes : total - i*strideBytes].
		slotEnd := total - i*strideBytes
		b := c.Bytes()
		if c.Sign() > 0 {
			copy(posBuf[slotEnd-len(b):slotEnd], b)
		} else {
			copy(negBuf[slotEnd-len(b):slotEnd], b)
		}
	}
	return new(big.Int).SetBytes(posBuf), new(big.Int).SetBytes(negBuf)
}

func unpackUnsignedPoly(val *big.Int, count, strideBytes int) []*big.Int {
	out := make([]*big.Int, count)
	raw := val.Bytes()
	total := count * strideBytes
	padded := make([]byte, total)
	if len(raw) <= total {
		copy(padded[total-len(raw):], raw)
	} else {
		copy(padded, raw[len(raw)-total:])
	}
	for i := range count {
		slotEnd := total - i*strideBytes
		out[i] = new(big.Int).SetBytes(padded[slotEnd-strideBytes : slotEnd])
	}
	return out
}

// fieldNorm maps a(x) in Z[x]/(x^n + 1) to N(a)(y) = a_even(y)^2 - y * a_odd(y)^2 in Z[y]/(y^{n/2} + 1).
func fieldNorm(a []*big.Int) []*big.Int {
	half := len(a) / 2
	even := make([]*big.Int, half)
	odd := make([]*big.Int, half)
	for i := range half {
		even[i] = new(big.Int).Set(a[2*i])
		odd[i] = new(big.Int).Set(a[2*i+1])
	}
	e2 := bigPolyMul(even, even)
	o2 := bigPolyMul(odd, odd)
	// Subtract y * o2(y) mod (y^{half} + 1): index 0 adds o2[half-1], index i>=1 subtracts o2[i-1].
	e2[0].Add(e2[0], o2[half-1])
	for i := 1; i < half; i++ {
		e2[i].Sub(e2[i], o2[i-1])
	}
	return e2
}

// liftHalf lifts p'(y) (len n/2) to p'(x^2) * q(-x) (len n) in Z[x]/(x^n + 1).
func liftHalf(pPrime, qPoly []*big.Int) []*big.Int {
	n := len(qPoly)
	pUp := make([]*big.Int, n)
	qNeg := make([]*big.Int, n)
	for i := range n {
		pUp[i] = new(big.Int)
		if i%2 == 0 {
			pUp[i].Set(pPrime[i/2])
			qNeg[i] = new(big.Int).Set(qPoly[i])
		} else {
			qNeg[i] = new(big.Int).Neg(qPoly[i])
		}
	}
	return bigPolyMul(pUp, qNeg)
}

func bigPolyMaxBits(p []*big.Int) int {
	maxB := 0
	for _, c := range p {
		if b := c.BitLen(); b > maxB {
			maxB = b
		}
	}
	return maxB
}

func bigPolyToScaledFloat(p []*big.Int, shift int) []float64 {
	out := make([]float64, len(p))
	tmp := new(big.Int)
	for i, c := range p {
		if shift > 0 {
			tmp.Rsh(c, uint(shift))
			out[i], _ = new(big.Float).SetInt(tmp).Float64()
		} else {
			out[i], _ = new(big.Float).SetInt(c).Float64()
		}
	}
	return out
}

func roundBabaiStep(kReal []float64, kShift int) ([]*big.Int, bool) {
	kPoly := make([]*big.Int, len(kReal))
	anyNonZero := false
	for i, rv := range kReal {
		ki := int64(math.Round(rv))
		kInt := big.NewInt(ki)
		if ki != 0 {
			if kShift > 0 {
				kInt.Lsh(kInt, uint(kShift))
			}
			anyNonZero = true
		}
		kPoly[i] = kInt
	}
	return kPoly, anyNonZero
}

// babaiReduce reduces (bigF, bigG) with respect to (f, g) in Z[x]/(x^n + 1) using Falcon's
// scaled FFT Babai nearest-plane reduction (eliminating ~30 bits per step without overshoot).
func babaiReduce(f, g, bigF, bigG []*big.Int) {
	n := len(f)
	fgBits := max(bigPolyMaxBits(f), bigPolyMaxBits(g))
	fgShift := max(0, fgBits-53)
	fHat := fftReal(bigPolyToScaledFloat(f, fgShift))
	gHat := fftReal(bigPolyToScaledFloat(g, fgShift))
	denom := fftAdd(fftNormSq(fHat), fftNormSq(gHat))

	for range 256 {
		curBits := max(bigPolyMaxBits(bigF), bigPolyMaxBits(bigG))
		kShift := max(0, curBits-fgBits-30)
		curShift := fgShift + kShift
		fGHat := fftReal(bigPolyToScaledFloat(bigF, curShift))
		gGHat := fftReal(bigPolyToScaledFloat(bigG, curShift))
		num := fftAdd(fftMul(fGHat, fftAdj(fHat)), fftMul(gGHat, fftAdj(gHat)))
		kReal := ifftReal(fftDiv(num, denom))

		kPoly, anyNonZero := roundBabaiStep(kReal, kShift)
		if !anyNonZero {
			break
		}
		kf := bigPolyMul(kPoly, f)
		kg := bigPolyMul(kPoly, g)
		for i := range n {
			bigF[i].Sub(bigF[i], kf[i])
			bigG[i].Sub(bigG[i], kg[i])
		}
	}
}

// ntruSolve recursively solves f*G - g*F = qMod in Z[x]/(x^n + 1).
func ntruSolve(f, g []*big.Int) (bigF, bigG []*big.Int, ok bool) {
	n := len(f)
	if n == 1 {
		u := new(big.Int)
		v := new(big.Int)
		gcd := new(big.Int).GCD(u, v, f[0], g[0])
		if gcd.Cmp(big.NewInt(1)) != 0 {
			return nil, nil, false
		}
		// f0*u + g0*v = 1 => f0*(q*u) - g0*(-q*v) = q.
		qBig := big.NewInt(fndsaint.Q)
		bigG = []*big.Int{new(big.Int).Mul(u, qBig)}
		bigF = []*big.Int{new(big.Int).Neg(new(big.Int).Mul(v, qBig))}
		return bigF, bigG, true
	}
	fPrime := fieldNorm(f)
	gPrime := fieldNorm(g)
	fpSol, gpSol, ok := ntruSolve(fPrime, gPrime)
	if !ok {
		return nil, nil, false
	}
	bigF = liftHalf(fpSol, g)
	bigG = liftHalf(gpSol, f)
	babaiReduce(f, g, bigF, bigG)
	return bigF, bigG, true
}

// solveNTRUBasis generates (f, g, F, G, h) from seed satisfying f*G - g*F = q and h = g*f^{-1} mod q.
func solveNTRUBasis(logn uint8, seed []byte) (f, g, bigF, bigG []int8, h []uint16, ok bool) {
	n := 1 << logn
	sigmaFG := 1.17 * math.Sqrt(float64(fndsaint.Q)/float64(2*n))
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte(domKeygen))
	_, _ = xof.Write([]byte{logn})
	_, _ = xof.Write(seed)

	for range 4096 {
		f = sampleGaussianPoly(xof, n, sigmaFG)
		g = sampleGaussianPoly(xof, n, sigmaFG)
		if !checkOrthoNorm(f, g) {
			clearInt8(f)
			clearInt8(g)
			continue
		}
		h, ok = fndsaint.ComputePublicH(f, g, logn)
		if !ok {
			clearInt8(f)
			clearInt8(g)
			continue
		}
		fBig := int8SliceToBig(f)
		gBig := int8SliceToBig(g)
		bfBig, bgBig, solved := ntruSolve(fBig, gBig)
		clearBigPoly(fBig)
		clearBigPoly(gBig)
		if !solved {
			clearInt8(f)
			clearInt8(g)
			continue
		}
		bf, okF := bigToInt8Bounded(bfBig)
		bg, okG := bigToInt8Bounded(bgBig)
		clearBigPoly(bfBig)
		clearBigPoly(bgBig)
		if !okF || !okG || !verifyNTRUEquation(f, g, bf, bg) {
			clearInt8(f)
			clearInt8(g)
			clearInt8(bf)
			clearInt8(bg)
			continue
		}
		return f, g, bf, bg, h, true
	}
	return nil, nil, nil, nil, nil, false
}

//go:noinline
func clearBigPoly(p []*big.Int) {
	for _, c := range p {
		if c != nil {
			clear(c.Bits())
			c.SetInt64(0)
		}
	}
	runtime.KeepAlive(p)
}

func int8SliceToBig(src []int8) []*big.Int {
	out := make([]*big.Int, len(src))
	for i, v := range src {
		out[i] = big.NewInt(int64(v))
	}
	return out
}

func bigToInt8Bounded(src []*big.Int) ([]int8, bool) {
	out := make([]int8, len(src))
	for i, c := range src {
		if !c.IsInt64() {
			return nil, false
		}
		v := c.Int64()
		if v < -127 || v > 127 {
			return nil, false
		}
		out[i] = int8(v)
	}
	return out, true
}

func verifyNTRUEquation(f, g, bigF, bigG []int8) bool {
	n := len(f)
	for k := range n {
		var acc int64
		for i := range n {
			j := k - i
			sign := int64(1)
			if j < 0 {
				j += n
				sign = -1
			}
			acc += sign * (int64(f[i])*int64(bigG[j]) - int64(g[i])*int64(bigF[j]))
		}
		want := int64(0)
		if k == 0 {
			want = fndsaint.Q
		}
		if acc != want {
			return false
		}
	}
	return true
}
