package decaf448

import (
	"crypto/rand"
	"sync"
	"sync/atomic"

	"gosuda.org/pqc"
	internaled448 "gosuda.org/pqc/internal/ed448"
	"gosuda.org/pqc/internal/entropy"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/rng"
)

const (
	// ElementSize is the canonical encoded byte length of a decaf448 group element.
	ElementSize = 56
	// ScalarSize is the canonical byte length of a decaf448 scalar.
	ScalarSize = 56
	// WideSeedLen is the uniform input byte length required for wide scalar reduction modulo L.
	WideSeedLen = 112

	ed448DNeg     uint64 = 39081
	fourDNeg      uint64 = 4 * ed448DNeg
	oneMinusD     uint64 = 39082
	oneMinusTwoD  uint64 = 78163
	cpaceSInBytes        = 136
	maxRandTries         = 16
)

// feSqrtMinusD returns RFC 9496 Section 5.1 SQRT_MINUS_D in radix-2^56 limbs.
//
//ct:strict
//go:noinline
func feSqrtMinusD() internaled448.FieldElem {
	return internaled448.FieldElem{
		0x42ef0f45572736, 0x7bf6aa20ce5296, 0xf4fd6eded26033, 0x968c14ba839a66,
		0xb8d54b64a2d780, 0x6aa0a1f1a7b8a5, 0x683bf68d722fa2, 0x22d962fbeb24f7,
	}
}

// feInvSqrtMinusD returns RFC 9496 Section 5.1 INVSQRT_MINUS_D in radix-2^56 limbs.
//
//ct:strict
//go:noinline
func feInvSqrtMinusD() internaled448.FieldElem {
	return internaled448.FieldElem{
		0xafbb5eb878682c, 0x2479f19e94f353, 0xe2c21fba15efbb, 0x28a6521abe707e,
		0x5b27a7d6ba56f1, 0xc8075a90950c3a, 0x57902be35a0bca, 0x6ef40652e222c0,
	}
}

// Security returns the security metadata for RFC 9496 decaf448 and CPace-decaf448.
func Security() pqc.Security {
	return pqc.Security{
		Category:      pqc.CategoryNone,
		IND:           pqc.INDNone,
		Reject:        pqc.RejectExplicit,
		ClassicalBits: 224,
		ConstantTime:  true,
		FIPS:          pqc.FIPSNone,
		Status:        pqc.StatusFinal,
		Assumptions:   pqc.AssumptionECC,
		Attrs:         pqc.AttrPAKE,
	}
}

// decafCTAbs sets dst = CT_ABS(a) = (IS_NEGATIVE(a) ? -a : a) mod p in constant time.
//
//ct:strict
//go:noinline
func decafCTAbs(dst, a *internaled448.FieldElem) {
	var negA internaled448.FieldElem
	t := *a
	neg := internaled448.FeIsNegative(&t)
	internaled448.FeNeg(&negA, &t)
	internaled448.FeCMov(&t, &negA, neg)
	internaled448.FeCanonicalize(&t)
	*dst = t
	internaled448.ClearFieldElem(&negA)
	internaled448.ClearFieldElem(&t)
}

// decafEncodeFixup applies the canonical RFC 9496 Section 5.3.2 sign fixup
// to the raw encoded field element s and serializes it into out in constant time.
//
//ct:strict
//go:noinline
func decafEncodeFixup(out *[ElementSize]byte, rawS *internaled448.FieldElem) {
	var s internaled448.FieldElem
	decafCTAbs(&s, rawS)
	internaled448.FeToBytes(out, &s)
	internaled448.ClearFieldElem(&s)
}

// clearFe4 overwrites four field elements with zeros in constant time.
//
//ct:strict
//go:noinline
func clearFe4(a, b, c, d *internaled448.FieldElem) {
	for i := range 8 { // ct:public-loop
		a[i] = 0
		b[i] = 0
		c[i] = 0
		d[i] = 0
	}
}

// decafDecodeCheck validates the canonicality, non-negativity, quadratic-residue,
// and optional non-identity flags of RFC 9496 Section 5.3.1 decoding in constant time.
// flags bit 0 = canon, bit 1 = wasSquare, bit 2 = rejectIdentity.
// Returns 1 iff all checks pass and overwrites dst with identity otherwise.
//
//ct:strict
//go:noinline
func decafDecodeCheck(dst *internaled448.ProjPoint, s *internaled448.FieldElem, flags uint8) uint8 {
	canon := flags & 1
	wasSquare := (flags >> 1) & 1
	rejectIdentity := (flags >> 2) & 1
	isNeg := internaled448.FeIsNegative(s)
	isZero := internaled448.FeIsZero(s)
	nonZeroOK := uint8(1) ^ (isZero & rejectIdentity)
	ok := canon & (uint8(1) ^ isNeg) & wasSquare & nonZeroOK
	bad := uint8(1) ^ ok
	px, py, pz := dst.Coords()
	var zero, one internaled448.FieldElem
	internaled448.FeZero(&zero)
	internaled448.FeOne(&one)
	internaled448.FeCMov(px, &zero, bad)
	internaled448.FeCMov(py, &one, bad)
	internaled448.FeCMov(pz, &one, bad)
	return ok
}

// decafElligatorSelect selects (vPrime, sgn) into out[0], out[1] for RFC 9496
// Section 5.3.4 Elligator 2 mapping in constant time: (v, +1) if wasSquare != 0,
// else (tv, -1).
//
//ct:strict
//go:noinline
func decafElligatorSelect(out *[2]internaled448.FieldElem, v, tv *internaled448.FieldElem, wasSquare uint8) {
	var one, negOne internaled448.FieldElem
	internaled448.FeOne(&one)
	internaled448.FeNeg(&negOne, &one)
	out[0] = *tv
	internaled448.FeCMov(&out[0], v, wasSquare)
	out[1] = negOne
	internaled448.FeCMov(&out[1], &one, wasSquare)
	internaled448.ClearFieldElem(&one)
	internaled448.ClearFieldElem(&negOne)
}

// encodePoint encodes a projective point (X:Y:Z) in 2E canonically into 56 bytes
// per RFC 9496 Section 5.3.2 by scaling (x0, y0, z0, t0) = (X*Z, Y*Z, Z^2, X*Y).
//
//ct:strict
//go:noinline
func encodePoint(out *[ElementSize]byte, p *internaled448.ProjPoint) {
	px, py, pz := p.Coords()
	var x0, z0, t0, sum, diff, u1, x0sq, u1d, denom, one, invsqrt internaled448.FieldElem
	var tmp, rawRatio, ratio, u2, rawS internaled448.FieldElem
	sqrtMD := feSqrtMinusD()
	invSqrtMD := feInvSqrtMinusD()

	internaled448.FeMul(&x0, px, pz)
	internaled448.FeSqr(&z0, pz)
	internaled448.FeMul(&t0, px, py)

	internaled448.FeAdd(&sum, &x0, &t0)
	internaled448.FeSub(&diff, &x0, &t0)
	internaled448.FeMul(&u1, &sum, &diff)

	internaled448.FeSqr(&x0sq, &x0)
	internaled448.FeMulSmall(&u1d, &u1, oneMinusD)
	internaled448.FeMul(&denom, &u1d, &x0sq)
	internaled448.FeOne(&one)
	_ = internaled448.FeInvSqrt(&invsqrt, &one, &denom)

	internaled448.FeMul(&tmp, &invsqrt, &u1)
	internaled448.FeMul(&rawRatio, &tmp, &sqrtMD)
	decafCTAbs(&ratio, &rawRatio)

	internaled448.FeMul(&tmp, &invSqrtMD, &ratio)
	internaled448.FeMul(&tmp, &tmp, &z0)
	internaled448.FeSub(&u2, &tmp, &t0)

	internaled448.FeMul(&tmp, &invsqrt, &x0)
	internaled448.FeMul(&tmp, &tmp, &u2)
	internaled448.FeMulSmall(&rawS, &tmp, oneMinusD)
	decafEncodeFixup(out, &rawS)

	clearFe4(&x0, &z0, &t0, &sum)
	clearFe4(&diff, &u1, &x0sq, &u1d)
	clearFe4(&denom, &invsqrt, &tmp, &rawRatio)
	clearFe4(&ratio, &u2, &rawS, &one)
}

// decodePoint decodes a canonical 56-byte decaf448 encoding per RFC 9496 Section 5.3.1.
// When rejectIdentity == 1, the identity encoding (all zeros) is rejected.
// Returns 1 on success and 0 on failure in constant time.
//
//ct:strict
//go:noinline
func decodePoint(dst *internaled448.ProjPoint, enc *[ElementSize]byte, rejectIdentity uint8) uint8 {
	var s, one, ss, u1, u1sq, fourDSS, u2, denom, invsqrt internaled448.FieldElem
	var twoS, tmp, u3, x, oneMinusSS, y internaled448.FieldElem
	sqrtMD := feSqrtMinusD()
	invSqrtMD := feInvSqrtMinusD()

	canon := internaled448.FeFromBytesStrict(&s, enc)
	internaled448.FeOne(&one)
	internaled448.FeSqr(&ss, &s)
	internaled448.FeAdd(&u1, &one, &ss)
	internaled448.FeSqr(&u1sq, &u1)
	internaled448.FeMulSmall(&fourDSS, &ss, fourDNeg)
	internaled448.FeAdd(&u2, &u1sq, &fourDSS)
	internaled448.FeMul(&denom, &u2, &u1sq)
	wasSquare := internaled448.FeInvSqrt(&invsqrt, &one, &denom)

	internaled448.FeAdd(&twoS, &s, &s)
	internaled448.FeMul(&tmp, &twoS, &invsqrt)
	internaled448.FeMul(&tmp, &tmp, &u1)
	internaled448.FeMul(&tmp, &tmp, &sqrtMD)
	decafCTAbs(&u3, &tmp)

	internaled448.FeMul(&tmp, &u3, &invsqrt)
	internaled448.FeMul(&tmp, &tmp, &u2)
	internaled448.FeMul(&x, &tmp, &invSqrtMD)

	internaled448.FeSub(&oneMinusSS, &one, &ss)
	internaled448.FeMul(&tmp, &oneMinusSS, &invsqrt)
	internaled448.FeMul(&y, &tmp, &u1)

	internaled448.SetProjPoint(dst, &x, &y, &one)
	flags := (canon & 1) | ((wasSquare & 1) << 1) | ((rejectIdentity & 1) << 2)
	ok := decafDecodeCheck(dst, &s, flags)

	clearFe4(&s, &ss, &u1, &u1sq)
	clearFe4(&fourDSS, &u2, &denom, &invsqrt)
	clearFe4(&twoS, &tmp, &u3, &x)
	clearFe4(&oneMinusSS, &y, &one, &sqrtMD)
	return ok
}

// mapToGroup maps 56 uniform bytes to a projective point in 2E per RFC 9496 Section 5.3.4 MAP.
//
//ct:strict
//go:noinline
func mapToGroup(dst *internaled448.ProjPoint, in *[ElementSize]byte) {
	var t, t2, r, one, oneMinusR, rPlus1, rMinus1, u0, u0Plus1, u0MinusR, u1, denom internaled448.FieldElem
	var v, tv, s, absS, s2, w0, w1, w2, w3, tmp, px, py, pz internaled448.FieldElem
	var sel [2]internaled448.FieldElem
	oneMinusTwoDFe := internaled448.FieldElem{oneMinusTwoD}

	_ = internaled448.FeFromBytesStrict(&t, in)
	internaled448.FeCanonicalize(&t)
	internaled448.FeOne(&one)
	internaled448.FeSqr(&t2, &t)
	internaled448.FeNeg(&r, &t2)

	internaled448.FeSub(&oneMinusR, &one, &r)
	internaled448.FeMulSmall(&u0, &oneMinusR, ed448DNeg)
	internaled448.FeAdd(&u0Plus1, &u0, &one)
	internaled448.FeSub(&u0MinusR, &u0, &r)
	internaled448.FeMul(&u1, &u0Plus1, &u0MinusR)

	internaled448.FeAdd(&rPlus1, &r, &one)
	internaled448.FeMul(&denom, &rPlus1, &u1)
	wasSquare := internaled448.FeInvSqrt(&v, &oneMinusTwoDFe, &denom)

	internaled448.FeMul(&tv, &t, &v)
	decafElligatorSelect(&sel, &v, &tv, wasSquare)

	internaled448.FeMul(&s, &sel[0], &rPlus1)
	decafCTAbs(&absS, &s)
	internaled448.FeAdd(&w0, &absS, &absS)
	internaled448.FeSqr(&s2, &s)
	internaled448.FeAdd(&w1, &s2, &one)
	internaled448.FeSub(&w2, &s2, &one)

	internaled448.FeSub(&rMinus1, &r, &one)
	internaled448.FeMul(&tmp, &sel[0], &s)
	internaled448.FeMul(&tmp, &tmp, &rMinus1)
	internaled448.FeMulSmall(&tmp, &tmp, oneMinusTwoD)
	internaled448.FeAdd(&w3, &tmp, &sel[1])

	internaled448.FeMul(&px, &w0, &w3)
	internaled448.FeMul(&py, &w2, &w1)
	internaled448.FeMul(&pz, &w1, &w3)
	internaled448.SetProjPoint(dst, &px, &py, &pz)

	clearFe4(&t, &t2, &r, &oneMinusR)
	clearFe4(&rPlus1, &rMinus1, &u0, &u0Plus1)
	clearFe4(&u0MinusR, &u1, &denom, &v)
	clearFe4(&tv, &sel[0], &sel[1], &s)
	clearFe4(&absS, &s2, &w0, &w1)
	clearFe4(&w2, &w3, &tmp, &px)
	clearFe4(&py, &pz, &one, &oneMinusTwoDFe)
}

// hashToGroup implements RFC 9496 Section 5.3.4 element derivation over 112 uniform bytes.
func hashToGroup(dst *internaled448.ProjPoint, uniform112 *[WideSeedLen]byte) {
	var b1, b2 [ElementSize]byte
	var p1, p2 internaled448.ProjPoint
	copy(b1[:], uniform112[:ElementSize])
	copy(b2[:], uniform112[ElementSize:])
	mapToGroup(&p1, &b1)
	mapToGroup(&p2, &b2)
	internaled448.PointAdd(dst, &p1, &p2)
	subtleext.Clear56(&b1)
	subtleext.Clear56(&b2)
	internaled448.ClearProjPoint(&p1)
	internaled448.ClearProjPoint(&p2)
}

// Support reports the availability of scalar generation and raw point decoding.
func Support(op pqc.Operation) pqc.OperationSupport {
	switch op {
	case pqc.OpGenerateKey, pqc.OpImportRaw:
		return policy.Allow(pqc.BackendLocal)
	default:
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
}

// Scalar is a canonical non-zero decaf448 private scalar modulo L.
// It is safe for concurrent use and wipes its secret material on Destroy.
// A Scalar must not be copied.
type Scalar struct {
	words     [ScalarSize / 8]atomic.Uint64
	destroyed atomic.Bool
	destroyMu sync.Mutex
	ok        bool // immutable
}

// GenerateScalar samples a fresh uniform non-zero decaf448 scalar by drawing
// 112 random bytes from crypto/rand and reducing modulo L without bit clamping.
func GenerateScalar() (*Scalar, error) {
	var wide [WideSeedLen]byte
	for range maxRandTries {
		_, _ = rand.Read(wide[:])
		if sc, err := reduceRandomScalar(&wide); err == nil {
			return sc, nil
		}
	}
	return nil, pqc.ErrInvalidKey
}

// GenerateScalarWithRNG samples a non-zero scalar using provider and the same
// wide reduction as GenerateScalar.
func GenerateScalarWithRNG(provider rng.Provider) (*Scalar, error) {
	var wide [WideSeedLen]byte
	for range maxRandTries {
		if err := entropy.Fill(provider, wide[:]); err != nil {
			return nil, err
		}
		if sc, err := reduceRandomScalar(&wide); err == nil {
			return sc, nil
		}
	}
	return nil, pqc.ErrInvalidKey
}

func reduceRandomScalar(wide *[WideSeedLen]byte) (*Scalar, error) {
	sc, err := NewScalarFromUniformBytes(wide[:])
	subtleext.ClearBytes(wide[:])
	return sc, err
}

// NewScalarFromUniformBytes reduces 112 uniform little-endian bytes modulo the
// decaf448 prime subgroup order L without Ed448/X448 bit clamping.
// Inputs whose length is not 112 bytes or that reduce to 0 mod L are rejected
// with pqc.ErrInvalidKey.
func NewScalarFromUniformBytes(wide112 []byte) (*Scalar, error) {
	if len(wide112) != WideSeedLen {
		return nil, pqc.ErrInvalidKey
	}
	var buf [WideSeedLen]byte
	copy(buf[:], wide112)
	var val internaled448.Scalar
	secretmem.Do(func() {
		internaled448.ScReduceWide112(&val, &buf)
	})
	subtleext.ClearBytes(buf[:])
	if internaled448.ScIsZero(&val) == 1 {
		internaled448.ClearScalar(&val)
		subtleext.ClearU64(val[:])
		return nil, pqc.ErrInvalidKey
	}
	sc := &Scalar{ok: true}
	for i := range val {
		sc.words[i].Store(val[i])
	}
	internaled448.ClearScalar(&val)
	subtleext.ClearU64(val[:])
	return sc, nil
}

// Support reports whether s can perform a Diffie-Hellman operation.
func (s *Scalar) Support(op pqc.Operation) pqc.OperationSupport {
	if op != pqc.OpECDH {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	if err := s.state(); err != nil {
		return policy.Deny(err)
	}
	return policy.Allow(pqc.BackendLocal)
}

func (s *Scalar) copyValTo(dst *internaled448.Scalar) error {
	if err := s.state(); err != nil {
		return err
	}
	for i := range s.words {
		dst[i] = s.words[i].Load()
	}
	if s.destroyed.Load() {
		internaled448.ClearScalar(dst)
		return pqc.ErrKeyDestroyed
	}
	return nil
}

func (s *Scalar) state() error {
	if s == nil || !s.ok {
		return pqc.ErrInvalidKey
	}
	if s.destroyed.Load() {
		return pqc.ErrKeyDestroyed
	}
	return nil
}

// BasePublicKey computes the canonical non-identity decaf448 public point [s]B
// on the RFC 9496 Section 5 basepoint B = 2 * B_Ed448.
// Returns the uninitialized zero BasePoint if s is nil, uninitialized, or destroyed.
func (s *Scalar) BasePublicKey() BasePoint {
	var k internaled448.Scalar
	if err := s.copyValTo(&k); err != nil {
		return BasePoint{}
	}
	var pt internaled448.ProjPoint
	var raw [ElementSize]byte
	secretmem.Do(func() {
		internaled448.ScalarBaseMultComb(&pt, &k)
		internaled448.PointDouble(&pt, &pt)
		encodePoint(&raw, &pt)
	})
	internaled448.ClearScalar(&k)
	subtleext.ClearU64(k[:])
	if subtleext.IsZero56(&raw) == 1 {
		internaled448.ClearProjPoint(&pt)
		subtleext.Clear56(&raw)
		return BasePoint{}
	}
	return BasePoint{pt: pt, raw: raw, ok: true}
}

// DH computes the 56-byte canonical decaf448 Diffie-Hellman shared secret [s]peer
// over the fixed-basepoint group. Returns pqc.ErrKeyDestroyed if s has been destroyed,
// and pqc.ErrInvalidKey if s or peer is uninitialized or if the output is the identity.
func (s *Scalar) DH(peer BasePoint) ([ElementSize]byte, error) {
	return scalarMultToBytes(s, &peer.pt, peer.ok)
}

// Destroy wipes the scalar material in place and marks s unusable.
// Repeated calls are idempotent.
//
//go:noinline
func (s *Scalar) Destroy() {
	if s == nil || !s.ok {
		return
	}
	s.destroyMu.Lock()
	defer s.destroyMu.Unlock()
	if s.destroyed.CompareAndSwap(false, true) {
		subtleext.ClearAtomicU64(s.words[:])
	}
}

func scalarMultToBytes(s *Scalar, pt *internaled448.ProjPoint, ptOK bool) ([ElementSize]byte, error) {
	var zero [ElementSize]byte
	var k internaled448.Scalar
	if err := s.copyValTo(&k); err != nil {
		return zero, err
	}
	if !ptOK {
		internaled448.ClearScalar(&k)
		subtleext.ClearU64(k[:])
		return zero, pqc.ErrInvalidKey
	}
	var shared internaled448.ProjPoint
	var out [ElementSize]byte
	peerPt := *pt
	secretmem.Do(func() {
		internaled448.PointScalarMult(&shared, &peerPt, &k)
		encodePoint(&out, &shared)
	})
	internaled448.ClearScalar(&k)
	subtleext.ClearU64(k[:])
	internaled448.ClearProjPoint(&shared)
	if subtleext.IsZero56(&out) == 1 {
		subtleext.Clear56(&out)
		return zero, pqc.ErrInvalidKey
	}
	return out, nil
}

// BasePoint is a canonical non-identity decaf448 point on the fixed RFC 9496 basepoint B.
type BasePoint struct {
	pt  internaled448.ProjPoint
	raw [ElementSize]byte
	ok  bool
}

// NewBasePoint strictly decodes a 56-byte canonical RFC 9496 decaf448 element on the
// fixed basepoint group. Non-canonical encodings, invalid points, and the identity
// element are rejected with pqc.ErrInvalidKey.
func NewBasePoint(encoded []byte) (BasePoint, error) {
	pt, raw, ok := decodeNonIdentity(encoded)
	if !ok {
		return BasePoint{}, pqc.ErrInvalidKey
	}
	return BasePoint{pt: pt, raw: raw, ok: true}, nil
}

// Bytes returns the 56-byte canonical RFC 9496 encoding of p,
// or all zeros if p is uninitialized.
func (p BasePoint) Bytes() [ElementSize]byte {
	if !p.ok {
		return [ElementSize]byte{}
	}
	return p.raw
}

// Generator is a non-identity dynamic generator G derived via CPACE-DECAF448-SHAKE256.
type Generator struct {
	pt internaled448.ProjPoint
	ok bool
}

func uleb128Len(n uint64) uint64 {
	var l uint64 = 1
	for n >= 0x80 {
		n >>= 7
		l++
	}
	return l
}

func writeLV(xof *keccak.Sponge, data []byte) {
	var lenBuf [10]byte
	n := uint64(max(len(data), 0))
	var k uint8
	for k < 10 {
		b := byte(n & 0x7F)
		n >>= 7
		if n != 0 {
			b |= 0x80
		}
		lenBuf[k] = b
		k++
		if n == 0 {
			break
		}
	}
	if k <= 10 {
		xof.Write(lenBuf[:k])
	}
	if len(data) > 0 {
		xof.Write(data)
	}
}

// DeriveGenerator derives a non-identity CPace dynamic generator G verbatim per
// draft-irtf-cfrg-cpace-18 (CPACE-DECAF448-SHAKE256):
//
//	generator_string = lv_cat("CPaceDecaf448", prs, zero_bytes(len_zpad), ci, sid)
//
// where lv_cat prefixes each field with its unsigned LEB128 byte length,
// s_in_bytes = 136, and len_zpad = max(0, 136 - 1 - len(prepend_len(prs)) - len(prepend_len("CPaceDecaf448"))).
// Associated data (AD) is excluded from generator_string. The resulting 112-byte
// SHAKE256 digest is mapped via RFC 9496 double Elligator 2 HashToGroup, rejecting
// the identity element with pqc.ErrInvalidKey.
func DeriveGenerator(prs, ci, sid []byte) (Generator, error) {
	dsi := [13]byte{'C', 'P', 'a', 'c', 'e', 'D', 'e', 'c', 'a', 'f', '4', '4', '8'}
	prsLen := uint64(max(len(prs), 0))
	used := uint64(1+len(dsi)) + uleb128Len(prsLen) + prsLen
	var lenZPad uint8
	if used < uint64(cpaceSInBytes-1) {
		lenZPad = uint8(uint64(cpaceSInBytes-1) - used)
	}

	var h [WideSeedLen]byte
	var pt internaled448.ProjPoint
	var enc [ElementSize]byte
	secretmem.Do(func() {
		xof := keccak.NewSHAKE256()
		writeLV(&xof, dsi[:])
		writeLV(&xof, prs)
		var zpad [cpaceSInBytes]byte
		if lenZPad <= cpaceSInBytes {
			writeLV(&xof, zpad[:lenZPad])
		}
		writeLV(&xof, ci)
		writeLV(&xof, sid)
		xof.Read(h[:])
		xof.Zeroize()

		hashToGroup(&pt, &h)
		encodePoint(&enc, &pt)
	})
	subtleext.ClearBytes(h[:])
	if subtleext.IsZero56(&enc) == 1 {
		internaled448.ClearProjPoint(&pt)
		subtleext.Clear56(&enc)
		return Generator{}, pqc.ErrInvalidKey
	}
	subtleext.Clear56(&enc)
	return Generator{pt: pt, ok: true}, nil
}

// ScalarMult computes the non-identity dynamic point [s]g on generator g.
// Returns pqc.ErrKeyDestroyed if s has been destroyed, and pqc.ErrInvalidKey if
// g or s is uninitialized or if the output is the identity.
func (g Generator) ScalarMult(s *Scalar) (DynamicPoint, error) {
	var k internaled448.Scalar
	if err := s.copyValTo(&k); err != nil {
		return DynamicPoint{}, err
	}
	if !g.ok {
		internaled448.ClearScalar(&k)
		subtleext.ClearU64(k[:])
		return DynamicPoint{}, pqc.ErrInvalidKey
	}
	var pt internaled448.ProjPoint
	var raw [ElementSize]byte
	genPt := g.pt
	secretmem.Do(func() {
		internaled448.PointScalarMult(&pt, &genPt, &k)
		encodePoint(&raw, &pt)
	})
	internaled448.ClearProjPoint(&genPt)
	internaled448.ClearScalar(&k)
	subtleext.ClearU64(k[:])
	if subtleext.IsZero56(&raw) == 1 {
		internaled448.ClearProjPoint(&pt)
		subtleext.Clear56(&raw)
		return DynamicPoint{}, pqc.ErrInvalidKey
	}
	return DynamicPoint{pt: pt, raw: raw, ok: true}, nil
}

// DynamicPoint is a canonical non-identity decaf448 point on a CPace dynamic generator G.
type DynamicPoint struct {
	pt  internaled448.ProjPoint
	raw [ElementSize]byte
	ok  bool
}

// NewDynamicPoint strictly decodes a 56-byte canonical RFC 9496 decaf448 element on a
// dynamic CPace generator. Non-canonical encodings, invalid points, and the identity
// element are rejected with pqc.ErrInvalidKey.
func NewDynamicPoint(encoded []byte) (DynamicPoint, error) {
	pt, raw, ok := decodeNonIdentity(encoded)
	if !ok {
		return DynamicPoint{}, pqc.ErrInvalidKey
	}
	return DynamicPoint{pt: pt, raw: raw, ok: true}, nil
}

// ScalarMult computes the 56-byte canonical decaf448 shared point [s]p on a dynamic
// CPace generator. Returns pqc.ErrKeyDestroyed if s has been destroyed, and
// pqc.ErrInvalidKey if p or s is uninitialized or if the output is the identity.
func (p DynamicPoint) ScalarMult(s *Scalar) ([ElementSize]byte, error) {
	return scalarMultToBytes(s, &p.pt, p.ok)
}

// Bytes returns the 56-byte canonical RFC 9496 encoding of p,
// or all zeros if p is uninitialized.
func (p DynamicPoint) Bytes() [ElementSize]byte {
	if !p.ok {
		return [ElementSize]byte{}
	}
	return p.raw
}

func decodeNonIdentity(encoded []byte) (internaled448.ProjPoint, [ElementSize]byte, bool) {
	var zeroPt internaled448.ProjPoint
	var raw [ElementSize]byte
	if len(encoded) != ElementSize {
		return zeroPt, raw, false
	}
	copy(raw[:], encoded)
	var pt internaled448.ProjPoint
	if decodePoint(&pt, &raw, 1) != 1 {
		internaled448.ClearProjPoint(&pt)
		subtleext.Clear56(&raw)
		return zeroPt, [ElementSize]byte{}, false
	}
	return pt, raw, true
}
