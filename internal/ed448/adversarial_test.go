package ed448

import (
	"encoding/binary"
	"math/bits"
	"testing"
)

// encodeSmallSubgroupPoints returns the 4 canonical RFC 8032 encodings of the
// Edwards448 4-torsion subgroup:
//   - order 1 (identity): (0, 1)
//   - order 2:            (0, p-1)
//   - order 4:            (+1, 0) and (-1, 0)
func encodeSmallSubgroupPoints() [4][PublicKeySize]byte {
	var pts [4][PublicKeySize]byte

	// (0, 1): y = 1, x sign = 0.
	pts[0][0] = 0x01

	// (0, p - 1): p = 2^448 - 2^224 - 1 => p - 1 has byte[0]=0xFE, byte[28]=0xFE, others=0xFF.
	for i := range 56 {
		pts[1][i] = 0xFF
	}
	pts[1][0] = 0xFE
	pts[1][28] = 0xFE

	// (+1, 0): y = 0, x = 1 (odd => sign bit 1).
	pts[2][56] = 0x80

	// (-1, 0): y = 0, x = p - 1 (even => sign bit 0).
	// pts[3] is already all zeros.
	return pts
}

func makeBaselineEd448(t *testing.T) (pk [PublicKeySize]byte, sig [SignatureSize]byte, msg []byte) {
	t.Helper()
	var seed [SeedSize]byte
	for i := range seed {
		seed[i] = byte(0x11 + i)
	}
	var sk [PrivateKeySize]byte
	NewKeyFromSeed(&seed, &sk)
	copy(pk[:], sk[SeedSize:])
	msg = []byte("ed448-rfc8032-adversarial-test")
	Sign(&sk, msg, nil, &sig)
	if !Verify(&pk, msg, nil, &sig) {
		t.Fatal("baseline Verify failed")
	}
	return pk, sig, msg
}

type ed448TorsionBaseline struct {
	pk   [PublicKeySize]byte
	sig  [SignatureSize]byte
	msg  []byte
	aPt  projPoint
	rPt  projPoint
	idPt projPoint
}

func checkTorsionOrderAndDirectReject(t *testing.T, base *ed448TorsionBaseline, idx int, enc [PublicKeySize]byte) projPoint {
	t.Helper()
	var tPt, dbl, quad projPoint
	if !pointDecode(&tPt, &enc) {
		t.Fatalf("canonical torsion point %d failed pointDecode", idx)
	}
	pointDouble(&dbl, &tPt)
	pointDouble(&quad, &dbl)
	if !pointEqual(&quad, &base.idPt) {
		t.Fatalf("torsion point %d does not have order dividing 4", idx)
	}
	if Verify(&enc, base.msg, nil, &base.sig) {
		t.Fatalf("Verify accepted torsion/identity point %d as public key", idx)
	}
	badSigR := base.sig
	copy(badSigR[:57], enc[:])
	if Verify(&base.pk, base.msg, nil, &badSigR) {
		t.Fatalf("Verify accepted torsion/identity point %d as R", idx)
	}
	return tPt
}

func checkTorsionShiftAndScalarReject(t *testing.T, base *ed448TorsionBaseline, idx int, enc [PublicKeySize]byte) {
	t.Helper()
	var zeroS, oneS [SignatureSize]byte
	copy(zeroS[:57], enc[:])
	if Verify(&base.pk, base.msg, nil, &zeroS) {
		t.Fatalf("Verify accepted S=0 with torsion/identity R %d and valid pk", idx)
	}
	copy(oneS[:57], enc[:])
	oneS[57] = 1
	if Verify(&enc, base.msg, nil, &oneS) {
		t.Fatalf("Verify accepted S=1 with torsion/identity pk and R %d", idx)
	}
}

func checkNonTrivialTorsionShift(t *testing.T, base *ed448TorsionBaseline, idx int, tPt *projPoint) {
	t.Helper()
	var shiftedA, shiftedR projPoint
	var encShiftedA, encShiftedR [PublicKeySize]byte
	pointAdd(&shiftedA, &base.aPt, tPt)
	pointEncode(&encShiftedA, &shiftedA)
	if Verify(&encShiftedA, base.msg, nil, &base.sig) {
		t.Fatalf("Verify accepted torsion-shifted public key A + T[%d]", idx)
	}
	pointAdd(&shiftedR, &base.rPt, tPt)
	pointEncode(&encShiftedR, &shiftedR)
	shiftedSig := base.sig
	copy(shiftedSig[:57], encShiftedR[:])
	if Verify(&base.pk, base.msg, nil, &shiftedSig) {
		t.Fatalf("Verify accepted torsion-shifted R + T[%d]", idx)
	}
}

func TestEd448SmallSubgroupAndIdentityRejections(t *testing.T) {
	pk, sig, msg := makeBaselineEd448(t)
	base := ed448TorsionBaseline{pk: pk, sig: sig, msg: msg}
	pointIdentity(&base.idPt)
	var rEnc [PublicKeySize]byte
	copy(rEnc[:], sig[:57])
	if !pointDecode(&base.aPt, &pk) || !pointDecode(&base.rPt, &rEnc) {
		t.Fatal("baseline pointDecode failed")
	}

	torsionPts := encodeSmallSubgroupPoints()
	idEnc := torsionPts[0]

	// Explicit regression test for the identity forgery (pk=(0,1), R=(0,1), S=0).
	var idForgerySig [SignatureSize]byte
	copy(idForgerySig[:57], idEnc[:])
	if Verify(&idEnc, msg, nil, &idForgerySig) {
		t.Fatal("Verify accepted identity forgery (pk=(0,1), R=(0,1), S=0)")
	}

	for idx, enc := range torsionPts {
		tPt := checkTorsionOrderAndDirectReject(t, &base, idx, enc)
		checkTorsionShiftAndScalarReject(t, &base, idx, enc)

		// Verify(pk=enc, msg, nil, R=(0,1)||S=0) and Verify(pk=enc, msg, nil, R=enc||S=0) must both reject.
		if Verify(&enc, msg, nil, &idForgerySig) {
			t.Fatalf("Verify accepted torsion forgery (pk=T[%d], R=(0,1), S=0)", idx)
		}
		var selfZeroS [SignatureSize]byte
		copy(selfZeroS[:57], enc[:])
		if Verify(&enc, msg, nil, &selfZeroS) {
			t.Fatalf("Verify accepted torsion forgery (pk=T[%d], R=T[%d], S=0)", idx, idx)
		}
		if idx > 0 {
			checkNonTrivialTorsionShift(t, &base, idx, &tPt)
		}
	}
}

func TestEd448NonCanonicalYAndSignBitOnZeroX(t *testing.T) {
	pk, sig, msg := makeBaselineEd448(t)

	// Construct y == p, y == p + 1, and y == 2^448 - 1 (all >= p).
	var yEqP, yEqPPlus1, yAllFF [PublicKeySize]byte
	for i := range 56 {
		yEqP[i] = 0xFF
		yAllFF[i] = 0xFF
	}
	yEqP[28] = 0xFE
	for i := 28; i < 56; i++ {
		yEqPPlus1[i] = 0xFF
	}

	// Sign-bit = 1 on x = 0 for both curve points with x == 0: (0, 1) and (0, p - 1).
	var x0y1Sign1, x0yNeg1Sign1 [PublicKeySize]byte
	x0y1Sign1[0] = 0x01
	x0y1Sign1[56] = 0x80
	for i := range 56 {
		x0yNeg1Sign1[i] = 0xFF
	}
	x0yNeg1Sign1[0] = 0xFE
	x0yNeg1Sign1[28] = 0xFE
	x0yNeg1Sign1[56] = 0x80

	// Non-zero low bits in enc[56] (bits 0..6 must be 0 in RFC 8032).
	badHighByte := pk
	badHighByte[56] |= 0x40

	badPoints := []struct {
		name string
		enc  [PublicKeySize]byte
	}{
		{"y_eq_p_sign0", yEqP},
		{"y_eq_p_sign1", func() [PublicKeySize]byte { b := yEqP; b[56] = 0x80; return b }()},
		{"y_eq_p_plus_1_sign0", yEqPPlus1},
		{"y_eq_p_plus_1_sign1", func() [PublicKeySize]byte { b := yEqPPlus1; b[56] = 0x80; return b }()},
		{"y_all_ff_sign0", yAllFF},
		{"y_all_ff_sign1", func() [PublicKeySize]byte { b := yAllFF; b[56] = 0x80; return b }()},
		{"x0_y1_sign1", x0y1Sign1},
		{"x0_y_p_minus_1_sign1", x0yNeg1Sign1},
		{"nonzero_low_bits_byte56", badHighByte},
	}

	for _, tc := range badPoints {
		t.Run(tc.name, func(t *testing.T) {
			var pt projPoint
			if pointDecode(&pt, &tc.enc) {
				t.Fatalf("pointDecode accepted %s", tc.name)
			}
			if Verify(&tc.enc, msg, nil, &sig) {
				t.Fatalf("Verify accepted %s as public key", tc.name)
			}
			badSig := sig
			copy(badSig[:57], tc.enc[:])
			if Verify(&pk, msg, nil, &badSig) {
				t.Fatalf("Verify accepted %s as signature R", tc.name)
			}
		})
	}
}

func TestEd448NonCanonicalScalarSRejections(t *testing.T) {
	pk, sig, msg := makeBaselineEd448(t)

	// Encode L and L + 1 in 57-byte little-endian.
	var sEqL, sEqLPlus1, sPlusL, sAllFF, sTopBit [57]byte
	for i := range 7 {
		binary.LittleEndian.PutUint64(sEqL[i*8:(i+1)*8], scalarOrderL[i])
	}
	copy(sEqLPlus1[:], sEqL[:])
	var carry uint64 = 1
	for i := range 7 {
		sum, c := bits.Add64(scalarOrderL[i], 0, carry)
		binary.LittleEndian.PutUint64(sEqLPlus1[i*8:(i+1)*8], sum)
		carry = c
	}

	// Malleability attack: S' = S_valid + L (same point [S']B == [S]B, fits in 56 bytes since 2*L < 2^447).
	carry = 0
	for i := range 7 {
		sLimb := binary.LittleEndian.Uint64(sig[57+i*8 : 57+(i+1)*8])
		sum, c := bits.Add64(sLimb, scalarOrderL[i], carry)
		binary.LittleEndian.PutUint64(sPlusL[i*8:(i+1)*8], sum)
		carry = c
	}
	sPlusL[56] = byte(carry)

	for i := range sAllFF {
		sAllFF[i] = 0xFF
	}
	copy(sTopBit[:], sig[57:])
	sTopBit[56] = 0x01

	cases := []struct {
		name string
		s    [57]byte
	}{
		{"S_eq_L", sEqL},
		{"S_eq_L_plus_1", sEqLPlus1},
		{"S_valid_plus_L_malleable", sPlusL},
		{"S_all_ff", sAllFF},
		{"S_nonzero_top_byte", sTopBit},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var sc scalar
			if scFromCanonicalBytes(&sc, &tc.s) != 0 {
				t.Fatalf("scFromCanonicalBytes accepted %s", tc.name)
			}
			badSig := sig
			copy(badSig[57:], tc.s[:])
			if Verify(&pk, msg, nil, &badSig) {
				t.Fatalf("Verify accepted non-canonical %s", tc.name)
			}
		})
	}

	// Context length > 255 must be rejected cleanly by Verify.
	longCtx := make([]byte, 256)
	if Verify(&pk, msg, longCtx, &sig) {
		t.Fatal("Verify accepted 256-byte context")
	}
}
