package aegis256

import "gosuda.org/pqc/internal/kernels"

type bitPlanes [8]uint16

type sboxTopState struct {
	x7, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21 uint16
}

type sboxMidState struct {
	z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17 uint16
}

//ct:strict
//go:noinline
func sboxPack(in [16]byte) bitPlanes {
	var p bitPlanes
	for i := range 16 { // ct:public-loop
		v := uint16(in[i])
		p[7] |= ((v >> 0) & 1) << i
		p[6] |= ((v >> 1) & 1) << i
		p[5] |= ((v >> 2) & 1) << i
		p[4] |= ((v >> 3) & 1) << i
		p[3] |= ((v >> 4) & 1) << i
		p[2] |= ((v >> 5) & 1) << i
		p[1] |= ((v >> 6) & 1) << i
		p[0] |= ((v >> 7) & 1) << i
	}
	return p
}

//ct:strict
//go:noinline
func sboxTopLinear(p bitPlanes) sboxTopState {
	x0, x1, x2, x3, x4, x5, x6, x7 := p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]
	y14 := x3 ^ x5
	y13 := x0 ^ x6
	y9 := x0 ^ x3
	y8 := x0 ^ x5
	t0 := x1 ^ x2
	y1 := t0 ^ x7
	y4 := y1 ^ x3
	y12 := y13 ^ y14
	y2 := y1 ^ x0
	y5 := y1 ^ x6
	y3 := y5 ^ y8
	t1 := x4 ^ y12
	y15 := t1 ^ x5
	y20 := t1 ^ x1
	y6 := y15 ^ x7
	y10 := y15 ^ t0
	y11 := y20 ^ y9
	y7 := x7 ^ y11
	y17 := y10 ^ y11
	y19 := y10 ^ y8
	y16 := t0 ^ y11
	y21 := y13 ^ y16
	y18 := x0 ^ y16
	return sboxTopState{
		x7: x7, y1: y1, y2: y2, y3: y3, y4: y4, y5: y5, y6: y6, y7: y7,
		y8: y8, y9: y9, y10: y10, y11: y11, y12: y12, y13: y13, y14: y14,
		y15: y15, y16: y16, y17: y17, y18: y18, y19: y19, y20: y20, y21: y21,
	}
}

//ct:strict
//go:noinline
func sboxMiddleNonlinear(s sboxTopState) sboxMidState {
	t2 := s.y12 & s.y15
	t4 := (s.y3 & s.y6) ^ t2
	t6 := (s.y4 & s.x7) ^ t2
	t7 := s.y13 & s.y16
	t9 := (s.y5 & s.y1) ^ t7
	t11 := (s.y2 & s.y7) ^ t7
	t12 := s.y9 & s.y11
	t14 := (s.y14 & s.y17) ^ t12
	t16 := (s.y8 & s.y10) ^ t12
	t21 := (t4 ^ t14) ^ s.y20
	t22 := (t6 ^ t16) ^ s.y19
	t23 := (t9 ^ t14) ^ s.y21
	t24 := (t11 ^ t16) ^ s.y18

	t25 := t21 ^ t22
	t26 := t21 & t23
	t27 := t24 ^ t26
	t29 := (t25 & t27) ^ t22
	t33 := ((t22 ^ t26) & (t23 ^ t24)) ^ t24
	t36 := t24 & (t27 ^ t33)
	t37 := t36 ^ (t23 ^ t33)
	t40 := t25 ^ (t29 & (t27 ^ t36))

	t41 := t40 ^ t37
	t42 := t29 ^ t33
	t43 := t29 ^ t40
	t44 := t33 ^ t37
	t45 := t42 ^ t41
	return sboxMidState{
		z0: t44 & s.y15, z1: t37 & s.y6, z2: t33 & s.x7, z3: t43 & s.y16,
		z4: t40 & s.y1, z5: t29 & s.y7, z6: t42 & s.y11, z7: t45 & s.y17,
		z8: t41 & s.y10, z9: t44 & s.y12, z10: t37 & s.y3, z11: t33 & s.y4,
		z12: t43 & s.y13, z13: t40 & s.y5, z14: t29 & s.y2, z15: t42 & s.y9,
		z16: t45 & s.y14, z17: t41 & s.y8,
	}
}

//ct:strict
//go:noinline
func sboxBottomLinear(m sboxMidState) bitPlanes {
	t46 := m.z15 ^ m.z16
	t47 := m.z10 ^ m.z11
	t48 := m.z5 ^ m.z13
	t49 := m.z9 ^ m.z10
	t50 := m.z2 ^ m.z12
	t51 := m.z2 ^ m.z5
	t52 := m.z7 ^ m.z8
	t53 := m.z0 ^ m.z3
	t54 := m.z6 ^ m.z7
	t55 := m.z16 ^ m.z17
	t56 := m.z12 ^ t48
	t57 := t50 ^ t53
	t58 := m.z4 ^ t46
	t59 := m.z3 ^ t54
	t60 := t46 ^ t57
	t61 := m.z14 ^ t57
	t62 := t52 ^ t58
	t63 := t49 ^ t58
	t64 := m.z4 ^ t59
	t65 := t61 ^ t62
	t66 := m.z1 ^ t63

	s0 := t59 ^ t63
	s6 := ^(t56 ^ t62)
	s7 := ^(t48 ^ t60)
	t67 := t64 ^ t65
	s3 := t53 ^ t66
	s4 := t51 ^ t66
	s5 := t47 ^ t65
	s1 := ^(t64 ^ s3)
	s2 := ^(t55 ^ t67)
	return bitPlanes{s0, s1, s2, s3, s4, s5, s6, s7}
}

//ct:strict
//go:noinline
func sboxUnpack(s bitPlanes) [16]byte {
	var out [16]byte
	for i := range 16 { // ct:public-loop
		var v uint8
		v |= uint8((s[7]>>i)&1) << 0
		v |= uint8((s[6]>>i)&1) << 1
		v |= uint8((s[5]>>i)&1) << 2
		v |= uint8((s[4]>>i)&1) << 3
		v |= uint8((s[3]>>i)&1) << 4
		v |= uint8((s[2]>>i)&1) << 5
		v |= uint8((s[1]>>i)&1) << 6
		v |= uint8((s[0]>>i)&1) << 7
		out[i] = v
	}
	return out
}

// aesSBoxBitsliced evaluates the AES SubBytes S-box on all 16 bytes in constant time
// using Boyar-Peralta tower-field decomposition with zero lookup tables and zero secret branches.
//
//ct:strict
//go:noinline
func aesSBoxBitsliced(in [16]byte) [16]byte {
	return sboxUnpack(sboxBottomLinear(sboxMiddleNonlinear(sboxTopLinear(sboxPack(in)))))
}

// xtime multiplies b by x in GF(2^8) mod x^8 + x^4 + x^3 + x + 1 without branches.
//
//ct:strict
//go:noinline
func xtime(b uint8) uint8 {
	return kernels.AEGISXTime(b)
}

// AESRound computes one AES encryption round: AddRoundKey(MixColumns(ShiftRows(SubBytes(st))), rk),
// using hardware AES-NI / ARMv8 Crypto leaves when available with constant-time bitsliced fallback.
//
//ct:strict
//go:noinline
func AESRound(st, rk [16]byte) [16]byte {
	return aesRoundArch(st, rk)
}

//ct:strict
//go:noinline
func aesRoundBitslice(st, rk [16]byte) [16]byte {
	s := aesSBoxBitsliced(st)

	var sr [16]byte
	sr[0], sr[1], sr[2], sr[3] = s[0], s[5], s[10], s[15]
	sr[4], sr[5], sr[6], sr[7] = s[4], s[9], s[14], s[3]
	sr[8], sr[9], sr[10], sr[11] = s[8], s[13], s[2], s[7]
	sr[12], sr[13], sr[14], sr[15] = s[12], s[1], s[6], s[11]

	var out [16]byte
	for c := range 4 { // ct:public-loop
		i := c * 4
		a0, a1, a2, a3 := sr[i], sr[i+1], sr[i+2], sr[i+3]
		t := a0 ^ a1 ^ a2 ^ a3
		out[i] = a0 ^ t ^ xtime(a0^a1) ^ rk[i]
		out[i+1] = a1 ^ t ^ xtime(a1^a2) ^ rk[i+1]
		out[i+2] = a2 ^ t ^ xtime(a2^a3) ^ rk[i+2]
		out[i+3] = a3 ^ t ^ xtime(a3^a0) ^ rk[i+3]
	}
	return out
}

//ct:strict
//go:noinline
func aegisUpdateBitslice(s *state, m [16]byte) {
	tmp := aesRoundBitslice(s[5], xor16(s[0], m))
	s[5] = aesRoundBitslice(s[4], s[5])
	s[4] = aesRoundBitslice(s[3], s[4])
	s[3] = aesRoundBitslice(s[2], s[3])
	s[2] = aesRoundBitslice(s[1], s[2])
	s[1] = aesRoundBitslice(s[0], s[1])
	s[0] = tmp
}
