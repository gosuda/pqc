import Std.Tactic.BVDecide

namespace Spec.AEAD

-- =============================================================================
-- 1. AEGIS-256 / AES GF(2^8) multiplication by x mod (x^8 + x^4 + x^3 + x + 1)
-- =============================================================================

def aegisXTime (b : BitVec 8) : BitVec 8 :=
  let b16 := b.zeroExtend 16
  let hi := b16 >>> 7
  let mask := BitVec.ofNat 16 0 - hi
  ((b16 <<< 1) ^^^ (BitVec.ofNat 16 0x1b &&& mask)).truncate 8

theorem aegisXTime_spec (b : BitVec 8) :
    aegisXTime b =
      if (b &&& BitVec.ofNat 8 0x80) != BitVec.ofNat 8 0 then
        (b <<< 1) ^^^ BitVec.ofNat 8 0x1b
      else
        b <<< 1 := by
  simp only [aegisXTime]
  bv_decide

#print axioms aegisXTime_spec

theorem aegisXTime_linear (a b : BitVec 8) :
    aegisXTime (a ^^^ b) = aegisXTime a ^^^ aegisXTime b := by
  simp only [aegisXTime]
  bv_decide

#print axioms aegisXTime_linear

theorem aegisXTime_zero :
    aegisXTime (BitVec.ofNat 8 0) = BitVec.ofNat 8 0 := by
  simp only [aegisXTime]
  bv_decide

#print axioms aegisXTime_zero

theorem aegisXTime_msb :
    aegisXTime (BitVec.ofNat 8 0x80) = BitVec.ofNat 8 0x1b := by
  simp only [aegisXTime]
  bv_decide

#print axioms aegisXTime_msb

-- =============================================================================
-- 2. RFC 8452 POLYVAL constant-time GF(2^128) step (x^-1 = 0xE100000000000000 << 64)
-- =============================================================================

def polyvalInvXHi : BitVec 64 := BitVec.ofNat 64 0xE100000000000000

def polyvalMulStepLo (zlo zhi alo ahi bit : BitVec 64) : BitVec 64 :=
  let bitMask := BitVec.ofNat 64 0 - (bit &&& BitVec.ofNat 64 1)
  let tlo := zlo ^^^ (alo &&& bitMask)
  let thi := zhi ^^^ (ahi &&& bitMask)
  (tlo >>> 1) ||| (thi <<< 63)

def polyvalMulStepHi (zlo zhi alo ahi bit : BitVec 64) : BitVec 64 :=
  let bitMask := BitVec.ofNat 64 0 - (bit &&& BitVec.ofNat 64 1)
  let tlo := zlo ^^^ (alo &&& bitMask)
  let thi := zhi ^^^ (ahi &&& bitMask)
  let redMask := BitVec.ofNat 64 0 - (tlo &&& BitVec.ofNat 64 1)
  (thi >>> 1) ^^^ (polyvalInvXHi &&& redMask)

theorem polyvalMulStep_eq_ref128 (zlo zhi alo ahi bit : BitVec 64)
    (hb : BitVec.ule bit (BitVec.ofNat 64 1) = true) :
    let z128 := (zhi.zeroExtend 128 <<< 64) ||| zlo.zeroExtend 128
    let a128 := (ahi.zeroExtend 128 <<< 64) ||| alo.zeroExtend 128
    let invX128 := polyvalInvXHi.zeroExtend 128 <<< 64
    let t := if bit == BitVec.ofNat 64 1 then z128 ^^^ a128 else z128
    let ref := if (t &&& BitVec.ofNat 128 1) == BitVec.ofNat 128 1 then (t >>> 1) ^^^ invX128 else t >>> 1
    let got := ((polyvalMulStepHi zlo zhi alo ahi bit).zeroExtend 128 <<< 64) |||
      (polyvalMulStepLo zlo zhi alo ahi bit).zeroExtend 128
    got = ref := by
  simp only [polyvalMulStepLo, polyvalMulStepHi, polyvalInvXHi]
  bv_decide

#print axioms polyvalMulStep_eq_ref128

theorem polyvalMulStep_zero_bit_zero_z (alo ahi : BitVec 64) :
    polyvalMulStepLo (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) alo ahi (BitVec.ofNat 64 0) = BitVec.ofNat 64 0 ∧
    polyvalMulStepHi (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) alo ahi (BitVec.ofNat 64 0) = BitVec.ofNat 64 0 := by
  simp only [polyvalMulStepLo, polyvalMulStepHi, polyvalInvXHi]
  bv_decide

#print axioms polyvalMulStep_zero_bit_zero_z

theorem polyvalMulStep_invX_one (alo ahi : BitVec 64) :
    polyvalMulStepLo (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) alo ahi (BitVec.ofNat 64 0) = BitVec.ofNat 64 0 ∧
    polyvalMulStepHi (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) alo ahi (BitVec.ofNat 64 0) = polyvalInvXHi := by
  simp only [polyvalMulStepLo, polyvalMulStepHi, polyvalInvXHi]
  bv_decide

#print axioms polyvalMulStep_invX_one

-- =============================================================================
-- 3. QF_UFBV abstract AES round and RFC 10032 AEGIS-256 6-state update
-- =============================================================================

def aesRoundUF (aesCore : BitVec 128 → BitVec 128) (st rk : BitVec 128) : BitVec 128 :=
  aesCore st ^^^ rk

def aegisUpdateUF (aesCore : BitVec 128 → BitVec 128)
    (s0 s1 s2 s3 s4 s5 m0 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  (aesRoundUF aesCore s5 (s0 ^^^ m0),
   aesRoundUF aesCore s0 s1,
   aesRoundUF aesCore s1 s2,
   aesRoundUF aesCore s2 s3,
   aesRoundUF aesCore s3 s4,
   aesRoundUF aesCore s4 s5)

theorem aesRoundUF_rk_xor (aesCore : BitVec 128 → BitVec 128) (st rk1 rk2 : BitVec 128) :
    aesRoundUF aesCore st (rk1 ^^^ rk2) = aesRoundUF aesCore st rk1 ^^^ rk2 := by
  simp only [aesRoundUF]
  generalize aesCore st = c
  bv_decide

#print axioms aesRoundUF_rk_xor

theorem aesRoundUF_zero_rk (aesCore : BitVec 128 → BitVec 128) (st : BitVec 128) :
    aesRoundUF aesCore st (BitVec.ofNat 128 0) = aesCore st := by
  simp only [aesRoundUF]
  generalize aesCore st = c
  bv_decide

#print axioms aesRoundUF_zero_rk

theorem aesRoundUF_cancel_rk (aesCore : BitVec 128 → BitVec 128) (st rk : BitVec 128) :
    aesRoundUF aesCore st rk ^^^ rk = aesCore st := by
  simp only [aesRoundUF]
  generalize aesCore st = c
  bv_decide

#print axioms aesRoundUF_cancel_rk

theorem aegisUpdateUF_zero_msg_s0 (aesCore : BitVec 128 → BitVec 128)
    (s0 s1 s2 s3 s4 s5 : BitVec 128) :
    (aegisUpdateUF aesCore s0 s1 s2 s3 s4 s5 (BitVec.ofNat 128 0)).1 =
      aesRoundUF aesCore s5 s0 := by
  simp only [aegisUpdateUF, aesRoundUF]
  generalize aesCore s5 = c
  bv_decide

#print axioms aegisUpdateUF_zero_msg_s0

theorem aegisUpdateUF_msg_linearity (aesCore : BitVec 128 → BitVec 128)
    (s0 s1 s2 s3 s4 s5 m1 m2 : BitVec 128) :
    (aegisUpdateUF aesCore s0 s1 s2 s3 s4 s5 (m1 ^^^ m2)).1 =
      (aegisUpdateUF aesCore s0 s1 s2 s3 s4 s5 m1).1 ^^^ m2 := by
  simp only [aegisUpdateUF, aesRoundUF]
  generalize aesCore s5 = c
  bv_decide

#print axioms aegisUpdateUF_msg_linearity

theorem aegisUpdateUF_tail_msg_indep (aesCore : BitVec 128 → BitVec 128)
    (s0 s1 s2 s3 s4 s5 m1 m2 : BitVec 128) :
    (aegisUpdateUF aesCore s0 s1 s2 s3 s4 s5 m1).2 =
      (aegisUpdateUF aesCore s0 s1 s2 s3 s4 s5 m2).2 := rfl

#print axioms aegisUpdateUF_tail_msg_indep

-- =============================================================================
-- 4. Full FIPS 197 QF_BV AES SubBytes, ShiftRows, MixColumns, and AESRound
-- =============================================================================

private def aesGFMulLoop (n : Nat) (acc a b : BitVec 8) : BitVec 8 :=
  match n with
  | 0 => acc
  | k + 1 =>
    let bit := b &&& BitVec.ofNat 8 1
    let mask := BitVec.ofNat 8 0 - bit
    aesGFMulLoop k (acc ^^^ (a &&& mask)) (aegisXTime a) (b >>> 1)

def aesGFMul (a b : BitVec 8) : BitVec 8 :=
  aesGFMulLoop 8 (BitVec.ofNat 8 0) a b

private def aesBind (v : BitVec 8) (k : BitVec 8 → BitVec 8) : BitVec 8 :=
  k v

-- Multiplicative inverse in GF(2^8) via Fermat's Little Theorem: x^254 (with 0^254 = 0).
def aesGFInv (x : BitVec 8) : BitVec 8 :=
  aesBind (aesGFMul x x) fun x2 =>
  aesBind (aesGFMul x2 x) fun x3 =>
  aesBind (aesGFMul x3 x3) fun x6 =>
  aesBind (aesGFMul x6 x6) fun x12 =>
  aesBind (aesGFMul x12 x2) fun x14 =>
  aesBind (aesGFMul x14 x) fun x15 =>
  aesBind (aesGFMul x15 x15) fun x30 =>
  aesBind (aesGFMul x30 x30) fun x60 =>
  aesBind (aesGFMul x60 x60) fun x120 =>
  aesBind (aesGFMul x120 x120) fun x240 =>
  aesGFMul x240 x14

def aesSBoxByte (x : BitVec 8) : BitVec 8 :=
  let b := aesGFInv x
  let b1 := (b <<< 1) ||| (b >>> 7)
  let b2 := (b <<< 2) ||| (b >>> 6)
  let b3 := (b <<< 3) ||| (b >>> 5)
  let b4 := (b <<< 4) ||| (b >>> 4)
  b ^^^ b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ BitVec.ofNat 8 0x63

def aesGetByte (st : BitVec 128) (i : Nat) : BitVec 8 :=
  (st >>> (8 * i)).truncate 8

def aesPackBytes (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) : BitVec 128 :=
  b0.zeroExtend 128 |||
  (b1.zeroExtend 128 <<< 8) |||
  (b2.zeroExtend 128 <<< 16) |||
  (b3.zeroExtend 128 <<< 24) |||
  (b4.zeroExtend 128 <<< 32) |||
  (b5.zeroExtend 128 <<< 40) |||
  (b6.zeroExtend 128 <<< 48) |||
  (b7.zeroExtend 128 <<< 56) |||
  (b8.zeroExtend 128 <<< 64) |||
  (b9.zeroExtend 128 <<< 72) |||
  (b10.zeroExtend 128 <<< 80) |||
  (b11.zeroExtend 128 <<< 88) |||
  (b12.zeroExtend 128 <<< 96) |||
  (b13.zeroExtend 128 <<< 104) |||
  (b14.zeroExtend 128 <<< 112) |||
  (b15.zeroExtend 128 <<< 120)

def aesSubBytes (st : BitVec 128) : BitVec 128 :=
  aesPackBytes
    (aesSBoxByte (aesGetByte st 0)) (aesSBoxByte (aesGetByte st 1))
    (aesSBoxByte (aesGetByte st 2)) (aesSBoxByte (aesGetByte st 3))
    (aesSBoxByte (aesGetByte st 4)) (aesSBoxByte (aesGetByte st 5))
    (aesSBoxByte (aesGetByte st 6)) (aesSBoxByte (aesGetByte st 7))
    (aesSBoxByte (aesGetByte st 8)) (aesSBoxByte (aesGetByte st 9))
    (aesSBoxByte (aesGetByte st 10)) (aesSBoxByte (aesGetByte st 11))
    (aesSBoxByte (aesGetByte st 12)) (aesSBoxByte (aesGetByte st 13))
    (aesSBoxByte (aesGetByte st 14)) (aesSBoxByte (aesGetByte st 15))

def aesShiftRows (st : BitVec 128) : BitVec 128 :=
  aesPackBytes
    (aesGetByte st 0) (aesGetByte st 5) (aesGetByte st 10) (aesGetByte st 15)
    (aesGetByte st 4) (aesGetByte st 9) (aesGetByte st 14) (aesGetByte st 3)
    (aesGetByte st 8) (aesGetByte st 13) (aesGetByte st 2) (aesGetByte st 7)
    (aesGetByte st 12) (aesGetByte st 1) (aesGetByte st 6) (aesGetByte st 11)

def aesMixColumn (a0 a1 a2 a3 : BitVec 8) : BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 :=
  let t := a0 ^^^ a1 ^^^ a2 ^^^ a3
  (a0 ^^^ t ^^^ aegisXTime (a0 ^^^ a1),
   a1 ^^^ t ^^^ aegisXTime (a1 ^^^ a2),
   a2 ^^^ t ^^^ aegisXTime (a2 ^^^ a3),
   a3 ^^^ t ^^^ aegisXTime (a3 ^^^ a0))

def aesMixColumns (st : BitVec 128) : BitVec 128 :=
  let c0 := aesMixColumn (aesGetByte st 0) (aesGetByte st 1) (aesGetByte st 2) (aesGetByte st 3)
  let c1 := aesMixColumn (aesGetByte st 4) (aesGetByte st 5) (aesGetByte st 6) (aesGetByte st 7)
  let c2 := aesMixColumn (aesGetByte st 8) (aesGetByte st 9) (aesGetByte st 10) (aesGetByte st 11)
  let c3 := aesMixColumn (aesGetByte st 12) (aesGetByte st 13) (aesGetByte st 14) (aesGetByte st 15)
  aesPackBytes
    c0.1 c0.2.1 c0.2.2.1 c0.2.2.2
    c1.1 c1.2.1 c1.2.2.1 c1.2.2.2
    c2.1 c2.2.1 c2.2.2.1 c2.2.2.2
    c3.1 c3.2.1 c3.2.2.1 c3.2.2.2

def aesCoreConcrete (st : BitVec 128) : BitVec 128 :=
  aesMixColumns (aesShiftRows (aesSubBytes st))

def aesRoundConcrete (st rk : BitVec 128) : BitVec 128 :=
  aesRoundUF aesCoreConcrete st rk

theorem aesSBoxByte_zero :
    aesSBoxByte (BitVec.ofNat 8 0x00) = BitVec.ofNat 8 0x63 := by
  have h0 : aesGFMul (BitVec.ofNat 8 0x00) (BitVec.ofNat 8 0x00) = BitVec.ofNat 8 0x00 := by decide
  have hinv : aesGFInv (BitVec.ofNat 8 0x00) = BitVec.ofNat 8 0x00 := by
    unfold aesGFInv
    rw [h0]; dsimp only [aesBind]
    rw [h0]; dsimp only [aesBind]
    rw [h0]; dsimp only [aesBind]
    rw [h0]; dsimp only [aesBind]
    rw [h0]; dsimp only [aesBind]
    rw [h0]; dsimp only [aesBind]
    rw [h0]; dsimp only [aesBind]
    rw [h0]; dsimp only [aesBind]
    rw [h0]; dsimp only [aesBind]
    rw [h0]; dsimp only [aesBind]
    exact h0
  rw [aesSBoxByte, hinv]
  decide

#print axioms aesSBoxByte_zero

theorem aesSBoxByte_53 :
    aesSBoxByte (BitVec.ofNat 8 0x53) = BitVec.ofNat 8 0xed := by
  have h2   : aesGFMul (BitVec.ofNat 8 0x53) (BitVec.ofNat 8 0x53) = BitVec.ofNat 8 0xb5 := by decide
  have h3   : aesGFMul (BitVec.ofNat 8 0xb5) (BitVec.ofNat 8 0x53) = BitVec.ofNat 8 0xc3 := by decide
  have h6   : aesGFMul (BitVec.ofNat 8 0xc3) (BitVec.ofNat 8 0xc3) = BitVec.ofNat 8 0x34 := by decide
  have h12  : aesGFMul (BitVec.ofNat 8 0x34) (BitVec.ofNat 8 0x34) = BitVec.ofNat 8 0x67 := by decide
  have h14  : aesGFMul (BitVec.ofNat 8 0x67) (BitVec.ofNat 8 0xb5) = BitVec.ofNat 8 0xd5 := by decide
  have h15  : aesGFMul (BitVec.ofNat 8 0xd5) (BitVec.ofNat 8 0x53) = BitVec.ofNat 8 0x4a := by decide
  have h30  : aesGFMul (BitVec.ofNat 8 0x4a) (BitVec.ofNat 8 0x4a) = BitVec.ofNat 8 0xef := by decide
  have h60  : aesGFMul (BitVec.ofNat 8 0xef) (BitVec.ofNat 8 0xef) = BitVec.ofNat 8 0x08 := by decide
  have h120 : aesGFMul (BitVec.ofNat 8 0x08) (BitVec.ofNat 8 0x08) = BitVec.ofNat 8 0x40 := by decide
  have h240 : aesGFMul (BitVec.ofNat 8 0x40) (BitVec.ofNat 8 0x40) = BitVec.ofNat 8 0xab := by decide
  have hm   : aesGFMul (BitVec.ofNat 8 0xab) (BitVec.ofNat 8 0xd5) = BitVec.ofNat 8 0xca := by decide
  have hinv : aesGFInv (BitVec.ofNat 8 0x53) = BitVec.ofNat 8 0xca := by
    unfold aesGFInv
    rw [h2]; dsimp only [aesBind]
    rw [h3]; dsimp only [aesBind]
    rw [h6]; dsimp only [aesBind]
    rw [h12]; dsimp only [aesBind]
    rw [h14]; dsimp only [aesBind]
    rw [h15]; dsimp only [aesBind]
    rw [h30]; dsimp only [aesBind]
    rw [h60]; dsimp only [aesBind]
    rw [h120]; dsimp only [aesBind]
    rw [h240]; dsimp only [aesBind]
    exact hm
  rw [aesSBoxByte, hinv]
  decide

#print axioms aesSBoxByte_53

theorem aesSBoxByte_ff :
    aesSBoxByte (BitVec.ofNat 8 0xff) = BitVec.ofNat 8 0x16 := by
  have h2   : aesGFMul (BitVec.ofNat 8 0xff) (BitVec.ofNat 8 0xff) = BitVec.ofNat 8 0x13 := by decide
  have h3   : aesGFMul (BitVec.ofNat 8 0x13) (BitVec.ofNat 8 0xff) = BitVec.ofNat 8 0x73 := by decide
  have h6   : aesGFMul (BitVec.ofNat 8 0x73) (BitVec.ofNat 8 0x73) = BitVec.ofNat 8 0xd9 := by decide
  have h12  : aesGFMul (BitVec.ofNat 8 0xd9) (BitVec.ofNat 8 0xd9) = BitVec.ofNat 8 0x6b := by decide
  have h14  : aesGFMul (BitVec.ofNat 8 0x6b) (BitVec.ofNat 8 0x13) = BitVec.ofNat 8 0x57 := by decide
  have h15  : aesGFMul (BitVec.ofNat 8 0x57) (BitVec.ofNat 8 0xff) = BitVec.ofNat 8 0x1d := by decide
  have h30  : aesGFMul (BitVec.ofNat 8 0x1d) (BitVec.ofNat 8 0x1d) = BitVec.ofNat 8 0x4a := by decide
  have h60  : aesGFMul (BitVec.ofNat 8 0x4a) (BitVec.ofNat 8 0x4a) = BitVec.ofNat 8 0xef := by decide
  have h120 : aesGFMul (BitVec.ofNat 8 0xef) (BitVec.ofNat 8 0xef) = BitVec.ofNat 8 0x08 := by decide
  have h240 : aesGFMul (BitVec.ofNat 8 0x08) (BitVec.ofNat 8 0x08) = BitVec.ofNat 8 0x40 := by decide
  have hm   : aesGFMul (BitVec.ofNat 8 0x40) (BitVec.ofNat 8 0x57) = BitVec.ofNat 8 0x1c := by decide
  have hinv : aesGFInv (BitVec.ofNat 8 0xff) = BitVec.ofNat 8 0x1c := by
    unfold aesGFInv
    rw [h2]; dsimp only [aesBind]
    rw [h3]; dsimp only [aesBind]
    rw [h6]; dsimp only [aesBind]
    rw [h12]; dsimp only [aesBind]
    rw [h14]; dsimp only [aesBind]
    rw [h15]; dsimp only [aesBind]
    rw [h30]; dsimp only [aesBind]
    rw [h60]; dsimp only [aesBind]
    rw [h120]; dsimp only [aesBind]
    rw [h240]; dsimp only [aesBind]
    exact hm
  rw [aesSBoxByte, hinv]
  decide

#print axioms aesSBoxByte_ff

theorem aesMixColumn_fips197_matrix (a0 a1 a2 a3 : BitVec 8) :
    let m := aesMixColumn a0 a1 a2 a3
    m.1 = aegisXTime a0 ^^^ (aegisXTime a1 ^^^ a1) ^^^ a2 ^^^ a3 ∧
    m.2.1 = a0 ^^^ aegisXTime a1 ^^^ (aegisXTime a2 ^^^ a2) ^^^ a3 ∧
    m.2.2.1 = a0 ^^^ a1 ^^^ aegisXTime a2 ^^^ (aegisXTime a3 ^^^ a3) ∧
    m.2.2.2 = (aegisXTime a0 ^^^ a0) ^^^ a1 ^^^ a2 ^^^ aegisXTime a3 := by
  simp only [aesMixColumn, aegisXTime]
  bv_decide

#print axioms aesMixColumn_fips197_matrix

theorem aesRoundConcrete_eq_uf (st rk : BitVec 128) :
    aesRoundConcrete st rk = aesRoundUF aesCoreConcrete st rk := rfl

#print axioms aesRoundConcrete_eq_uf

end Spec.AEAD
