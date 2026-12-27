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

end Spec.AEAD
