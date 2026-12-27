import Std.Tactic.BVDecide

namespace Spec.X448

-- =============================================================================
-- 1. Constant-time conditional swap on a 64-bit Goldilocks field limb
-- =============================================================================

def x448CSwapStep (a b swap : BitVec 64) : BitVec 64 :=
  let mask := BitVec.ofNat 64 0 - (swap &&& BitVec.ofNat 64 1)
  a ^^^ ((a ^^^ b) &&& mask)

theorem x448CSwapStep_zero (a b : BitVec 64) :
    x448CSwapStep a b (BitVec.ofNat 64 0) = a := by
  simp only [x448CSwapStep]
  bv_decide

#print axioms x448CSwapStep_zero

theorem x448CSwapStep_one (a b : BitVec 64) :
    x448CSwapStep a b (BitVec.ofNat 64 1) = b := by
  simp only [x448CSwapStep]
  bv_decide

#print axioms x448CSwapStep_one

theorem x448CSwapStep_involution (a b swap : BitVec 64)
    (hs : BitVec.ule swap (BitVec.ofNat 64 1) = true) :
    x448CSwapStep (x448CSwapStep a b swap) (x448CSwapStep b a swap) swap = a := by
  simp only [x448CSwapStep]
  bv_decide

#print axioms x448CSwapStep_involution

-- =============================================================================
-- 2. RFC 7748 scalar clamping (byte 0 clears bits 0..1; byte 55 sets bit 7)
-- =============================================================================

def x448ClampLow (b0 : BitVec 8) : BitVec 8 :=
  b0 &&& BitVec.ofNat 8 0xFC

def x448ClampHigh (b55 : BitVec 8) : BitVec 8 :=
  b55 ||| BitVec.ofNat 8 0x80

theorem x448ClampLow_spec (b0 : BitVec 8) :
    (x448ClampLow b0 &&& BitVec.ofNat 8 0x03) = BitVec.ofNat 8 0 ∧
      x448ClampLow (x448ClampLow b0) = x448ClampLow b0 := by
  simp only [x448ClampLow]
  bv_decide

#print axioms x448ClampLow_spec

theorem x448ClampHigh_spec (b55 : BitVec 8) :
    (x448ClampHigh b55 &&& BitVec.ofNat 8 0x80) = BitVec.ofNat 8 0x80 ∧
      x448ClampHigh (x448ClampHigh b55) = x448ClampHigh b55 := by
  simp only [x448ClampHigh]
  bv_decide

#print axioms x448ClampHigh_spec

-- =============================================================================
-- 3. Constant-time all-zero shared secret rejection bitmask (RFC 7748 Sec. 6.2)
-- =============================================================================

def x448ByteNonZeroMask (acc : BitVec 8) : BitVec 8 :=
  (acc ||| (BitVec.ofNat 8 0 - acc)) >>> 7

private theorem bv8_or_zero_iff (x y : BitVec 8) :
    (x ||| y) = BitVec.ofNat 8 0 ↔ x = BitVec.ofNat 8 0 ∧ y = BitVec.ofNat 8 0 := by
  bv_decide

theorem x448ByteNonZeroMask_zero_iff (acc : BitVec 8) :
    x448ByteNonZeroMask acc = BitVec.ofNat 8 0 ↔ acc = BitVec.ofNat 8 0 := by
  simp only [x448ByteNonZeroMask]
  bv_decide

#print axioms x448ByteNonZeroMask_zero_iff

def x448OrFoldPrefix (b : Nat → BitVec 8) : Nat → BitVec 8
  | 0 => BitVec.ofNat 8 0
  | k + 1 => x448OrFoldPrefix b k ||| b k

private theorem x448OrFoldPrefix_zero_iff (b : Nat → BitVec 8) :
    ∀ (n : Nat), x448OrFoldPrefix b n = BitVec.ofNat 8 0 ↔
      ∀ (i : Nat), i < n → b i = BitVec.ofNat 8 0
  | 0 => by
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | k + 1 => by
    rw [x448OrFoldPrefix, bv8_or_zero_iff, x448OrFoldPrefix_zero_iff b k]
    constructor
    · intro ⟨hk, hlast⟩ i hi
      by_cases h : i < k
      · exact hk i h
      · have heq : i = k := by omega
        rw [heq]
        exact hlast
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

def x448AllZeroMask (b : Nat → BitVec 8) : BitVec 8 :=
  x448ByteNonZeroMask (x448OrFoldPrefix b 56)

theorem x448AllZeroMask_zero_iff (b : Nat → BitVec 8) :
    x448AllZeroMask b = BitVec.ofNat 8 0 ↔ ∀ (i : Nat), i < 56 → b i = BitVec.ofNat 8 0 := by
  unfold x448AllZeroMask
  rw [x448ByteNonZeroMask_zero_iff, x448OrFoldPrefix_zero_iff]

#print axioms x448AllZeroMask_zero_iff

-- =============================================================================
-- 4. Radix-2^56 limb addition and subtraction overflow freedom (< 2^56 inputs)
-- =============================================================================

def x448TwoP : BitVec 64 := BitVec.ofNat 64 0x01fffffffffffffe

def x448FeAddLimb (a b : BitVec 64) : BitVec 64 := a + b

def x448FeSubLimb (a b : BitVec 64) : BitVec 64 := (a + x448TwoP) - b

theorem x448FeAddLimb_no_overflow (a b : BitVec 64)
    (ha : BitVec.ult a (BitVec.ofNat 64 0x0100000000000000) = true)
    (hb : BitVec.ult b (BitVec.ofNat 64 0x0100000000000000) = true) :
    (x448FeAddLimb a b).zeroExtend 128 = a.zeroExtend 128 + b.zeroExtend 128 ∧
      BitVec.ult (x448FeAddLimb a b) (BitVec.ofNat 64 0x0200000000000000) = true := by
  simp only [x448FeAddLimb]
  bv_decide

#print axioms x448FeAddLimb_no_overflow

theorem x448FeSubLimb_no_overflow (a b : BitVec 64)
    (ha : BitVec.ult a (BitVec.ofNat 64 0x0100000000000000) = true)
    (hb : BitVec.ult b (BitVec.ofNat 64 0x0100000000000000) = true) :
    (x448FeSubLimb a b).zeroExtend 128 + b.zeroExtend 128 =
      a.zeroExtend 128 + x448TwoP.zeroExtend 128 ∧
      BitVec.ult (x448FeSubLimb a b) (BitVec.ofNat 64 0x0300000000000000) = true := by
  simp only [x448FeSubLimb, x448TwoP]
  bv_decide

#print axioms x448FeSubLimb_no_overflow

end Spec.X448
