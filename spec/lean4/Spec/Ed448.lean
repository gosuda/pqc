import Std.Tactic.BVDecide

namespace Spec.Ed448

-- =============================================================================
-- 1. Constant-time conditional move on a 64-bit Goldilocks field limb
-- =============================================================================

def ed448FeCMovLimb (dst src cond : BitVec 64) : BitVec 64 :=
  let mask := BitVec.ofNat 64 0 - (cond &&& BitVec.ofNat 64 1)
  (src &&& mask) ||| (dst &&& BitVec.not mask)

theorem ed448FeCMovLimb_zero (dst src : BitVec 64) :
    ed448FeCMovLimb dst src (BitVec.ofNat 64 0) = dst := by
  simp only [ed448FeCMovLimb]
  bv_decide

#print axioms ed448FeCMovLimb_zero

theorem ed448FeCMovLimb_one (dst src : BitVec 64) :
    ed448FeCMovLimb dst src (BitVec.ofNat 64 1) = src := by
  simp only [ed448FeCMovLimb]
  bv_decide

#print axioms ed448FeCMovLimb_one

theorem ed448FeCMovLimb_same (a cond : BitVec 64)
    (hc : BitVec.ule cond (BitVec.ofNat 64 1) = true) :
    ed448FeCMovLimb a a cond = a := by
  simp only [ed448FeCMovLimb]
  bv_decide

#print axioms ed448FeCMovLimb_same

-- =============================================================================
-- 2. Constant-time 4-bit window table selection equality mask
-- =============================================================================

def ed448WindowSelectMask (nibble idx : BitVec 8) : BitVec 64 :=
  let diff := nibble.zeroExtend 64 ^^^ idx.zeroExtend 64
  let nz := (diff ||| (BitVec.ofNat 64 0 - diff)) >>> 63
  let eq := BitVec.ofNat 64 1 ^^^ nz
  BitVec.ofNat 64 0 - eq

theorem ed448WindowSelectMask_spec (nibble idx : BitVec 8) :
    ed448WindowSelectMask nibble idx =
      if nibble == idx then BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF else BitVec.ofNat 64 0 := by
  simp only [ed448WindowSelectMask]
  bv_decide

#print axioms ed448WindowSelectMask_spec

theorem ed448WindowSelectMask_self (nibble : BitVec 8) :
    ed448WindowSelectMask nibble nibble = BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF := by
  simp only [ed448WindowSelectMask]
  bv_decide

#print axioms ed448WindowSelectMask_self

-- =============================================================================
-- 3. Non-malleability canonical scalar check (s < L with top byte 56 == 0)
-- =============================================================================

def ed448OrderL : Nat :=
  0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffff7cca23e9c44edb49aed63690216cc2728dc58f552378c292ab5844f3

def ed448ScalarHighCanonical (topByte borrow : BitVec 8) : BitVec 8 :=
  let topZero := BitVec.ofNat 8 1 ^^^ ((topByte ||| (BitVec.ofNat 8 0 - topByte)) >>> 7)
  topZero &&& (borrow &&& BitVec.ofNat 8 1)

theorem ed448ScalarHighCanonical_spec (topByte borrow : BitVec 8)
    (hb : BitVec.ule borrow (BitVec.ofNat 8 1) = true) :
    ed448ScalarHighCanonical topByte borrow =
      if topByte == BitVec.ofNat 8 0 && borrow == BitVec.ofNat 8 1 then
        BitVec.ofNat 8 1
      else
        BitVec.ofNat 8 0 := by
  simp only [ed448ScalarHighCanonical]
  bv_decide

#print axioms ed448ScalarHighCanonical_spec

theorem ed448ScalarCanonical_lt_orderL (low448 topByte : Nat) (hLow : low448 < 2 ^ 448) :
    (topByte = 0 ∧ low448 < ed448OrderL) ↔ low448 + topByte * 2 ^ 448 < ed448OrderL := by
  have hL : ed448OrderL < 2 ^ 448 := by decide
  constructor
  · intro ⟨ht, hlt⟩
    rw [ht]
    omega
  · intro h
    have ht : topByte = 0 := by omega
    refine ⟨ht, ?_⟩
    rw [ht] at h
    omega

#print axioms ed448ScalarCanonical_lt_orderL

end Spec.Ed448
