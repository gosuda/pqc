import Std.Tactic.BVDecide

namespace Spec.McEliece

-- =============================================================================
-- 0. Shared GF(2)[x] carryless multiplication and degree reduction primitives
-- =============================================================================

def mcPolyTerm (a32 b32 : BitVec 32) (i : Nat) : BitVec 32 :=
  (a32 <<< i) &&& (BitVec.ofNat 32 0 - ((b32 >>> i) &&& BitVec.ofNat 32 1))

def mcPolyTermRef (a32 b32 : BitVec 32) (i : Nat) : BitVec 32 :=
  if ((b32 >>> i) &&& BitVec.ofNat 32 1) != BitVec.ofNat 32 0 then a32 <<< i else BitVec.ofNat 32 0

def mcPolyFold (a32 b32 : BitVec 32) : Nat → BitVec 32
  | 0 => BitVec.ofNat 32 0
  | k + 1 => mcPolyFold a32 b32 k ^^^ mcPolyTerm a32 b32 k

def mcPolyFoldRef (a32 b32 : BitVec 32) : Nat → BitVec 32
  | 0 => BitVec.ofNat 32 0
  | k + 1 => mcPolyFoldRef a32 b32 k ^^^ mcPolyTermRef a32 b32 k

def mcRedStep (poly : BitVec 32) (m deg : Nat) (p : BitVec 32) : BitVec 32 :=
  p ^^^ ((poly <<< (deg - m)) &&& (BitVec.ofNat 32 0 - (p >>> deg)))

def mcRedStepRef (poly : BitVec 32) (m deg : Nat) (p : BitVec 32) : BitVec 32 :=
  if (p >>> deg) != BitVec.ofNat 32 0 then p ^^^ (poly <<< (deg - m)) else p

private theorem bv32_mask_lsb_eq (x s : BitVec 32) :
    x &&& (BitVec.ofNat 32 0 - (s &&& BitVec.ofNat 32 1)) =
      if (s &&& BitVec.ofNat 32 1) != BitVec.ofNat 32 0 then x else BitVec.ofNat 32 0 := by
  bv_decide

private theorem mcPolyTerm_eq_ref (a32 b32 : BitVec 32) (i : Nat) :
    mcPolyTerm a32 b32 i = mcPolyTermRef a32 b32 i :=
  bv32_mask_lsb_eq (a32 <<< i) (b32 >>> i)

private theorem mcPolyFold_eq_ref (a32 b32 : BitVec 32) :
    ∀ (n : Nat), mcPolyFold a32 b32 n = mcPolyFoldRef a32 b32 n
  | 0 => rfl
  | k + 1 => by
    simp only [mcPolyFold, mcPolyFoldRef, mcPolyFold_eq_ref a32 b32 k, mcPolyTerm_eq_ref]

private theorem bv32_xor_interleave (a b c d : BitVec 32) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  bv_decide

private theorem bv32_xor_zero_self :
    BitVec.ofNat 32 0 ^^^ BitVec.ofNat 32 0 = BitVec.ofNat 32 0 := by
  bv_decide

private theorem mcPolyTerm_xor_left (a1 a2 b : BitVec 32) (i : Nat) (hi : i < 13) :
    mcPolyTerm (a1 ^^^ a2) b i = mcPolyTerm a1 b i ^^^ mcPolyTerm a2 b i := by
  unfold mcPolyTerm
  match i, hi with
  | 0, _ => bv_decide
  | 1, _ => bv_decide
  | 2, _ => bv_decide
  | 3, _ => bv_decide
  | 4, _ => bv_decide
  | 5, _ => bv_decide
  | 6, _ => bv_decide
  | 7, _ => bv_decide
  | 8, _ => bv_decide
  | 9, _ => bv_decide
  | 10, _ => bv_decide
  | 11, _ => bv_decide
  | 12, _ => bv_decide

private theorem mcPolyTerm_xor_right (a b1 b2 : BitVec 32) (i : Nat) (hi : i < 13) :
    mcPolyTerm a (b1 ^^^ b2) i = mcPolyTerm a b1 i ^^^ mcPolyTerm a b2 i := by
  unfold mcPolyTerm
  match i, hi with
  | 0, _ => bv_decide
  | 1, _ => bv_decide
  | 2, _ => bv_decide
  | 3, _ => bv_decide
  | 4, _ => bv_decide
  | 5, _ => bv_decide
  | 6, _ => bv_decide
  | 7, _ => bv_decide
  | 8, _ => bv_decide
  | 9, _ => bv_decide
  | 10, _ => bv_decide
  | 11, _ => bv_decide
  | 12, _ => bv_decide

private theorem mcPolyTerm_zero_left (b : BitVec 32) (i : Nat) (hi : i < 13) :
    mcPolyTerm (BitVec.ofNat 32 0) b i = BitVec.ofNat 32 0 := by
  unfold mcPolyTerm
  match i, hi with
  | 0, _ => bv_decide
  | 1, _ => bv_decide
  | 2, _ => bv_decide
  | 3, _ => bv_decide
  | 4, _ => bv_decide
  | 5, _ => bv_decide
  | 6, _ => bv_decide
  | 7, _ => bv_decide
  | 8, _ => bv_decide
  | 9, _ => bv_decide
  | 10, _ => bv_decide
  | 11, _ => bv_decide
  | 12, _ => bv_decide

private theorem mcPolyTerm_zero_right (a : BitVec 32) (i : Nat) (hi : i < 13) :
    mcPolyTerm a (BitVec.ofNat 32 0) i = BitVec.ofNat 32 0 := by
  unfold mcPolyTerm
  match i, hi with
  | 0, _ => bv_decide
  | 1, _ => bv_decide
  | 2, _ => bv_decide
  | 3, _ => bv_decide
  | 4, _ => bv_decide
  | 5, _ => bv_decide
  | 6, _ => bv_decide
  | 7, _ => bv_decide
  | 8, _ => bv_decide
  | 9, _ => bv_decide
  | 10, _ => bv_decide
  | 11, _ => bv_decide
  | 12, _ => bv_decide

private theorem mcPolyFold_xor_left (a1 a2 b : BitVec 32) :
    ∀ (n : Nat), n ≤ 13 → mcPolyFold (a1 ^^^ a2) b n = mcPolyFold a1 b n ^^^ mcPolyFold a2 b n
  | 0, _ => by simp only [mcPolyFold, bv32_xor_zero_self]
  | k + 1, hk => by
    simp only [mcPolyFold]
    rw [mcPolyFold_xor_left a1 a2 b k (by omega), mcPolyTerm_xor_left a1 a2 b k (by omega), bv32_xor_interleave]

private theorem mcPolyFold_xor_right (a b1 b2 : BitVec 32) :
    ∀ (n : Nat), n ≤ 13 → mcPolyFold a (b1 ^^^ b2) n = mcPolyFold a b1 n ^^^ mcPolyFold a b2 n
  | 0, _ => by simp only [mcPolyFold, bv32_xor_zero_self]
  | k + 1, hk => by
    simp only [mcPolyFold]
    rw [mcPolyFold_xor_right a b1 b2 k (by omega), mcPolyTerm_xor_right a b1 b2 k (by omega), bv32_xor_interleave]

private theorem mcPolyFold_zero_left (b : BitVec 32) :
    ∀ (n : Nat), n ≤ 13 → mcPolyFold (BitVec.ofNat 32 0) b n = BitVec.ofNat 32 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [mcPolyFold]
    rw [mcPolyFold_zero_left b k (by omega), mcPolyTerm_zero_left b k (by omega), bv32_xor_zero_self]

private theorem mcPolyFold_zero_right (a : BitVec 32) :
    ∀ (n : Nat), n ≤ 13 → mcPolyFold a (BitVec.ofNat 32 0) n = BitVec.ofNat 32 0
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [mcPolyFold]
    rw [mcPolyFold_zero_right a k (by omega), mcPolyTerm_zero_right a k (by omega), bv32_xor_zero_self]

private theorem bv32_red_noop (p q : BitVec 32) :
    p ^^^ (q &&& (BitVec.ofNat 32 0 - BitVec.ofNat 32 0)) = p := by
  bv_decide

private theorem mcRedStep_noop (poly : BitVec 32) (m deg : Nat) (p : BitVec 32)
    (h : p >>> deg = BitVec.ofNat 32 0) :
    mcRedStep poly m deg p = p := by
  unfold mcRedStep
  rw [h]
  exact bv32_red_noop p (poly <<< (deg - m))

private theorem bv16_zext_xor (x y : BitVec 16) :
    (x ^^^ y).zeroExtend 32 = x.zeroExtend 32 ^^^ y.zeroExtend 32 := by
  bv_decide

private theorem bv16_zero_zext :
    (BitVec.ofNat 16 0).zeroExtend 32 = BitVec.ofNat 32 0 := by
  bv_decide

-- =============================================================================
-- 1. Classic McEliece GF(2^12) multiplication mod x^12 + x^3 + 1 (0x1009)
-- =============================================================================

def mcPoly12 : BitVec 32 := BitVec.ofNat 32 0x1009

def mcPolyProd12 (a b : BitVec 16) : BitVec 32 :=
  mcPolyFold (a.zeroExtend 32) (b.zeroExtend 32) 12

def mcReduce12 (p : BitVec 32) : BitVec 32 :=
  mcRedStep mcPoly12 12 12 (
  mcRedStep mcPoly12 12 13 (
  mcRedStep mcPoly12 12 14 (
  mcRedStep mcPoly12 12 15 (
  mcRedStep mcPoly12 12 16 (
  mcRedStep mcPoly12 12 17 (
  mcRedStep mcPoly12 12 18 (
  mcRedStep mcPoly12 12 19 (
  mcRedStep mcPoly12 12 20 (
  mcRedStep mcPoly12 12 21 (
  mcRedStep mcPoly12 12 22 p))))))))))

def mcelieceGFMul12 (a b : BitVec 16) : BitVec 16 :=
  (mcReduce12 (mcPolyProd12 a b)).truncate 16

def mcelieceGFMul12Ref (a b : BitVec 16) : BitVec 16 :=
  (mcRedStepRef mcPoly12 12 12 (
  mcRedStepRef mcPoly12 12 13 (
  mcRedStepRef mcPoly12 12 14 (
  mcRedStepRef mcPoly12 12 15 (
  mcRedStepRef mcPoly12 12 16 (
  mcRedStepRef mcPoly12 12 17 (
  mcRedStepRef mcPoly12 12 18 (
  mcRedStepRef mcPoly12 12 19 (
  mcRedStepRef mcPoly12 12 20 (
  mcRedStepRef mcPoly12 12 21 (
  mcRedStepRef mcPoly12 12 22 (
  mcPolyFoldRef (a.zeroExtend 32) (b.zeroExtend 32) 12)))))))))))).truncate 16

private theorem mcRed12_22 (p : BitVec 32) (h : p >>> 23 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 22 p = mcRedStepRef mcPoly12 12 22 p ∧
    mcRedStep mcPoly12 12 22 p >>> 22 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_21 (p : BitVec 32) (h : p >>> 22 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 21 p = mcRedStepRef mcPoly12 12 21 p ∧
    mcRedStep mcPoly12 12 21 p >>> 21 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_20 (p : BitVec 32) (h : p >>> 21 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 20 p = mcRedStepRef mcPoly12 12 20 p ∧
    mcRedStep mcPoly12 12 20 p >>> 20 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_19 (p : BitVec 32) (h : p >>> 20 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 19 p = mcRedStepRef mcPoly12 12 19 p ∧
    mcRedStep mcPoly12 12 19 p >>> 19 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_18 (p : BitVec 32) (h : p >>> 19 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 18 p = mcRedStepRef mcPoly12 12 18 p ∧
    mcRedStep mcPoly12 12 18 p >>> 18 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_17 (p : BitVec 32) (h : p >>> 18 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 17 p = mcRedStepRef mcPoly12 12 17 p ∧
    mcRedStep mcPoly12 12 17 p >>> 17 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_16 (p : BitVec 32) (h : p >>> 17 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 16 p = mcRedStepRef mcPoly12 12 16 p ∧
    mcRedStep mcPoly12 12 16 p >>> 16 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_15 (p : BitVec 32) (h : p >>> 16 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 15 p = mcRedStepRef mcPoly12 12 15 p ∧
    mcRedStep mcPoly12 12 15 p >>> 15 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_14 (p : BitVec 32) (h : p >>> 15 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 14 p = mcRedStepRef mcPoly12 12 14 p ∧
    mcRedStep mcPoly12 12 14 p >>> 14 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_13 (p : BitVec 32) (h : p >>> 14 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 13 p = mcRedStepRef mcPoly12 12 13 p ∧
    mcRedStep mcPoly12 12 13 p >>> 13 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcRed12_12 (p : BitVec 32) (h : p >>> 13 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly12 12 12 p = mcRedStepRef mcPoly12 12 12 p ∧
    mcRedStep mcPoly12 12 12 p >>> 12 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly12]; bv_decide

private theorem mcPolyProd12_hi_zero (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 4096) = true) :
    mcPolyProd12 a b >>> 23 = BitVec.ofNat 32 0 := by
  simp only [mcPolyProd12, mcPolyFold, mcPolyTerm]
  bv_decide

theorem mcelieceGFMul12_eq_ref (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 4096) = true) :
    mcelieceGFMul12 a b = mcelieceGFMul12Ref a b := by
  unfold mcelieceGFMul12 mcelieceGFMul12Ref mcReduce12
  have h22 := mcRed12_22 (mcPolyProd12 a b) (mcPolyProd12_hi_zero a b ha)
  have h21 := mcRed12_21 _ h22.2
  have h20 := mcRed12_20 _ h21.2
  have h19 := mcRed12_19 _ h20.2
  have h18 := mcRed12_18 _ h19.2
  have h17 := mcRed12_17 _ h18.2
  have h16 := mcRed12_16 _ h17.2
  have h15 := mcRed12_15 _ h16.2
  have h14 := mcRed12_14 _ h15.2
  have h13 := mcRed12_13 _ h14.2
  have h12 := mcRed12_12 _ h13.2
  rw [h12.1, h13.1, h14.1, h15.1, h16.1, h17.1, h18.1, h19.1, h20.1, h21.1, h22.1]
  unfold mcPolyProd12
  rw [mcPolyFold_eq_ref]

#print axioms mcelieceGFMul12_eq_ref

private theorem bv32_shr12_zero_ult4096 (p : BitVec 32) (h : p >>> 12 = BitVec.ofNat 32 0) :
    BitVec.ult (p.truncate 16) (BitVec.ofNat 16 4096) = true := by
  bv_decide

theorem mcelieceGFMul12_bound (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 4096) = true) :
    BitVec.ult (mcelieceGFMul12 a b) (BitVec.ofNat 16 4096) = true := by
  unfold mcelieceGFMul12 mcReduce12
  have h22 := mcRed12_22 (mcPolyProd12 a b) (mcPolyProd12_hi_zero a b ha)
  have h21 := mcRed12_21 _ h22.2
  have h20 := mcRed12_20 _ h21.2
  have h19 := mcRed12_19 _ h20.2
  have h18 := mcRed12_18 _ h19.2
  have h17 := mcRed12_17 _ h18.2
  have h16 := mcRed12_16 _ h17.2
  have h15 := mcRed12_15 _ h16.2
  have h14 := mcRed12_14 _ h15.2
  have h13 := mcRed12_13 _ h14.2
  have h12 := mcRed12_12 _ h13.2
  exact bv32_shr12_zero_ult4096 _ h12.2

#print axioms mcelieceGFMul12_bound

private theorem bv12_xor_ind (P : BitVec 16 → Prop)
    (h0 : P (BitVec.ofNat 16 0))
    (hbasis : ∀ i : Fin 12, P (BitVec.ofNat 16 1 <<< i.val))
    (hxor : ∀ x y, P x → P y → P (x ^^^ y)) :
    ∀ x : BitVec 16, BitVec.ult x (BitVec.ofNat 16 4096) = true → P x := by
  intro x hx
  have hbit : ∀ i : Fin 12, P (x &&& (BitVec.ofNat 16 1 <<< i.val)) := by
    intro i
    have hcase : (x &&& (BitVec.ofNat 16 1 <<< i.val)) = BitVec.ofNat 16 0 ∨
                 (x &&& (BitVec.ofNat 16 1 <<< i.val)) = (BitVec.ofNat 16 1 <<< i.val) := by
      rcases i with ⟨v, hv⟩
      match v, hv with
      | 0, _ => bv_decide
      | 1, _ => bv_decide
      | 2, _ => bv_decide
      | 3, _ => bv_decide
      | 4, _ => bv_decide
      | 5, _ => bv_decide
      | 6, _ => bv_decide
      | 7, _ => bv_decide
      | 8, _ => bv_decide
      | 9, _ => bv_decide
      | 10, _ => bv_decide
      | 11, _ => bv_decide
    rcases hcase with h | h <;> rw [h]
    · exact h0
    · exact hbasis i
  have hdecomp : x =
      ((((((((((x &&& (BitVec.ofNat 16 1 <<< 0)) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 1))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 2))) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 3))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 4))) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 5))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 6))) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 7))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 8))) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 9))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 10)) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 11)) := by
    bv_decide
  rw [hdecomp]
  exact hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _
    (hbit ⟨0, by decide⟩) (hbit ⟨1, by decide⟩)) (hbit ⟨2, by decide⟩)) (hbit ⟨3, by decide⟩))
    (hbit ⟨4, by decide⟩)) (hbit ⟨5, by decide⟩)) (hbit ⟨6, by decide⟩)) (hbit ⟨7, by decide⟩))
    (hbit ⟨8, by decide⟩)) (hbit ⟨9, by decide⟩)) (hbit ⟨10, by decide⟩)) (hbit ⟨11, by decide⟩)

private theorem mcPolyProd12_comm_basis (i j : Fin 12) :
    mcPolyProd12 (BitVec.ofNat 16 1 <<< i.val) (BitVec.ofNat 16 1 <<< j.val) =
      mcPolyProd12 (BitVec.ofNat 16 1 <<< j.val) (BitVec.ofNat 16 1 <<< i.val) := by
  revert i j
  decide

private theorem mcPolyProd12_comm (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 4096) = true)
    (hb : BitVec.ult b (BitVec.ofNat 16 4096) = true) :
    mcPolyProd12 a b = mcPolyProd12 b a := by
  have hbStep : ∀ (i : Fin 12) (y : BitVec 16), BitVec.ult y (BitVec.ofNat 16 4096) = true →
      mcPolyProd12 (BitVec.ofNat 16 1 <<< i.val) y = mcPolyProd12 y (BitVec.ofNat 16 1 <<< i.val) := by
    intro i
    apply bv12_xor_ind
    · unfold mcPolyProd12
      rw [bv16_zero_zext, mcPolyFold_zero_right _ 12 (by omega), mcPolyFold_zero_left _ 12 (by omega)]
    · intro j
      exact mcPolyProd12_comm_basis i j
    · intro x y hx hy
      unfold mcPolyProd12 at hx hy ⊢
      rw [bv16_zext_xor, mcPolyFold_xor_right _ _ _ 12 (by omega), mcPolyFold_xor_left _ _ _ 12 (by omega), hx, hy]
  revert ha
  revert a
  apply bv12_xor_ind
  · unfold mcPolyProd12
    rw [bv16_zero_zext, mcPolyFold_zero_left _ 12 (by omega), mcPolyFold_zero_right _ 12 (by omega)]
  · intro i
    exact hbStep i b hb
  · intro x y hx hy
    unfold mcPolyProd12 at hx hy ⊢
    rw [bv16_zext_xor, mcPolyFold_xor_left _ _ _ 12 (by omega), mcPolyFold_xor_right _ _ _ 12 (by omega), hx, hy]

theorem mcelieceGFMul12_comm (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 4096) = true)
    (hb : BitVec.ult b (BitVec.ofNat 16 4096) = true) :
    mcelieceGFMul12 a b = mcelieceGFMul12 b a := by
  unfold mcelieceGFMul12
  rw [mcPolyProd12_comm a b ha hb]

#print axioms mcelieceGFMul12_comm

private theorem mcReduce12_small (p : BitVec 32) (h : p >>> 12 = BitVec.ofNat 32 0) :
    mcReduce12 p = p := by
  have h22 : p >>> 22 = BitVec.ofNat 32 0 := by bv_decide
  have h21 : p >>> 21 = BitVec.ofNat 32 0 := by bv_decide
  have h20 : p >>> 20 = BitVec.ofNat 32 0 := by bv_decide
  have h19 : p >>> 19 = BitVec.ofNat 32 0 := by bv_decide
  have h18 : p >>> 18 = BitVec.ofNat 32 0 := by bv_decide
  have h17 : p >>> 17 = BitVec.ofNat 32 0 := by bv_decide
  have h16 : p >>> 16 = BitVec.ofNat 32 0 := by bv_decide
  have h15 : p >>> 15 = BitVec.ofNat 32 0 := by bv_decide
  have h14 : p >>> 14 = BitVec.ofNat 32 0 := by bv_decide
  have h13 : p >>> 13 = BitVec.ofNat 32 0 := by bv_decide
  unfold mcReduce12
  rw [mcRedStep_noop _ _ _ _ h22, mcRedStep_noop _ _ _ _ h21, mcRedStep_noop _ _ _ _ h20,
      mcRedStep_noop _ _ _ _ h19, mcRedStep_noop _ _ _ _ h18, mcRedStep_noop _ _ _ _ h17,
      mcRedStep_noop _ _ _ _ h16, mcRedStep_noop _ _ _ _ h15, mcRedStep_noop _ _ _ _ h14,
      mcRedStep_noop _ _ _ _ h13, mcRedStep_noop _ _ _ _ h]

theorem mcelieceGFMul12_zero_right (a : BitVec 16) :
    mcelieceGFMul12 a (BitVec.ofNat 16 0) = BitVec.ofNat 16 0 := by
  unfold mcelieceGFMul12 mcPolyProd12
  rw [bv16_zero_zext, mcPolyFold_zero_right _ 12 (by omega), mcReduce12_small _ (by bv_decide)]
  bv_decide

#print axioms mcelieceGFMul12_zero_right

private theorem mcPolyProd12_one_right (a : BitVec 16) :
    mcPolyProd12 a (BitVec.ofNat 16 1) = a.zeroExtend 32 := by
  simp only [mcPolyProd12, mcPolyFold, mcPolyTerm]
  bv_decide

theorem mcelieceGFMul12_one_right (a : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 4096) = true) :
    mcelieceGFMul12 a (BitVec.ofNat 16 1) = a := by
  unfold mcelieceGFMul12
  rw [mcPolyProd12_one_right, mcReduce12_small _ (by bv_decide)]
  bv_decide

#print axioms mcelieceGFMul12_one_right

theorem mcelieceGFMul12_mod_poly :
    mcelieceGFMul12 (BitVec.ofNat 16 0x0800) (BitVec.ofNat 16 0x0002) = BitVec.ofNat 16 0x0009 := by
  decide

#print axioms mcelieceGFMul12_mod_poly

-- =============================================================================
-- 2. Classic McEliece GF(2^13) multiplication mod x^13 + x^4 + x^3 + x + 1 (0x201B)
-- =============================================================================

def mcPoly13 : BitVec 32 := BitVec.ofNat 32 0x201B

def mcPolyProd13 (a b : BitVec 16) : BitVec 32 :=
  mcPolyFold (a.zeroExtend 32) (b.zeroExtend 32) 13

def mcReduce13 (p : BitVec 32) : BitVec 32 :=
  mcRedStep mcPoly13 13 13 (
  mcRedStep mcPoly13 13 14 (
  mcRedStep mcPoly13 13 15 (
  mcRedStep mcPoly13 13 16 (
  mcRedStep mcPoly13 13 17 (
  mcRedStep mcPoly13 13 18 (
  mcRedStep mcPoly13 13 19 (
  mcRedStep mcPoly13 13 20 (
  mcRedStep mcPoly13 13 21 (
  mcRedStep mcPoly13 13 22 (
  mcRedStep mcPoly13 13 23 (
  mcRedStep mcPoly13 13 24 p)))))))))))

def mcelieceGFMul13 (a b : BitVec 16) : BitVec 16 :=
  (mcReduce13 (mcPolyProd13 a b)).truncate 16

def mcelieceGFMul13Ref (a b : BitVec 16) : BitVec 16 :=
  (mcRedStepRef mcPoly13 13 13 (
  mcRedStepRef mcPoly13 13 14 (
  mcRedStepRef mcPoly13 13 15 (
  mcRedStepRef mcPoly13 13 16 (
  mcRedStepRef mcPoly13 13 17 (
  mcRedStepRef mcPoly13 13 18 (
  mcRedStepRef mcPoly13 13 19 (
  mcRedStepRef mcPoly13 13 20 (
  mcRedStepRef mcPoly13 13 21 (
  mcRedStepRef mcPoly13 13 22 (
  mcRedStepRef mcPoly13 13 23 (
  mcRedStepRef mcPoly13 13 24 (
  mcPolyFoldRef (a.zeroExtend 32) (b.zeroExtend 32) 13))))))))))))).truncate 16

private theorem mcRed13_24 (p : BitVec 32) (h : p >>> 25 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 24 p = mcRedStepRef mcPoly13 13 24 p ∧
    mcRedStep mcPoly13 13 24 p >>> 24 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_23 (p : BitVec 32) (h : p >>> 24 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 23 p = mcRedStepRef mcPoly13 13 23 p ∧
    mcRedStep mcPoly13 13 23 p >>> 23 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_22 (p : BitVec 32) (h : p >>> 23 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 22 p = mcRedStepRef mcPoly13 13 22 p ∧
    mcRedStep mcPoly13 13 22 p >>> 22 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_21 (p : BitVec 32) (h : p >>> 22 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 21 p = mcRedStepRef mcPoly13 13 21 p ∧
    mcRedStep mcPoly13 13 21 p >>> 21 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_20 (p : BitVec 32) (h : p >>> 21 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 20 p = mcRedStepRef mcPoly13 13 20 p ∧
    mcRedStep mcPoly13 13 20 p >>> 20 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_19 (p : BitVec 32) (h : p >>> 20 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 19 p = mcRedStepRef mcPoly13 13 19 p ∧
    mcRedStep mcPoly13 13 19 p >>> 19 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_18 (p : BitVec 32) (h : p >>> 19 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 18 p = mcRedStepRef mcPoly13 13 18 p ∧
    mcRedStep mcPoly13 13 18 p >>> 18 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_17 (p : BitVec 32) (h : p >>> 18 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 17 p = mcRedStepRef mcPoly13 13 17 p ∧
    mcRedStep mcPoly13 13 17 p >>> 17 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_16 (p : BitVec 32) (h : p >>> 17 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 16 p = mcRedStepRef mcPoly13 13 16 p ∧
    mcRedStep mcPoly13 13 16 p >>> 16 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_15 (p : BitVec 32) (h : p >>> 16 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 15 p = mcRedStepRef mcPoly13 13 15 p ∧
    mcRedStep mcPoly13 13 15 p >>> 15 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_14 (p : BitVec 32) (h : p >>> 15 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 14 p = mcRedStepRef mcPoly13 13 14 p ∧
    mcRedStep mcPoly13 13 14 p >>> 14 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcRed13_13 (p : BitVec 32) (h : p >>> 14 = BitVec.ofNat 32 0) :
    mcRedStep mcPoly13 13 13 p = mcRedStepRef mcPoly13 13 13 p ∧
    mcRedStep mcPoly13 13 13 p >>> 13 = BitVec.ofNat 32 0 := by
  simp only [mcRedStep, mcRedStepRef, mcPoly13]; bv_decide

private theorem mcPolyProd13_hi_zero (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 8192) = true) :
    mcPolyProd13 a b >>> 25 = BitVec.ofNat 32 0 := by
  simp only [mcPolyProd13, mcPolyFold, mcPolyTerm]
  bv_decide

theorem mcelieceGFMul13_eq_ref (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 8192) = true) :
    mcelieceGFMul13 a b = mcelieceGFMul13Ref a b := by
  unfold mcelieceGFMul13 mcelieceGFMul13Ref mcReduce13
  have h24 := mcRed13_24 (mcPolyProd13 a b) (mcPolyProd13_hi_zero a b ha)
  have h23 := mcRed13_23 _ h24.2
  have h22 := mcRed13_22 _ h23.2
  have h21 := mcRed13_21 _ h22.2
  have h20 := mcRed13_20 _ h21.2
  have h19 := mcRed13_19 _ h20.2
  have h18 := mcRed13_18 _ h19.2
  have h17 := mcRed13_17 _ h18.2
  have h16 := mcRed13_16 _ h17.2
  have h15 := mcRed13_15 _ h16.2
  have h14 := mcRed13_14 _ h15.2
  have h13 := mcRed13_13 _ h14.2
  rw [h13.1, h14.1, h15.1, h16.1, h17.1, h18.1, h19.1, h20.1, h21.1, h22.1, h23.1, h24.1]
  unfold mcPolyProd13
  rw [mcPolyFold_eq_ref]

#print axioms mcelieceGFMul13_eq_ref

private theorem bv32_shr13_zero_ult8192 (p : BitVec 32) (h : p >>> 13 = BitVec.ofNat 32 0) :
    BitVec.ult (p.truncate 16) (BitVec.ofNat 16 8192) = true := by
  bv_decide

theorem mcelieceGFMul13_bound (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 8192) = true) :
    BitVec.ult (mcelieceGFMul13 a b) (BitVec.ofNat 16 8192) = true := by
  unfold mcelieceGFMul13 mcReduce13
  have h24 := mcRed13_24 (mcPolyProd13 a b) (mcPolyProd13_hi_zero a b ha)
  have h23 := mcRed13_23 _ h24.2
  have h22 := mcRed13_22 _ h23.2
  have h21 := mcRed13_21 _ h22.2
  have h20 := mcRed13_20 _ h21.2
  have h19 := mcRed13_19 _ h20.2
  have h18 := mcRed13_18 _ h19.2
  have h17 := mcRed13_17 _ h18.2
  have h16 := mcRed13_16 _ h17.2
  have h15 := mcRed13_15 _ h16.2
  have h14 := mcRed13_14 _ h15.2
  have h13 := mcRed13_13 _ h14.2
  exact bv32_shr13_zero_ult8192 _ h13.2

#print axioms mcelieceGFMul13_bound

private theorem bv13_xor_ind (P : BitVec 16 → Prop)
    (h0 : P (BitVec.ofNat 16 0))
    (hbasis : ∀ i : Fin 13, P (BitVec.ofNat 16 1 <<< i.val))
    (hxor : ∀ x y, P x → P y → P (x ^^^ y)) :
    ∀ x : BitVec 16, BitVec.ult x (BitVec.ofNat 16 8192) = true → P x := by
  intro x hx
  have hbit : ∀ i : Fin 13, P (x &&& (BitVec.ofNat 16 1 <<< i.val)) := by
    intro i
    have hcase : (x &&& (BitVec.ofNat 16 1 <<< i.val)) = BitVec.ofNat 16 0 ∨
                 (x &&& (BitVec.ofNat 16 1 <<< i.val)) = (BitVec.ofNat 16 1 <<< i.val) := by
      rcases i with ⟨v, hv⟩
      match v, hv with
      | 0, _ => bv_decide
      | 1, _ => bv_decide
      | 2, _ => bv_decide
      | 3, _ => bv_decide
      | 4, _ => bv_decide
      | 5, _ => bv_decide
      | 6, _ => bv_decide
      | 7, _ => bv_decide
      | 8, _ => bv_decide
      | 9, _ => bv_decide
      | 10, _ => bv_decide
      | 11, _ => bv_decide
      | 12, _ => bv_decide
    rcases hcase with h | h <;> rw [h]
    · exact h0
    · exact hbasis i
  have hdecomp : x =
      (((((((((((x &&& (BitVec.ofNat 16 1 <<< 0)) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 1))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 2))) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 3))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 4))) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 5))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 6))) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 7))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 8))) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 9))) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 10))) ^^^ (x &&& (BitVec.ofNat 16 1 <<< 11)) ^^^
        (x &&& (BitVec.ofNat 16 1 <<< 12)) := by
    bv_decide
  rw [hdecomp]
  exact hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _ (hxor _ _
    (hbit ⟨0, by decide⟩) (hbit ⟨1, by decide⟩)) (hbit ⟨2, by decide⟩)) (hbit ⟨3, by decide⟩))
    (hbit ⟨4, by decide⟩)) (hbit ⟨5, by decide⟩)) (hbit ⟨6, by decide⟩)) (hbit ⟨7, by decide⟩))
    (hbit ⟨8, by decide⟩)) (hbit ⟨9, by decide⟩)) (hbit ⟨10, by decide⟩)) (hbit ⟨11, by decide⟩))
    (hbit ⟨12, by decide⟩)

private theorem mcPolyProd13_comm_basis (i j : Fin 13) :
    mcPolyProd13 (BitVec.ofNat 16 1 <<< i.val) (BitVec.ofNat 16 1 <<< j.val) =
      mcPolyProd13 (BitVec.ofNat 16 1 <<< j.val) (BitVec.ofNat 16 1 <<< i.val) := by
  revert i j
  decide

private theorem mcPolyProd13_comm (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 8192) = true)
    (hb : BitVec.ult b (BitVec.ofNat 16 8192) = true) :
    mcPolyProd13 a b = mcPolyProd13 b a := by
  have hbStep : ∀ (i : Fin 13) (y : BitVec 16), BitVec.ult y (BitVec.ofNat 16 8192) = true →
      mcPolyProd13 (BitVec.ofNat 16 1 <<< i.val) y = mcPolyProd13 y (BitVec.ofNat 16 1 <<< i.val) := by
    intro i
    apply bv13_xor_ind
    · unfold mcPolyProd13
      rw [bv16_zero_zext, mcPolyFold_zero_right _ 13 (by omega), mcPolyFold_zero_left _ 13 (by omega)]
    · intro j
      exact mcPolyProd13_comm_basis i j
    · intro x y hx hy
      unfold mcPolyProd13 at hx hy ⊢
      rw [bv16_zext_xor, mcPolyFold_xor_right _ _ _ 13 (by omega), mcPolyFold_xor_left _ _ _ 13 (by omega), hx, hy]
  revert ha
  revert a
  apply bv13_xor_ind
  · unfold mcPolyProd13
    rw [bv16_zero_zext, mcPolyFold_zero_left _ 13 (by omega), mcPolyFold_zero_right _ 13 (by omega)]
  · intro i
    exact hbStep i b hb
  · intro x y hx hy
    unfold mcPolyProd13 at hx hy ⊢
    rw [bv16_zext_xor, mcPolyFold_xor_left _ _ _ 13 (by omega), mcPolyFold_xor_right _ _ _ 13 (by omega), hx, hy]

theorem mcelieceGFMul13_comm (a b : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 8192) = true)
    (hb : BitVec.ult b (BitVec.ofNat 16 8192) = true) :
    mcelieceGFMul13 a b = mcelieceGFMul13 b a := by
  unfold mcelieceGFMul13
  rw [mcPolyProd13_comm a b ha hb]

#print axioms mcelieceGFMul13_comm

private theorem mcReduce13_small (p : BitVec 32) (h : p >>> 13 = BitVec.ofNat 32 0) :
    mcReduce13 p = p := by
  have h24 : p >>> 24 = BitVec.ofNat 32 0 := by bv_decide
  have h23 : p >>> 23 = BitVec.ofNat 32 0 := by bv_decide
  have h22 : p >>> 22 = BitVec.ofNat 32 0 := by bv_decide
  have h21 : p >>> 21 = BitVec.ofNat 32 0 := by bv_decide
  have h20 : p >>> 20 = BitVec.ofNat 32 0 := by bv_decide
  have h19 : p >>> 19 = BitVec.ofNat 32 0 := by bv_decide
  have h18 : p >>> 18 = BitVec.ofNat 32 0 := by bv_decide
  have h17 : p >>> 17 = BitVec.ofNat 32 0 := by bv_decide
  have h16 : p >>> 16 = BitVec.ofNat 32 0 := by bv_decide
  have h15 : p >>> 15 = BitVec.ofNat 32 0 := by bv_decide
  have h14 : p >>> 14 = BitVec.ofNat 32 0 := by bv_decide
  unfold mcReduce13
  rw [mcRedStep_noop _ _ _ _ h24, mcRedStep_noop _ _ _ _ h23, mcRedStep_noop _ _ _ _ h22,
      mcRedStep_noop _ _ _ _ h21, mcRedStep_noop _ _ _ _ h20, mcRedStep_noop _ _ _ _ h19,
      mcRedStep_noop _ _ _ _ h18, mcRedStep_noop _ _ _ _ h17, mcRedStep_noop _ _ _ _ h16,
      mcRedStep_noop _ _ _ _ h15, mcRedStep_noop _ _ _ _ h14, mcRedStep_noop _ _ _ _ h]

theorem mcelieceGFMul13_zero_right (a : BitVec 16) :
    mcelieceGFMul13 a (BitVec.ofNat 16 0) = BitVec.ofNat 16 0 := by
  unfold mcelieceGFMul13 mcPolyProd13
  rw [bv16_zero_zext, mcPolyFold_zero_right _ 13 (by omega), mcReduce13_small _ (by bv_decide)]
  bv_decide

#print axioms mcelieceGFMul13_zero_right

private theorem mcPolyProd13_one_right (a : BitVec 16) :
    mcPolyProd13 a (BitVec.ofNat 16 1) = a.zeroExtend 32 := by
  simp only [mcPolyProd13, mcPolyFold, mcPolyTerm]
  bv_decide

theorem mcelieceGFMul13_one_right (a : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 8192) = true) :
    mcelieceGFMul13 a (BitVec.ofNat 16 1) = a := by
  unfold mcelieceGFMul13
  rw [mcPolyProd13_one_right, mcReduce13_small _ (by bv_decide)]
  bv_decide

#print axioms mcelieceGFMul13_one_right

theorem mcelieceGFMul13_mod_poly :
    mcelieceGFMul13 (BitVec.ofNat 16 0x1000) (BitVec.ofNat 16 0x0002) = BitVec.ofNat 16 0x001B := by
  decide

#print axioms mcelieceGFMul13_mod_poly

-- =============================================================================
-- 3. Classic McEliece Benes network conditional swap step & Berlekamp-Massey mask
-- =============================================================================

def mcelieceBenesSwapStep (a b cond : BitVec 64) : BitVec 64 :=
  let mask := BitVec.ofNat 64 0 - (cond &&& BitVec.ofNat 64 1)
  a ^^^ ((a ^^^ b) &&& mask)

theorem mcelieceBenesSwapStep_spec (a b cond : BitVec 64)
    (hc : BitVec.ule cond (BitVec.ofNat 64 1) = true) :
    mcelieceBenesSwapStep a b cond =
      if cond == BitVec.ofNat 64 1 then b else a := by
  simp only [mcelieceBenesSwapStep]
  bv_decide

#print axioms mcelieceBenesSwapStep_spec

theorem mcelieceBenesSwapStep_involution (a b cond : BitVec 64)
    (hc : BitVec.ule cond (BitVec.ofNat 64 1) = true) :
    mcelieceBenesSwapStep (mcelieceBenesSwapStep a b cond) (mcelieceBenesSwapStep b a cond) cond = a := by
  simp only [mcelieceBenesSwapStep]
  bv_decide

#print axioms mcelieceBenesSwapStep_involution

def mcelieceBMSelectMask (discrepancy twoL n : BitVec 32) : BitVec 32 :=
  let dNZ := (discrepancy ||| (BitVec.ofNat 32 0 - discrepancy)) >>> 31
  let le := BitVec.ofNat 32 1 ^^^ ((n - twoL) >>> 31)
  BitVec.ofNat 32 0 - (dNZ &&& le)

theorem mcelieceBMSelectMask_spec (discrepancy twoL n : BitVec 32)
    (hl : BitVec.ule twoL (BitVec.ofNat 32 65535) = true)
    (hn : BitVec.ule n (BitVec.ofNat 32 65535) = true) :
    mcelieceBMSelectMask discrepancy twoL n =
      if discrepancy != BitVec.ofNat 32 0 && BitVec.ule twoL n then
        BitVec.ofNat 32 0xFFFFFFFF
      else
        BitVec.ofNat 32 0 := by
  simp only [mcelieceBMSelectMask]
  bv_decide

#print axioms mcelieceBMSelectMask_spec

end Spec.McEliece
