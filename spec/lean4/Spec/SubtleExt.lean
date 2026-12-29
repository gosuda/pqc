import Std.Tactic.BVDecide

namespace Spec.SubtleExt

-- =============================================================================
-- 1. Constant-Time Bitmasks, Zero/NonZero Predicates, and Conditional Select
-- =============================================================================

def ctMaskU8 (cond : UInt8) : UInt8 :=
  if cond = 0 then 0 else 0xFF

def ctMaskU16 (cond : UInt16) : UInt16 :=
  if cond = 0 then 0 else 0xFFFF

def ctMaskU32 (cond : UInt32) : UInt32 :=
  if cond = 0 then 0 else 0xFFFFFFFF

def ctEqMaskU8 (a b : UInt8) : UInt8 :=
  if a = b then 0xFF else 0

def ctEqMaskU16 (a b : UInt16) : UInt16 :=
  if a = b then 0xFFFF else 0

def ctIsZeroU8 (v : UInt8) : UInt8 :=
  if v = 0 then 1 else 0

def ctIsNonZeroU8 (v : UInt8) : UInt8 :=
  if v = 0 then 0 else 1

def ctIsNonZeroU32 (v : UInt32) : UInt8 :=
  if v = 0 then 0 else 1

def ctIsNonZeroU64 (v : UInt64) : UInt8 :=
  if v = 0 then 0 else 1

def ctSelectU8 (cond : UInt8) (a b : UInt8) : UInt8 :=
  if cond = 0 then b else a

def ctSelectU16 (cond : UInt16) (a b : UInt16) : UInt16 :=
  if cond = 0 then b else a

def ctSelectI16 (cond : UInt16) (a b : Int16) : Int16 :=
  if cond = 0 then b else a

def ctSelectI32 (cond : UInt32) (a b : Int32) : Int32 :=
  if cond = 0 then b else a

def ctToI8 (u : UInt8) : Int8 :=
  Int8.mk u

def ctToI16 (u : UInt16) : Int16 :=
  Int16.mk u

-- =============================================================================
-- 2. Constant-Time Sequence Equality, Zero-Check, Conditional Copy, Zeroization
-- =============================================================================

def allEqualPrefix (n : Nat) (a b : Nat → UInt8) : Prop :=
  ∀ i : Nat, i < n → a i = b i

def ctEqualPrefix (n : Nat) (a b : Nat → UInt8) : UInt8 :=
  if (List.range n).all (fun i => a i == b i) then 1 else 0

def isZeroized {α : Type} (zero : α) (n : Nat) (f : Nat → α) : Prop :=
  ∀ i : Nat, i < n → f i = zero

def ctIsZeroPrefix (n : Nat) (a : Nat → UInt8) : UInt8 :=
  if (List.range n).all (fun i => a i == 0) then 1 else 0

def ctCopyPrefix (cond : UInt8) (n : Nat) (dst src : Nat → UInt8) (i : Nat) : UInt8 :=
  if i < n ∧ cond ≠ 0 then src i else dst i

-- =============================================================================
-- 3. Independent Algebraic Properties
-- =============================================================================

theorem ctMaskU8_dichotomy (cond : UInt8) :
    ctMaskU8 cond = 0 ∨ ctMaskU8 cond = 0xFF := by
  unfold ctMaskU8
  by_cases h : cond = 0
  · left; simp [h]
  · right; simp [h]

#print axioms ctMaskU8_dichotomy

theorem ctMaskU16_dichotomy (cond : UInt16) :
    ctMaskU16 cond = 0 ∨ ctMaskU16 cond = 0xFFFF := by
  unfold ctMaskU16
  by_cases h : cond = 0
  · left; simp [h]
  · right; simp [h]

#print axioms ctMaskU16_dichotomy

theorem ctMaskU32_dichotomy (cond : UInt32) :
    ctMaskU32 cond = 0 ∨ ctMaskU32 cond = 0xFFFFFFFF := by
  unfold ctMaskU32
  by_cases h : cond = 0
  · left; simp [h]
  · right; simp [h]

#print axioms ctMaskU32_dichotomy

theorem ctIsZeroU8_add_isNonZeroU8 (v : UInt8) :
    ctIsZeroU8 v + ctIsNonZeroU8 v = 1 := by
  unfold ctIsZeroU8 ctIsNonZeroU8
  by_cases h : v = 0
  · simp [h]
  · simp [h]

#print axioms ctIsZeroU8_add_isNonZeroU8

theorem ctEqMaskU8_refl (a : UInt8) :
    ctEqMaskU8 a a = 0xFF := by
  unfold ctEqMaskU8
  simp

#print axioms ctEqMaskU8_refl

theorem ctEqMaskU8_symm (a b : UInt8) :
    ctEqMaskU8 a b = ctEqMaskU8 b a := by
  unfold ctEqMaskU8
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

#print axioms ctEqMaskU8_symm

theorem ctEqMaskU16_refl (a : UInt16) :
    ctEqMaskU16 a a = 0xFFFF := by
  unfold ctEqMaskU16
  simp

#print axioms ctEqMaskU16_refl

theorem ctEqMaskU16_symm (a b : UInt16) :
    ctEqMaskU16 a b = ctEqMaskU16 b a := by
  unfold ctEqMaskU16
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

#print axioms ctEqMaskU16_symm

theorem ctSelectU8_idem (cond a : UInt8) :
    ctSelectU8 cond a a = a := by
  unfold ctSelectU8
  by_cases h : cond = 0 <;> simp [h]

#print axioms ctSelectU8_idem

theorem ctSelectU16_idem (cond a : UInt16) :
    ctSelectU16 cond a a = a := by
  unfold ctSelectU16
  by_cases h : cond = 0 <;> simp [h]

#print axioms ctSelectU16_idem

theorem ctSelectI16_idem (cond : UInt16) (a : Int16) :
    ctSelectI16 cond a a = a := by
  unfold ctSelectI16
  by_cases h : cond = 0 <;> simp [h]

#print axioms ctSelectI16_idem

theorem ctSelectI32_idem (cond : UInt32) (a : Int32) :
    ctSelectI32 cond a a = a := by
  unfold ctSelectI32
  by_cases h : cond = 0 <;> simp [h]

#print axioms ctSelectI32_idem

theorem ctEqualPrefix_eq_one_iff (n : Nat) (a b : Nat → UInt8) :
    ctEqualPrefix n a b = 1 ↔ allEqualPrefix n a b := by
  unfold ctEqualPrefix allEqualPrefix
  constructor
  · intro h i hi
    by_cases hall : (List.range n).all (fun j => a j == b j) = true
    · have hmem : i ∈ List.range n := List.mem_range.mpr hi
      have hbi : (a i == b i) = true := (List.all_eq_true.mp hall) i hmem
      exact beq_iff_eq.mp hbi
    · rw [if_neg hall] at h
      exact absurd h (by decide)
  · intro h
    have hall : (List.range n).all (fun j => a j == b j) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      have hjlt : j < n := List.mem_range.mp hj
      exact beq_iff_eq.mpr (h j hjlt)
    simp only [hall, ↓reduceIte]

#print axioms ctEqualPrefix_eq_one_iff

theorem ctEqualPrefix_eq_zero_iff (n : Nat) (a b : Nat → UInt8) :
    ctEqualPrefix n a b = 0 ↔ ¬ allEqualPrefix n a b := by
  unfold ctEqualPrefix
  constructor
  · intro h hall
    have h1 : ctEqualPrefix n a b = 1 := (ctEqualPrefix_eq_one_iff n a b).mpr hall
    unfold ctEqualPrefix at h1
    rw [h] at h1
    exact absurd h1 (by decide)
  · intro hnot
    by_cases hall : (List.range n).all (fun j => a j == b j) = true
    · exfalso
      apply hnot
      intro i hi
      exact beq_iff_eq.mp ((List.all_eq_true.mp hall) i (List.mem_range.mpr hi))
    · rw [if_neg hall]

#print axioms ctEqualPrefix_eq_zero_iff

theorem ctIsZeroPrefix_eq_one_iff (n : Nat) (a : Nat → UInt8) :
    ctIsZeroPrefix n a = 1 ↔ isZeroized 0 n a := by
  unfold ctIsZeroPrefix isZeroized
  constructor
  · intro h i hi
    by_cases hall : (List.range n).all (fun j => a j == 0) = true
    · exact beq_iff_eq.mp ((List.all_eq_true.mp hall) i (List.mem_range.mpr hi))
    · rw [if_neg hall] at h
      exact absurd h (by decide)
  · intro h
    have hall : (List.range n).all (fun j => a j == 0) = true := by
      apply List.all_eq_true.mpr
      intro j hj
      exact beq_iff_eq.mpr (h j (List.mem_range.mp hj))
    simp only [hall, ↓reduceIte]

#print axioms ctIsZeroPrefix_eq_one_iff

theorem ctCopyPrefix_zero (n : Nat) (dst src : Nat → UInt8) (i : Nat) :
    ctCopyPrefix 0 n dst src i = dst i := by
  unfold ctCopyPrefix
  simp

#print axioms ctCopyPrefix_zero

theorem ctCopyPrefix_nonzero (cond : UInt8) (hc : cond ≠ 0) (n : Nat) (dst src : Nat → UInt8) (i : Nat) :
    ctCopyPrefix cond n dst src i = if i < n then src i else dst i := by
  unfold ctCopyPrefix
  by_cases hi : i < n <;> simp [hi, hc]

#print axioms ctCopyPrefix_nonzero

theorem ctToI8_toInt_range (u : UInt8) :
    -128 ≤ (ctToI8 u).toInt ∧ (ctToI8 u).toInt ≤ 127 := by
  unfold ctToI8
  have h : (Int8.mk u).toInt = u.toBitVec.toInt := rfl
  rw [h, BitVec.toInt_eq_toNat_cond]
  have hlt : u.toBitVec.toNat < 256 := u.toBitVec.isLt
  split <;> omega

#print axioms ctToI8_toInt_range

theorem ctToI16_toInt_range (u : UInt16) :
    -32768 ≤ (ctToI16 u).toInt ∧ (ctToI16 u).toInt ≤ 32767 := by
  unfold ctToI16
  have h : (Int16.mk u).toInt = u.toBitVec.toInt := rfl
  rw [h, BitVec.toInt_eq_toNat_cond]
  have hlt : u.toBitVec.toNat < 65536 := u.toBitVec.isLt
  split <;> omega

#print axioms ctToI16_toInt_range

end Spec.SubtleExt
