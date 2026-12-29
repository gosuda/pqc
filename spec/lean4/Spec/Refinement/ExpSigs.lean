import Std.Tactic.BVDecide
import Spec.ExpSigs
import Spec.ProbabilisticCT
import Spec.GoModel.Runtime
import Spec.GoModel.SubtleExt
import Spec.GoModel.FNDSAInt
import Spec.GoModel.FNDSA
import Spec.GoModel.MAYO
import Spec.GoModel.UOV
import Spec.GoModel.VoleITH
import Spec.GoModel.FAEST
import Spec.GoModel.SDitH

set_option autoImplicit false

namespace Spec.Refinement.ExpSigs

open Spec.GoModel.Runtime

-- =============================================================================
-- 0. Private Runtime, BitVec, Signed-Integer, Loop, and SubtleExt Bridge Lemmas
-- =============================================================================

private theorem u8_add_bv (a b : UInt8) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem u8_sub_bv (a b : UInt8) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem u16_add_bv (a b : UInt16) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem u16_sub_bv (a b : UInt16) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem u32_add_bv (a b : UInt32) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem u32_sub_bv (a b : UInt32) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem bitNotU8_bv (x : UInt8) : (bitNotU8 x).toBitVec = ~~~x.toBitVec := rfl
private theorem bitNotU16_bv (x : UInt16) : (bitNotU16 x).toBitVec = ~~~x.toBitVec := rfl
private theorem bitNotU32_bv (x : UInt32) : (bitNotU32 x).toBitVec = ~~~x.toBitVec := rfl

private theorem shrU8_bv (x : UInt8) (n : Nat) (hn : n < 8) :
    (shrU8 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU8
  have hnot : ¬ (n ≥ 8) := by omega
  rw [if_neg hnot, UInt8.toBitVec_shiftRight]
  have hm : ((UInt8.ofNat n).toBitVec % 8).toNat = n := by
    rw [BitVec.toNat_umod]; change (n % 256) % 8 = n; omega
  change x.toBitVec >>> ((UInt8.ofNat n).toBitVec % 8).toNat = x.toBitVec >>> n
  rw [hm]

private theorem shlU8_bv (x : UInt8) (n : Nat) (hn : n < 8) :
    (shlU8 x n).toBitVec = x.toBitVec <<< n := by
  unfold shlU8
  have hnot : ¬ (n ≥ 8) := by omega
  rw [if_neg hnot, UInt8.toBitVec_shiftLeft]
  have hm : ((UInt8.ofNat n).toBitVec % 8).toNat = n := by
    rw [BitVec.toNat_umod]; change (n % 256) % 8 = n; omega
  change x.toBitVec <<< ((UInt8.ofNat n).toBitVec % 8).toNat = x.toBitVec <<< n
  rw [hm]

private theorem shrU16_bv (x : UInt16) (n : Nat) (hn : n < 16) :
    (shrU16 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU16
  have hnot : ¬ (n ≥ 16) := by omega
  rw [if_neg hnot, UInt16.toBitVec_shiftRight]
  have hm : ((UInt16.ofNat n).toBitVec % 16).toNat = n := by
    rw [BitVec.toNat_umod]; change (n % 65536) % 16 = n; omega
  change x.toBitVec >>> ((UInt16.ofNat n).toBitVec % 16).toNat = x.toBitVec >>> n
  rw [hm]

private theorem shrU32_bv (x : UInt32) (n : Nat) (hn : n < 32) :
    (shrU32 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU32
  have hnot : ¬ (n ≥ 32) := by omega
  rw [if_neg hnot, UInt32.toBitVec_shiftRight]
  have hm : ((UInt32.ofNat n).toBitVec % 32).toNat = n := by
    rw [BitVec.toNat_umod]; change (n % 4294967296) % 32 = n; omega
  change x.toBitVec >>> ((UInt32.ofNat n).toBitVec % 32).toNat = x.toBitVec >>> n
  rw [hm]

private theorem i16_toInt_bounds (x : Int16) : -32768 ≤ x.toInt ∧ x.toInt ≤ 32767 := by
  have hlt : x.toBitVec.toNat < 65536 := x.toBitVec.isLt
  change -32768 ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt ≤ 32767
  unfold BitVec.toInt
  by_cases h : 2 * x.toBitVec.toNat < 2 ^ 16
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

private theorem i32_toInt_bounds (x : Int32) : -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := by
  have hlt : x.toBitVec.toNat < 4294967296 := x.toBitVec.isLt
  change -2147483648 ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt ≤ 2147483647
  unfold BitVec.toInt
  by_cases h : 2 * x.toBitVec.toNat < 2 ^ 32
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

private theorem i32_le_iff (a b : Int32) : a ≤ b ↔ a.toInt ≤ b.toInt := by
  change a.toBitVec.sle b.toBitVec = true ↔ a.toBitVec.toInt ≤ b.toBitVec.toInt
  simp [BitVec.sle]

private theorem i32_lt_iff (a b : Int32) : a < b ↔ a.toInt < b.toInt := by
  change a.toBitVec.slt b.toBitVec = true ↔ a.toBitVec.toInt < b.toBitVec.toInt
  simp [BitVec.slt]

private theorem i64_lt_iff (a b : Int64) : a < b ↔ a.toInt < b.toInt := by
  change a.toBitVec.slt b.toBitVec = true ↔ a.toBitVec.toInt < b.toBitVec.toInt
  simp [BitVec.slt]

private theorem bmod_pow2_eq (m half : Nat) (hpow : m = 2 * half) (z : Int)
    (hlo : -(half : Int) ≤ z) (hhi : z < (half : Int)) :
    Int.bmod z m = z := by
  unfold Int.bmod
  have hm : (m : Int) = 2 * (half : Int) := by omega
  have hdiv : ((m : Nat) + 1) / 2 = half := by omega
  by_cases hneg : z < 0
  · have hsh : z = (z + (m : Int)) + (-1) * (m : Int) := by omega
    have hrem : z % (m : Int) = z + (m : Int) := by
      conv => lhs; rw [hsh]
      rw [Int.add_mul_emod_self, Int.emod_eq_of_lt (by omega) (by omega)]
    change (if z % (m : Int) < (((m + 1) / 2 : Nat) : Int) then z % (m : Int) else z % (m : Int) - (m : Int)) = z
    rw [hdiv, hrem, if_neg (by omega)]
    omega
  · have hrem : z % (m : Int) = z := Int.emod_eq_of_lt (by omega) (by omega)
    change (if z % (m : Int) < (((m + 1) / 2 : Nat) : Int) then z % (m : Int) else z % (m : Int) - (m : Int)) = z
    rw [hdiv, hrem, if_pos (by omega)]

private theorem i16_ofInt_toInt (z : Int) (hlo : -32768 ≤ z) (hhi : z < 32768) :
    (Int16.ofInt z).toInt = z := by
  change (BitVec.ofInt 16 z).toInt = z
  rw [BitVec.toInt_ofInt]
  exact bmod_pow2_eq (2 ^ 16) 32768 (by decide) z hlo hhi

private theorem i32_ofInt_toInt (z : Int) (hlo : -2147483648 ≤ z) (hhi : z < 2147483648) :
    (Int32.ofInt z).toInt = z := by
  change (BitVec.ofInt 32 z).toInt = z
  rw [BitVec.toInt_ofInt]
  exact bmod_pow2_eq (2 ^ 32) 2147483648 (by decide) z hlo hhi

private theorem i32_add_toInt {a b : Int32} {va vb : Int}
    (ha : a.toInt = va) (hb : b.toInt = vb)
    (hlo : -2147483648 ≤ va + vb) (hhi : va + vb < 2147483648) :
    (a + b).toInt = va + vb := by
  subst ha; subst hb
  change (a.toBitVec + b.toBitVec).toInt = a.toBitVec.toInt + b.toBitVec.toInt
  rw [BitVec.toInt_add]
  exact bmod_pow2_eq (2 ^ 32) 2147483648 (by decide) _ hlo hhi

private theorem i32_sub_toInt {a b : Int32} {va vb : Int}
    (ha : a.toInt = va) (hb : b.toInt = vb)
    (hlo : -2147483648 ≤ va - vb) (hhi : va - vb < 2147483648) :
    (a - b).toInt = va - vb := by
  subst ha; subst hb
  change (a.toBitVec - b.toBitVec).toInt = a.toBitVec.toInt - b.toBitVec.toInt
  rw [BitVec.toInt_sub]
  exact bmod_pow2_eq (2 ^ 32) 2147483648 (by decide) _ hlo hhi

private theorem i32_mul_toInt {a b : Int32} {va vb : Int}
    (ha : a.toInt = va) (hb : b.toInt = vb)
    (hlo : -2147483648 ≤ va * vb) (hhi : va * vb < 2147483648) :
    (a * b).toInt = va * vb := by
  subst ha; subst hb
  change (a.toBitVec * b.toBitVec).toInt = a.toBitVec.toInt * b.toBitVec.toInt
  rw [BitVec.toInt_mul]
  exact bmod_pow2_eq (2 ^ 32) 2147483648 (by decide) _ hlo hhi

private theorem i64_ofInt_toInt (z : Int) (hlo : -9223372036854775808 ≤ z) (hhi : z < 9223372036854775808) :
    (Int64.ofInt z).toInt = z := by
  change (BitVec.ofInt 64 z).toInt = z
  rw [BitVec.toInt_ofInt]
  exact bmod_pow2_eq (2 ^ 64) 9223372036854775808 (by decide) z hlo hhi

private theorem i64_add_toInt {a b : Int64} {va vb : Int}
    (ha : a.toInt = va) (hb : b.toInt = vb)
    (hlo : -9223372036854775808 ≤ va + vb) (hhi : va + vb < 9223372036854775808) :
    (a + b).toInt = va + vb := by
  subst ha; subst hb
  change (a.toBitVec + b.toBitVec).toInt = a.toBitVec.toInt + b.toBitVec.toInt
  rw [BitVec.toInt_add]
  exact bmod_pow2_eq (2 ^ 64) 9223372036854775808 (by decide) _ hlo hhi

private theorem i64_mul_toInt {a b : Int64} {va vb : Int}
    (ha : a.toInt = va) (hb : b.toInt = vb)
    (hlo : -9223372036854775808 ≤ va * vb) (hhi : va * vb < 9223372036854775808) :
    (a * b).toInt = va * vb := by
  subst ha; subst hb
  change (a.toBitVec * b.toBitVec).toInt = a.toBitVec.toInt * b.toBitVec.toInt
  rw [BitVec.toInt_mul]
  exact bmod_pow2_eq (2 ^ 64) 9223372036854775808 (by decide) _ hlo hhi

private theorem i64_toU64_of_nonneg (x : Int64) (hx : 0 ≤ x.toInt) :
    (x.toUInt64.toNat : Int) = x.toInt := by
  have hlt := x.toUInt64.toBitVec.isLt
  change (x.toBitVec.toNat : Int) = x.toBitVec.toInt
  unfold BitVec.toInt
  by_cases h : 2 * x.toBitVec.toNat < 2 ^ 64
  · rw [if_pos h]
  · have hneg : x.toBitVec.toInt < 0 := by
      unfold BitVec.toInt; rw [if_neg h]; omega
    exact absurd hneg (by change ¬ (x.toInt < 0); omega)

private theorem forRange_0_4 {σ : Type} (st : σ) (f : Int → σ → σ) :
    forRange (0 : Int) (4 : Int) st f = f 3 (f 2 (f 1 (f 0 st))) := by
  rw [forRange_step 0 4 st f (by omega), show (0 : Int) + 1 = 1 from rfl,
      forRange_step 1 4 _ f (by omega), show (1 : Int) + 1 = 2 from rfl,
      forRange_step 2 4 _ f (by omega), show (2 : Int) + 1 = 3 from rfl,
      forRange_step 3 4 _ f (by omega), show (3 : Int) + 1 = 4 from rfl,
      forRange_empty 4 4 _ f (by omega)]

private theorem forRange_0_7 {σ : Type} (st : σ) (f : Int → σ → σ) :
    forRange (0 : Int) (7 : Int) st f = f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 st)))))) := by
  rw [forRange_step 0 7 st f (by omega), show (0 : Int) + 1 = 1 from rfl,
      forRange_step 1 7 _ f (by omega), show (1 : Int) + 1 = 2 from rfl,
      forRange_step 2 7 _ f (by omega), show (2 : Int) + 1 = 3 from rfl,
      forRange_step 3 7 _ f (by omega), show (3 : Int) + 1 = 4 from rfl,
      forRange_step 4 7 _ f (by omega), show (4 : Int) + 1 = 5 from rfl,
      forRange_step 5 7 _ f (by omega), show (5 : Int) + 1 = 6 from rfl,
      forRange_step 6 7 _ f (by omega), show (6 : Int) + 1 = 7 from rfl,
      forRange_empty 7 7 _ f (by omega)]

private theorem forRange_0_8 {σ : Type} (st : σ) (f : Int → σ → σ) :
    forRange (0 : Int) (8 : Int) st f = f 7 (f 6 (f 5 (f 4 (f 3 (f 2 (f 1 (f 0 st))))))) := by
  rw [forRange_step 0 8 st f (by omega), show (0 : Int) + 1 = 1 from rfl,
      forRange_step 1 8 _ f (by omega), show (1 : Int) + 1 = 2 from rfl,
      forRange_step 2 8 _ f (by omega), show (2 : Int) + 1 = 3 from rfl,
      forRange_step 3 8 _ f (by omega), show (3 : Int) + 1 = 4 from rfl,
      forRange_step 4 8 _ f (by omega), show (4 : Int) + 1 = 5 from rfl,
      forRange_step 5 8 _ f (by omega), show (5 : Int) + 1 = 6 from rfl,
      forRange_step 6 8 _ f (by omega), show (6 : Int) + 1 = 7 from rfl,
      forRange_step 7 8 _ f (by omega), show (7 : Int) + 1 = 8 from rfl,
      forRange_empty 8 8 _ f (by omega)]

private theorem sSet_meta {α : Type} (s : GoSlice α) (i : Int) (v : α) :
    (sSet s i v).len = s.len ∧ (sSet s i v).off = s.off ∧ (sSet s i v).data.size = s.data.size := by
  unfold sSet
  by_cases h0 : i < 0
  · simp [h0]
  · by_cases hlt : i.toNat < s.len
    · simp [h0, hlt, Array.size_setIfInBounds]
    · simp [h0, hlt]

private theorem sGet_sSet_same' {α : Type} [Inhabited α] (s : GoSlice α) (i : Int) (v : α)
    (h0 : 0 ≤ i) (hlt : i.toNat < s.len) (hdata : s.off + s.len ≤ s.data.size) :
    sGet (sSet s i v) i = v := by
  exact sGet_sSet_same s i v h0 (by unfold sLen; simp only [Int.ofNat_eq_coe]; omega) (by omega)

private theorem u8_ofNat_toNat_eq (a : Nat) (ha : a < 256) :
    (u8 (a : Int)).toNat = a := by
  unfold u8
  change (BitVec.ofInt 8 (a : Int)).toNat = a
  rw [BitVec.toNat_ofInt]
  have hm : (a : Int) % ((2 ^ 8 : Nat) : Int) = (a : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hm]; rfl

private theorem bv_select_mask {w : Nat} (a b : BitVec w) :
    (b ^^^ ((a ^^^ b) &&& 0#w) = b) ∧
    (b ^^^ ((a ^^^ b) &&& BitVec.allOnes w) = a) := by
  constructor
  · rw [BitVec.and_zero, BitVec.xor_zero]
  · rw [BitVec.and_allOnes, BitVec.xor_comm a b, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem u8_tr4_zext8 (x : BitVec 4) : (x.zeroExtend 8).truncate 4 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hx : x.toNat < 16 := x.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem nz_bit8 (x : BitVec 8) :
    (x ||| (~~~x + 1#8)) >>> 7 = if x = 0#8 then 0#8 else 1#8 := by bv_decide

private theorem nz_bit16 (x : BitVec 16) :
    (x ||| (~~~x + 1#16)) >>> 15 = if x = 0#16 then 0#16 else 1#16 := by bv_decide

private theorem nz_bit32 (x : BitVec 32) :
    (x ||| (~~~x + 1#32)) >>> 31 = if x = 0#32 then 0#32 else 1#32 := by bv_decide

private theorem selectMaskU32_bv (c : UInt32) :
    (Spec.GoModel.SubtleExt.SelectMaskU32 c).toBitVec =
      if c.toBitVec = 0#32 then 0#32 else 0xffffffff#32 := by
  unfold Spec.GoModel.SubtleExt.SelectMaskU32
  rw [u32_sub_bv, shrU32_bv _ 31 (by decide), UInt32.toBitVec_or, u32_add_bv, bitNotU32_bv]
  change 0#32 - ((c.toBitVec ||| (~~~c.toBitVec + 1#32)) >>> 31) = _
  rw [nz_bit32]
  split <;> decide

private theorem isNonZeroU8_eq (v : UInt8) :
    Spec.GoModel.SubtleExt.IsNonZeroU8 v = if v = 0 then 0 else 1 := by
  apply UInt8.toBitVec_inj.mp
  unfold Spec.GoModel.SubtleExt.IsNonZeroU8
  rw [shrU8_bv _ 7 (by decide), UInt8.toBitVec_or, u8_add_bv, bitNotU8_bv]
  change (v.toBitVec ||| (~~~v.toBitVec + 1#8)) >>> 7 = (if v = 0 then (0 : UInt8) else 1).toBitVec
  rw [nz_bit8]
  by_cases hv : v = 0
  · subst hv; rfl
  · have hne : v.toBitVec ≠ 0#8 := fun h => hv (UInt8.toBitVec_inj.mp h)
    rw [if_neg hv, if_neg hne]; rfl

private theorem isNonZeroU32_eq (v : UInt32) :
    Spec.GoModel.SubtleExt.IsNonZeroU32 v = if v = 0 then 0 else 1 := by
  apply UInt8.toBitVec_inj.mp
  unfold Spec.GoModel.SubtleExt.IsNonZeroU32 u32ToU8
  have htr : ∀ x : UInt32, x.toUInt8.toBitVec = x.toBitVec.truncate 8 := fun _ => rfl
  rw [htr, shrU32_bv _ 31 (by decide), UInt32.toBitVec_or, u32_add_bv, bitNotU32_bv]
  change ((v.toBitVec ||| (~~~v.toBitVec + 1#32)) >>> 31).truncate 8 = (if v = 0 then (0 : UInt8) else 1).toBitVec
  rw [nz_bit32]
  by_cases hv : v = 0
  · subst hv; rfl
  · have hne : v.toBitVec ≠ 0#32 := fun h => hv (UInt32.toBitVec_inj.mp h)
    rw [if_neg hv, if_neg hne]; rfl

private theorem selectU16_eq (cond a b : UInt16) :
    Spec.GoModel.SubtleExt.SelectU16 cond a b = if cond = 0 then b else a := by
  apply UInt16.toBitVec_inj.mp
  unfold Spec.GoModel.SubtleExt.SelectU16
  rw [UInt16.toBitVec_xor, UInt16.toBitVec_and, UInt16.toBitVec_xor, u16_sub_bv,
      shrU16_bv _ 15 (by decide), UInt16.toBitVec_or, u16_add_bv, bitNotU16_bv]
  change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#16 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#16)) >>> 15))) =
    (if cond = 0 then b else a).toBitVec
  rw [nz_bit16]
  by_cases hc : cond = 0
  · subst hc; rw [if_pos rfl]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& 0#16) = b.toBitVec
    exact (bv_select_mask a.toBitVec b.toBitVec).1
  · have hne : cond.toBitVec ≠ 0#16 := fun h => hc (UInt16.toBitVec_inj.mp h)
    rw [if_neg hc, if_neg hne]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& BitVec.allOnes 16) = a.toBitVec
    exact (bv_select_mask a.toBitVec b.toBitVec).2

private theorem selectU8_eq (cond a b : UInt8) :
    Spec.GoModel.SubtleExt.SelectU8 cond a b = if cond = 0 then b else a := by
  apply UInt8.toBitVec_inj.mp
  unfold Spec.GoModel.SubtleExt.SelectU8
  rw [UInt8.toBitVec_xor, UInt8.toBitVec_and, UInt8.toBitVec_xor, u8_sub_bv,
      shrU8_bv _ 7 (by decide), UInt8.toBitVec_or, u8_add_bv, bitNotU8_bv]
  change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#8 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#8)) >>> 7))) =
    (if cond = 0 then b else a).toBitVec
  rw [nz_bit8]
  by_cases hc : cond = 0
  · subst hc; rw [if_pos rfl]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& 0#8) = b.toBitVec
    exact (bv_select_mask a.toBitVec b.toBitVec).1
  · have hne : cond.toBitVec ≠ 0#8 := fun h => hc (UInt8.toBitVec_inj.mp h)
    rw [if_neg hc, if_neg hne]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& BitVec.allOnes 8) = a.toBitVec
    exact (bv_select_mask a.toBitVec b.toBitVec).2

private theorem eqMaskU8_eq (a b : UInt8) :
    Spec.GoModel.SubtleExt.EqMaskU8 a b = if a = b then 255 else 0 := by
  apply UInt8.toBitVec_inj.mp
  unfold Spec.GoModel.SubtleExt.EqMaskU8
  rw [u8_sub_bv, UInt8.toBitVec_xor, shrU8_bv _ 7 (by decide), UInt8.toBitVec_or,
      u8_add_bv, bitNotU8_bv, UInt8.toBitVec_xor]
  change 0#8 - (1#8 ^^^ (((a.toBitVec ^^^ b.toBitVec) ||| (~~~(a.toBitVec ^^^ b.toBitVec) + 1#8)) >>> 7)) =
    (if a = b then (255 : UInt8) else 0).toBitVec
  rw [nz_bit8]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, BitVec.xor_self]; decide
  · have hne : a.toBitVec ^^^ b.toBitVec ≠ 0#8 := by
      intro hz; apply hab; apply UInt8.toBitVec_inj.mp
      have h1 : (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec = 0#8 ^^^ b.toBitVec := congrArg (· ^^^ b.toBitVec) hz
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h1
      exact h1
    rw [if_neg hab, if_neg hne]; decide

private theorem selectI32_eq (cond : UInt32) (a b : Int32) :
    Spec.GoModel.SubtleExt.SelectI32 cond a b = if cond = 0 then b else a := by
  have hi32_inj : ∀ x y : Int32, x.toBitVec = y.toBitVec → x = y := by
    intro ⟨ux⟩ ⟨uy⟩ h; congr 1; exact UInt32.toBitVec_inj.mp h
  apply hi32_inj
  unfold Spec.GoModel.SubtleExt.SelectI32 u32ToI32
  have hxor : ∀ x y : Int32, (x ^^^ y).toBitVec = x.toBitVec ^^^ y.toBitVec := fun _ _ => rfl
  have hand : ∀ x y : Int32, (x &&& y).toBitVec = x.toBitVec &&& y.toBitVec := fun _ _ => rfl
  have hsub : ∀ x y : Int32, (x - y).toBitVec = x.toBitVec - y.toBitVec := fun _ _ => rfl
  rw [hxor, hand, hxor, hsub]
  dsimp only [Int32.toBitVec]
  rw [shrU32_bv _ 31 (by decide), UInt32.toBitVec_or, u32_add_bv, bitNotU32_bv]
  change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#32 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#32)) >>> 31))) =
    (if cond = 0 then b else a).toBitVec
  rw [nz_bit32]
  by_cases hc : cond = 0
  · subst hc; rw [if_pos rfl]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& 0#32) = b.toBitVec
    exact (bv_select_mask a.toBitVec b.toBitVec).1
  · have hne : cond.toBitVec ≠ 0#32 := fun h => hc (UInt32.toBitVec_inj.mp h)
    rw [if_neg hc, if_neg hne]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& BitVec.allOnes 32) = a.toBitVec
    exact (bv_select_mask a.toBitVec b.toBitVec).2

-- =============================================================================
-- 1. FN-DSA Refinement (FNDSAInt + FNDSA <-> Spec.ExpSigs + Spec.ProbabilisticCT)
-- =============================================================================

private theorem condSubQ32_exact (r : UInt32) (hr : r.toNat < 2 * Spec.ExpSigs.fndsaQ) :
    (Spec.GoModel.FNDSAInt.condSubQ32 r).toNat =
      if Spec.ExpSigs.fndsaQ ≤ r.toNat then r.toNat - Spec.ExpSigs.fndsaQ else r.toNat := by
  unfold Spec.ExpSigs.fndsaQ at hr ⊢
  have hrBv : r.toBitVec < 24578#32 := by rw [BitVec.lt_def]; exact hr
  have hbv : ((r - 12289 + (12289 &&& Spec.GoModel.SubtleExt.SelectMaskU32 (shrU32 (r - 12289) 31))).toUInt16).toBitVec =
      (if 12289#32 ≤ r.toBitVec then r.toBitVec - 12289#32 else r.toBitVec).truncate 16 := by
    have htr : ∀ x : UInt32, x.toUInt16.toBitVec = x.toBitVec.truncate 16 := fun _ => rfl
    rw [htr, u32_add_bv, UInt32.toBitVec_and, selectMaskU32_bv,
        shrU32_bv _ 31 (by decide), u32_sub_bv]
    change (((r.toBitVec - 12289#32) + (12289#32 &&& (if ((r.toBitVec - 12289#32) >>> 31) = 0#32 then 0#32 else 0xffffffff#32))).truncate 16) = _
    bv_decide
  have hres : ((r - 12289 + (12289 &&& Spec.GoModel.SubtleExt.SelectMaskU32 (shrU32 (r - 12289) 31))).toUInt16).toNat =
      ((if 12289#32 ≤ r.toBitVec then r.toBitVec - 12289#32 else r.toBitVec).truncate 16).toNat :=
    congrArg BitVec.toNat hbv
  unfold Spec.GoModel.FNDSAInt.condSubQ32 u32ToU16
  rw [hres]
  by_cases hge : 12289 ≤ r.toNat
  · have hgeBv : 12289#32 ≤ r.toBitVec := by rw [BitVec.le_def]; exact hge
    rw [if_pos hgeBv, if_pos hge, BitVec.toNat_setWidth, BitVec.toNat_sub_of_le hgeBv]
    change (r.toNat - 12289) % 65536 = r.toNat - 12289
    exact Nat.mod_eq_of_lt (by omega)
  · have hltBv : ¬ (12289#32 ≤ r.toBitVec) := by rw [BitVec.le_def]; exact hge
    rw [if_neg hltBv, if_neg hge, BitVec.toNat_setWidth]
    change r.toNat % 65536 = r.toNat
    exact Nat.mod_eq_of_lt (by omega)

private theorem reduceU64_barrett_exact (u : UInt64) (hu : u.toNat ≤ 4294974108) :
    let q : UInt64 := shrU64 (u * (349496 : UInt64)) 32
    let r : UInt32 := u64ToU32 (u - q * (12289 : UInt64))
    (Spec.GoModel.FNDSAInt.condSubQ32 r).toNat = Spec.ExpSigs.fndsaBarrettReduce32 u.toNat ∧
    (Spec.GoModel.FNDSAInt.condSubQ32 r).toNat = u.toNat % Spec.ExpSigs.fndsaQ := by
  dsimp only
  have hmulNoOv : u.toNat * 349496 < 2 ^ 64 := by
    have h1 : u.toNat * 349496 ≤ 4294974108 * 349496 := Nat.mul_le_mul_right 349496 hu
    have h2 : 4294974108 * 349496 < 2 ^ 64 := by decide
    omega
  have hqVal : (shrU64 (u * (349496 : UInt64)) 32).toNat = (u.toNat * 349496) / 2 ^ 32 := by
    unfold shrU64
    have hlt : ¬ (32 ≥ 64) := by decide
    simp only [hlt, ↓reduceIte, UInt64.toNat_shiftRight, UInt64.toNat_mul]
    have hmod : u.toNat * (349496 : UInt64).toNat % 2 ^ 64 = u.toNat * 349496 := by
      change u.toNat * 349496 % 2 ^ 64 = u.toNat * 349496
      exact Nat.mod_eq_of_lt hmulNoOv
    rw [hmod]
    change (u.toNat * 349496) >>> (32 % 64) = (u.toNat * 349496) / 2 ^ 32
    rw [Nat.shiftRight_eq_div_pow]
  let qNat := (u.toNat * 349496) / 2 ^ 32
  have hbar := Spec.ExpSigs.fndsa_barrett_reduce32_exact u.toNat hu
  have hqBound : qNat * 12289 ≤ u.toNat := by
    have h1 : qNat * 2 ^ 32 ≤ u.toNat * 349496 := by
      have hdm := Nat.div_add_mod (u.toNat * 349496) (2 ^ 32)
      rw [Nat.mul_comm]; omega
    have h2 : qNat * 2 ^ 32 * 12289 ≤ u.toNat * 349496 * 12289 := Nat.mul_le_mul_right 12289 h1
    have h3 : 349496 * 12289 ≤ 2 ^ 32 := by decide
    have h4 : u.toNat * 349496 * 12289 ≤ u.toNat * 2 ^ 32 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left u.toNat h3
    have h5 : (qNat * 12289) * 2 ^ 32 ≤ u.toNat * 2 ^ 32 := by
      have hc : (qNat * 12289) * 2 ^ 32 = qNat * 2 ^ 32 * 12289 := by rw [Nat.mul_right_comm]
      omega
    by_cases hle : qNat * 12289 ≤ u.toNat
    · exact hle
    · have hlt : u.toNat * 2 ^ 32 < (qNat * 12289) * 2 ^ 32 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
      omega
  have hrLt : u.toNat - qNat * 12289 < 2 * Spec.ExpSigs.fndsaQ := by
    have h1 : u.toNat * 349496 < (qNat + 1) * 2 ^ 32 := by
      have hdm := Nat.div_add_mod (u.toNat * 349496) (2 ^ 32)
      have hmlt : (u.toNat * 349496) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm qNat]; omega
    have h2 : u.toNat * 349496 * 12289 < (qNat + 1) * 2 ^ 32 * 12289 :=
      Nat.mul_lt_mul_of_pos_right h1 (by decide)
    have h3 : u.toNat * 2 ^ 32 = u.toNat * (349496 * 12289) + u.toNat * 10952 := by
      rw [← Nat.mul_add]
    have h4 : u.toNat * 10952 < 12289 * 2 ^ 32 := by
      have hb : 4294974108 * 10952 < 12289 * 2 ^ 32 := by decide
      have hl : u.toNat * 10952 ≤ 4294974108 * 10952 := Nat.mul_le_mul_right 10952 hu
      omega
    have h5 : (u.toNat - qNat * 12289) * 2 ^ 32 < (2 * 12289) * 2 ^ 32 := by
      have hsub : (u.toNat - qNat * 12289) * 2 ^ 32 + qNat * 12289 * 2 ^ 32 = u.toNat * 2 ^ 32 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hqBound]
      have hc1 : qNat * 12289 * 2 ^ 32 = qNat * 2 ^ 32 * 12289 := by rw [Nat.mul_right_comm]
      have hc2 : (qNat + 1) * 2 ^ 32 * 12289 = qNat * 2 ^ 32 * 12289 + 12289 * 2 ^ 32 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm (2 ^ 32) 12289]
      have hc3 : u.toNat * 349496 * 12289 = u.toNat * (349496 * 12289) := Nat.mul_assoc _ _ _
      have hc4 : (2 * 12289) * 2 ^ 32 = 12289 * 2 ^ 32 + 12289 * 2 ^ 32 := by omega
      omega
    exact Nat.lt_of_mul_lt_mul_right h5
  have hrVal : (u64ToU32 (u - shrU64 (u * 349496) 32 * 12289)).toNat = u.toNat - qNat * 12289 := by
    unfold u64ToU32
    have hmulEq : (shrU64 (u * 349496) 32 * 12289).toNat = qNat * 12289 := by
      rw [UInt64.toNat_mul, hqVal]
      change qNat * 12289 % 2 ^ 64 = qNat * 12289
      exact Nat.mod_eq_of_lt (by omega)
    have hleU : shrU64 (u * 349496) 32 * 12289 ≤ u := by
      rw [UInt64.le_iff_toNat_le, hmulEq]; exact hqBound
    have hsubEq : (u - shrU64 (u * 349496) 32 * 12289).toNat = u.toNat - qNat * 12289 := by
      rw [UInt64.toNat_sub_of_le _ _ hleU, hmulEq]
    change (u - shrU64 (u * 349496) 32 * 12289).toNat % 2 ^ 32 = u.toNat - qNat * 12289
    rw [hsubEq]
    exact Nat.mod_eq_of_lt (by unfold Spec.ExpSigs.fndsaQ at hrLt; omega)
  have hcond := condSubQ32_exact (u64ToU32 (u - shrU64 (u * 349496) 32 * 12289)) (by rw [hrVal]; exact hrLt)
  rw [hrVal] at hcond
  have heqBar : (if Spec.ExpSigs.fndsaQ ≤ u.toNat - qNat * 12289
      then u.toNat - qNat * 12289 - Spec.ExpSigs.fndsaQ else u.toNat - qNat * 12289) =
      Spec.ExpSigs.fndsaBarrettReduce32 u.toNat := rfl
  rw [heqBar] at hcond
  exact ⟨hcond, hcond.trans hbar⟩

theorem fndsaint_reduce_and_modq_refines (x : UInt32) (v : UInt16) (s : Int32) :
    (Spec.GoModel.FNDSAInt.ReduceU32 x).toNat = Spec.ExpSigs.fndsaBarrettReduce32 x.toNat ∧
    (Spec.GoModel.FNDSAInt.ReduceU32 x).toNat = x.toNat % Spec.ExpSigs.fndsaQ ∧
    (Spec.GoModel.FNDSAInt.ReduceU16 v).toNat = v.toNat % Spec.ExpSigs.fndsaQ ∧
    ((Spec.GoModel.FNDSAInt.ModQ s).toNat : Int) = s.toInt % (Spec.ExpSigs.fndsaQ : Int) := by
  have hxBound : (u32ToU64 x).toNat ≤ 4294974108 := by
    unfold u32ToU64
    have hlt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    change x.toNat ≤ 4294974108
    omega
  have hred := reduceU64_barrett_exact (u32ToU64 x) hxBound
  have hvBound : (u32ToU64 (u16ToU32 v)).toNat ≤ 4294974108 := by
    unfold u32ToU64 u16ToU32
    have hlt : v.toNat < 2 ^ 16 := v.toBitVec.isLt
    change v.toNat ≤ 4294974108
    omega
  have hred16 := reduceU64_barrett_exact (u32ToU64 (u16ToU32 v)) hvBound
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.FNDSAInt.ReduceU32; exact hred.1
  · unfold Spec.GoModel.FNDSAInt.ReduceU32; exact hred.2
  · unfold Spec.GoModel.FNDSAInt.ReduceU16 Spec.GoModel.FNDSAInt.ReduceU32; exact hred16.2
  · clear hred hred16 hxBound hvBound
    unfold Spec.GoModel.FNDSAInt.ModQ
    let u : UInt64 := i64ToU64 (i64 (i32ToInt s) + (2147490461 : Int64))
    rcases i32_toInt_bounds s with ⟨hsLo, hsHi⟩
    have huNat : (u.toNat : Int) = s.toInt + Spec.ExpSigs.fndsaModQOffset := by
      unfold u i64ToU64 i64 i32ToInt Spec.ExpSigs.fndsaModQOffset
      have hs64 : (Int64.ofInt s.toInt).toInt = s.toInt := i64_ofInt_toInt s.toInt (by omega) (by omega)
      have h2 : (2147490461 : Int64).toInt = 2147490461 := by decide
      have hsum : (Int64.ofInt s.toInt + (2147490461 : Int64)).toInt = s.toInt + 2147490461 :=
        i64_add_toInt hs64 h2 (by omega) (by omega)
      exact (i64_toU64_of_nonneg (Int64.ofInt s.toInt + (2147490461 : Int64)) (by rw [hsum]; omega)).trans hsum
    have huBound : u.toNat ≤ 4294974108 := by
      unfold Spec.ExpSigs.fndsaModQOffset at huNat; omega
    have hru := reduceU64_barrett_exact u huBound
    change ((Spec.GoModel.FNDSAInt.condSubQ32 (u64ToU32 (u - shrU64 (u * 349496) 32 * 12289))).toNat : Int) = _
    rw [hru.2]
    have hcast : ((u.toNat % Spec.ExpSigs.fndsaQ : Nat) : Int) = (u.toNat : Int) % (Spec.ExpSigs.fndsaQ : Int) :=
      (Int.ofNat_emod u.toNat Spec.ExpSigs.fndsaQ).symm
    rw [hcast, huNat]
    unfold Spec.ExpSigs.fndsaModQOffset Spec.ExpSigs.fndsaQ
    have hoff : (2147490461 : Int) = (174749 : Int) * (12289 : Int) := by decide
    change (s.toInt + (2147490461 : Int)) % (12289 : Int) = s.toInt % (12289 : Int)
    rw [hoff, Int.add_mul_emod_self]

#print axioms Spec.Refinement.ExpSigs.fndsaint_reduce_and_modq_refines

private theorem fndsaint_modAdd_exact (a b : UInt16)
    (ha : a.toNat < Spec.ExpSigs.fndsaQ) (hb : b.toNat < Spec.ExpSigs.fndsaQ) :
    (Spec.GoModel.FNDSAInt.ModAdd a b).toNat = Spec.ExpSigs.fndsaModAdd a.toNat b.toNat := by
  unfold Spec.GoModel.FNDSAInt.ModAdd Spec.ExpSigs.fndsaModAdd u16ToU32
  have hsumNat : (a.toUInt32 + b.toUInt32).toNat = a.toNat + b.toNat := by
    rw [UInt32.toNat_add]
    change (a.toNat + b.toNat) % 2 ^ 32 = a.toNat + b.toNat
    unfold Spec.ExpSigs.fndsaQ at ha hb
    exact Nat.mod_eq_of_lt (by omega)
  have hcond := condSubQ32_exact (a.toUInt32 + b.toUInt32) (by rw [hsumNat]; omega)
  rw [hcond, hsumNat]
  unfold Spec.ExpSigs.fndsaQ at *
  by_cases hge : 12289 ≤ a.toNat + b.toNat
  · rw [if_pos hge]
    have heq : a.toNat + b.toNat = (a.toNat + b.toNat - 12289) + 12289 := by omega
    conv => rhs; rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg hge, Nat.mod_eq_of_lt (by omega)]

private theorem fndsaint_modSub_exact (a b : UInt16)
    (ha : a.toNat < Spec.ExpSigs.fndsaQ) (hb : b.toNat < Spec.ExpSigs.fndsaQ) :
    (Spec.GoModel.FNDSAInt.ModSub a b).toNat = Spec.ExpSigs.fndsaModSub a.toNat b.toNat := by
  unfold Spec.GoModel.FNDSAInt.ModSub Spec.ExpSigs.fndsaModSub u16ToU32 u32ToU16
  unfold Spec.ExpSigs.fndsaQ at *
  have haBv : a.toUInt32.toBitVec < 12289#32 := by rw [BitVec.lt_def]; exact ha
  have hbBv : b.toUInt32.toBitVec < 12289#32 := by rw [BitVec.lt_def]; exact hb
  have hbv : ((a.toUInt32 - b.toUInt32 + (12289 &&& Spec.GoModel.SubtleExt.SelectMaskU32 (shrU32 (a.toUInt32 - b.toUInt32) 31))).toUInt16).toBitVec =
      (if a.toUInt32.toBitVec < b.toUInt32.toBitVec
       then a.toUInt32.toBitVec + 12289#32 - b.toUInt32.toBitVec
       else a.toUInt32.toBitVec - b.toUInt32.toBitVec).truncate 16 := by
    have htr : ∀ x : UInt32, x.toUInt16.toBitVec = x.toBitVec.truncate 16 := fun _ => rfl
    rw [htr, u32_add_bv, UInt32.toBitVec_and, selectMaskU32_bv,
        shrU32_bv _ 31 (by decide), u32_sub_bv]
    change (((a.toUInt32.toBitVec - b.toUInt32.toBitVec) + (12289#32 &&& (if ((a.toUInt32.toBitVec - b.toUInt32.toBitVec) >>> 31) = 0#32 then 0#32 else 0xffffffff#32))).truncate 16) = _
    bv_decide
  have hnat : ((a.toUInt32 - b.toUInt32 + (12289 &&& Spec.GoModel.SubtleExt.SelectMaskU32 (shrU32 (a.toUInt32 - b.toUInt32) 31))).toUInt16).toNat =
      ((if a.toUInt32.toBitVec < b.toUInt32.toBitVec
        then a.toUInt32.toBitVec + 12289#32 - b.toUInt32.toBitVec
        else a.toUInt32.toBitVec - b.toUInt32.toBitVec).truncate 16).toNat :=
    congrArg BitVec.toNat hbv
  rw [hnat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases hlt : a.toNat < b.toNat
  · have hltBv : a.toUInt32.toBitVec < b.toUInt32.toBitVec := by rw [BitVec.lt_def]; exact hlt
    rw [if_pos hltBv, BitVec.toNat_setWidth]
    have hsum : (a.toUInt32.toBitVec + 12289#32).toNat = a.toNat + 12289 := by
      rw [BitVec.toNat_add]
      change (a.toNat + 12289) % 2 ^ 32 = a.toNat + 12289
      exact Nat.mod_eq_of_lt (by omega)
    have hleBv : b.toUInt32.toBitVec ≤ a.toUInt32.toBitVec + 12289#32 := by
      rw [BitVec.le_def, hsum]; change b.toNat ≤ a.toNat + 12289; omega
    rw [BitVec.toNat_sub_of_le hleBv, hsum]
    change (a.toNat + 12289 - b.toNat) % 65536 = (a.toNat + 12289 - b.toNat) % 12289
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have hgeBv : ¬ (a.toUInt32.toBitVec < b.toUInt32.toBitVec) := by rw [BitVec.lt_def]; exact hlt
    have hleBv : b.toUInt32.toBitVec ≤ a.toUInt32.toBitVec := by
      rw [BitVec.le_def]; change b.toNat ≤ a.toNat; omega
    rw [if_neg hgeBv, BitVec.toNat_setWidth, BitVec.toNat_sub_of_le hleBv]
    change (a.toNat - b.toNat) % 65536 = (a.toNat + 12289 - b.toNat) % 12289
    have heq : a.toNat + 12289 - b.toNat = (a.toNat - b.toNat) + 12289 := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem fndsaint_modMul_exact (a b : UInt16) :
    (Spec.GoModel.FNDSAInt.ModMul a b).toNat = Spec.ExpSigs.fndsaModMul a.toNat b.toNat := by
  unfold Spec.GoModel.FNDSAInt.ModMul Spec.ExpSigs.fndsaModMul u16ToU32
  have hprod : (a.toUInt32 * b.toUInt32).toNat = a.toNat * b.toNat := by
    rw [UInt32.toNat_mul]
    have ha : a.toNat < 2 ^ 16 := a.toBitVec.isLt
    have hb : b.toNat < 2 ^ 16 := b.toBitVec.isLt
    have hmul : a.toNat * b.toNat < 2 ^ 32 := by
      have h1 : a.toNat * b.toNat ≤ 65535 * 65535 := Nat.mul_le_mul (by omega) (by omega)
      have h2 : 65535 * 65535 < 2 ^ 32 := by decide
      omega
    exact Nat.mod_eq_of_lt hmul
  have hred := (fndsaint_reduce_and_modq_refines (a.toUInt32 * b.toUInt32) 0 0).2.1
  rw [hred, hprod]

theorem fndsaint_mod_arith_and_butterfly_refines (a b s sInv : UInt16)
    (ha : a.toNat < Spec.ExpSigs.fndsaQ) (hb : b.toNat < Spec.ExpSigs.fndsaQ)
    (hinv : Spec.ExpSigs.fndsaModMul s.toNat sInv.toNat = 1) :
    (Spec.GoModel.FNDSAInt.ModAdd a b).toNat = Spec.ExpSigs.fndsaModAdd a.toNat b.toNat ∧
    (Spec.GoModel.FNDSAInt.ModSub a b).toNat = Spec.ExpSigs.fndsaModSub a.toNat b.toNat ∧
    (Spec.GoModel.FNDSAInt.ModMul a b).toNat = Spec.ExpSigs.fndsaModMul a.toNat b.toNat ∧
    (let v := Spec.GoModel.FNDSAInt.ModMul b s
     let u' := Spec.GoModel.FNDSAInt.ModAdd a v
     let v' := Spec.GoModel.FNDSAInt.ModSub a v
     let r0 := Spec.GoModel.FNDSAInt.ModAdd u' v'
     let r1 := Spec.GoModel.FNDSAInt.ModMul (Spec.GoModel.FNDSAInt.ModSub u' v') sInv
     (u'.toNat, v'.toNat) = Spec.ExpSigs.fndsaFwdButterfly a.toNat b.toNat s.toNat ∧
     (r0.toNat, r1.toNat) = ((2 * a.toNat) % Spec.ExpSigs.fndsaQ, (2 * b.toNat) % Spec.ExpSigs.fndsaQ)) := by
  have hAdd := fndsaint_modAdd_exact a b ha hb
  have hSub := fndsaint_modSub_exact a b ha hb
  have hMul := fndsaint_modMul_exact a b
  refine ⟨hAdd, hSub, hMul, ?_⟩
  dsimp only
  have hvEq : (Spec.GoModel.FNDSAInt.ModMul b s).toNat = Spec.ExpSigs.fndsaModMul b.toNat s.toNat :=
    fndsaint_modMul_exact b s
  have hvLt : (Spec.GoModel.FNDSAInt.ModMul b s).toNat < Spec.ExpSigs.fndsaQ := by
    rw [hvEq]; exact Nat.mod_lt _ (by decide)
  have hu'Eq : (Spec.GoModel.FNDSAInt.ModAdd a (Spec.GoModel.FNDSAInt.ModMul b s)).toNat =
      Spec.ExpSigs.fndsaModAdd a.toNat (Spec.ExpSigs.fndsaModMul b.toNat s.toNat) := by
    rw [fndsaint_modAdd_exact a _ ha hvLt, hvEq]
  have hv'Eq : (Spec.GoModel.FNDSAInt.ModSub a (Spec.GoModel.FNDSAInt.ModMul b s)).toNat =
      Spec.ExpSigs.fndsaModSub a.toNat (Spec.ExpSigs.fndsaModMul b.toNat s.toNat) := by
    rw [fndsaint_modSub_exact a _ ha hvLt, hvEq]
  have hu'Lt : (Spec.GoModel.FNDSAInt.ModAdd a (Spec.GoModel.FNDSAInt.ModMul b s)).toNat < Spec.ExpSigs.fndsaQ := by
    rw [hu'Eq]; exact Nat.mod_lt _ (by decide)
  have hv'Lt : (Spec.GoModel.FNDSAInt.ModSub a (Spec.GoModel.FNDSAInt.ModMul b s)).toNat < Spec.ExpSigs.fndsaQ := by
    rw [hv'Eq]; exact Nat.mod_lt _ (by decide)
  have hfwd : ((Spec.GoModel.FNDSAInt.ModAdd a (Spec.GoModel.FNDSAInt.ModMul b s)).toNat,
      (Spec.GoModel.FNDSAInt.ModSub a (Spec.GoModel.FNDSAInt.ModMul b s)).toNat) =
      Spec.ExpSigs.fndsaFwdButterfly a.toNat b.toNat s.toNat := by
    unfold Spec.ExpSigs.fndsaFwdButterfly; exact Prod.ext hu'Eq hv'Eq
  have hrt := Spec.ExpSigs.fndsa_ntt_roots_and_butterfly_roundtrip.2.2.2.2.2.2 a.toNat b.toNat s.toNat sInv.toNat ha hb hinv
  have hr0 : (Spec.GoModel.FNDSAInt.ModAdd
      (Spec.GoModel.FNDSAInt.ModAdd a (Spec.GoModel.FNDSAInt.ModMul b s))
      (Spec.GoModel.FNDSAInt.ModSub a (Spec.GoModel.FNDSAInt.ModMul b s))).toNat =
      (Spec.ExpSigs.fndsaInvButterfly
        (Spec.ExpSigs.fndsaFwdButterfly a.toNat b.toNat s.toNat).1
        (Spec.ExpSigs.fndsaFwdButterfly a.toNat b.toNat s.toNat).2 sInv.toNat).1 := by
    rw [fndsaint_modAdd_exact _ _ hu'Lt hv'Lt, hu'Eq, hv'Eq]; rfl
  have hr1 : (Spec.GoModel.FNDSAInt.ModMul
      (Spec.GoModel.FNDSAInt.ModSub
        (Spec.GoModel.FNDSAInt.ModAdd a (Spec.GoModel.FNDSAInt.ModMul b s))
        (Spec.GoModel.FNDSAInt.ModSub a (Spec.GoModel.FNDSAInt.ModMul b s))) sInv).toNat =
      (Spec.ExpSigs.fndsaInvButterfly
        (Spec.ExpSigs.fndsaFwdButterfly a.toNat b.toNat s.toNat).1
        (Spec.ExpSigs.fndsaFwdButterfly a.toNat b.toNat s.toNat).2 sInv.toNat).2 := by
    rw [fndsaint_modMul_exact, fndsaint_modSub_exact _ _ hu'Lt hv'Lt, hu'Eq, hv'Eq]; rfl
  exact ⟨hfwd, (Prod.ext hr0 hr1).trans hrt⟩

#print axioms Spec.Refinement.ExpSigs.fndsaint_mod_arith_and_butterfly_refines

private theorem fndsa_pow_mod_mul (a e1 e2 : Nat) :
    ((a ^ e1 % Spec.ExpSigs.fndsaQ) * (a ^ e2 % Spec.ExpSigs.fndsaQ)) % Spec.ExpSigs.fndsaQ =
      (a ^ (e1 + e2)) % Spec.ExpSigs.fndsaQ := by
  rw [← Nat.mul_mod, ← Nat.pow_add]

private theorem fndsaint_modInvMask_exact (a : UInt16) (ha : a.toNat < Spec.ExpSigs.fndsaQ) :
    (Spec.GoModel.FNDSAInt.ModInvMask a).1.toNat = Spec.ExpSigs.fndsaModInv a.toNat ∧
    (Spec.GoModel.FNDSAInt.ModInvMask a).2 = (if a = 0 then 0 else 1) := by
  unfold Spec.GoModel.FNDSAInt.ModInvMask
  let step := fun (bit : Int) (st : UInt16 × UInt16) =>
    let prod : UInt16 := Spec.GoModel.FNDSAInt.ModMul st.2 st.1
    let sel : UInt16 := u32ToU16 (shrU32 (12287 : UInt32) (Int.toNat bit) &&& (1 : UInt32))
    let res : UInt16 := Spec.GoModel.SubtleExt.SelectU16 sel prod st.2
    let base : UInt16 := Spec.GoModel.FNDSAInt.ModMul st.1 st.1
    (base, res)
  have hstepSel : ∀ (k : Nat) (st : UInt16 × UInt16) (eb er : Nat),
      st.1.toNat = a.toNat ^ eb % Spec.ExpSigs.fndsaQ →
      st.2.toNat = a.toNat ^ er % Spec.ExpSigs.fndsaQ →
      (step (k : Int) st).1.toNat = a.toNat ^ (eb + eb) % Spec.ExpSigs.fndsaQ ∧
      (step (k : Int) st).2.toNat =
        if u32ToU16 (shrU32 (12287 : UInt32) k &&& (1 : UInt32)) = 0
        then a.toNat ^ er % Spec.ExpSigs.fndsaQ
        else a.toNat ^ (er + eb) % Spec.ExpSigs.fndsaQ := by
    intro k st eb er h1 h2
    dsimp only [step]
    constructor
    · rw [fndsaint_modMul_exact]; unfold Spec.ExpSigs.fndsaModMul
      rw [h1, fndsa_pow_mod_mul]
    · rw [selectU16_eq]
      change (if u32ToU16 (shrU32 (12287 : UInt32) k &&& (1 : UInt32)) = 0 then st.2 else Spec.GoModel.FNDSAInt.ModMul st.2 st.1).toNat = _
      split
      · exact h2
      · rw [fndsaint_modMul_exact]; unfold Spec.ExpSigs.fndsaModMul
        rw [h2, h1, fndsa_pow_mod_mul]
  have hloop : (forRange (0 : Int) (14 : Int) (a, (1 : UInt16)) step).2.toNat =
      a.toNat ^ 12287 % Spec.ExpSigs.fndsaQ := by
    have h0 : a.toNat = a.toNat ^ 1 % Spec.ExpSigs.fndsaQ := by
      rw [Nat.pow_one, Nat.mod_eq_of_lt ha]
    have hr0 : (1 : UInt16).toNat = a.toNat ^ 0 % Spec.ExpSigs.fndsaQ := by
      rw [Nat.pow_zero]; decide
    have hrun : ∀ (n : Nat), n ≤ 14 →
        ∃ eb er : Nat,
          (forRange (0 : Int) (n : Int) (a, (1 : UInt16)) step).1.toNat = a.toNat ^ eb % Spec.ExpSigs.fndsaQ ∧
          (forRange (0 : Int) (n : Int) (a, (1 : UInt16)) step).2.toNat = a.toNat ^ er % Spec.ExpSigs.fndsaQ ∧
          eb = 2 ^ n ∧
          er = 12287 % 2 ^ n := by
      intro n hn
      induction n with
      | zero =>
        rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
        exact ⟨1, 0, h0, hr0, rfl, rfl⟩
      | succ k ih =>
        rcases ih (by omega) with ⟨eb, er, hb1, hr1, heb, her⟩
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega,
            forRange_succ 0 (k : Int) _ _ (by omega)]
        have hs := hstepSel k _ eb er hb1 hr1
        have hbit : u32ToU16 (shrU32 (12287 : UInt32) k &&& (1 : UInt32)) = 0 ↔ (12287 / 2 ^ k) % 2 = 0 := by
          unfold u32ToU16 shrU32
          have hlt32 : ¬ (k ≥ 32) := by omega
          simp only [hlt32, ↓reduceIte]
          have hval : (((12287 : UInt32) >>> UInt32.ofNat k &&& (1 : UInt32)).toUInt16).toNat =
              (12287 / 2 ^ k) % 2 := by
            have h1 : (((12287 : UInt32) >>> UInt32.ofNat k).toNat) = 12287 / 2 ^ k := by
              rw [UInt32.toNat_shiftRight]
              have hkmod : (UInt32.ofNat k).toNat % 32 = k := by
                rw [UInt32.toNat_ofNat]; omega
              rw [hkmod]
              change 12287 >>> k = 12287 / 2 ^ k
              rw [Nat.shiftRight_eq_div_pow]
            have h2 : (((12287 : UInt32) >>> UInt32.ofNat k &&& (1 : UInt32)).toNat) = (12287 / 2 ^ k) % 2 := by
              rw [UInt32.toNat_and, h1]
              change (12287 / 2 ^ k) &&& 1 = (12287 / 2 ^ k) % 2
              exact Nat.and_one_is_mod _
            have htrNat : ∀ u : UInt32, u.toUInt16.toNat = u.toNat % 2 ^ 16 := fun _ => rfl
            rw [htrNat, h2]; exact Nat.mod_eq_of_lt (by omega)
          constructor
          · intro hz; rw [← hval, hz]; rfl
          · intro hz; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hval.trans hz
        have hdiv : 12287 % 2 ^ (k + 1) = 12287 % 2 ^ k + ((12287 / 2 ^ k) % 2) * 2 ^ k := by
          have h1 := Nat.div_add_mod (12287 / 2 ^ k) 2
          have h2 := Nat.div_add_mod 12287 (2 ^ k)
          have h3 : 12287 = (12287 / 2 ^ k / 2) * 2 ^ (k + 1) + (12287 % 2 ^ k + (12287 / 2 ^ k) % 2 * 2 ^ k) := by
            rw [Nat.pow_succ]
            have hc : 2 ^ k * (2 * (12287 / 2 ^ k / 2) + (12287 / 2 ^ k) % 2) = 2 ^ k * (12287 / 2 ^ k) := by
              rw [h1]
            rw [Nat.mul_add] at hc
            have hc2 : 2 ^ k * (2 * (12287 / 2 ^ k / 2)) = (12287 / 2 ^ k / 2) * (2 ^ k * 2) := by
              rw [Nat.mul_comm 2 (12287 / 2 ^ k / 2), ← Nat.mul_assoc, Nat.mul_comm (2 ^ k) (12287 / 2 ^ k / 2), Nat.mul_assoc]
            have hc3 : 2 ^ k * ((12287 / 2 ^ k) % 2) = (12287 / 2 ^ k) % 2 * 2 ^ k := Nat.mul_comm _ _
            omega
          have hltPow : 12287 % 2 ^ k + (12287 / 2 ^ k) % 2 * 2 ^ k < 2 ^ (k + 1) := by
            have hm1 : 12287 % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
            have hm2 : (12287 / 2 ^ k) % 2 ≤ 1 := by omega
            have hmul : (12287 / 2 ^ k) % 2 * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hm2
            rw [Nat.pow_succ]; omega
          conv => lhs; rw [h3]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltPow]
        by_cases hbz : u32ToU16 (shrU32 (12287 : UInt32) k &&& (1 : UInt32)) = 0
        · have hb0 : (12287 / 2 ^ k) % 2 = 0 := hbit.mp hbz
          refine ⟨eb + eb, er, hs.1, by rw [hs.2, if_pos hbz], ?_, ?_⟩
          · rw [heb, Nat.pow_succ]; omega
          · rw [her, hdiv, hb0]; simp
        · have hb1' : (12287 / 2 ^ k) % 2 = 1 := by
            have hne := mt hbit.mpr hbz; omega
          refine ⟨eb + eb, er + eb, hs.1, by rw [hs.2, if_neg hbz], ?_, ?_⟩
          · rw [heb, Nat.pow_succ]; omega
          · rw [her, heb, hdiv, hb1']; simp
    rcases hrun 14 (Nat.le_refl 14) with ⟨_, er, _, hr, _, her⟩
    have h14 : 12287 % 2 ^ 14 = 12287 := by decide
    have h14i : ((14 : Nat) : Int) = (14 : Int) := rfl
    rw [her, h14, h14i] at hr
    exact hr
  dsimp only
  have hnz : Spec.GoModel.SubtleExt.IsNonZeroU32 (u16ToU32 a) = if a = 0 then 0 else 1 := by
    rw [isNonZeroU32_eq]
    have hiff : u16ToU32 a = 0 ↔ a = 0 := by
      unfold u16ToU32
      constructor
      · intro h; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have : a.toUInt32.toNat = 0 := by rw [h]; rfl
        exact this
      · intro h; subst h; rfl
    by_cases ha0 : a = 0
    · rw [if_pos (hiff.mpr ha0), if_pos ha0]
    · rw [if_neg (mt hiff.mp ha0), if_neg ha0]
  rw [hnz, selectU16_eq]
  constructor
  · by_cases ha0 : a = 0
    · subst ha0
      change (if u8ToU16 (0 : UInt8) = 0 then (0 : UInt16) else _).toNat = Spec.ExpSigs.fndsaModInv 0
      rw [if_pos (by decide)]
      decide
    · have h1ne : u8ToU16 (1 : UInt8) ≠ 0 := by decide
      simp only [ha0, ↓reduceIte, h1ne]
      have hmodNe : a.toNat % Spec.ExpSigs.fndsaQ ≠ 0 := by
        rw [Nat.mod_eq_of_lt ha]
        intro hz; apply ha0; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hz
      unfold Spec.ExpSigs.fndsaModInv
      rw [if_neg hmodNe, Nat.mod_eq_of_lt ha]
      have hpow : Spec.ExpSigs.fndsaModPow a.toNat (Spec.ExpSigs.fndsaQ - 2) =
          a.toNat ^ 12287 % Spec.ExpSigs.fndsaQ := by
        have hq2 : Spec.ExpSigs.fndsaQ - 2 = 12287 := rfl
        rw [hq2]
        have haux : ∀ e : Nat, Spec.ExpSigs.fndsaModPow a.toNat e = a.toNat ^ e % Spec.ExpSigs.fndsaQ := by
          intro e
          induction e with
          | zero => simp [Spec.ExpSigs.fndsaModPow]; decide
          | succ m ihm =>
            simp only [Spec.ExpSigs.fndsaModPow]
            rw [ihm, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm]
        exact haux 12287
      rw [hpow]
      exact hloop
  · rfl

theorem fndsaint_modinv_and_probabilisticCT_refines (a : UInt16)
    (ha : a.toNat < Spec.ExpSigs.fndsaQ)
    (n : Nat) (D : List (Nat → Nat)) (w : (Nat → Nat) → Nat) (T : Nat)
    (f1 f2 : Nat → UInt16)
    (hf1b : ∀ i, i < n → (f1 i).toNat < Spec.ExpSigs.fndsaQ ∧ (Spec.GoModel.FNDSAInt.ModInvMask (f1 i)).2 = 1)
    (hf2b : ∀ i, i < n → (f2 i).toNat < Spec.ExpSigs.fndsaQ ∧ (Spec.GoModel.FNDSAInt.ModInvMask (f2 i)).2 = 1) :
    (Spec.GoModel.FNDSAInt.ModInvMask a).1.toNat = Spec.ExpSigs.fndsaModInv a.toNat ∧
    (a ≠ 0 → (Spec.GoModel.FNDSAInt.ModMul a (Spec.GoModel.FNDSAInt.ModInvMask a).1).toNat = 1) ∧
    (let valid := Spec.ProbabilisticCT.nttAllNonzero n
     let g1 : Nat → Nat := fun i => (f1 i).toNat
     let g2 : Nat → Nat := fun i => (f2 i).toNat
     valid g1 = true ∧ valid g2 = true ∧
     Spec.ProbabilisticCT.resampleMassAt D w valid T g1 * w g2 =
       Spec.ProbabilisticCT.resampleMassAt D w valid T g2 * w g1 ∧
     Spec.ProbabilisticCT.validWeight w valid D *
         Spec.ProbabilisticCT.acceptWithin (Spec.ProbabilisticCT.sumWeight w D) (Spec.ProbabilisticCT.validWeight w valid D) T +
       (Spec.ProbabilisticCT.rejectWeight w valid D) ^ (T + 1) =
       (Spec.ProbabilisticCT.sumWeight w D) ^ (T + 1)) := by
  have hinv := fndsaint_modInvMask_exact a ha
  refine ⟨hinv.1, ?_, ?_⟩
  · intro hne
    rw [fndsaint_modMul_exact, hinv.1]
    have hmod : a.toNat % Spec.ExpSigs.fndsaQ ≠ 0 := by
      rw [Nat.mod_eq_of_lt ha]
      intro hz; apply hne; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hz
    exact (Spec.ExpSigs.fndsa_fermat_inv_exact a.toNat hmod).2.2
  · dsimp only
    have hg1 : ∀ i, i < n → (f1 i).toNat % Spec.ProbabilisticCT.fndsaQ ≠ 0 := by
      intro i hi
      rcases hf1b i hi with ⟨hlt, hnz⟩
      have he := (fndsaint_modInvMask_exact (f1 i) hlt).2
      rw [hnz] at he
      have hne0 : f1 i ≠ 0 := by
        intro h0; rw [if_pos h0] at he; cases he
      have hqEq : Spec.ProbabilisticCT.fndsaQ = Spec.ExpSigs.fndsaQ := rfl
      rw [hqEq, Nat.mod_eq_of_lt hlt]
      intro hz; apply hne0; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hz
    have hg2 : ∀ i, i < n → (f2 i).toNat % Spec.ProbabilisticCT.fndsaQ ≠ 0 := by
      intro i hi
      rcases hf2b i hi with ⟨hlt, hnz⟩
      have he := (fndsaint_modInvMask_exact (f2 i) hlt).2
      rw [hnz] at he
      have hne0 : f2 i ≠ 0 := by
        intro h0; rw [if_pos h0] at he; cases he
      have hqEq : Spec.ProbabilisticCT.fndsaQ = Spec.ExpSigs.fndsaQ := rfl
      rw [hqEq, Nat.mod_eq_of_lt hlt]
      intro hz; apply hne0; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hz
    have hpct := Spec.ProbabilisticCT.fndsa_keygen_f_invertible n D w T (fun i => (f1 i).toNat) (fun i => (f2 i).toNat) hg1 hg2
    exact ⟨(hpct.2.1 _).mpr hg1, (hpct.2.1 _).mpr hg2, hpct.2.2.2.2.2.1, hpct.2.2.2.2.1⟩

#print axioms Spec.Refinement.ExpSigs.fndsaint_modinv_and_probabilisticCT_refines

private theorem centeredDiffModQ_exact (c prod : UInt16)
    (hc : c.toNat < Spec.ExpSigs.fndsaQ) (hp : prod.toNat < Spec.ExpSigs.fndsaQ) :
    (Spec.GoModel.FNDSAInt.centeredDiffModQ c prod).toInt =
      Spec.ExpSigs.fndsaRecoverS1 c.toNat prod.toNat := by
  unfold Spec.GoModel.FNDSAInt.centeredDiffModQ Spec.ExpSigs.fndsaRecoverS1 Spec.ExpSigs.fndsaCentered
  rw [selectI32_eq]
  have huEq : (Spec.GoModel.FNDSAInt.ModSub c prod).toNat = Spec.ExpSigs.fndsaModSub c.toNat prod.toNat :=
    fndsaint_modSub_exact c prod hc hp
  have huLt : (Spec.GoModel.FNDSAInt.ModSub c prod).toNat < Spec.ExpSigs.fndsaQ := by
    rw [huEq]; exact Nat.mod_lt _ (by decide)
  let u := Spec.GoModel.FNDSAInt.ModSub c prod
  have hgt : shrU32 ((6144 : UInt32) - u16ToU32 u) 31 = 0 ↔ u.toNat ≤ 6144 := by
    unfold u16ToU32
    have huBv : u.toUInt32.toBitVec < 12289#32 := by
      rw [BitVec.lt_def]; change u.toNat < 12289; exact huLt
    have hbv : (shrU32 ((6144 : UInt32) - u.toUInt32) 31 = 0) ↔ u.toUInt32.toBitVec ≤ 6144#32 := by
      have hiff : shrU32 ((6144 : UInt32) - u.toUInt32) 31 = 0 ↔
          (shrU32 ((6144 : UInt32) - u.toUInt32) 31).toBitVec = 0#32 :=
        ⟨fun h => by rw [h]; rfl, fun h => UInt32.toBitVec_inj.mp h⟩
      rw [hiff, shrU32_bv _ 31 (by decide), u32_sub_bv]
      change ((6144#32 - u.toUInt32.toBitVec) >>> 31 = 0#32) ↔ u.toUInt32.toBitVec ≤ 6144#32
      bv_decide
    rw [hbv, BitVec.le_def]; rfl
  have huLt' : u.toNat < 12289 := huLt
  have hi32u : (i32 (u16ToInt u)).toInt = (u.toNat : Int) := by
    unfold i32 u16ToInt
    exact i32_ofInt_toInt (u.toNat : Int) (by omega) (by omega)
  have hi32sub : ((i32 (u16ToInt u)) - (12289 : Int32)).toInt = (u.toNat : Int) - 12289 := by
    have hq32 : (12289 : Int32).toInt = 12289 := by decide
    exact i32_sub_toInt hi32u hq32 (by omega) (by omega)
  have hmodU : (Spec.ExpSigs.fndsaModSub c.toNat prod.toNat) % Spec.ExpSigs.fndsaQ = u.toNat := by
    rw [← huEq, Nat.mod_eq_of_lt huLt]
  change (if shrU32 ((6144 : UInt32) - u16ToU32 u) 31 = 0 then i32 (u16ToInt u) else i32 (u16ToInt u) - (12289 : Int32)).toInt = _
  rw [hmodU]
  by_cases hle : u.toNat ≤ 6144
  · rw [if_pos (hgt.mpr hle), if_neg (by unfold Spec.ExpSigs.fndsaQHalf; omega), hi32u]
  · rw [if_neg (mt hgt.mp hle), if_pos (by unfold Spec.ExpSigs.fndsaQHalf; omega), hi32sub]
    rfl

private theorem normTermBound_exact (v1 : Int32) (v2 : Int16)
    (hv1 : -6144 ≤ v1.toInt ∧ v1.toInt ≤ 6144) :
    Spec.GoModel.FNDSAInt.NormTermBound v1 v2 =
      (UInt64.ofNat (Spec.ExpSigs.fndsaTermNormSq v1.toInt v2.toInt), true) := by
  unfold Spec.GoModel.FNDSAInt.NormTermBound Spec.GoModel.FNDSAInt.CenteredModQBound
    Spec.ExpSigs.fndsaTermNormSq i64 i16ToInt i32ToInt i64ToU64
  have hc1 : (-6144 : Int32) ≤ v1 := (i32_le_iff (-6144 : Int32) v1).mpr (by
    have h : (-6144 : Int32).toInt = -6144 := by decide
    rw [h]; exact hv1.1)
  have hc2 : v1 ≤ (6144 : Int32) := (i32_le_iff v1 (6144 : Int32)).mpr (by
    have h : (6144 : Int32).toInt = 6144 := by decide
    rw [h]; exact hv1.2)
  rcases i16_toInt_bounds v2 with ⟨hv2Lo, hv2Hi⟩
  have hv2i : (Int64.ofInt v2.toInt).toInt = v2.toInt := i64_ofInt_toInt v2.toInt (by omega) (by omega)
  have hv1i : (Int64.ofInt v1.toInt).toInt = v1.toInt := i64_ofInt_toInt v1.toInt (by omega) (by omega)
  have hnlt : ¬ (Int64.ofInt v2.toInt < (-32768 : Int64)) := by
    rw [i64_lt_iff, hv2i]
    have h : (-32768 : Int64).toInt = -32768 := by decide
    rw [h]; omega
  have hngt : ¬ ((32767 : Int64) < Int64.ofInt v2.toInt) := by
    rw [i64_lt_iff, hv2i]
    have h : (32767 : Int64).toInt = 32767 := by decide
    rw [h]; omega
  simp only [hc1, hc2, decide_true, Bool.and_self, Bool.not_true, hnlt, hngt, decide_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hsqInt : ∀ z : Int, ((z.natAbs * z.natAbs : Nat) : Int) = z * z := by
    intro z
    cases z with
    | ofNat m => simp [Int.natAbs]
    | negSucc m =>
      simp only [Int.natAbs, Int.negSucc_eq]
      rw [Int.ofNat_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      simp [Int.ofNat_add]
  have hsq1B : 0 ≤ v1.toInt * v1.toInt ∧ v1.toInt * v1.toInt ≤ 37748736 := by
    have hna : v1.toInt.natAbs ≤ 6144 := by omega
    have hmul : v1.toInt.natAbs * v1.toInt.natAbs ≤ 6144 * 6144 := Nat.mul_le_mul hna hna
    have hEq := hsqInt v1.toInt
    omega
  have hsq2B : 0 ≤ v2.toInt * v2.toInt ∧ v2.toInt * v2.toInt ≤ 1073741824 := by
    have hna : v2.toInt.natAbs ≤ 32768 := by omega
    have hmul : v2.toInt.natAbs * v2.toInt.natAbs ≤ 32768 * 32768 := Nat.mul_le_mul hna hna
    have hEq := hsqInt v2.toInt
    omega
  have hsq1Eq : (Int64.ofInt v1.toInt * Int64.ofInt v1.toInt).toInt = v1.toInt * v1.toInt :=
    i64_mul_toInt hv1i hv1i (by omega) (by omega)
  have hsq2Eq : (Int64.ofInt v2.toInt * Int64.ofInt v2.toInt).toInt = v2.toInt * v2.toInt :=
    i64_mul_toInt hv2i hv2i (by omega) (by omega)
  have hok1 : ¬ (Int64.ofInt v1.toInt * Int64.ofInt v1.toInt < (0 : Int64)) := by
    rw [i64_lt_iff, hsq1Eq]
    have h : (0 : Int64).toInt = 0 := by decide
    rw [h]; omega
  have hok2 : ¬ ((37748736 : Int64) < Int64.ofInt v1.toInt * Int64.ofInt v1.toInt) := by
    rw [i64_lt_iff, hsq1Eq]
    have h : (37748736 : Int64).toInt = 37748736 := by decide
    rw [h]; omega
  have hok3 : ¬ (Int64.ofInt v2.toInt * Int64.ofInt v2.toInt < (0 : Int64)) := by
    rw [i64_lt_iff, hsq2Eq]
    have h : (0 : Int64).toInt = 0 := by decide
    rw [h]; omega
  have hok4 : ¬ ((1073741824 : Int64) < Int64.ofInt v2.toInt * Int64.ofInt v2.toInt) := by
    rw [i64_lt_iff, hsq2Eq]
    have h : (1073741824 : Int64).toInt = 1073741824 := by decide
    rw [h]; omega
  simp only [hok1, hok2, hok3, hok4, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hu1 : ((Int64.ofInt v1.toInt * Int64.ofInt v1.toInt).toUInt64.toNat : Int) = v1.toInt * v1.toInt :=
    (i64_toU64_of_nonneg (Int64.ofInt v1.toInt * Int64.ofInt v1.toInt) (by rw [hsq1Eq]; omega)).trans hsq1Eq
  have hu2 : ((Int64.ofInt v2.toInt * Int64.ofInt v2.toInt).toUInt64.toNat : Int) = v2.toInt * v2.toInt :=
    (i64_toU64_of_nonneg (Int64.ofInt v2.toInt * Int64.ofInt v2.toInt) (by rw [hsq2Eq]; omega)).trans hsq2Eq
  have heq1 : (Int64.ofInt v1.toInt * Int64.ofInt v1.toInt).toUInt64.toNat = v1.toInt.natAbs * v1.toInt.natAbs := by
    have := hsqInt v1.toInt; omega
  have heq2 : (Int64.ofInt v2.toInt * Int64.ofInt v2.toInt).toUInt64.toNat = v2.toInt.natAbs * v2.toInt.natAbs := by
    have := hsqInt v2.toInt; omega
  change ((Int64.ofInt v1.toInt * Int64.ofInt v1.toInt).toUInt64 + (Int64.ofInt v2.toInt * Int64.ofInt v2.toInt).toUInt64).toNat =
      (UInt64.ofNat (v1.toInt.natAbs * v1.toInt.natAbs + v2.toInt.natAbs * v2.toInt.natAbs)).toNat
  rw [UInt64.toNat_add, UInt64.toNat_ofNat, heq1, heq2]

theorem fndsaint_verify_eq_and_norm_bound_refines (c prod : UInt16) (v1 : Int32) (v2 : Int16)
    (hc : c.toNat < Spec.ExpSigs.fndsaQ) (hp : prod.toNat < Spec.ExpSigs.fndsaQ) :
    Spec.ExpSigs.fndsaVerifyEquation c.toNat prod.toNat (Spec.GoModel.FNDSAInt.centeredDiffModQ c prod).toInt ∧
    (Spec.GoModel.FNDSAInt.CenteredModQBound v1 = true ↔
      -(Spec.ExpSigs.fndsaQHalf : Int) ≤ v1.toInt ∧ v1.toInt ≤ (Spec.ExpSigs.fndsaQHalf : Int)) ∧
    (Spec.GoModel.FNDSAInt.CenteredModQBound v1 = true →
      Spec.GoModel.FNDSAInt.NormTermBound v1 v2 =
        (UInt64.ofNat (Spec.ExpSigs.fndsaTermNormSq v1.toInt v2.toInt), true) ∧
      Spec.ExpSigs.fndsaTermNormSq v1.toInt v2.toInt ≤ Spec.GoModel.FNDSAInt.MaxTermNormSq.toNat) := by
  have hdiff := centeredDiffModQ_exact c prod hc hp
  have hcb : Spec.GoModel.FNDSAInt.CenteredModQBound v1 = true ↔
      -(Spec.ExpSigs.fndsaQHalf : Int) ≤ v1.toInt ∧ v1.toInt ≤ (Spec.ExpSigs.fndsaQHalf : Int) := by
    unfold Spec.GoModel.FNDSAInt.CenteredModQBound Spec.ExpSigs.fndsaQHalf
    simp only [Bool.and_eq_true, decide_eq_true_eq, i32_le_iff]
    have h1 : (-6144 : Int32).toInt = -(6144 : Int) := by decide
    have h2 : (6144 : Int32).toInt = (6144 : Int) := by decide
    rw [h1, h2]; rfl
  refine ⟨?_, hcb, ?_⟩
  · rw [hdiff]
    exact (Spec.ExpSigs.fndsa_recoverS1_unique_verify_eq c.toNat prod.toNat).1
  · intro hv1
    have hbd := hcb.mp hv1
    unfold Spec.ExpSigs.fndsaQHalf at hbd
    refine ⟨normTermBound_exact v1 v2 hbd, ?_⟩
    unfold Spec.ExpSigs.fndsaTermNormSq Spec.GoModel.FNDSAInt.MaxTermNormSq
    have h1 : v1.toInt.natAbs ≤ 6144 := by omega
    rcases i16_toInt_bounds v2 with ⟨hv2Lo, hv2Hi⟩
    have h2 : v2.toInt.natAbs ≤ 32768 := by omega
    have hm1 : v1.toInt.natAbs * v1.toInt.natAbs ≤ 6144 * 6144 := Nat.mul_le_mul h1 h1
    have hm2 : v2.toInt.natAbs * v2.toInt.natAbs ≤ 32768 * 32768 := Nat.mul_le_mul h2 h2
    change v1.toInt.natAbs * v1.toInt.natAbs + v2.toInt.natAbs * v2.toInt.natAbs ≤ 1111490560
    omega

#print axioms Spec.Refinement.ExpSigs.fndsaint_verify_eq_and_norm_bound_refines

theorem fndsaint_ntt_bounds_and_roots_refines (p : Spec.ExpSigs.FNDSAParam)
    (m t i : Int) :
    Spec.GoModel.FNDSAInt.ValidLogN (UInt8.ofNat p.logn) = true ∧
    Spec.GoModel.FNDSAInt.DegreeForLogN (UInt8.ofNat p.logn) = ((p.degree : Int), true) ∧
    Spec.GoModel.FNDSAInt.ValidNTTInput (UInt8.ofNat p.logn) (p.degree : Int) = true ∧
    Spec.GoModel.FNDSAInt.ValidNormInputs (p.degree : Int) (p.degree : Int) (p.degree : Int) = true ∧
    (let (psi, invPsi, invN) := Spec.GoModel.FNDSAInt.psiForN (p.degree : Int)
     (psi.toNat, invPsi.toNat, invN.toNat) = Spec.ExpSigs.fndsaNTTConstants p.degree ∧
     (Spec.GoModel.FNDSAInt.ModMul psi invPsi).toNat = 1 ∧
     (Spec.GoModel.FNDSAInt.ModMul (UInt16.ofNat p.degree) invN).toNat = 1) ∧
    (Spec.GoModel.FNDSAInt.NTTStageSpan (p.degree : Int) m t = true → 0 ≤ i → i < m →
      let (j1, j2, okB) := Spec.GoModel.FNDSAInt.NTTButterflyBounds (p.degree : Int) m t i
      let (rIdx, okR) := Spec.GoModel.FNDSAInt.NTTRootIndexValid (p.degree : Int) m i
      okB = true ∧ okR = true ∧ 0 ≤ j1 ∧ j1 < j2 ∧ j2 + t ≤ (p.degree : Int) ∧
      1 ≤ rIdx ∧ rIdx < (p.degree : Int)) := by
  have h1 : Spec.GoModel.FNDSAInt.ValidLogN (UInt8.ofNat p.logn) = true ∧
      Spec.GoModel.FNDSAInt.DegreeForLogN (UInt8.ofNat p.logn) = ((p.degree : Int), true) ∧
      Spec.GoModel.FNDSAInt.ValidNTTInput (UInt8.ofNat p.logn) (p.degree : Int) = true ∧
      Spec.GoModel.FNDSAInt.ValidNormInputs (p.degree : Int) (p.degree : Int) (p.degree : Int) = true := by
    cases p <;> decide
  have h2 : let (psi, invPsi, invN) := Spec.GoModel.FNDSAInt.psiForN (p.degree : Int)
      (psi.toNat, invPsi.toNat, invN.toNat) = Spec.ExpSigs.fndsaNTTConstants p.degree ∧
      (Spec.GoModel.FNDSAInt.ModMul psi invPsi).toNat = 1 ∧
      (Spec.GoModel.FNDSAInt.ModMul (UInt16.ofNat p.degree) invN).toNat = 1 := by
    cases p
    · refine ⟨by decide, ?_, ?_⟩
      · rw [fndsaint_modMul_exact]; exact Spec.ExpSigs.fndsa_ntt_roots_and_butterfly_roundtrip.1
      · rw [fndsaint_modMul_exact]; exact Spec.ExpSigs.fndsa_ntt_roots_and_butterfly_roundtrip.2.2.1
    · refine ⟨by decide, ?_, ?_⟩
      · rw [fndsaint_modMul_exact]; exact Spec.ExpSigs.fndsa_ntt_roots_and_butterfly_roundtrip.2.2.2.1
      · rw [fndsaint_modMul_exact]; exact Spec.ExpSigs.fndsa_ntt_roots_and_butterfly_roundtrip.2.2.2.2.2.1
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2, ?_⟩
  intro hspan hi0 him
  have hspTrue : Spec.GoModel.FNDSAInt.NTTStageSpan (p.degree : Int) m t = true := hspan
  unfold Spec.GoModel.FNDSAInt.NTTStageSpan at hspan
  unfold Spec.GoModel.FNDSAInt.NTTButterflyBounds Spec.GoModel.FNDSAInt.NTTRootIndexValid
  have hdeg : (p.degree : Int) = 512 ∨ (p.degree : Int) = 1024 := by
    cases p <;> simp [Spec.ExpSigs.FNDSAParam.degree]
  have hspan' : 1 ≤ m ∧ m ≤ divInt (p.degree : Int) 2 ∧ 1 ≤ t ∧ t ≤ divInt (p.degree : Int) 2 ∧ 2 * m * t = (p.degree : Int) := by
    split at hspan
    · cases hspan
    · rename_i hcond
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_or] at hcond
      simp only [beq_iff_eq] at hspan
      omega
  have hj1 : 0 ≤ 2 * i * t := by
    have hmul : (0 : Int) * t ≤ (2 * i) * t := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hj2 : 2 * i * t + t + t ≤ (p.degree : Int) := by
    have hmul : (2 * (i + 1)) * t ≤ (2 * m) * t := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hexp : 2 * (i + 1) * t = 2 * i * t + t + t := by
      rw [Int.mul_add, Int.mul_one, Int.add_mul]; omega
    omega
  have hmhi : m + i < (p.degree : Int) := by
    cases p
    · have hd : divInt ((512 : Nat) : Int) 2 = 256 := by decide
      simp only [Spec.ExpSigs.FNDSAParam.degree] at hspan' ⊢
      rw [hd] at hspan'; omega
    · have hd : divInt ((1024 : Nat) : Int) 2 = 512 := by decide
      simp only [Spec.ExpSigs.FNDSAParam.degree] at hspan' ⊢
      rw [hd] at hspan'; omega
  simp only [hspTrue, Bool.not_true, Bool.false_or]
  split
  · rename_i hbad; simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
  · split
    · rename_i hbad; simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
    · split
      · rename_i hbad
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hbad
        rcases hdeg with hd | hd <;> rw [hd] at hbad hspan' <;> omega
      · split
        · rename_i hbad; simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
        · exact ⟨rfl, rfl, hj1, by omega, hj2, by omega, hmhi⟩

#print axioms Spec.Refinement.ExpSigs.fndsaint_ntt_bounds_and_roots_refines

theorem fndsa_params_layout_and_codecs_refines (p : Spec.ExpSigs.FNDSAParam)
    (sign : UInt8) (lo hi : Nat) (c0 c1 c2 c3 : Nat)
    (h0 : c0 < Spec.ExpSigs.fndsaQ) (h1 : c1 < Spec.ExpSigs.fndsaQ)
    (h2 : c2 < Spec.ExpSigs.fndsaQ) (h3 : c3 < Spec.ExpSigs.fndsaQ) :
    let spec : Spec.GoModel.FNDSA.fndsaParamSpec :=
      { id := UInt8.ofNat p.id, logn := UInt8.ofNat p.logn,
        degree := Int32.ofInt p.degree, pkSize := Int32.ofInt p.pkSize,
        sigSize := Int32.ofInt p.sigSize, beta2 := UInt64.ofNat p.beta2 }
    Spec.GoModel.FNDSA.validFNDSASpec spec = true ∧
    Spec.GoModel.FNDSA.computeFNDSAPublicKeySize spec = ((p.pkSize : Int), true) ∧
    (let (lay, ok) := Spec.GoModel.FNDSA.computeFNDSASigLayout spec
     ok = true ∧ lay.headerByte.toNat = p.headerByte ∧
     lay.nonceOff.toInt = 1 ∧ lay.nonceEnd.toInt = 41 ∧
     lay.compOff.toInt = 41 ∧ lay.compOff.toInt + lay.compLen.toInt = (p.sigSize : Int) ∧
     lay.totalLen.toInt = (p.sigSize : Int)) ∧
    Spec.GoModel.FNDSA.fndsaPKGroups (UInt8.ofNat p.logn) (p.degree : Int) (p.pkSize : Int) =
      (((p.degree / 4 : Nat) : Int), true) ∧
    Spec.GoModel.FNDSA.fndsaCoeffsCanonical4 (c0 : Int) (c1 : Int) (c2 : Int) (c3 : Int) = true ∧
    (let bs := Spec.ExpSigs.fndsaPack4Coeffs14 c0 c1 c2 c3
     match bs with
     | [b0, b1, b2, b3, b4, b5, b6] =>
       (u8 (divInt (c0 : Int) 64)).toNat = b0 ∧
       (u8 (remInt (c0 : Int) 64 * 4 + divInt (c1 : Int) 4096)).toNat = b1 ∧
       (u8 (remInt (divInt (c1 : Int) 16) 256)).toNat = b2 ∧
       (u8 (remInt (c1 : Int) 16 * 16 + divInt (c2 : Int) 1024)).toNat = b3 ∧
       (u8 (remInt (divInt (c2 : Int) 4) 256)).toNat = b4 ∧
       (u8 (remInt (c2 : Int) 4 * 64 + divInt (c3 : Int) 256)).toNat = b5 ∧
       (u8 (remInt (c3 : Int) 256)).toNat = b6
     | _ => False) ∧
    (let (val, ok) := Spec.GoModel.FNDSA.fndsaValidCompCoeff sign (lo : Int) (hi : Int)
     match Spec.ExpSigs.fndsaDecodeCompCoeff sign.toNat lo hi with
     | none => ok = false ∧ val = 0
     | some v => ok = true ∧ val.toInt = v) := by
  have hparams : let spec : Spec.GoModel.FNDSA.fndsaParamSpec :=
      { id := UInt8.ofNat p.id, logn := UInt8.ofNat p.logn,
        degree := Int32.ofInt p.degree, pkSize := Int32.ofInt p.pkSize,
        sigSize := Int32.ofInt p.sigSize, beta2 := UInt64.ofNat p.beta2 }
      Spec.GoModel.FNDSA.validFNDSASpec spec = true ∧
      Spec.GoModel.FNDSA.computeFNDSAPublicKeySize spec = ((p.pkSize : Int), true) ∧
      (let (lay, ok) := Spec.GoModel.FNDSA.computeFNDSASigLayout spec
       ok = true ∧ lay.headerByte.toNat = p.headerByte ∧
       lay.nonceOff.toInt = 1 ∧ lay.nonceEnd.toInt = 41 ∧
       lay.compOff.toInt = 41 ∧ lay.compOff.toInt + lay.compLen.toInt = (p.sigSize : Int) ∧
       lay.totalLen.toInt = (p.sigSize : Int)) ∧
      Spec.GoModel.FNDSA.fndsaPKGroups (UInt8.ofNat p.logn) (p.degree : Int) (p.pkSize : Int) =
        (((p.degree / 4 : Nat) : Int), true) := by
    cases p <;> decide
  refine ⟨hparams.1, hparams.2.1, hparams.2.2.1, hparams.2.2.2, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.FNDSA.fndsaCoeffsCanonical4 Spec.ExpSigs.fndsaQ at *
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · unfold Spec.ExpSigs.fndsaPack4Coeffs14 divInt remInt Spec.ExpSigs.fndsaQ at *
    have htdiv : ∀ a b : Nat, Int.tdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := fun _ _ => rfl
    have htmod : ∀ a b : Nat, Int.tmod (a : Int) (b : Int) = ((a % b : Nat) : Int) := fun _ _ => rfl
    dsimp only
    simp only [show ((64 : Int) == 0) = false from rfl, show ((4096 : Int) == 0) = false from rfl,
      show ((16 : Int) == 0) = false from rfl, show ((256 : Int) == 0) = false from rfl,
      show ((1024 : Int) == 0) = false from rfl, show ((4 : Int) == 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (u8 (Int.tdiv (c0 : Int) (64 : Nat))).toNat = c0 / 64
      rw [htdiv c0 64]; exact u8_ofNat_toNat_eq (c0 / 64) (by omega)
    · have heq : Int.tmod (c0 : Int) (64 : Nat) * 4 + Int.tdiv (c1 : Int) (4096 : Nat) =
          (((c0 % 64) * 4 + c1 / 4096 : Nat) : Int) := by
        rw [htmod c0 64, htdiv c1 4096]; simp [Int.ofNat_add, Int.ofNat_mul]
      change (u8 (Int.tmod (c0 : Int) (64 : Nat) * 4 + Int.tdiv (c1 : Int) (4096 : Nat))).toNat = _
      rw [heq]; exact u8_ofNat_toNat_eq _ (by omega)
    · have heq : Int.tmod (Int.tdiv (c1 : Int) (16 : Nat)) (256 : Nat) = (((c1 / 16) % 256 : Nat) : Int) := by
        rw [htdiv c1 16, htmod (c1 / 16) 256]
      change (u8 (Int.tmod (Int.tdiv (c1 : Int) (16 : Nat)) (256 : Nat))).toNat = _
      rw [heq]; exact u8_ofNat_toNat_eq _ (by omega)
    · have heq : Int.tmod (c1 : Int) (16 : Nat) * 16 + Int.tdiv (c2 : Int) (1024 : Nat) =
          (((c1 % 16) * 16 + c2 / 1024 : Nat) : Int) := by
        rw [htmod c1 16, htdiv c2 1024]; simp [Int.ofNat_add, Int.ofNat_mul]
      change (u8 (Int.tmod (c1 : Int) (16 : Nat) * 16 + Int.tdiv (c2 : Int) (1024 : Nat))).toNat = _
      rw [heq]; exact u8_ofNat_toNat_eq _ (by omega)
    · have heq : Int.tmod (Int.tdiv (c2 : Int) (4 : Nat)) (256 : Nat) = (((c2 / 4) % 256 : Nat) : Int) := by
        rw [htdiv c2 4, htmod (c2 / 4) 256]
      change (u8 (Int.tmod (Int.tdiv (c2 : Int) (4 : Nat)) (256 : Nat))).toNat = _
      rw [heq]; exact u8_ofNat_toNat_eq _ (by omega)
    · have heq : Int.tmod (c2 : Int) (4 : Nat) * 64 + Int.tdiv (c3 : Int) (256 : Nat) =
          (((c2 % 4) * 64 + c3 / 256 : Nat) : Int) := by
        rw [htmod c2 4, htdiv c3 256]; simp [Int.ofNat_add, Int.ofNat_mul]
      change (u8 (Int.tmod (c2 : Int) (4 : Nat) * 64 + Int.tdiv (c3 : Int) (256 : Nat))).toNat = _
      rw [heq]; exact u8_ofNat_toNat_eq _ (by omega)
    · change (u8 (Int.tmod (c3 : Int) (256 : Nat))).toNat = c3 % 256
      rw [htmod c3 256]; exact u8_ofNat_toNat_eq (c3 % 256) (by omega)
  · unfold Spec.GoModel.FNDSA.fndsaValidCompCoeff Spec.GoModel.FNDSA.fndsaValidCompRange
      Spec.ExpSigs.fndsaDecodeCompCoeff i16
    have hs0 : (sign == 0) = true ↔ sign.toNat = 0 := by
      rw [beq_iff_eq]; constructor
      · intro h; rw [h]; rfl
      · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
    have hs1 : (sign == 1) = true ↔ sign.toNat = 1 := by
      rw [beq_iff_eq]; constructor
      · intro h; rw [h]; rfl
      · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
    by_cases hr : (sign.toNat = 0 ∨ sign.toNat = 1) ∧ lo < 128 ∧ hi ≤ 16
    · have hrg : (((((sign == 0 || sign == 1) && decide ((0 : Int) ≤ lo)) && decide ((lo : Int) < 128)) &&
          decide ((0 : Int) ≤ hi)) && decide ((hi : Int) ≤ 16)) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hs0, hs1]; omega
      rw [if_pos hr, hrg]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hmagEq : (hi : Int) * 128 + (lo : Int) = ((hi * 128 + lo : Nat) : Int) := by
        simp [Int.ofNat_add, Int.ofNat_mul]
      by_cases hbad : (sign.toNat = 1 ∧ hi * 128 + lo = 0) ∨ 2047 < hi * 128 + lo
      · have hbadG : ((sign == 1 && ((hi : Int) * 128 + (lo : Int) == 0)) || decide ((2047 : Int) < (hi : Int) * 128 + (lo : Int))) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hs1, hmagEq]
          omega
        rw [if_pos hbad, if_pos hbadG]
        exact ⟨rfl, rfl⟩
      · have hbadG : ((sign == 1 && ((hi : Int) * 128 + (lo : Int) == 0)) || decide ((2047 : Int) < (hi : Int) * 128 + (lo : Int))) = false := by
          cases h : ((sign == 1 && ((hi : Int) * 128 + (lo : Int) == 0)) || decide ((2047 : Int) < (hi : Int) * 128 + (lo : Int)))
          · rfl
          · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hs1, hmagEq] at h
            omega
        rw [if_neg hbad, hbadG]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmagLe : hi * 128 + lo ≤ 2047 := by omega
        by_cases hsn : sign.toNat = 1
        · rw [if_pos hsn, if_pos (hs1.mpr hsn)]
          refine ⟨rfl, ?_⟩
          rw [hmagEq]
          exact i16_ofInt_toInt _ (by omega) (by omega)
        · rw [if_neg hsn, if_neg (mt hs1.mp hsn)]
          refine ⟨rfl, ?_⟩
          rw [hmagEq]
          exact i16_ofInt_toInt _ (by omega) (by omega)
    · have hrg : (((((sign == 0 || sign == 1) && decide ((0 : Int) ≤ lo)) && decide ((lo : Int) < 128)) &&
          decide ((0 : Int) ≤ hi)) && decide ((hi : Int) ≤ 16)) = false := by
        cases h : (((((sign == 0 || sign == 1) && decide ((0 : Int) ≤ lo)) && decide ((lo : Int) < 128)) &&
            decide ((0 : Int) ≤ hi)) && decide ((hi : Int) ≤ 16))
        · rfl
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hs0, hs1] at h; omega
      rw [if_neg hr, hrg]
      exact ⟨rfl, rfl⟩

#print axioms Spec.Refinement.ExpSigs.fndsa_params_layout_and_codecs_refines

-- =============================================================================
-- 2. MAYO Refinement (Spec.GoModel.MAYO <-> Spec.ExpSigs)
-- =============================================================================

private theorem gf16_loop_refines (a b : UInt8) :
    (forRange (0 : Int) (4 : Int) ((0 : UInt8), a &&& (15 : UInt8), b &&& (15 : UInt8))
      (fun (_ : Int) (res, x, y) =>
        let mask : UInt8 := (0 : UInt8) - (y &&& (1 : UInt8))
        let res : UInt8 := res ^^^ (x &&& mask)
        let hi : UInt8 := (0 : UInt8) - (shrU8 x 3 &&& (1 : UInt8))
        let x : UInt8 := ((shlU8 x 1 ^^^ ((3 : UInt8) &&& hi)) &&& (15 : UInt8))
        let y : UInt8 := shrU8 y 1
        (res, x, y))).1.toBitVec &&& 15#8 =
      (Spec.ExpSigs.gf16Mul (a.toBitVec.truncate 4) (b.toBitVec.truncate 4)).zeroExtend 8 := by
  let stepBV : BitVec 8 × BitVec 8 × BitVec 8 → BitVec 8 × BitVec 8 × BitVec 8 :=
    fun (r, x, y) =>
      let mask := 0#8 - (y &&& 1#8)
      let r' := r ^^^ (x &&& mask)
      let hi := 0#8 - ((x >>> 3) &&& 1#8)
      let x' := ((x <<< 1) ^^^ (3#8 &&& hi)) &&& 15#8
      let y' := y >>> 1
      (r', x', y')
  let stepGo : UInt8 × UInt8 × UInt8 → UInt8 × UInt8 × UInt8 :=
    fun (res, x, y) =>
      let mask : UInt8 := (0 : UInt8) - (y &&& (1 : UInt8))
      let res : UInt8 := res ^^^ (x &&& mask)
      let hi : UInt8 := (0 : UInt8) - (shrU8 x 3 &&& (1 : UInt8))
      let x : UInt8 := ((shlU8 x 1 ^^^ ((3 : UInt8) &&& hi)) &&& (15 : UInt8))
      let y : UInt8 := shrU8 y 1
      (res, x, y)
  have hstepEq : ∀ (st : UInt8 × UInt8 × UInt8),
      ((stepGo st).1.toBitVec, (stepGo st).2.1.toBitVec, (stepGo st).2.2.toBitVec) =
        stepBV (st.1.toBitVec, st.2.1.toBitVec, st.2.2.toBitVec) := by
    intro ⟨r, x, y⟩
    dsimp only [stepGo, stepBV]
    rw [UInt8.toBitVec_xor, UInt8.toBitVec_and, UInt8.toBitVec_and, UInt8.toBitVec_xor,
        UInt8.toBitVec_and, u8_sub_bv, u8_sub_bv, UInt8.toBitVec_and, UInt8.toBitVec_and,
        shrU8_bv x 3 (by decide), shlU8_bv x 1 (by decide), shrU8_bv y 1 (by decide)]
    rfl
  change (forRange (0 : Int) (4 : Int) ((0 : UInt8), a &&& (15 : UInt8), b &&& (15 : UInt8)) (fun _ st => stepGo st)).1.toBitVec &&& 15#8 = _
  rw [forRange_0_4]
  have hlift : ∀ (s0 : UInt8 × UInt8 × UInt8),
      (stepGo (stepGo (stepGo (stepGo s0)))).1.toBitVec =
        (stepBV (stepBV (stepBV (stepBV (s0.1.toBitVec, s0.2.1.toBitVec, s0.2.2.toBitVec))))).1 := by
    intro s0
    have h4g : ((stepGo (stepGo (stepGo (stepGo s0)))).1.toBitVec,
                (stepGo (stepGo (stepGo (stepGo s0)))).2.1.toBitVec,
                (stepGo (stepGo (stepGo (stepGo s0)))).2.2.toBitVec) =
        stepBV (stepBV (stepBV (stepBV (s0.1.toBitVec, s0.2.1.toBitVec, s0.2.2.toBitVec)))) := by
      rw [hstepEq (stepGo (stepGo (stepGo s0))), hstepEq (stepGo (stepGo s0)), hstepEq (stepGo s0), hstepEq s0]
    exact congrArg Prod.fst h4g
  rw [hlift ((0 : UInt8), a &&& 15, b &&& 15)]
  change (stepBV (stepBV (stepBV (stepBV (0#8, a.toBitVec &&& 15#8, b.toBitVec &&& 15#8))))).1 &&& 15#8 = _
  generalize hs1 : stepBV (0#8, a.toBitVec &&& 15#8, b.toBitVec &&& 15#8) = s1
  generalize hs2 : stepBV s1 = s2
  generalize hs3 : stepBV s2 = s3
  generalize hs4 : stepBV s3 = s4
  rcases s1 with ⟨r1, x1, y1⟩
  rcases s2 with ⟨r2, x2, y2⟩
  rcases s3 with ⟨r3, x3, y3⟩
  rcases s4 with ⟨r4, x4, y4⟩
  simp only [stepBV, Prod.mk.injEq] at hs1 hs2 hs3 hs4
  rcases hs1 with ⟨hr1, hx1, hy1⟩
  rcases hs2 with ⟨hr2, hx2, hy2⟩
  rcases hs3 with ⟨hr3, hx3, hy3⟩
  rcases hs4 with ⟨hr4, hx4, hy4⟩
  unfold Spec.ExpSigs.gf16Mul Spec.ExpSigs.polyModGF16 Spec.ExpSigs.clMul4
  bv_decide

private theorem mayo_gf16Mul_exact (a b : UInt8) :
    (Spec.GoModel.MAYO.gf16Mul a b).toBitVec =
      (Spec.ExpSigs.gf16Mul (a.toBitVec.truncate 4) (b.toBitVec.truncate 4)).zeroExtend 8 := by
  unfold Spec.GoModel.MAYO.gf16Mul
  dsimp only
  rw [UInt8.toBitVec_and]
  exact gf16_loop_refines a b

private theorem mayo_gf16Inv_exact (a : UInt8) :
    (Spec.GoModel.MAYO.gf16Inv a).toBitVec =
      (Spec.ExpSigs.gf16Inv (a.toBitVec.truncate 4)).zeroExtend 8 := by
  unfold Spec.GoModel.MAYO.gf16Inv Spec.ExpSigs.gf16Inv
  simp only [mayo_gf16Mul_exact, u8_tr4_zext8]

theorem mayo_gf16_mul_inv_and_mulAdd_refines (a b scalar : UInt8)
    (dst src : GoSlice UInt8) (hdst : dst.off + dst.len ≤ dst.data.size) :
    (Spec.GoModel.MAYO.gf16Mul a b).toBitVec =
      (Spec.ExpSigs.gf16Mul (a.toBitVec.truncate 4) (b.toBitVec.truncate 4)).zeroExtend 8 ∧
    (Spec.GoModel.MAYO.gf16Inv a).toBitVec =
      (Spec.ExpSigs.gf16Inv (a.toBitVec.truncate 4)).zeroExtend 8 ∧
    (a &&& 15 ≠ 0 → Spec.GoModel.MAYO.gf16Mul a (Spec.GoModel.MAYO.gf16Inv a) = 1) ∧
    (Spec.GoModel.MAYO.gf16Inv a = 0 ↔ a &&& 15 = 0) ∧
    (let out := Spec.GoModel.MAYO.mulAddGF16 dst src scalar
     out.len = dst.len ∧
     ∀ k : Nat, k < dst.len →
       (sGet out (k : Int)).toBitVec =
         (sGet dst (k : Int)).toBitVec ^^^
           (Spec.ExpSigs.gf16Mul ((sGet src (k : Int)).toBitVec.truncate 4) (scalar.toBitVec.truncate 4)).zeroExtend 8) := by
  have hmask : a &&& 15 = 0 ↔ a.toBitVec.truncate 4 = 0#4 := by
    have hiff : a.toBitVec &&& 15#8 = 0#8 ↔ a.toBitVec.truncate 4 = 0#4 := by bv_decide
    constructor
    · intro h
      have hbv : a.toBitVec &&& 15#8 = 0#8 := by
        have := congrArg UInt8.toBitVec h; rw [UInt8.toBitVec_and] at this; exact this
      exact hiff.mp hbv
    · intro h
      apply UInt8.toBitVec_inj.mp
      rw [UInt8.toBitVec_and]
      exact hiff.mpr h
  refine ⟨mayo_gf16Mul_exact a b, mayo_gf16Inv_exact a, ?_, ?_, ?_⟩
  · intro hne
    apply UInt8.toBitVec_inj.mp
    rw [mayo_gf16Mul_exact, mayo_gf16Inv_exact, u8_tr4_zext8]
    have hne4 : a.toBitVec.truncate 4 ≠ 0#4 := mt hmask.mpr hne
    rw [(Spec.ExpSigs.gf16_inv_exact (a.toBitVec.truncate 4)).1 hne4]
    rfl
  · rw [hmask]
    constructor
    · intro h
      have hbv : (Spec.ExpSigs.gf16Inv (a.toBitVec.truncate 4)).zeroExtend 8 = 0#8 := by
        rw [← mayo_gf16Inv_exact a, h]; rfl
      have h4 : Spec.ExpSigs.gf16Inv (a.toBitVec.truncate 4) = 0#4 := by
        have := congrArg (BitVec.truncate 4) hbv
        rw [u8_tr4_zext8] at this
        exact this
      exact (Spec.ExpSigs.gf16_inv_exact _).2.2.mp h4
    · intro h
      apply UInt8.toBitVec_inj.mp
      rw [mayo_gf16Inv_exact, (Spec.ExpSigs.gf16_inv_exact _).2.2.mpr h]
      rfl
  · unfold Spec.GoModel.MAYO.mulAddGF16
    let body := fun (eq : Int) (d : GoSlice UInt8) =>
      sSet d eq (sGet d eq ^^^ Spec.GoModel.MAYO.gf16Mul (sGet src eq) scalar)
    have hloop : ∀ n : Nat, n ≤ dst.len →
        let out := forRange (0 : Int) (n : Int) dst body
        out.len = dst.len ∧ out.off = dst.off ∧ out.data.size = dst.data.size ∧
        (∀ k : Nat, k < n → (sGet out (k : Int)).toBitVec =
          (sGet dst (k : Int)).toBitVec ^^^
            (Spec.ExpSigs.gf16Mul ((sGet src (k : Int)).toBitVec.truncate 4) (scalar.toBitVec.truncate 4)).zeroExtend 8) ∧
        (∀ k : Nat, n ≤ k → sGet out (k : Int) = sGet dst (k : Int)) := by
      intro n hn
      induction n with
      | zero =>
        dsimp only
        rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
        exact ⟨rfl, rfl, rfl, fun k hk => by omega, fun _ _ => rfl⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨hlen, hoff, hsz, hin, hout⟩
        dsimp only
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
            forRange_succ 0 (m : Int) _ _ (by omega)]
        dsimp only [body]
        have hm := sSet_meta (forRange 0 (m : Int) dst body) (m : Int)
          (sGet (forRange 0 (m : Int) dst body) (m : Int) ^^^ Spec.GoModel.MAYO.gf16Mul (sGet src (m : Int)) scalar)
        refine ⟨hm.1.trans hlen, hm.2.1.trans hoff, hm.2.2.trans hsz, ?_, ?_⟩
        · intro k hk
          by_cases hkm : k = m
          · subst hkm
            rw [sGet_sSet_same' _ (k : Int) _ (by omega) (by rw [hlen]; omega) (by rw [hoff, hlen, hsz]; exact hdst),
                hout k (Nat.le_refl k), UInt8.toBitVec_xor, mayo_gf16Mul_exact]
          · rw [sGet_sSet_other _ (m : Int) (k : Int) _ (by omega)]
            exact hin k (by omega)
        · intro k hk
          rw [sGet_sSet_other _ (m : Int) (k : Int) _ (by omega)]
          exact hout k (by omega)
    have hfin := hloop dst.len (Nat.le_refl dst.len)
    exact ⟨hfin.1, hfin.2.2.2.1⟩

#print axioms Spec.Refinement.ExpSigs.mayo_gf16_mul_inv_and_mulAdd_refines

theorem mayo_nibbles_and_upperIdx_refines (n dim i1 j1 i2 j2 : Nat)
    (hdim1 : 1 ≤ dim) (hdim2 : dim ≤ 256)
    (h1 : i1 ≤ j1) (hj1 : j1 < dim) (h2 : i2 ≤ j2) (hj2 : j2 < dim) :
    Spec.GoModel.MAYO.mayoNibbleByteLen (n : Int) = (Spec.ExpSigs.nibbleByteLen n : Int) ∧
    Spec.GoModel.MAYO.mayoUpperCount (dim : Int) = (Spec.ExpSigs.upperTriCount dim : Int) ∧
    Spec.GoModel.MAYO.mayoUpperIdxVerified (dim : Int) (i1 : Int) (j1 : Int) =
      ((Spec.ExpSigs.upperTriIdx dim i1 j1 : Int), true) ∧
    ((Spec.GoModel.MAYO.mayoUpperIdxVerified (dim : Int) (i1 : Int) (j1 : Int)).1 =
      (Spec.GoModel.MAYO.mayoUpperIdxVerified (dim : Int) (i2 : Int) (j2 : Int)).1 →
      i1 = i2 ∧ j1 = j2) := by
  have htdiv2 : ∀ a : Nat, divInt (a : Int) 2 = ((a / 2 : Nat) : Int) := fun _ => rfl
  have hnib : Spec.GoModel.MAYO.mayoNibbleByteLen (n : Int) = (Spec.ExpSigs.nibbleByteLen n : Int) := by
    unfold Spec.GoModel.MAYO.mayoNibbleByteLen Spec.ExpSigs.nibbleByteLen
    have heq : (n : Int) + 1 = ((n + 1 : Nat) : Int) := by simp [Int.ofNat_add]
    rw [heq, htdiv2]
  have hcnt : Spec.GoModel.MAYO.mayoUpperCount (dim : Int) = (Spec.ExpSigs.upperTriCount dim : Int) := by
    unfold Spec.GoModel.MAYO.mayoUpperCount Spec.ExpSigs.upperTriCount
    have heq : (dim : Int) * ((dim : Int) + 1) = ((dim * (dim + 1) : Nat) : Int) := by
      simp [Int.ofNat_add, Int.ofNat_mul]
    rw [heq, htdiv2]
  have hidxOf : ∀ i j : Nat, i ≤ j → j < dim →
      Spec.GoModel.MAYO.mayoUpperIdxVerified (dim : Int) (i : Int) (j : Int) =
        ((Spec.ExpSigs.upperTriIdx dim i j : Int), true) := by
    intro i j hij hj
    have hub := (Spec.ExpSigs.upperTriIdx_bounds_and_injective dim i j i j hij hj hij hj).1
    unfold Spec.GoModel.MAYO.mayoUpperIdxVerified
    rw [hcnt]
    have hnot1 : (((((decide ((dim : Int) < 1) || decide ((256 : Int) < dim)) || decide ((i : Int) < 0)) ||
        decide ((j : Int) < i)) || decide ((dim : Int) ≤ j))) = false := by
      cases h : (((((decide ((dim : Int) < 1) || decide ((256 : Int) < dim)) || decide ((i : Int) < 0)) ||
          decide ((j : Int) < i)) || decide ((dim : Int) ≤ j)))
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
    rw [hnot1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htriEq : divInt ((i : Int) * ((i : Int) - 1)) 2 = ((i * (i - 1) / 2 : Nat) : Int) := by
      cases i with
      | zero => decide
      | succ k =>
        have heq : ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) - 1) = (((k + 1) * k : Nat) : Int) := by
          simp [Int.ofNat_mul, Int.ofNat_add]
        simp only [Nat.add_sub_cancel]
        rw [heq, htdiv2]
    have hle : i * (i - 1) / 2 ≤ i * dim := by
      have : i * (i - 1) ≤ i * dim := Nat.mul_le_mul_left i (by omega)
      omega
    have hvalEq : (i : Int) * (dim : Int) - divInt ((i : Int) * ((i : Int) - 1)) 2 + ((j : Int) - (i : Int)) =
        (Spec.ExpSigs.upperTriIdx dim i j : Int) := by
      rw [htriEq]; unfold Spec.ExpSigs.upperTriIdx; omega
    rw [hvalEq]
    have hnot2 : (decide ((Spec.ExpSigs.upperTriIdx dim i j : Int) < 0) ||
        decide ((Spec.ExpSigs.upperTriCount dim : Int) ≤ (Spec.ExpSigs.upperTriIdx dim i j : Int))) = false := by
      cases h : (decide ((Spec.ExpSigs.upperTriIdx dim i j : Int) < 0) ||
          decide ((Spec.ExpSigs.upperTriCount dim : Int) ≤ (Spec.ExpSigs.upperTriIdx dim i j : Int)))
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
    rw [hnot2]
    rfl
  have hi1 := hidxOf i1 j1 h1 hj1
  have hi2 := hidxOf i2 j2 h2 hj2
  refine ⟨hnib, hcnt, hi1, ?_⟩
  intro heq
  rw [hi1, hi2] at heq
  have hnat : Spec.ExpSigs.upperTriIdx dim i1 j1 = Spec.ExpSigs.upperTriIdx dim i2 j2 := by omega
  exact (Spec.ExpSigs.upperTriIdx_bounds_and_injective dim i1 j1 i2 j2 h1 hj1 h2 hj2).2 hnat

#print axioms Spec.Refinement.ExpSigs.mayo_nibbles_and_upperIdx_refines

-- Note: Gaussian-elimination rank-retry uniformity is proved in Spec/ProbabilisticCT.lean
-- (`mayo_uov_rank_retry_msg_independent`), while `Spec.GoModel.MAYO` extracts the pure-Go
-- GF(16), nibble-packing, upper-triangular indexing, and parameter/layout kernels.
theorem mayo_params_and_layout_refines (p : Spec.ExpSigs.MAYOParam)
    (ctxLen r : Nat) (hctx : ctxLen ≤ 255) (hr : r < p.m) :
    let spec : Spec.GoModel.MAYO.mayoParamSpec :=
      { id := UInt8.ofNat p.id, n := Int32.ofInt p.n, m := Int32.ofInt p.m,
        o := Int32.ofInt p.o, k := Int32.ofInt p.k }
    Spec.GoModel.MAYO.validMAYOSpec spec = true ∧
    (let (lay, ok) := Spec.GoModel.MAYO.computeMAYOSizes spec
     ok = true ∧
     lay.v.toInt = p.v ∧ lay.cols.toInt = p.cols ∧
     lay.p1Elems.toInt = p.p1Elems ∧ lay.p2Elems.toInt = p.p2Elems ∧
     lay.p3Elems.toInt = p.p3Elems ∧ lay.pkSize.toInt = p.pkSize ∧
     lay.skSize.toInt = p.skSize ∧ lay.sigSplit.toInt = p.sigSplit ∧
     lay.sigSize.toInt = p.sigSize ∧
     Spec.GoModel.MAYO.mayoLinSysLayout spec.m.toInt lay.cols.toInt =
       ((p.augStride : Int), (p.augLen : Int), true) ∧
     Spec.GoModel.MAYO.mayoMatrixRowBounds spec.m.toInt (p.augStride : Int) (r : Int) =
       (((r * p.augStride : Nat) : Int), (((r + 1) * p.augStride : Nat) : Int), true) ∧
     Spec.GoModel.MAYO.mayoWhippedTermCount spec.k.toInt = ((p.whippedTerms : Int), true) ∧
     Spec.GoModel.MAYO.mayoVerifyInputsValid spec lay.pkSize.toInt lay.sigSize.toInt (ctxLen : Int) =
       ((p.sigSplit : Int), true)) := by
  have hbase : let spec : Spec.GoModel.MAYO.mayoParamSpec :=
      { id := UInt8.ofNat p.id, n := Int32.ofInt p.n, m := Int32.ofInt p.m,
        o := Int32.ofInt p.o, k := Int32.ofInt p.k }
      Spec.GoModel.MAYO.validMAYOSpec spec = true ∧
      (let (lay, ok) := Spec.GoModel.MAYO.computeMAYOSizes spec
       ok = true ∧
       lay.v.toInt = p.v ∧ lay.cols.toInt = p.cols ∧
       lay.p1Elems.toInt = p.p1Elems ∧ lay.p2Elems.toInt = p.p2Elems ∧
       lay.p3Elems.toInt = p.p3Elems ∧ lay.pkSize.toInt = p.pkSize ∧
       lay.skSize.toInt = p.skSize ∧ lay.sigSplit.toInt = p.sigSplit ∧
       lay.sigSize.toInt = p.sigSize ∧
       Spec.GoModel.MAYO.mayoLinSysLayout spec.m.toInt lay.cols.toInt =
         ((p.augStride : Int), (p.augLen : Int), true) ∧
       Spec.GoModel.MAYO.mayoWhippedTermCount spec.k.toInt = ((p.whippedTerms : Int), true) ∧
       spec.m.toInt = (p.m : Int) ∧ 1 ≤ p.m ∧ p.m ≤ 256 ∧ 1 ≤ p.augStride ∧ p.augStride ≤ 256) := by
    cases p <;> decide
  dsimp only at hbase ⊢
  rcases hbase with ⟨hval, hok, hv, hcols, hp1, hp2, hp3, hpk, hsk, hss, hsig, hlin, hwhip, hmEq, hm1, hm2, ha1, ha2⟩
  have hrow : Spec.GoModel.MAYO.mayoMatrixRowBounds (Int32.ofInt p.m).toInt (p.augStride : Int) (r : Int) =
      (((r * p.augStride : Nat) : Int), (((r + 1) * p.augStride : Nat) : Int), true) := by
    rw [hmEq]
    unfold Spec.GoModel.MAYO.mayoMatrixRowBounds
    have hnot1 : ((((((decide ((p.m : Int) < 1) || decide ((256 : Int) < p.m)) ||
        decide ((p.augStride : Int) < 1)) || decide ((256 : Int) < p.augStride)) ||
        decide ((r : Int) < 0)) || decide ((p.m : Int) ≤ r))) = false := by
      cases h : ((((((decide ((p.m : Int) < 1) || decide ((256 : Int) < p.m)) ||
          decide ((p.augStride : Int) < 1)) || decide ((256 : Int) < p.augStride)) ||
          decide ((r : Int) < 0)) || decide ((p.m : Int) ≤ r)))
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
    rw [hnot1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlo : (r : Int) * (p.augStride : Int) = ((r * p.augStride : Nat) : Int) := by
      simp [Int.ofNat_mul]
    have hhi : ((r * p.augStride : Nat) : Int) + (p.augStride : Int) = (((r + 1) * p.augStride : Nat) : Int) := by
      rw [Nat.add_mul, Nat.one_mul]; simp [Int.ofNat_add, Int.ofNat_mul]
    have htot : (p.m : Int) * (p.augStride : Int) = ((p.m * p.augStride : Nat) : Int) := by
      simp [Int.ofNat_mul]
    have hle : (r + 1) * p.augStride ≤ p.m * p.augStride := Nat.mul_le_mul_right p.augStride (by omega)
    rw [hlo, hhi, htot]
    have hnot2 : (decide (((r * p.augStride : Nat) : Int) < 0) ||
        decide (((p.m * p.augStride : Nat) : Int) < (((r + 1) * p.augStride : Nat) : Int))) = false := by
      cases h : (decide (((r * p.augStride : Nat) : Int) < 0) ||
          decide (((p.m * p.augStride : Nat) : Int) < (((r + 1) * p.augStride : Nat) : Int)))
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
    rw [hnot2]
    rfl
  have hver : Spec.GoModel.MAYO.mayoVerifyInputsValid
      { id := UInt8.ofNat p.id, n := Int32.ofInt p.n, m := Int32.ofInt p.m,
        o := Int32.ofInt p.o, k := Int32.ofInt p.k }
      (Spec.GoModel.MAYO.computeMAYOSizes
        { id := UInt8.ofNat p.id, n := Int32.ofInt p.n, m := Int32.ofInt p.m,
          o := Int32.ofInt p.o, k := Int32.ofInt p.k }).1.pkSize.toInt
      (Spec.GoModel.MAYO.computeMAYOSizes
        { id := UInt8.ofNat p.id, n := Int32.ofInt p.n, m := Int32.ofInt p.m,
          o := Int32.ofInt p.o, k := Int32.ofInt p.k }).1.sigSize.toInt (ctxLen : Int) =
      ((p.sigSplit : Int), true) := by
    unfold Spec.GoModel.MAYO.mayoVerifyInputsValid i32ToInt
    dsimp only
    rw [hok]
    have hc1 : ((!true || decide ((ctxLen : Int) < 0)) || decide ((255 : Int) < ctxLen)) = false := by
      cases h : ((!true || decide ((ctxLen : Int) < 0)) || decide ((255 : Int) < ctxLen))
      · rfl
      · simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h; omega
    rw [hc1]
    simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_false, hss]
  exact ⟨hval, hok, hv, hcols, hp1, hp2, hp3, hpk, hsk, hss, hsig, hlin, hrow, hwhip, hver⟩

#print axioms Spec.Refinement.ExpSigs.mayo_params_and_layout_refines

-- =============================================================================
-- 3. UOV Refinement (Spec.GoModel.UOV <-> Spec.ExpSigs)
-- =============================================================================

private theorem gf256_loop_refines (a b : UInt8) :
    (forRange (0 : Int) (8 : Int) ((0 : UInt8), a, b)
      (fun (_ : Int) (res, x, y) =>
        let mask : UInt8 := (0 : UInt8) - (y &&& (1 : UInt8))
        let res : UInt8 := res ^^^ (x &&& mask)
        let hi : UInt8 := (0 : UInt8) - shrU8 x 7
        let x : UInt8 := shlU8 x 1 ^^^ ((27 : UInt8) &&& hi)
        let y : UInt8 := shrU8 y 1
        (res, x, y))).1.toBitVec =
      Spec.ExpSigs.gf256Mul a.toBitVec b.toBitVec := by
  let stepBV : BitVec 8 × BitVec 8 × BitVec 8 → BitVec 8 × BitVec 8 × BitVec 8 :=
    fun (r, x, y) =>
      let mask := 0#8 - (y &&& 1#8)
      let r' := r ^^^ (x &&& mask)
      let hi := 0#8 - (x >>> 7)
      let x' := (x <<< 1) ^^^ (27#8 &&& hi)
      let y' := y >>> 1
      (r', x', y')
  let stepGo : UInt8 × UInt8 × UInt8 → UInt8 × UInt8 × UInt8 :=
    fun (res, x, y) =>
      let mask : UInt8 := (0 : UInt8) - (y &&& (1 : UInt8))
      let res : UInt8 := res ^^^ (x &&& mask)
      let hi : UInt8 := (0 : UInt8) - shrU8 x 7
      let x : UInt8 := shlU8 x 1 ^^^ ((27 : UInt8) &&& hi)
      let y : UInt8 := shrU8 y 1
      (res, x, y)
  have hstepEq : ∀ (st : UInt8 × UInt8 × UInt8),
      ((stepGo st).1.toBitVec, (stepGo st).2.1.toBitVec, (stepGo st).2.2.toBitVec) =
        stepBV (st.1.toBitVec, st.2.1.toBitVec, st.2.2.toBitVec) := by
    intro ⟨r, x, y⟩
    dsimp only [stepGo, stepBV]
    rw [UInt8.toBitVec_xor, UInt8.toBitVec_and, u8_sub_bv, UInt8.toBitVec_and,
        UInt8.toBitVec_xor, UInt8.toBitVec_and, u8_sub_bv,
        shrU8_bv x 7 (by decide), shlU8_bv x 1 (by decide), shrU8_bv y 1 (by decide)]
    rfl
  change (forRange (0 : Int) (8 : Int) ((0 : UInt8), a, b) (fun _ st => stepGo st)).1.toBitVec = _
  rw [forRange_0_8]
  have hchain : ∀ (s0 : UInt8 × UInt8 × UInt8),
      (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo s0)))))))).1.toBitVec =
        (stepBV (stepBV (stepBV (stepBV (stepBV (stepBV (stepBV (stepBV (s0.1.toBitVec, s0.2.1.toBitVec, s0.2.2.toBitVec))))))))).1 := by
    intro s0
    have h8g : ((stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo s0)))))))).1.toBitVec,
                (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo s0)))))))).2.1.toBitVec,
                (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo s0)))))))).2.2.toBitVec) =
        stepBV (stepBV (stepBV (stepBV (stepBV (stepBV (stepBV (stepBV (s0.1.toBitVec, s0.2.1.toBitVec, s0.2.2.toBitVec)))))))) := by
      rw [hstepEq (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo s0))))))),
          hstepEq (stepGo (stepGo (stepGo (stepGo (stepGo (stepGo s0)))))),
          hstepEq (stepGo (stepGo (stepGo (stepGo (stepGo s0))))),
          hstepEq (stepGo (stepGo (stepGo (stepGo s0)))),
          hstepEq (stepGo (stepGo (stepGo s0))),
          hstepEq (stepGo (stepGo s0)),
          hstepEq (stepGo s0),
          hstepEq s0]
    exact congrArg Prod.fst h8g
  rw [hchain ((0 : UInt8), a, b)]
  change (stepBV (stepBV (stepBV (stepBV (stepBV (stepBV (stepBV (stepBV (0#8, a.toBitVec, b.toBitVec))))))))).1 = _
  generalize hs1 : stepBV (0#8, a.toBitVec, b.toBitVec) = s1
  generalize hs2 : stepBV s1 = s2
  generalize hs3 : stepBV s2 = s3
  generalize hs4 : stepBV s3 = s4
  generalize hs5 : stepBV s4 = s5
  generalize hs6 : stepBV s5 = s6
  generalize hs7 : stepBV s6 = s7
  generalize hs8 : stepBV s7 = s8
  rcases s1 with ⟨r1, x1, y1⟩
  rcases s2 with ⟨r2, x2, y2⟩
  rcases s3 with ⟨r3, x3, y3⟩
  rcases s4 with ⟨r4, x4, y4⟩
  rcases s5 with ⟨r5, x5, y5⟩
  rcases s6 with ⟨r6, x6, y6⟩
  rcases s7 with ⟨r7, x7, y7⟩
  rcases s8 with ⟨r8, x8, y8⟩
  simp only [stepBV, Prod.mk.injEq] at hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
  rcases hs1 with ⟨hr1, hx1, hy1⟩
  rcases hs2 with ⟨hr2, hx2, hy2⟩
  rcases hs3 with ⟨hr3, hx3, hy3⟩
  rcases hs4 with ⟨hr4, hx4, hy4⟩
  rcases hs5 with ⟨hr5, hx5, hy5⟩
  rcases hs6 with ⟨hr6, hx6, hy6⟩
  rcases hs7 with ⟨hr7, hx7, hy7⟩
  rcases hs8 with ⟨hr8, hx8, hy8⟩
  unfold Spec.ExpSigs.gf256Mul Spec.ExpSigs.polyModGF256 Spec.ExpSigs.clMul8
  bv_decide

private theorem uov_gf256Mul_exact (a b : UInt8) :
    (Spec.GoModel.UOV.gf256Mul a b).toBitVec = Spec.ExpSigs.gf256Mul a.toBitVec b.toBitVec := by
  unfold Spec.GoModel.UOV.gf256Mul
  exact gf256_loop_refines a b

private theorem gf256_inv_loop_refines (a : UInt8) (mul : UInt8 → UInt8 → UInt8)
    (hmul : ∀ x y, (mul x y).toBitVec = Spec.ExpSigs.gf256Mul x.toBitVec y.toBitVec) :
    (forRange (0 : Int) (7 : Int) ((1 : UInt8), a) (fun (_ : Int) (res, sq) =>
      let sq := mul sq sq
      let res := mul res sq
      (res, sq))).1.toBitVec = Spec.ExpSigs.gf256Inv a.toBitVec := by
  rw [forRange_0_7]
  dsimp only
  simp only [hmul]
  unfold Spec.ExpSigs.gf256Inv
  have h1mul : ∀ x : BitVec 8, Spec.ExpSigs.gf256Mul 1#8 x = x := by
    intro x
    rw [(Spec.ExpSigs.gf256_ring_axioms 1#8 x 0#8).1]
    exact (Spec.ExpSigs.gf256_ring_axioms x 0#8 0#8).2.2.1
  change Spec.ExpSigs.gf256Mul
    (Spec.ExpSigs.gf256Mul
      (Spec.ExpSigs.gf256Mul
        (Spec.ExpSigs.gf256Mul
          (Spec.ExpSigs.gf256Mul
            (Spec.ExpSigs.gf256Mul (Spec.ExpSigs.gf256Mul 1#8 (Spec.ExpSigs.gf256Mul a.toBitVec a.toBitVec)) _) _) _) _) _) _ = _
  rw [h1mul]

theorem uov_gf16_and_gf256_refines (a b : UInt8) :
    (Spec.GoModel.UOV.gf16Mul a b).toBitVec =
      (Spec.ExpSigs.gf16Mul (a.toBitVec.truncate 4) (b.toBitVec.truncate 4)).zeroExtend 8 ∧
    (Spec.GoModel.UOV.gf16Inv a).toBitVec =
      (Spec.ExpSigs.gf16Inv (a.toBitVec.truncate 4)).zeroExtend 8 ∧
    (Spec.GoModel.UOV.gf256Mul a b).toBitVec = Spec.ExpSigs.gf256Mul a.toBitVec b.toBitVec ∧
    (Spec.GoModel.UOV.gf256Inv a).toBitVec = Spec.ExpSigs.gf256Inv a.toBitVec ∧
    (a ≠ 0 → Spec.GoModel.UOV.gf256Mul a (Spec.GoModel.UOV.gf256Inv a) = 1) ∧
    (Spec.GoModel.UOV.gf256Inv a = 0 ↔ a = 0) := by
  have h16m : ∀ x y, (Spec.GoModel.UOV.gf16Mul x y).toBitVec =
      (Spec.ExpSigs.gf16Mul (x.toBitVec.truncate 4) (y.toBitVec.truncate 4)).zeroExtend 8 := by
    intro x y; unfold Spec.GoModel.UOV.gf16Mul; dsimp only; rw [UInt8.toBitVec_and]; exact gf16_loop_refines x y
  have h16i : (Spec.GoModel.UOV.gf16Inv a).toBitVec =
      (Spec.ExpSigs.gf16Inv (a.toBitVec.truncate 4)).zeroExtend 8 := by
    unfold Spec.GoModel.UOV.gf16Inv Spec.ExpSigs.gf16Inv
    simp only [h16m, u8_tr4_zext8]
  have h256i : (Spec.GoModel.UOV.gf256Inv a).toBitVec = Spec.ExpSigs.gf256Inv a.toBitVec := by
    unfold Spec.GoModel.UOV.gf256Inv
    exact gf256_inv_loop_refines a Spec.GoModel.UOV.gf256Mul uov_gf256Mul_exact
  refine ⟨h16m a b, h16i, uov_gf256Mul_exact a b, h256i, ?_, ?_⟩
  · intro hne
    apply UInt8.toBitVec_inj.mp
    rw [uov_gf256Mul_exact, h256i]
    have hneBv : a.toBitVec ≠ 0#8 := fun h => hne (UInt8.toBitVec_inj.mp h)
    exact (Spec.ExpSigs.gf256_inv_exact a.toBitVec).1 hneBv
  · constructor
    · intro hz
      apply UInt8.toBitVec_inj.mp
      have hbv : Spec.ExpSigs.gf256Inv a.toBitVec = 0#8 := by rw [← h256i, hz]; rfl
      exact (Spec.ExpSigs.gf256_inv_exact a.toBitVec).2.2.mp hbv
    · intro hz
      apply UInt8.toBitVec_inj.mp
      rw [h256i, (Spec.ExpSigs.gf256_inv_exact a.toBitVec).2.2.mpr (by rw [hz]; rfl)]
      rfl

#print axioms Spec.Refinement.ExpSigs.uov_gf16_and_gf256_refines

theorem uov_packing_and_quadMap_refines (isGF16 : Bool) (n dim m i j : Nat)
    (hdim1 : 1 ≤ dim) (hdim2 : dim ≤ 148) (hm1 : 1 ≤ m) (hm2 : m ≤ 96)
    (hij : i ≤ j) (hj : j < dim) :
    Spec.GoModel.UOV.uovPackBytesCore isGF16 (n : Int) = ((Spec.ExpSigs.uovPackBytes isGF16 n : Int), true) ∧
    Spec.GoModel.UOV.uovUpperCount (dim : Int) = (Spec.ExpSigs.upperTriCount dim : Int) ∧
    Spec.GoModel.UOV.uovUpperIdxVerified (dim : Int) (i : Int) (j : Int) =
      ((Spec.ExpSigs.upperTriIdx dim i j : Int), true) ∧
    Spec.GoModel.UOV.uovQuadMapSliceBounds (dim : Int) (m : Int) (i : Int) (j : Int) =
      (((Spec.ExpSigs.upperTriIdx dim i j * m : Nat) : Int),
       (((Spec.ExpSigs.upperTriIdx dim i j + 1) * m : Nat) : Int), true) := by
  have htdiv2 : ∀ a : Nat, divInt (a : Int) 2 = ((a / 2 : Nat) : Int) := fun _ => rfl
  have hpack : Spec.GoModel.UOV.uovPackBytesCore isGF16 (n : Int) = ((Spec.ExpSigs.uovPackBytes isGF16 n : Int), true) := by
    unfold Spec.GoModel.UOV.uovPackBytesCore Spec.ExpSigs.uovPackBytes Spec.ExpSigs.nibbleByteLen
    have hnn : ¬ ((n : Int) < 0) := by omega
    simp only [hnn, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases isGF16
    · rfl
    · have heq : (n : Int) + 1 = ((n + 1 : Nat) : Int) := by simp [Int.ofNat_add]
      rw [if_pos rfl, if_pos rfl, heq, htdiv2]
  have hcnt : Spec.GoModel.UOV.uovUpperCount (dim : Int) = (Spec.ExpSigs.upperTriCount dim : Int) := by
    unfold Spec.GoModel.UOV.uovUpperCount Spec.ExpSigs.upperTriCount
    have heq : (dim : Int) * ((dim : Int) + 1) = ((dim * (dim + 1) : Nat) : Int) := by
      simp [Int.ofNat_add, Int.ofNat_mul]
    rw [heq, htdiv2]
  have hub := (Spec.ExpSigs.upperTriIdx_bounds_and_injective dim i j i j hij hj hij hj).1
  have hidx : Spec.GoModel.UOV.uovUpperIdxVerified (dim : Int) (i : Int) (j : Int) =
      ((Spec.ExpSigs.upperTriIdx dim i j : Int), true) := by
    unfold Spec.GoModel.UOV.uovUpperIdxVerified
    rw [hcnt]
    have hnot1 : (((((decide ((dim : Int) < 1) || decide ((256 : Int) < dim)) || decide ((i : Int) < 0)) ||
        decide ((j : Int) < i)) || decide ((dim : Int) ≤ j))) = false := by
      cases h : (((((decide ((dim : Int) < 1) || decide ((256 : Int) < dim)) || decide ((i : Int) < 0)) ||
          decide ((j : Int) < i)) || decide ((dim : Int) ≤ j)))
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
    rw [hnot1]; simp only [Bool.false_eq_true, ↓reduceIte]
    have htriEq : divInt ((i : Int) * ((i : Int) - 1)) 2 = ((i * (i - 1) / 2 : Nat) : Int) := by
      cases i with
      | zero => decide
      | succ k =>
        have heq : ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) - 1) = (((k + 1) * k : Nat) : Int) := by
          simp [Int.ofNat_mul, Int.ofNat_add]
        simp only [Nat.add_sub_cancel]; rw [heq, htdiv2]
    have hle : i * (i - 1) / 2 ≤ i * dim := by
      have : i * (i - 1) ≤ i * dim := Nat.mul_le_mul_left i (by omega)
      omega
    have hvalEq : (i : Int) * (dim : Int) - divInt ((i : Int) * ((i : Int) - 1)) 2 + ((j : Int) - (i : Int)) =
        (Spec.ExpSigs.upperTriIdx dim i j : Int) := by
      rw [htriEq]; unfold Spec.ExpSigs.upperTriIdx; omega
    rw [hvalEq]
    have hnot2 : (decide ((Spec.ExpSigs.upperTriIdx dim i j : Int) < 0) ||
        decide ((Spec.ExpSigs.upperTriCount dim : Int) ≤ (Spec.ExpSigs.upperTriIdx dim i j : Int))) = false := by
      cases h : (decide ((Spec.ExpSigs.upperTriIdx dim i j : Int) < 0) ||
          decide ((Spec.ExpSigs.upperTriCount dim : Int) ≤ (Spec.ExpSigs.upperTriIdx dim i j : Int)))
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
    rw [hnot2]; rfl
  refine ⟨hpack, hcnt, hidx, ?_⟩
  unfold Spec.GoModel.UOV.uovQuadMapSliceBounds Spec.GoModel.UOV.validUOVQuadArgs
  have hvArgs : (((((((decide ((1 : Int) ≤ dim) && decide ((dim : Int) ≤ 148)) && decide ((1 : Int) ≤ m)) &&
      decide ((m : Int) ≤ 96)) && decide ((0 : Int) ≤ i)) && decide ((i : Int) ≤ j)) &&
      decide ((j : Int) < dim))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  rw [hvArgs, hidx, hcnt]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hmulBound : (Spec.ExpSigs.upperTriIdx dim i j + 1) * m ≤ Spec.ExpSigs.upperTriCount dim * m :=
    Nat.mul_le_mul_right m (by omega)
  have hhiEq : (Spec.ExpSigs.upperTriIdx dim i j : Int) * (m : Int) + (m : Int) =
      (((Spec.ExpSigs.upperTriIdx dim i j + 1) * m : Nat) : Int) := by
    rw [Nat.add_mul, Nat.one_mul]; simp [Int.ofNat_add, Int.ofNat_mul]
  have htotEq : (Spec.ExpSigs.upperTriCount dim : Int) * (m : Int) =
      ((Spec.ExpSigs.upperTriCount dim * m : Nat) : Int) := by simp [Int.ofNat_mul]
  have hloEq : (Spec.ExpSigs.upperTriIdx dim i j : Int) * (m : Int) =
      ((Spec.ExpSigs.upperTriIdx dim i j * m : Nat) : Int) := by simp [Int.ofNat_mul]
  rw [hhiEq, htotEq, hloEq]
  have hnot3 : (decide (((Spec.ExpSigs.upperTriIdx dim i j * m : Nat) : Int) < 0) ||
      decide (((Spec.ExpSigs.upperTriCount dim * m : Nat) : Int) < (((Spec.ExpSigs.upperTriIdx dim i j + 1) * m : Nat) : Int))) = false := by
    cases h : (decide (((Spec.ExpSigs.upperTriIdx dim i j * m : Nat) : Int) < 0) ||
        decide (((Spec.ExpSigs.upperTriCount dim * m : Nat) : Int) < (((Spec.ExpSigs.upperTriIdx dim i j + 1) * m : Nat) : Int)))
    · rfl
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
  rw [hnot3]; rfl

#print axioms Spec.Refinement.ExpSigs.uov_packing_and_quadMap_refines

-- Note: Gaussian-elimination rank-retry uniformity is proved in Spec/ProbabilisticCT.lean
-- (`mayo_uov_rank_retry_msg_independent`), while `Spec.GoModel.UOV` extracts the pure-Go
-- GF(16)/GF(256), vector-packing, quadratic-map indexing, and parameter/layout kernels.
theorem uov_params_and_layout_refines (p : Spec.ExpSigs.UOVParam)
    (ctxLen : Nat) (hctx : ctxLen ≤ 255) :
    let spec : Spec.GoModel.UOV.uovParamSpec :=
      { id := UInt8.ofNat p.id, gf16 := p.isGF16, n := Int32.ofInt p.n,
        m := Int32.ofInt p.m, v := Int32.ofInt p.v }
    Spec.GoModel.UOV.validUOVSpec spec = true ∧
    (let (lay, ok) := Spec.GoModel.UOV.computeUOVSizes spec
     ok = true ∧
     lay.p1Elems.toInt = p.p1Elems ∧ lay.p2Elems.toInt = p.p2Elems ∧
     lay.p3Elems.toInt = p.p3Elems ∧ lay.p1Bytes.toInt = p.p1Bytes ∧
     lay.p2Bytes.toInt = p.p2Bytes ∧ lay.pkSize.toInt = p.pkSize ∧
     lay.skSize.toInt = p.skSize ∧ lay.sigSplit.toInt = p.sigSplit ∧
     lay.sigSize.toInt = p.sigSize ∧
     Spec.GoModel.UOV.uovLinSysLayout spec.m.toInt = ((p.augStride : Int), (p.augLen : Int), true) ∧
     Spec.GoModel.UOV.uovVerifyInputsValid spec lay.pkSize.toInt lay.sigSize.toInt (ctxLen : Int) =
       ((p.sigSplit : Int), true)) := by
  have hbase : let spec : Spec.GoModel.UOV.uovParamSpec :=
      { id := UInt8.ofNat p.id, gf16 := p.isGF16, n := Int32.ofInt p.n,
        m := Int32.ofInt p.m, v := Int32.ofInt p.v }
      Spec.GoModel.UOV.validUOVSpec spec = true ∧
      (let (lay, ok) := Spec.GoModel.UOV.computeUOVSizes spec
       ok = true ∧
       lay.p1Elems.toInt = p.p1Elems ∧ lay.p2Elems.toInt = p.p2Elems ∧
       lay.p3Elems.toInt = p.p3Elems ∧ lay.p1Bytes.toInt = p.p1Bytes ∧
       lay.p2Bytes.toInt = p.p2Bytes ∧ lay.pkSize.toInt = p.pkSize ∧
       lay.skSize.toInt = p.skSize ∧ lay.sigSplit.toInt = p.sigSplit ∧
       lay.sigSize.toInt = p.sigSize ∧
       Spec.GoModel.UOV.uovLinSysLayout spec.m.toInt = ((p.augStride : Int), (p.augLen : Int), true)) := by
    cases p <;> decide
  dsimp only at hbase ⊢
  rcases hbase with ⟨hval, hok, hp1, hp2, hp3, hp1b, hp2b, hpk, hsk, hss, hsig, hlin⟩
  have hver : Spec.GoModel.UOV.uovVerifyInputsValid
      { id := UInt8.ofNat p.id, gf16 := p.isGF16, n := Int32.ofInt p.n,
        m := Int32.ofInt p.m, v := Int32.ofInt p.v }
      (Spec.GoModel.UOV.computeUOVSizes
        { id := UInt8.ofNat p.id, gf16 := p.isGF16, n := Int32.ofInt p.n,
          m := Int32.ofInt p.m, v := Int32.ofInt p.v }).1.pkSize.toInt
      (Spec.GoModel.UOV.computeUOVSizes
        { id := UInt8.ofNat p.id, gf16 := p.isGF16, n := Int32.ofInt p.n,
          m := Int32.ofInt p.m, v := Int32.ofInt p.v }).1.sigSize.toInt (ctxLen : Int) =
      ((p.sigSplit : Int), true) := by
    unfold Spec.GoModel.UOV.uovVerifyInputsValid i32ToInt
    dsimp only
    rw [hok]
    have hc1 : ((!true || decide ((ctxLen : Int) < 0)) || decide ((255 : Int) < ctxLen)) = false := by
      cases h : ((!true || decide ((ctxLen : Int) < 0)) || decide ((255 : Int) < ctxLen))
      · rfl
      · simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h; omega
    rw [hc1]
    simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.or_false, hss]
  exact ⟨hval, hok, hp1, hp2, hp3, hp1b, hp2b, hpk, hsk, hss, hsig, hlin, hver⟩

#print axioms Spec.Refinement.ExpSigs.uov_params_and_layout_refines

-- =============================================================================
-- 4. VOLE-in-the-Head & FAEST Refinement (VoleITH + FAEST <-> Spec.ExpSigs)
-- =============================================================================

private theorem voleith_gf256Mul_exact (a b : UInt8) :
    (Spec.GoModel.VoleITH.GF256Mul a b).toBitVec = Spec.ExpSigs.gf256Mul a.toBitVec b.toBitVec := by
  unfold Spec.GoModel.VoleITH.GF256Mul
  exact gf256_loop_refines a b

private theorem voleith_gf256Inv_exact (a : UInt8) :
    (Spec.GoModel.VoleITH.GF256Inv a).toBitVec = Spec.ExpSigs.gf256Inv a.toBitVec := by
  unfold Spec.GoModel.VoleITH.GF256Inv
  exact gf256_inv_loop_refines a Spec.GoModel.VoleITH.GF256Mul voleith_gf256Mul_exact

private def voleFieldForLevel : Spec.ExpSigs.VoleSecLevel → Spec.GoModel.VoleITH.Field
  | .sec128 => Spec.GoModel.VoleITH.Field128
  | .sec192 => Spec.GoModel.VoleITH.Field192
  | .sec256 => Spec.GoModel.VoleITH.Field256

theorem voleith_gf256_and_field_params_refines (a b : UInt8) (lvl : Spec.ExpSigs.VoleSecLevel)
    (e1 e2 : Spec.GoModel.VoleITH.Elem) :
    (Spec.GoModel.VoleITH.GF256Mul a b).toBitVec = Spec.ExpSigs.gf256Mul a.toBitVec b.toBitVec ∧
    (Spec.GoModel.VoleITH.GF256Inv a).toBitVec = Spec.ExpSigs.gf256Inv a.toBitVec ∧
    (a ≠ 0 → Spec.GoModel.VoleITH.GF256Mul a (Spec.GoModel.VoleITH.GF256Inv a) = 1) ∧
    (let f := voleFieldForLevel lvl
     Spec.GoModel.VoleITH.Field_Bits f = (lvl.deg : Int) ∧
     Spec.GoModel.VoleITH.Field_BytesLen f = (lvl.secBytes : Int) ∧
     f.red.toNat = lvl.redPolyLow ∧
     Spec.GoModel.VoleITH.validVoleFieldSpec (lvl.deg : Int) (lvl.words : Int) = true ∧
     Spec.GoModel.VoleITH.voleFieldByteSizes (lvl.deg : Int) (lvl.words : Int) =
       ((lvl.secBytes : Int), (lvl.comBytes : Int), true) ∧
     Spec.GoModel.VoleITH.Field_Add f e1 e2 = Spec.GoModel.VoleITH.Field_Add f e2 e1 ∧
     Spec.GoModel.VoleITH.Field_Add f e1 e1 = #[0, 0, 0, 0]) := by
  refine ⟨voleith_gf256Mul_exact a b, voleith_gf256Inv_exact a, ?_, ?_⟩
  · intro hne
    apply UInt8.toBitVec_inj.mp
    rw [voleith_gf256Mul_exact, voleith_gf256Inv_exact]
    have hneBv : a.toBitVec ≠ 0#8 := fun h => hne (UInt8.toBitVec_inj.mp h)
    exact (Spec.ExpSigs.gf256_inv_exact a.toBitVec).1 hneBv
  · dsimp only
    have hf : let f := voleFieldForLevel lvl
        Spec.GoModel.VoleITH.Field_Bits f = (lvl.deg : Int) ∧
        Spec.GoModel.VoleITH.Field_BytesLen f = (lvl.secBytes : Int) ∧
        f.red.toNat = lvl.redPolyLow ∧
        Spec.GoModel.VoleITH.validVoleFieldSpec (lvl.deg : Int) (lvl.words : Int) = true ∧
        Spec.GoModel.VoleITH.voleFieldByteSizes (lvl.deg : Int) (lvl.words : Int) =
          ((lvl.secBytes : Int), (lvl.comBytes : Int), true) := by
      cases lvl <;> decide
    refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2, ?_, ?_⟩
    · unfold Spec.GoModel.VoleITH.Field_Add
      have hxcomm : ∀ x y : UInt64, x ^^^ y = y ^^^ x := fun x y => by
        apply UInt64.toBitVec_inj.mp; rw [UInt64.toBitVec_xor, UInt64.toBitVec_xor]; exact BitVec.xor_comm _ _
      rw [hxcomm (getArr e1 0), hxcomm (getArr e1 1), hxcomm (getArr e1 2), hxcomm (getArr e1 3)]
    · unfold Spec.GoModel.VoleITH.Field_Add
      have hxself : ∀ x : UInt64, x ^^^ x = 0 := fun x => by
        apply UInt64.toBitVec_inj.mp; rw [UInt64.toBitVec_xor]; exact BitVec.xor_self
      rw [hxself, hxself, hxself, hxself]

#print axioms Spec.Refinement.ExpSigs.voleith_gf256_and_field_params_refines

theorem voleith_tree_and_proofLayout_refines (depth : Nat) (hd1 : 1 ≤ depth) (hd2 : depth ≤ 16)
    (lvl : Spec.ExpSigs.VoleSecLevel) (witnessBytes numTrees : Nat)
    (hw1 : 1 ≤ witnessBytes) (hw2 : witnessBytes ≤ 8192)
    (ht1 : 1 ≤ numTrees) (ht2 : numTrees ≤ 32) :
    Spec.GoModel.VoleITH.voleTreeBounds (depth : Int) =
      ((Spec.ExpSigs.voleTreeLeaves depth : Int), (Spec.ExpSigs.voleTreeTotalNodes depth : Int), true) ∧
    (let spec : Spec.GoModel.VoleITH.voleConfigSpec :=
       { deg := Int32.ofInt lvl.deg, words := Int32.ofInt lvl.words,
         witnessBits := Int32.ofInt (witnessBytes * 8),
         numTrees := Int32.ofInt numTrees, sumDepths := Int32.ofInt lvl.deg }
     let (lay, ok) := Spec.GoModel.VoleITH.voleComputeProofLayout spec
     ok = true ∧
     lay.ivOff.toInt = 0 ∧
     lay.ivOff.toInt ≤ lay.dCorrOff.toInt ∧
     lay.dCorrOff.toInt ≤ lay.corrsOff.toInt ∧
     lay.corrsOff.toInt ≤ lay.a1Off.toInt ∧
     lay.a1Off.toInt ≤ lay.chall2Off.toInt ∧
     lay.chall2Off.toInt ≤ lay.openOff.toInt ∧
     lay.openOff.toInt + lay.openLen.toInt = lay.proofSize.toInt ∧
     lay.proofSize.toInt = (Spec.ExpSigs.voleProofSize lvl.secBytes witnessBytes numTrees : Int)) := by
  have htree : Spec.GoModel.VoleITH.voleTreeBounds (depth : Int) =
      ((Spec.ExpSigs.voleTreeLeaves depth : Int), (Spec.ExpSigs.voleTreeTotalNodes depth : Int), true) := by
    have hall : (List.range 17).all (fun d =>
        d < 1 || Spec.GoModel.VoleITH.voleTreeBounds (d : Int) ==
          ((Spec.ExpSigs.voleTreeLeaves d : Int), (Spec.ExpSigs.voleTreeTotalNodes d : Int), true)) = true := by
      decide
    have hmem : depth ∈ List.range 17 := List.mem_range.mpr (by omega)
    have hd := List.all_eq_true.mp hall depth hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
    cases hd with
    | inl hlt => omega
    | inr heq => exact heq
  refine ⟨htree, ?_⟩
  dsimp only
  unfold Spec.GoModel.VoleITH.voleComputeProofLayout Spec.ExpSigs.voleProofSize
  have hwb : (Int32.ofInt ((witnessBytes * 8 : Nat) : Int)).toInt = (witnessBytes * 8 : Nat) :=
    i32_ofInt_toInt _ (by omega) (by omega)
  have hnt : (Int32.ofInt (numTrees : Int)).toInt = (numTrees : Int) :=
    i32_ofInt_toInt _ (by omega) (by omega)
  have hvWb : Spec.GoModel.VoleITH.validVoleWitnessBits (i32ToInt (Int32.ofInt ((witnessBytes * 8 : Nat) : Int))) = true := by
    unfold Spec.GoModel.VoleITH.validVoleWitnessBits i32ToInt remInt
    rw [hwb]
    simp only [show ((8 : Int) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hm : Int.tmod ((witnessBytes * 8 : Nat) : Int) 8 = (((witnessBytes * 8) % 8 : Nat) : Int) := rfl
    rw [hm, Nat.mul_mod_left]
    omega
  have hdiv8 : divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int)) (8 : Int32) = Int32.ofInt (witnessBytes : Int) := by
    unfold divI32
    simp only [show ((8 : Int32) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, hwb]
    have hm : Int.tdiv ((witnessBytes * 8 : Nat) : Int) (8 : Int32).toInt = (witnessBytes : Int) := by
      change Int.tdiv ((witnessBytes * 8 : Nat) : Int) ((8 : Nat) : Int) = (witnessBytes : Int)
      have : Int.tdiv ((witnessBytes * 8 : Nat) : Int) ((8 : Nat) : Int) = (((witnessBytes * 8) / 8 : Nat) : Int) := rfl
      rw [this, Nat.mul_div_cancel witnessBytes (by decide)]
    rw [hm]
  have hcheck : ∀ (deg words secBytes : Nat),
      (deg = 128 ∧ words = 2 ∧ secBytes = 16) ∨
      (deg = 192 ∧ words = 3 ∧ secBytes = 24) ∨
      (deg = 256 ∧ words = 4 ∧ secBytes = 32) →
      let spec : Spec.GoModel.VoleITH.voleConfigSpec :=
        { deg := Int32.ofInt deg, words := Int32.ofInt words,
          witnessBits := Int32.ofInt (witnessBytes * 8),
          numTrees := Int32.ofInt numTrees, sumDepths := Int32.ofInt deg }
      let (lay, ok) :=
        if (((((!(Spec.GoModel.VoleITH.voleFieldByteSizes (i32ToInt spec.deg) (i32ToInt spec.words)).2.2 ||
            !Spec.GoModel.VoleITH.validVoleWitnessBits (i32ToInt spec.witnessBits)) ||
            decide (spec.numTrees < 1)) || decide (32 < spec.numTrees)) || spec.sumDepths != spec.deg)) then
          (({} : Spec.GoModel.VoleITH.voleProofLayout), false)
        else
          let secB : Int32 := spec.words * 8
          let comB : Int32 := 2 * secB
          let wB : Int32 := divI32 spec.witnessBits 8
          let tVB : Int32 := spec.witnessBits + spec.deg
          let tVBy : Int32 := divI32 tVB 8
          let cLen : Int32 := (spec.numTrees - 1) * tVBy
          let oLen : Int32 := spec.numTrees * comB + spec.sumDepths * secB
          if decide (cLen < 0) || decide (oLen ≤ 0) then
            (({} : Spec.GoModel.VoleITH.voleProofLayout), false)
          else
            let dOff : Int32 := secB
            let cOff : Int32 := dOff + wB
            let aOff : Int32 := cOff + cLen
            let chOff : Int32 := aOff + secB
            let opOff : Int32 := chOff + secB
            ({ secBytes := secB, comBytes := comB, witnessBytes := wB, totalVoleBits := tVB,
               totalVoleBytes := tVBy, ivOff := 0, dCorrOff := dOff, corrsOff := cOff,
               corrsLen := cLen, a1Off := aOff, chall2Off := chOff, openOff := opOff,
               openLen := oLen, proofSize := opOff + oLen }, true)
      ok = true ∧
      lay.ivOff.toInt = 0 ∧
      lay.ivOff.toInt ≤ lay.dCorrOff.toInt ∧
      lay.dCorrOff.toInt ≤ lay.corrsOff.toInt ∧
      lay.corrsOff.toInt ≤ lay.a1Off.toInt ∧
      lay.a1Off.toInt ≤ lay.chall2Off.toInt ∧
      lay.chall2Off.toInt ≤ lay.openOff.toInt ∧
      lay.openOff.toInt + lay.openLen.toInt = lay.proofSize.toInt ∧
      lay.proofSize.toInt =
        ((3 * secBytes + witnessBytes + (numTrees - 1) * (witnessBytes + secBytes) +
          numTrees * (2 * secBytes) + secBytes * 8 * secBytes : Nat) : Int) := by
    intro deg words secBytes hcase
    have hfok : (Spec.GoModel.VoleITH.voleFieldByteSizes (i32ToInt (Int32.ofInt deg)) (i32ToInt (Int32.ofInt words))).2.2 = true := by
      rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hdegEq : (Int32.ofInt deg).toInt = deg :=
      i32_ofInt_toInt _ (by omega) (by rcases hcase with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> omega)
    have hwEq : (Int32.ofInt words).toInt = words :=
      i32_ofInt_toInt _ (by omega) (by rcases hcase with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> omega)
    have h8i : (8 : Int32).toInt = 8 := by decide
    have h2i : (2 : Int32).toInt = 2 := by decide
    have h1i : (1 : Int32).toInt = 1 := by decide
    have h0i : (0 : Int32).toInt = 0 := by decide
    have h32i : (32 : Int32).toInt = 32 := by decide
    have hsecB : (Int32.ofInt words * (8 : Int32)).toInt = (secBytes : Int) := by
      have h1 := i32_mul_toInt hwEq h8i
        (by rcases hcase with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> omega)
        (by rcases hcase with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> omega)
      rw [h1]; rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    have hcomB : ((2 : Int32) * (Int32.ofInt words * (8 : Int32))).toInt = ((2 * secBytes : Nat) : Int) := by
      have h1 := i32_mul_toInt h2i hsecB
        (by rcases hcase with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> omega)
        (by rcases hcase with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> omega)
      rw [h1]; simp [Int.ofNat_mul]
    have hmul8 : (witnessBytes : Int) * 8 = ((witnessBytes * 8 : Nat) : Int) := by
      simp [Int.ofNat_mul]
    dsimp only
    rw [hmul8]
    have hnotFail1 : (((((!(Spec.GoModel.VoleITH.voleFieldByteSizes (i32ToInt (Int32.ofInt deg)) (i32ToInt (Int32.ofInt words))).2.2 ||
        !Spec.GoModel.VoleITH.validVoleWitnessBits (i32ToInt (Int32.ofInt ((witnessBytes * 8 : Nat) : Int)))) ||
        decide (Int32.ofInt (numTrees : Int) < 1)) || decide ((32 : Int32) < Int32.ofInt (numTrees : Int))) ||
        (Int32.ofInt deg != Int32.ofInt deg))) = false := by
      have hn1 : ¬ (Int32.ofInt (numTrees : Int) < 1) := by rw [i32_lt_iff, hnt, h1i]; omega
      have hn2 : ¬ ((32 : Int32) < Int32.ofInt (numTrees : Int)) := by rw [i32_lt_iff, hnt, h32i]; omega
      simp only [hfok, hvWb, hn1, hn2, Bool.not_true, Bool.false_or, bne_self_eq_false, decide_false, Bool.or_false]
    rw [if_neg (by rw [hnotFail1]; decide)]
    have hwbInt : (divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int)) (8 : Int32)).toInt = (witnessBytes : Int) := by
      rw [hdiv8]; exact i32_ofInt_toInt _ (by omega) (by omega)
    have htvBits : (Int32.ofInt ((witnessBytes * 8 : Nat) : Int) + Int32.ofInt deg).toInt = (((witnessBytes + secBytes) * 8 : Nat) : Int) := by
      have h1 := i32_add_toInt hwb hdegEq (by omega)
        (by rcases hcase with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> omega)
      rw [h1]; rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    have htvBytes : (divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int) + Int32.ofInt deg) (8 : Int32)).toInt = ((witnessBytes + secBytes : Nat) : Int) := by
      unfold divI32
      simp only [show ((8 : Int32) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, htvBits]
      have hm : Int.tdiv (((witnessBytes + secBytes) * 8 : Nat) : Int) (8 : Int32).toInt = ((witnessBytes + secBytes : Nat) : Int) := by
        change Int.tdiv (((witnessBytes + secBytes) * 8 : Nat) : Int) ((8 : Nat) : Int) = _
        have : Int.tdiv (((witnessBytes + secBytes) * 8 : Nat) : Int) ((8 : Nat) : Int) =
            ((((witnessBytes + secBytes) * 8) / 8 : Nat) : Int) := rfl
        rw [this, Nat.mul_div_cancel _ (by decide)]
      rw [hm]; exact i32_ofInt_toInt _ (by omega) (by rcases hcase with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> omega)
    have hnt1 : (Int32.ofInt (numTrees : Int) - 1).toInt = ((numTrees - 1 : Nat) : Int) := by
      have h1 := i32_sub_toInt hnt h1i (by omega) (by omega)
      rw [h1]; omega
    have hsecLe : secBytes ≤ 32 := by rcases hcase with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> omega
    have hdegSec : deg = secBytes * 8 := by rcases hcase with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ <;> omega
    have hcBound : (numTrees - 1) * (witnessBytes + secBytes) ≤ 31 * 8224 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hoBound1 : numTrees * (2 * secBytes) ≤ 32 * 64 := Nat.mul_le_mul (by omega) (by omega)
    have hoBound2 : secBytes * 8 * secBytes ≤ 256 * 32 := Nat.mul_le_mul (by omega) (by omega)
    have hcLen : ((Int32.ofInt (numTrees : Int) - 1) * divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int) + Int32.ofInt deg) 8).toInt =
        (((numTrees - 1) * (witnessBytes + secBytes) : Nat) : Int) := by
      have hcast : ((numTrees - 1 : Nat) : Int) * ((witnessBytes + secBytes : Nat) : Int) =
          (((numTrees - 1) * (witnessBytes + secBytes) : Nat) : Int) := (Int.ofNat_mul _ _).symm
      have h1 := i32_mul_toInt hnt1 htvBytes (by omega) (by omega)
      rw [h1, hcast]
    have hoLen : (Int32.ofInt (numTrees : Int) * ((2 : Int32) * (Int32.ofInt words * 8)) + Int32.ofInt deg * (Int32.ofInt words * 8)).toInt =
        ((numTrees * (2 * secBytes) + secBytes * 8 * secBytes : Nat) : Int) := by
      have hm1 : (Int32.ofInt (numTrees : Int) * ((2 : Int32) * (Int32.ofInt words * 8))).toInt = ((numTrees * (2 * secBytes) : Nat) : Int) := by
        have hcast : (numTrees : Int) * ((2 * secBytes : Nat) : Int) = ((numTrees * (2 * secBytes) : Nat) : Int) :=
          (Int.ofNat_mul _ _).symm
        have h1 := i32_mul_toInt hnt hcomB (by omega) (by omega)
        rw [h1, hcast]
      have hm2 : (Int32.ofInt deg * (Int32.ofInt words * 8)).toInt = ((secBytes * 8 * secBytes : Nat) : Int) := by
        have hdegEq' : (Int32.ofInt deg).toInt = ((secBytes * 8 : Nat) : Int) := by rw [hdegEq, hdegSec]
        have hcast : ((secBytes * 8 : Nat) : Int) * (secBytes : Int) = ((secBytes * 8 * secBytes : Nat) : Int) :=
          (Int.ofNat_mul _ _).symm
        have h1 := i32_mul_toInt hdegEq' hsecB (by omega) (by omega)
        rw [h1, hcast]
      have h1 := i32_add_toInt hm1 hm2 (by omega) (by omega)
      rw [h1]; simp [Int.ofNat_add]
    have hnotFail2 : (decide (((Int32.ofInt (numTrees : Int) - 1) * divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int) + Int32.ofInt deg) 8) < 0) ||
        decide ((Int32.ofInt (numTrees : Int) * ((2 : Int32) * (Int32.ofInt words * 8)) + Int32.ofInt deg * (Int32.ofInt words * 8)) ≤ 0)) = false := by
      have ha : ¬ ((Int32.ofInt (numTrees : Int) - 1) * divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int) + Int32.ofInt deg) 8 < 0) := by
        rw [i32_lt_iff, hcLen, h0i]; omega
      have hb : ¬ (Int32.ofInt (numTrees : Int) * ((2 : Int32) * (Int32.ofInt words * 8)) + Int32.ofInt deg * (Int32.ofInt words * 8) ≤ 0) := by
        rw [i32_le_iff, hoLen, h0i]
        have hpos : 0 < numTrees * (2 * secBytes) + secBytes * 8 * secBytes := by
          rcases hcase with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> omega
        omega
      simp only [ha, hb, decide_false, Bool.or_false]
    rw [if_neg (by rw [hnotFail2]; decide)]
    dsimp only
    have hdOff : (Int32.ofInt words * 8).toInt = (secBytes : Int) := hsecB
    have hcOff : (Int32.ofInt words * 8 + divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int)) 8).toInt =
        (secBytes : Int) + (witnessBytes : Int) :=
      i32_add_toInt hdOff hwbInt (by omega) (by omega)
    have haOff : (Int32.ofInt words * 8 + divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int)) 8 +
        (Int32.ofInt (numTrees : Int) - 1) * divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int) + Int32.ofInt deg) 8).toInt =
        (secBytes : Int) + (witnessBytes : Int) + (((numTrees - 1) * (witnessBytes + secBytes) : Nat) : Int) :=
      i32_add_toInt hcOff hcLen (by omega) (by omega)
    have hchOff : (Int32.ofInt words * 8 + divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int)) 8 +
        (Int32.ofInt (numTrees : Int) - 1) * divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int) + Int32.ofInt deg) 8 +
        Int32.ofInt words * 8).toInt =
        (2 * secBytes : Int) + (witnessBytes : Int) + (((numTrees - 1) * (witnessBytes + secBytes) : Nat) : Int) := by
      have h1 := i32_add_toInt haOff hdOff (by omega) (by omega)
      rw [h1]; omega
    have hopOff : (Int32.ofInt words * 8 + divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int)) 8 +
        (Int32.ofInt (numTrees : Int) - 1) * divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int) + Int32.ofInt deg) 8 +
        Int32.ofInt words * 8 + Int32.ofInt words * 8).toInt =
        (3 * secBytes : Int) + (witnessBytes : Int) + (((numTrees - 1) * (witnessBytes + secBytes) : Nat) : Int) := by
      have h1 := i32_add_toInt hchOff hdOff (by omega) (by omega)
      rw [h1]; omega
    have hpfSz : (Int32.ofInt words * 8 + divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int)) 8 +
        (Int32.ofInt (numTrees : Int) - 1) * divI32 (Int32.ofInt ((witnessBytes * 8 : Nat) : Int) + Int32.ofInt deg) 8 +
        Int32.ofInt words * 8 + Int32.ofInt words * 8 +
        (Int32.ofInt (numTrees : Int) * ((2 : Int32) * (Int32.ofInt words * 8)) + Int32.ofInt deg * (Int32.ofInt words * 8))).toInt =
        ((3 * secBytes + witnessBytes + (numTrees - 1) * (witnessBytes + secBytes) +
          numTrees * (2 * secBytes) + secBytes * 8 * secBytes : Nat) : Int) := by
      have h1 := i32_add_toInt hopOff hoLen (by omega) (by omega)
      rw [h1]; simp [Int.ofNat_add, Int.ofNat_mul]; omega
    refine ⟨rfl, h0i, ?_, ?_, ?_, ?_, ?_, ?_, hpfSz⟩
    · rw [h0i, hdOff]; omega
    · rw [hdOff, hcOff]; omega
    · rw [hcOff, haOff]; omega
    · rw [haOff, hchOff]; omega
    · rw [hchOff, hopOff]; omega
    · rw [hopOff, hoLen, hpfSz]; simp [Int.ofNat_add, Int.ofNat_mul]; omega
  cases lvl
  · exact hcheck 128 2 16 (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact hcheck 192 3 24 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · exact hcheck 256 4 32 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

#print axioms Spec.Refinement.ExpSigs.voleith_tree_and_proofLayout_refines

theorem faest_params_keyschedule_and_layout_refines (p : Spec.ExpSigs.FAESTParam) :
    let (spec, okId) := Spec.GoModel.FAEST.faestParamSpecForID (UInt8.ofNat p.id)
    let (lay, okLay) := Spec.GoModel.FAEST.faestComputeLayout spec
    let (ksCnt, okKS) := Spec.GoModel.FAEST.faestCountKeyScheduleSBoxes spec
    let vSpec : Spec.GoModel.VoleITH.voleConfigSpec :=
      { deg := Int32.ofInt p.secLevel.deg, words := Int32.ofInt p.secLevel.words,
        witnessBits := lay.witnessBits, numTrees := spec.numTrees,
        sumDepths := Int32.ofInt p.secLevel.deg }
    okId = true ∧
    Spec.GoModel.FAEST.validFAESTParamSpec spec = true ∧
    okLay = true ∧
    lay.nk.toInt = p.nk ∧
    lay.totalWords.toInt = p.totalWords ∧
    lay.rkBytes.toInt = p.rkBytes ∧
    lay.encSBoxes.toInt = p.encSBoxes ∧
    lay.witnessBytes.toInt = p.witnessBytes ∧
    lay.witnessBits.toInt = p.witnessBits ∧
    lay.totalVoleBytes.toInt = p.totalVoleBytes ∧
    lay.pkSize.toInt = p.pkSize ∧
    lay.skSize.toInt = p.skSize ∧
    lay.sigSize.toInt = p.sigSize ∧
    okKS = true ∧
    ksCnt = (Spec.ExpSigs.aesKeyScheduleSBoxCount p.nk p.totalWords : Int) ∧
    Spec.GoModel.FAEST.faestValidateKeyLengths spec lay.pkSize.toInt lay.skSize.toInt = true ∧
    Spec.GoModel.FAEST.faestValidateSigLen spec lay.sigSize.toInt = true ∧
    (Spec.GoModel.VoleITH.voleComputeProofLayout vSpec).2 = true ∧
    (Spec.GoModel.VoleITH.voleComputeProofLayout vSpec).1.proofSize = lay.sigSize := by
  cases p <;> decide

#print axioms Spec.Refinement.ExpSigs.faest_params_keyschedule_and_layout_refines

private theorem aesAffineByte_exact (b : UInt8) :
    (Spec.GoModel.FAEST.aesAffineByte b).toBitVec = Spec.ExpSigs.aesAffineSpec b.toBitVec := by
  unfold Spec.GoModel.FAEST.aesAffineByte
  simp only [forRange_0_8]
  unfold i64 i64ToInt Spec.ExpSigs.aesAffineSpec
  simp only [show (Int64.ofInt (0 + 4) &&& Int64.ofInt 7).toInt = 4 by decide,
    show (Int64.ofInt (0 + 5) &&& Int64.ofInt 7).toInt = 5 by decide,
    show (Int64.ofInt (0 + 6) &&& Int64.ofInt 7).toInt = 6 by decide,
    show (Int64.ofInt (0 + 7) &&& Int64.ofInt 7).toInt = 7 by decide,
    show (Int64.ofInt (1 + 4) &&& Int64.ofInt 7).toInt = 5 by decide,
    show (Int64.ofInt (1 + 5) &&& Int64.ofInt 7).toInt = 6 by decide,
    show (Int64.ofInt (1 + 6) &&& Int64.ofInt 7).toInt = 7 by decide,
    show (Int64.ofInt (1 + 7) &&& Int64.ofInt 7).toInt = 0 by decide,
    show (Int64.ofInt (2 + 4) &&& Int64.ofInt 7).toInt = 6 by decide,
    show (Int64.ofInt (2 + 5) &&& Int64.ofInt 7).toInt = 7 by decide,
    show (Int64.ofInt (2 + 6) &&& Int64.ofInt 7).toInt = 0 by decide,
    show (Int64.ofInt (2 + 7) &&& Int64.ofInt 7).toInt = 1 by decide,
    show (Int64.ofInt (3 + 4) &&& Int64.ofInt 7).toInt = 7 by decide,
    show (Int64.ofInt (3 + 5) &&& Int64.ofInt 7).toInt = 0 by decide,
    show (Int64.ofInt (3 + 6) &&& Int64.ofInt 7).toInt = 1 by decide,
    show (Int64.ofInt (3 + 7) &&& Int64.ofInt 7).toInt = 2 by decide,
    show (Int64.ofInt (4 + 4) &&& Int64.ofInt 7).toInt = 0 by decide,
    show (Int64.ofInt (4 + 5) &&& Int64.ofInt 7).toInt = 1 by decide,
    show (Int64.ofInt (4 + 6) &&& Int64.ofInt 7).toInt = 2 by decide,
    show (Int64.ofInt (4 + 7) &&& Int64.ofInt 7).toInt = 3 by decide,
    show (Int64.ofInt (5 + 4) &&& Int64.ofInt 7).toInt = 1 by decide,
    show (Int64.ofInt (5 + 5) &&& Int64.ofInt 7).toInt = 2 by decide,
    show (Int64.ofInt (5 + 6) &&& Int64.ofInt 7).toInt = 3 by decide,
    show (Int64.ofInt (5 + 7) &&& Int64.ofInt 7).toInt = 4 by decide,
    show (Int64.ofInt (6 + 4) &&& Int64.ofInt 7).toInt = 2 by decide,
    show (Int64.ofInt (6 + 5) &&& Int64.ofInt 7).toInt = 3 by decide,
    show (Int64.ofInt (6 + 6) &&& Int64.ofInt 7).toInt = 4 by decide,
    show (Int64.ofInt (6 + 7) &&& Int64.ofInt 7).toInt = 5 by decide,
    show (Int64.ofInt (7 + 4) &&& Int64.ofInt 7).toInt = 3 by decide,
    show (Int64.ofInt (7 + 5) &&& Int64.ofInt 7).toInt = 4 by decide,
    show (Int64.ofInt (7 + 6) &&& Int64.ofInt 7).toInt = 5 by decide,
    show (Int64.ofInt (7 + 7) &&& Int64.ofInt 7).toInt = 6 by decide]
  simp only [show Int.toNat 0 = 0 from rfl, show Int.toNat 1 = 1 from rfl,
    show Int.toNat 2 = 2 from rfl, show Int.toNat 3 = 3 from rfl,
    show Int.toNat 4 = 4 from rfl, show Int.toNat 5 = 5 from rfl,
    show Int.toNat 6 = 6 from rfl, show Int.toNat 7 = 7 from rfl,
    show (0 : UInt8).toBitVec = 0#8 from rfl, show (1 : UInt8).toBitVec = 1#8 from rfl,
    show (99 : UInt8).toBitVec = 99#8 from rfl,
    UInt8.toBitVec_or, UInt8.toBitVec_xor, UInt8.toBitVec_and,
    shrU8_bv _ 0 (by decide), shrU8_bv _ 1 (by decide), shrU8_bv _ 2 (by decide), shrU8_bv _ 3 (by decide),
    shrU8_bv _ 4 (by decide), shrU8_bv _ 5 (by decide), shrU8_bv _ 6 (by decide), shrU8_bv _ 7 (by decide),
    shlU8_bv _ 0 (by decide), shlU8_bv _ 1 (by decide), shlU8_bv _ 2 (by decide), shlU8_bv _ 3 (by decide),
    shlU8_bv _ 4 (by decide), shlU8_bv _ 5 (by decide), shlU8_bv _ 6 (by decide), shlU8_bv _ 7 (by decide)]
  bv_decide

private def maskElem (bit : Bool) (delta : Spec.GoModel.VoleITH.Elem) : Spec.GoModel.VoleITH.Elem :=
  if bit then #[getArr delta 0, getArr delta 1, getArr delta 2, getArr delta 3] else #[0, 0, 0, 0]

private theorem xorElem_maskElem (b1 b2 : Bool) (delta : Spec.GoModel.VoleITH.Elem) :
    Spec.GoModel.FAEST.xorElem (maskElem b1 delta) (maskElem b2 delta) = maskElem (xor b1 b2) delta := by
  have hxself : ∀ x : UInt64, x ^^^ x = 0 := fun x => by
    apply UInt64.toBitVec_inj.mp; rw [UInt64.toBitVec_xor]; exact BitVec.xor_self
  have hx0l : ∀ x : UInt64, (0 : UInt64) ^^^ x = x := fun x => by
    apply UInt64.toBitVec_inj.mp; rw [UInt64.toBitVec_xor]; exact BitVec.zero_xor
  have hx0r : ∀ x : UInt64, x ^^^ (0 : UInt64) = x := fun x => by
    apply UInt64.toBitVec_inj.mp; rw [UInt64.toBitVec_xor]; exact BitVec.xor_zero
  cases b1 <;> cases b2 <;> unfold Spec.GoModel.FAEST.xorElem maskElem <;>
    simp [getArr, Array.getD, hxself, hx0l, hx0r]

private theorem constByteBits_eq (v : UInt8) (delta : Spec.GoModel.VoleITH.Elem) :
    Spec.GoModel.FAEST.constByteBits v delta =
      #[maskElem (v.toBitVec.getLsbD 0) delta, maskElem (v.toBitVec.getLsbD 1) delta,
        maskElem (v.toBitVec.getLsbD 2) delta, maskElem (v.toBitVec.getLsbD 3) delta,
        maskElem (v.toBitVec.getLsbD 4) delta, maskElem (v.toBitVec.getLsbD 5) delta,
        maskElem (v.toBitVec.getLsbD 6) delta, maskElem (v.toBitVec.getLsbD 7) delta] := by
  unfold Spec.GoModel.FAEST.constByteBits
  simp only [forRange_0_8]
  have hbit : ∀ (k : Nat) (ki : Int), ki = (k : Int) → k < 8 →
      let mask : UInt64 := (0 : UInt64) - u8ToU64 (shrU8 v (UInt64.toNat (u64 ki)) &&& (1 : UInt8))
      #[getArr delta 0 &&& mask, getArr delta 1 &&& mask, getArr delta 2 &&& mask, getArr delta 3 &&& mask] =
        maskElem (v.toBitVec.getLsbD k) delta := by
    intro k ki hki hk
    subst hki
    dsimp only [maskElem]
    have hu64 : UInt64.toNat (u64 (k : Int)) = k := by
      unfold u64; change (BitVec.ofInt 64 (k : Int)).toNat = k
      rw [BitVec.toNat_ofInt]
      have hm : (k : Int) % ((2 ^ 64 : Nat) : Int) = (k : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm]; rfl
    rw [hu64]
    unfold shrU8 u8ToU64
    have hlt8 : ¬ (k ≥ 8) := by omega
    simp only [hlt8, ↓reduceIte]
    have hbitEq : ((v >>> UInt8.ofNat k &&& (1 : UInt8)).toUInt64) = if v.toBitVec.getLsbD k then 1 else 0 := by
      have h1 : (v >>> UInt8.ofNat k &&& (1 : UInt8)).toNat = if v.toBitVec.getLsbD k then 1 else 0 := by
        rw [UInt8.toNat_and, UInt8.toNat_shiftRight]
        have hkmod : (UInt8.ofNat k).toNat % 8 = k := by
          rw [UInt8.toNat_ofNat]; omega
        rw [hkmod]
        change (v.toNat >>> k) &&& 1 = _
        rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
        have htb : v.toBitVec.getLsbD k = Nat.testBit v.toNat k := rfl
        rw [htb]
        unfold Nat.testBit
        rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
        by_cases h1 : v.toNat / 2 ^ k % 2 = 1
        · simp [h1]
        · have h0 : v.toNat / 2 ^ k % 2 = 0 := by omega
          simp [h0]
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (v >>> UInt8.ofNat k &&& (1 : UInt8)).toNat = (if v.toBitVec.getLsbD k then (1 : UInt64) else 0).toNat
      rw [h1]; cases v.toBitVec.getLsbD k <;> rfl
    rw [hbitEq]
    cases v.toBitVec.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ x : UInt64, x &&& (0 : UInt64) = 0 := fun x => by
        apply UInt64.toBitVec_inj.mp; rw [UInt64.toBitVec_and]; exact BitVec.and_zero
      change #[getArr delta 0 &&& 0, getArr delta 1 &&& 0, getArr delta 2 &&& 0, getArr delta 3 &&& 0] = #[0, 0, 0, 0]
      simp only [h0]
    · simp only [↓reduceIte]
      have h1 : ∀ x : UInt64, x &&& (18446744073709551615 : UInt64) = x := fun x => by
        apply UInt64.toBitVec_inj.mp; rw [UInt64.toBitVec_and]
        change x.toBitVec &&& BitVec.allOnes 64 = x.toBitVec
        exact BitVec.and_allOnes
      change #[getArr delta 0 &&& 18446744073709551615, getArr delta 1 &&& 18446744073709551615,
        getArr delta 2 &&& 18446744073709551615, getArr delta 3 &&& 18446744073709551615] =
        #[getArr delta 0, getArr delta 1, getArr delta 2, getArr delta 3]
      simp only [h1]
  rw [hbit 0 0 rfl (by decide), hbit 1 1 rfl (by decide), hbit 2 2 rfl (by decide), hbit 3 3 rfl (by decide),
    hbit 4 4 rfl (by decide), hbit 5 5 rfl (by decide), hbit 6 6 rfl (by decide), hbit 7 7 rfl (by decide)]
  simp [mkArr, setArr, Array.mkArray, Array.setIfInBounds]

theorem faest_aes_circuit_bits_refines (b s0 s1 s2 s3 : UInt8) (delta : Spec.GoModel.VoleITH.Elem) :
    (Spec.GoModel.FAEST.aesAffineByte b).toBitVec = Spec.ExpSigs.aesAffineSpec b.toBitVec ∧
    (Spec.GoModel.FAEST.aesAffineByte (Spec.GoModel.VoleITH.GF256Inv b)).toBitVec =
      Spec.ExpSigs.aesSBoxSpec b.toBitVec ∧
    Spec.GoModel.FAEST.mul2Bits (Spec.GoModel.FAEST.constByteBits b delta) =
      Spec.GoModel.FAEST.constByteBits (UInt8.mk (Spec.ExpSigs.gf256Mul 2#8 b.toBitVec)) delta ∧
    Spec.GoModel.FAEST.gf256SqBits (Spec.GoModel.FAEST.constByteBits b delta) =
      Spec.GoModel.FAEST.constByteBits (UInt8.mk (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec)) delta ∧
    Spec.GoModel.FAEST.mixColumnBits
        #[Spec.GoModel.FAEST.constByteBits s0 delta, Spec.GoModel.FAEST.constByteBits s1 delta,
          Spec.GoModel.FAEST.constByteBits s2 delta, Spec.GoModel.FAEST.constByteBits s3 delta] =
      (let (r0, r1, r2, r3) := Spec.ExpSigs.aesMixColumnSpec s0.toBitVec s1.toBitVec s2.toBitVec s3.toBitVec
       #[Spec.GoModel.FAEST.constByteBits (UInt8.mk r0) delta,
         Spec.GoModel.FAEST.constByteBits (UInt8.mk r1) delta,
         Spec.GoModel.FAEST.constByteBits (UInt8.mk r2) delta,
         Spec.GoModel.FAEST.constByteBits (UInt8.mk r3) delta]) := by
  have hxorByte : ∀ u v : UInt8,
      Spec.GoModel.FAEST.xorByteBits (Spec.GoModel.FAEST.constByteBits u delta)
        (Spec.GoModel.FAEST.constByteBits v delta) =
      Spec.GoModel.FAEST.constByteBits (u ^^^ v) delta := by
    intro u v
    rw [constByteBits_eq u, constByteBits_eq v, constByteBits_eq (u ^^^ v)]
    unfold Spec.GoModel.FAEST.xorByteBits
    simp only [forRange_0_8]
    simp [mkArr, setArr, getArr, Array.mkArray, Array.setIfInBounds, Array.getD,
      xorElem_maskElem, UInt8.toBitVec_xor, BitVec.getLsbD_xor]
  have hmul2 : ∀ x : UInt8,
      Spec.GoModel.FAEST.mul2Bits (Spec.GoModel.FAEST.constByteBits x delta) =
      Spec.GoModel.FAEST.constByteBits (UInt8.mk (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec)) delta := by
    intro x
    rw [constByteBits_eq x, constByteBits_eq (UInt8.mk (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec))]
    unfold Spec.GoModel.FAEST.mul2Bits
    have hbits :
        (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec).getLsbD 0 = x.toBitVec.getLsbD 7 ∧
        (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec).getLsbD 1 = xor (x.toBitVec.getLsbD 0) (x.toBitVec.getLsbD 7) ∧
        (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec).getLsbD 2 = x.toBitVec.getLsbD 1 ∧
        (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec).getLsbD 3 = xor (x.toBitVec.getLsbD 2) (x.toBitVec.getLsbD 7) ∧
        (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec).getLsbD 4 = xor (x.toBitVec.getLsbD 3) (x.toBitVec.getLsbD 7) ∧
        (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec).getLsbD 5 = x.toBitVec.getLsbD 4 ∧
        (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec).getLsbD 6 = x.toBitVec.getLsbD 5 ∧
        (Spec.ExpSigs.gf256Mul 2#8 x.toBitVec).getLsbD 7 = x.toBitVec.getLsbD 6 := by
      unfold Spec.ExpSigs.gf256Mul Spec.ExpSigs.polyModGF256 Spec.ExpSigs.clMul8
      bv_decide
    simp [getArr, Array.getD, xorElem_maskElem, hbits]
  refine ⟨aesAffineByte_exact b, ?_, hmul2 b, ?_, ?_⟩
  · rw [aesAffineByte_exact, voleith_gf256Inv_exact]; rfl
  · rw [constByteBits_eq b, constByteBits_eq (UInt8.mk (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec))]
    unfold Spec.GoModel.FAEST.gf256SqBits
    have hsq :
        (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec).getLsbD 0 = xor (xor (b.toBitVec.getLsbD 0) (b.toBitVec.getLsbD 4)) (b.toBitVec.getLsbD 6) ∧
        (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec).getLsbD 1 = xor (xor (b.toBitVec.getLsbD 4) (b.toBitVec.getLsbD 6)) (b.toBitVec.getLsbD 7) ∧
        (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec).getLsbD 2 = xor (b.toBitVec.getLsbD 1) (b.toBitVec.getLsbD 5) ∧
        (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec).getLsbD 3 = xor (xor (xor (b.toBitVec.getLsbD 4) (b.toBitVec.getLsbD 5)) (b.toBitVec.getLsbD 6)) (b.toBitVec.getLsbD 7) ∧
        (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec).getLsbD 4 = xor (xor (b.toBitVec.getLsbD 2) (b.toBitVec.getLsbD 4)) (b.toBitVec.getLsbD 7) ∧
        (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec).getLsbD 5 = xor (b.toBitVec.getLsbD 5) (b.toBitVec.getLsbD 6) ∧
        (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec).getLsbD 6 = xor (b.toBitVec.getLsbD 3) (b.toBitVec.getLsbD 5) ∧
        (Spec.ExpSigs.gf256Mul b.toBitVec b.toBitVec).getLsbD 7 = xor (b.toBitVec.getLsbD 6) (b.toBitVec.getLsbD 7) := by
      unfold Spec.ExpSigs.gf256Mul Spec.ExpSigs.polyModGF256 Spec.ExpSigs.clMul8
      bv_decide
    simp [getArr, Array.getD, xorElem_maskElem, hsq]
  · unfold Spec.GoModel.FAEST.mixColumnBits Spec.ExpSigs.aesMixColumnSpec
    have hrow : ∀ a b c d : UInt8,
        a ^^^ (UInt8.mk (Spec.ExpSigs.gf256Mul 2#8 (a ^^^ b).toBitVec) ^^^ ((a ^^^ b) ^^^ (c ^^^ d))) =
        UInt8.mk (Spec.ExpSigs.gf256Mul 2#8 a.toBitVec ^^^ Spec.ExpSigs.gf256Mul 3#8 b.toBitVec ^^^ c.toBitVec ^^^ d.toBitVec) := by
      intro a b c d
      apply UInt8.toBitVec_inj.mp
      simp only [UInt8.toBitVec_xor]
      have h2x : Spec.ExpSigs.gf256Mul 2#8 (a.toBitVec ^^^ b.toBitVec) =
          Spec.ExpSigs.gf256Mul 2#8 a.toBitVec ^^^ Spec.ExpSigs.gf256Mul 2#8 b.toBitVec :=
        (Spec.ExpSigs.gf256_ring_axioms 2#8 a.toBitVec b.toBitVec).2.1
      have h3 : Spec.ExpSigs.gf256Mul 3#8 b.toBitVec =
          Spec.ExpSigs.gf256Mul 2#8 b.toBitVec ^^^ b.toBitVec := by
        unfold Spec.ExpSigs.gf256Mul Spec.ExpSigs.polyModGF256 Spec.ExpSigs.clMul8
        bv_decide
      change a.toBitVec ^^^ (Spec.ExpSigs.gf256Mul 2#8 (a.toBitVec ^^^ b.toBitVec) ^^^ ((a.toBitVec ^^^ b.toBitVec) ^^^ (c.toBitVec ^^^ d.toBitVec))) = _
      rw [h2x, h3]
      have hrearr : ∀ u v w x y z : BitVec 8,
          u ^^^ ((v ^^^ w) ^^^ ((u ^^^ x) ^^^ (y ^^^ z))) = ((v ^^^ (w ^^^ x)) ^^^ y) ^^^ z := by
        intro u v w x y z
        rw [← BitVec.xor_assoc u, BitVec.xor_comm u (v ^^^ w), BitVec.xor_assoc (v ^^^ w),
            ← BitVec.xor_assoc u (u ^^^ x), ← BitVec.xor_assoc u u x, BitVec.xor_self, BitVec.zero_xor,
            ← BitVec.xor_assoc x y z, ← BitVec.xor_assoc (v ^^^ w) (x ^^^ y) z,
            ← BitVec.xor_assoc (v ^^^ w) x y, BitVec.xor_assoc v w x]
      exact hrearr _ _ _ _ _ _
    have hrot4 : ∀ a b c d : UInt8, (a ^^^ b) ^^^ (c ^^^ d) = (b ^^^ c) ^^^ (d ^^^ a) := by
      intro a b c d
      apply UInt8.toBitVec_inj.mp; simp only [UInt8.toBitVec_xor]
      rw [BitVec.xor_assoc a.toBitVec b.toBitVec, BitVec.xor_comm a.toBitVec,
          ← BitVec.xor_assoc b.toBitVec, BitVec.xor_assoc (b.toBitVec ^^^ c.toBitVec)]
    have hperm4 : ∀ x0 x1 x2 x3 : BitVec 8,
        ((x0 ^^^ x1) ^^^ x2) ^^^ x3 = ((x3 ^^^ x0) ^^^ x1) ^^^ x2 := by
      intro x0 x1 x2 x3
      rw [BitVec.xor_comm _ x3, ← BitVec.xor_assoc x3, ← BitVec.xor_assoc x3]
    have h0 := hrow s0 s1 s2 s3
    have h1 : s1 ^^^ (UInt8.mk (Spec.ExpSigs.gf256Mul 2#8 (s1 ^^^ s2).toBitVec) ^^^ ((s0 ^^^ s1) ^^^ (s2 ^^^ s3))) =
        UInt8.mk (s0.toBitVec ^^^ Spec.ExpSigs.gf256Mul 2#8 s1.toBitVec ^^^ Spec.ExpSigs.gf256Mul 3#8 s2.toBitVec ^^^ s3.toBitVec) := by
      rw [hrot4 s0 s1 s2 s3, hrow s1 s2 s3 s0]
      apply UInt8.toBitVec_inj.mp
      exact hperm4 _ _ _ _
    have h2 : s2 ^^^ (UInt8.mk (Spec.ExpSigs.gf256Mul 2#8 (s2 ^^^ s3).toBitVec) ^^^ ((s0 ^^^ s1) ^^^ (s2 ^^^ s3))) =
        UInt8.mk (s0.toBitVec ^^^ s1.toBitVec ^^^ Spec.ExpSigs.gf256Mul 2#8 s2.toBitVec ^^^ Spec.ExpSigs.gf256Mul 3#8 s3.toBitVec) := by
      rw [hrot4 s0 s1 s2 s3, hrot4 s1 s2 s3 s0, hrow s2 s3 s0 s1]
      apply UInt8.toBitVec_inj.mp
      rw [hperm4, hperm4]
    have h3 : s3 ^^^ (UInt8.mk (Spec.ExpSigs.gf256Mul 2#8 (s3 ^^^ s0).toBitVec) ^^^ ((s0 ^^^ s1) ^^^ (s2 ^^^ s3))) =
        UInt8.mk (Spec.ExpSigs.gf256Mul 3#8 s0.toBitVec ^^^ s1.toBitVec ^^^ s2.toBitVec ^^^ Spec.ExpSigs.gf256Mul 2#8 s3.toBitVec) := by
      rw [hrot4 s0 s1 s2 s3, hrot4 s1 s2 s3 s0, hrot4 s2 s3 s0 s1, hrow s3 s0 s1 s2]
      apply UInt8.toBitVec_inj.mp
      rw [hperm4, hperm4, hperm4]
    have hget4 : ∀ {α : Type} [Inhabited α] (x0 x1 x2 x3 : α),
        getArr #[x0, x1, x2, x3] (0 : Int) = x0 ∧
        getArr #[x0, x1, x2, x3] (1 : Int) = x1 ∧
        getArr #[x0, x1, x2, x3] (2 : Int) = x2 ∧
        getArr #[x0, x1, x2, x3] (3 : Int) = x3 := fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
    rcases hget4 (Spec.GoModel.FAEST.constByteBits s0 delta) (Spec.GoModel.FAEST.constByteBits s1 delta)
        (Spec.GoModel.FAEST.constByteBits s2 delta) (Spec.GoModel.FAEST.constByteBits s3 delta) with ⟨hg0, hg1, hg2, hg3⟩
    dsimp only
    rw [hg0, hg1, hg2, hg3]
    simp only [hxorByte, hmul2, h0, h1, h2, h3]

#print axioms Spec.Refinement.ExpSigs.faest_aes_circuit_bits_refines

-- =============================================================================
-- 5. SDitH Refinement (Spec.GoModel.SDitH <-> Spec.ExpSigs + Spec.ProbabilisticCT)
-- =============================================================================

private def sdithRecipValOK (k : Nat) (r : UInt32) : Bool :=
  k == 0 || (r.toNat == Spec.ExpSigs.sdithBarrettRecip k &&
    Spec.GoModel.SDitH.sdithValidBarrettRecip (UInt16.ofNat k) r)

private def checkRecipList2 : Nat → List UInt32 → Bool
  | _, [] => true
  | k, [a] => sdithRecipValOK k a
  | k, a :: b :: rs => sdithRecipValOK k a && sdithRecipValOK (k + 1) b && checkRecipList2 (k + 2) rs

private theorem checkRecipList2_getD : ∀ (rs : List UInt32) (k i : Nat),
    checkRecipList2 k rs = true → i < rs.length →
    sdithRecipValOK (k + i) (rs.getD i 0) = true
  | [], _, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | [a], k, i, hok, hlt => by
    have hi : i = 0 := by simp at hlt; omega
    subst hi; simpa [checkRecipList2] using hok
  | a :: b :: rs, k, i, hok, hlt => by
    simp only [checkRecipList2, Bool.and_eq_true] at hok
    cases i with
    | zero => simpa using hok.1.1
    | succ i' =>
      cases i' with
      | zero => simpa [Nat.add_assoc] using hok.1.2
      | succ j =>
        have hlt' : j < rs.length := by simp at hlt; omega
        have hrec := checkRecipList2_getD rs (k + 2) j hok.2 hlt'
        have hidx : k + 2 + j = k + (j + 2) := by omega
        rw [hidx] at hrec
        exact hrec

set_option maxRecDepth 2048 in
private theorem sdith_recip_table_matches (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 240) :
    (getArr Spec.GoModel.SDitH.sdithBarrettRecip24 (m : Int)).toNat =
      Spec.ExpSigs.sdithBarrettRecip m ∧
    Spec.GoModel.SDitH.sdithValidBarrettRecip (UInt16.ofNat m)
      (getArr Spec.GoModel.SDitH.sdithBarrettRecip24 (m : Int)) = true := by
  have hall : checkRecipList2 0 Spec.GoModel.SDitH.sdithBarrettRecip24.toList = true := by decide
  have hlen : Spec.GoModel.SDitH.sdithBarrettRecip24.toList.length = 241 := by decide
  have hok := checkRecipList2_getD Spec.GoModel.SDitH.sdithBarrettRecip24.toList 0 m hall (by omega)
  simp only [Nat.zero_add] at hok
  have hgetEq : getArr Spec.GoModel.SDitH.sdithBarrettRecip24 (m : Int) =
      Spec.GoModel.SDitH.sdithBarrettRecip24.toList.getD m 0 := by
    unfold getArr Array.getD
    have hnn : ¬ ((m : Int) < 0) := by omega
    rw [if_neg hnn]
    have htoNat : (m : Int).toNat = m := Int.toNat_ofNat m
    have hlt : m < Spec.GoModel.SDitH.sdithBarrettRecip24.size := by
      change m < Spec.GoModel.SDitH.sdithBarrettRecip24.toList.length; omega
    simp only [htoNat, hlt, ↓reduceDIte]
    have hlistGetD : ∀ (l : List UInt32) (i : Nat) (h : i < l.length), l[i] = l.getD i 0 := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons a t ih =>
        intro i h
        cases i with
        | zero => rfl
        | succ j => exact ih j (Nat.lt_of_succ_lt_succ h)
    exact hlistGetD Spec.GoModel.SDitH.sdithBarrettRecip24.toList m (by omega)
  rw [← hgetEq] at hok
  unfold sdithRecipValOK at hok
  have hm0 : (m == 0) = false := by
    cases h : (m == 0)
    · rfl
    · have := eq_of_beq h; omega
  simp only [hm0, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
  exact hok

theorem sdith_barrett_exact_all_moduli_refines (x m : UInt16)
    (hm1 : 1 ≤ m.toNat) (hm2 : m.toNat ≤ 240) :
    (getArr Spec.GoModel.SDitH.sdithBarrettRecip24 (u16ToInt m)).toNat =
      Spec.ExpSigs.sdithBarrettRecip m.toNat ∧
    Spec.GoModel.SDitH.sdithValidBarrettRecip m
      (getArr Spec.GoModel.SDitH.sdithBarrettRecip24 (u16ToInt m)) = true ∧
    Spec.GoModel.SDitH.barrettModU16 x m = (Spec.ExpSigs.sdithBarrettMod x.toNat m.toNat : Int) ∧
    Spec.GoModel.SDitH.barrettModU16 x m = ((x.toNat % m.toNat : Nat) : Int) := by
  have htab := sdith_recip_table_matches m.toNat hm1 hm2
  have hmEq : UInt16.ofNat m.toNat = m := by
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt16.ofNat m.toNat).toNat = m.toNat
    rw [UInt16.toNat_ofNat]; exact Nat.mod_eq_of_lt m.toBitVec.isLt
  have hu16Int : u16ToInt m = (m.toNat : Int) := rfl
  have htab2 : Spec.GoModel.SDitH.sdithValidBarrettRecip m
      (getArr Spec.GoModel.SDitH.sdithBarrettRecip24 (u16ToInt m)) = true := by
    generalize Spec.GoModel.SDitH.sdithBarrettRecip24 = tbl at htab ⊢
    rw [hu16Int]
    rw [hmEq] at htab
    exact htab.2
  have hrecipEq : (getArr Spec.GoModel.SDitH.sdithBarrettRecip24 (u16ToInt m)).toNat =
      Spec.ExpSigs.sdithBarrettRecip m.toNat := by
    generalize Spec.GoModel.SDitH.sdithBarrettRecip24 = tbl at htab ⊢
    rw [hu16Int]; exact htab.1
  have hxLt : x.toNat < 65536 := x.toBitVec.isLt
  have hexact := Spec.ExpSigs.sdith_barrett_mod_exact x.toNat m.toNat hxLt hm1 hm2
  have hbar : Spec.GoModel.SDitH.barrettModU16 x m = (Spec.ExpSigs.sdithBarrettMod x.toNat m.toNat : Int) := by
    unfold Spec.GoModel.SDitH.barrettModU16 Spec.ExpSigs.sdithBarrettMod u64ToInt u16ToU64 u32ToU64 shrU64
    generalize hrecVar : getArr Spec.GoModel.SDitH.sdithBarrettRecip24 (u16ToInt m) = rec
    rw [hrecVar] at hrecipEq
    have hlt24 : ¬ (24 ≥ 64) := by decide
    simp only [hlt24, ↓reduceIte]
    have hRle : Spec.ExpSigs.sdithBarrettRecip m.toNat ≤ 16777216 := by
      have hb := (Spec.ExpSigs.sdith_barrett_recip_bounds m.toNat hm1 hm2).2
      unfold Spec.ExpSigs.sdithBarrettScale at hb
      by_cases hm_eq1 : m.toNat = 1
      · rw [hm_eq1] at hb ⊢; rw [Nat.mul_one] at hb; omega
      · have hge2 : 2 ≤ m.toNat := by omega
        have h1 : Spec.ExpSigs.sdithBarrettRecip m.toNat * 2 ≤ Spec.ExpSigs.sdithBarrettRecip m.toNat * m.toNat :=
          Nat.mul_le_mul_left _ hge2
        omega
    have hmulNoOv : x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat < 2 ^ 64 := by
      have h1 : x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat ≤ 65535 * 16777216 :=
        Nat.mul_le_mul (by omega) hRle
      have h2 : 65535 * 16777216 < 2 ^ 64 := by decide
      omega
    have hqVal : ((x.toUInt64 * rec.toUInt64) >>> UInt64.ofNat 24).toNat =
        (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) / Spec.ExpSigs.sdithBarrettScale := by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_mul]
      have hRnat : rec.toUInt64.toNat = Spec.ExpSigs.sdithBarrettRecip m.toNat := hrecipEq
      change (x.toNat * rec.toUInt64.toNat % 2 ^ 64) >>> (24 % 64) = _
      rw [hRnat, Nat.mod_eq_of_lt hmulNoOv, Nat.shiftRight_eq_div_pow]
      rfl
    have hqExact : (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) / Spec.ExpSigs.sdithBarrettScale * m.toNat ≤ x.toNat := by
      have hdm := Nat.div_add_mod x.toNat m.toNat
      have hmulLe : (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) / Spec.ExpSigs.sdithBarrettScale ≤ x.toNat / m.toNat := by
        have hlt1 : x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat < (x.toNat / m.toNat + 1) * Spec.ExpSigs.sdithBarrettScale := by
          have hb := (Spec.ExpSigs.sdith_barrett_recip_bounds m.toNat hm1 hm2).2
          have hm1' : m.toNat * (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) <
              m.toNat * ((x.toNat / m.toNat + 1) * Spec.ExpSigs.sdithBarrettScale) := by
            have h1 : m.toNat * (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) =
                x.toNat * (Spec.ExpSigs.sdithBarrettRecip m.toNat * m.toNat) := by
              rw [Nat.mul_left_comm, Nat.mul_comm m.toNat]
            have h2 : x.toNat * (Spec.ExpSigs.sdithBarrettRecip m.toNat * m.toNat) ≤
                x.toNat * (Spec.ExpSigs.sdithBarrettScale + (m.toNat - 1)) := Nat.mul_le_mul_left _ (by omega)
            have h3 : x.toNat * (Spec.ExpSigs.sdithBarrettScale + (m.toNat - 1)) =
                x.toNat * Spec.ExpSigs.sdithBarrettScale + x.toNat * (m.toNat - 1) := Nat.mul_add _ _ _
            have h4 : x.toNat * (m.toNat - 1) < Spec.ExpSigs.sdithBarrettScale := by
              have hl : x.toNat * (m.toNat - 1) ≤ 65535 * 239 := Nat.mul_le_mul (by omega) (by omega)
              have hg : 65535 * 239 < Spec.ExpSigs.sdithBarrettScale := by decide
              omega
            have h5 : (x.toNat + 1) * Spec.ExpSigs.sdithBarrettScale ≤
                ((x.toNat / m.toNat + 1) * m.toNat) * Spec.ExpSigs.sdithBarrettScale := by
              apply Nat.mul_le_mul_right
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x.toNat / m.toNat) m.toNat]
              have hrem : x.toNat % m.toNat < m.toNat := Nat.mod_lt _ (by omega)
              omega
            rw [Nat.add_mul, Nat.one_mul] at h5
            have hc : ((x.toNat / m.toNat + 1) * m.toNat) * Spec.ExpSigs.sdithBarrettScale =
                m.toNat * ((x.toNat / m.toNat + 1) * Spec.ExpSigs.sdithBarrettScale) := by
              rw [Nat.mul_comm (x.toNat / m.toNat + 1) m.toNat, Nat.mul_assoc]
            omega
          exact Nat.lt_of_mul_lt_mul_left hm1'
        have hdm2 := Nat.div_add_mod (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) Spec.ExpSigs.sdithBarrettScale
        by_cases hle : (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) / Spec.ExpSigs.sdithBarrettScale ≤ x.toNat / m.toNat
        · exact hle
        · have hge : x.toNat / m.toNat + 1 ≤ (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) / Spec.ExpSigs.sdithBarrettScale := by omega
          have hm := Nat.mul_le_mul_right Spec.ExpSigs.sdithBarrettScale hge
          rw [Nat.mul_comm Spec.ExpSigs.sdithBarrettScale] at hdm2
          omega
      have hm2' := Nat.mul_le_mul_right m.toNat hmulLe
      rw [Nat.mul_comm] at hdm
      omega
    have hqmNat : (((x.toUInt64 * rec.toUInt64) >>> UInt64.ofNat 24) * m.toUInt64).toNat =
        (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) / Spec.ExpSigs.sdithBarrettScale * m.toNat := by
      rw [UInt64.toNat_mul, hqVal]
      change ((x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) / Spec.ExpSigs.sdithBarrettScale * m.toNat) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have hleU : ((x.toUInt64 * rec.toUInt64) >>> UInt64.ofNat 24) * m.toUInt64 ≤ x.toUInt64 := by
      rw [UInt64.le_iff_toNat_le, hqmNat]; exact hqExact
    have hsubNat : (x.toUInt64 - ((x.toUInt64 * rec.toUInt64) >>> UInt64.ofNat 24) * m.toUInt64).toNat =
        x.toNat - (x.toNat * Spec.ExpSigs.sdithBarrettRecip m.toNat) / Spec.ExpSigs.sdithBarrettScale * m.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ hleU, hqmNat]; rfl
    exact congrArg Int.ofNat hsubNat
  exact ⟨hrecipEq, htab2, hbar, hbar.trans (congrArg Int.ofNat hexact)⟩

#print axioms Spec.Refinement.ExpSigs.sdith_barrett_exact_all_moduli_refines

theorem sdith_evalPoint_scatter_and_perm_refines (pos blockLen : Nat)
    (dst perm : GoSlice UInt8) (posU jU val : UInt8) (i : Nat)
    (hdstLen : dst.len ≤ 256) (hdstB : dst.off + dst.len ≤ dst.data.size)
    (hposLt : posU.toNat < dst.len)
    (hpermLen : perm.len ≤ 240) (hpermB : perm.off + perm.len ≤ perm.data.size)
    (hi : i ≤ jU.toNat) (hj : jU.toNat < perm.len) :
    (match Spec.ExpSigs.sdithEvalPointSpec pos blockLen with
     | none => (Spec.GoModel.SDitH.sdithEvalPoint (pos : Int) (blockLen : Int)).2 = false
     | some a =>
       Spec.GoModel.SDitH.sdithEvalPoint (pos : Int) (blockLen : Int) = (UInt8.ofNat a, true) ∧
       Spec.ProbabilisticCT.sdithByteNonzero a = true) ∧
    (let out := Spec.GoModel.SDitH.ctScatterByte dst posU val
     out.len = dst.len ∧
     sGet out (posU.toNat : Int) = val ∧
     ∀ k : Nat, k < dst.len → k ≠ posU.toNat → sGet out (k : Int) = sGet dst (k : Int)) ∧
    (let out := Spec.GoModel.SDitH.ctSwapPerm perm (i : Int) jU
     out.len = perm.len ∧
     ∀ k : Nat, k < perm.len →
       sGet out (k : Int) = Spec.ExpSigs.swapAt (fun idx => sGet perm (idx : Int)) i jU.toNat k) := by
  have hu8Eq : ∀ a b : Nat, a < 256 → b < 256 → (u8 (a : Int) = UInt8.ofNat b ↔ a = b) := by
    intro a b ha hb
    have ha' := u8_ofNat_toNat_eq a ha
    have hb' : (UInt8.ofNat b).toNat = b := by
      rw [UInt8.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
    constructor
    · intro h; have := congrArg UInt8.toNat h; omega
    · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (u8 (a : Int)).toNat = (UInt8.ofNat b).toNat; omega
  have hu8Nat : ∀ (u : UInt8) (a : Nat), a < 256 → (u8 (a : Int) = u ↔ a = u.toNat) := by
    intro u a ha
    have ha' := u8_ofNat_toNat_eq a ha
    constructor
    · intro h; have := congrArg UInt8.toNat h; omega
    · intro h; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (u8 (a : Int)).toNat = u.toNat; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold Spec.ExpSigs.sdithEvalPointSpec Spec.GoModel.SDitH.sdithEvalPoint
    by_cases hok : 1 ≤ blockLen ∧ blockLen ≤ 240 ∧ pos < blockLen
    · rw [if_pos hok]
      have hnf : ((((decide ((blockLen : Int) < 1) || decide ((240 : Int) < blockLen)) ||
          decide ((pos : Int) < 0)) || decide ((blockLen : Int) ≤ pos))) = false := by
        cases h : ((((decide ((blockLen : Int) < 1) || decide ((240 : Int) < blockLen)) ||
            decide ((pos : Int) < 0)) || decide ((blockLen : Int) ≤ pos)))
        · rfl
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
      rw [hnf]; simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · exact Prod.ext (by
          have heq : (pos : Int) + 1 = ((pos + 1 : Nat) : Int) := by simp [Int.ofNat_add]
          rw [heq]; exact (hu8Eq (pos + 1) (pos + 1) (by omega) (by omega)).mpr rfl) rfl
      · unfold Spec.ProbabilisticCT.sdithByteNonzero
        rw [if_neg (by omega)]
    · rw [if_neg hok]
      have hf : ((((decide ((blockLen : Int) < 1) || decide ((240 : Int) < blockLen)) ||
          decide ((pos : Int) < 0)) || decide ((blockLen : Int) ≤ pos))) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [hf]
      rfl
  · unfold Spec.GoModel.SDitH.ctScatterByte
    let sBody := fun (k : Int) (d : GoSlice UInt8) =>
      let eq := Spec.GoModel.SubtleExt.EqMaskU8 (u8 k) posU
      sSet d k (Spec.GoModel.SubtleExt.SelectU8 eq val (sGet d k))
    have hloop : ∀ n : Nat, n ≤ dst.len →
        let out := forRange (0 : Int) (n : Int) dst sBody
        out.len = dst.len ∧ out.off = dst.off ∧ out.data.size = dst.data.size ∧
        (∀ m : Nat, m < dst.len →
          sGet out (m : Int) = if m < n ∧ m = posU.toNat then val else sGet dst (m : Int)) := by
      intro n hn
      induction n with
      | zero =>
        dsimp only
        rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
        exact ⟨rfl, rfl, rfl, fun m _ => by simp⟩
      | succ r ih =>
        rcases ih (by omega) with ⟨hlen, hoff, hsz, hget⟩
        dsimp only
        rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega,
            forRange_succ 0 (r : Int) _ _ (by omega)]
        dsimp only [sBody]
        have hm := sSet_meta (forRange 0 (r : Int) dst sBody) (r : Int)
          (Spec.GoModel.SubtleExt.SelectU8 (Spec.GoModel.SubtleExt.EqMaskU8 (u8 (r : Int)) posU) val
            (sGet (forRange 0 (r : Int) dst sBody) (r : Int)))
        refine ⟨hm.1.trans hlen, hm.2.1.trans hoff, hm.2.2.trans hsz, ?_⟩
        intro m hmlt
        by_cases hmr : m = r
        · subst hmr
          rw [sGet_sSet_same' _ (m : Int) _ (by omega) (by rw [hlen]; omega) (by rw [hoff, hlen, hsz]; exact hdstB)]
          rw [eqMaskU8_eq, selectU8_eq, hget m hmlt]
          by_cases hmp : m = posU.toNat
          · have h255 : (255 : UInt8) ≠ 0 := by decide
            rw [if_pos ((hu8Nat posU m (by omega)).mpr hmp), if_neg h255, if_pos ⟨by omega, hmp⟩]
          · rw [if_neg (mt (hu8Nat posU m (by omega)).mp hmp), if_pos rfl, if_neg (by omega), if_neg (by omega)]
        · rw [sGet_sSet_other _ (r : Int) (m : Int) _ (by omega), hget m hmlt]
          by_cases hc : m < r ∧ m = posU.toNat
          · rw [if_pos hc, if_pos ⟨by omega, hc.2⟩]
          · rw [if_neg hc, if_neg (by omega)]
    have hfin := hloop dst.len (Nat.le_refl dst.len)
    refine ⟨hfin.1, ?_, ?_⟩
    · have h := hfin.2.2.2 posU.toNat hposLt
      rw [if_pos ⟨hposLt, rfl⟩] at h; exact h
    · intro k hk hne
      have h := hfin.2.2.2 k hk
      rw [if_neg (fun c => hne c.2)] at h; exact h
  · unfold Spec.GoModel.SDitH.ctSwapPerm
    dsimp only
    let pi := sGet perm (i : Int)
    let swBody : Int → GoSlice UInt8 × UInt8 → GoSlice UInt8 × UInt8 :=
      fun k st =>
        let eq := Spec.GoModel.SubtleExt.EqMaskU8 (u8 k) jU
        (sSet st.1 k (Spec.GoModel.SubtleExt.SelectU8 eq pi (sGet st.1 k)), st.2 ||| (sGet st.1 k &&& eq))
    have hloop : ∀ step : Nat, i + step ≤ perm.len →
        let res := forRange (i : Int) ((i + step : Nat) : Int) (perm, (0 : UInt8)) swBody
        res.1.len = perm.len ∧ res.1.off = perm.off ∧ res.1.data.size = perm.data.size ∧
        res.2 = (if jU.toNat < i + step then sGet perm (jU.toNat : Int) else 0) ∧
        (∀ m : Nat, m < perm.len →
          sGet res.1 (m : Int) =
            if i ≤ m ∧ m < i + step ∧ m = jU.toNat then pi else sGet perm (m : Int)) := by
      intro step hstep
      induction step with
      | zero =>
        dsimp only
        rw [Nat.add_zero, forRange_empty (i : Int) (i : Int) _ _ (by omega)]
        exact ⟨rfl, rfl, rfl, by rw [if_neg (by omega)], fun m _ => by rw [if_neg (by omega)]⟩
      | succ r ih =>
        rcases ih (by omega) with ⟨hlen, hoff, hsz, hpj, hget⟩
        dsimp only
        rw [show ((i + (r + 1) : Nat) : Int) = ((i + r : Nat) : Int) + 1 by omega,
            forRange_succ (i : Int) ((i + r : Nat) : Int) _ _ (by omega)]
        dsimp only [swBody]
        have hm := sSet_meta (forRange (i : Int) ((i + r : Nat) : Int) (perm, (0 : UInt8)) swBody).1 ((i + r : Nat) : Int)
          (Spec.GoModel.SubtleExt.SelectU8 (Spec.GoModel.SubtleExt.EqMaskU8 (u8 ((i + r : Nat) : Int)) jU) pi
            (sGet (forRange (i : Int) ((i + r : Nat) : Int) (perm, (0 : UInt8)) swBody).1 ((i + r : Nat) : Int)))
        have hpjStep : ((forRange (i : Int) ((i + r : Nat) : Int) (perm, (0 : UInt8)) swBody).2 |||
            (sGet (forRange (i : Int) ((i + r : Nat) : Int) (perm, (0 : UInt8)) swBody).1 ((i + r : Nat) : Int) &&&
              Spec.GoModel.SubtleExt.EqMaskU8 (u8 ((i + r : Nat) : Int)) jU)) =
            if jU.toNat < i + (r + 1) then sGet perm (jU.toNat : Int) else 0 := by
          have hgr := hget (i + r) (by omega)
          rw [if_neg (by omega)] at hgr
          rw [eqMaskU8_eq, hpj, hgr]
          by_cases hir : i + r = jU.toNat
          · rw [if_pos ((hu8Nat jU (i + r) (by omega)).mpr hir), if_neg (by omega), if_pos (by omega), hir]
            have h0or : ∀ x : UInt8, (0 : UInt8) ||| (x &&& 255) = x := fun x => by
              apply UInt8.toBitVec_inj.mp; rw [UInt8.toBitVec_or, UInt8.toBitVec_and]
              change 0#8 ||| (x.toBitVec &&& BitVec.allOnes 8) = x.toBitVec
              rw [BitVec.and_allOnes, BitVec.zero_or]
            exact h0or _
          · rw [if_neg (mt (hu8Nat jU (i + r) (by omega)).mp hir)]
            have h0and : ∀ a b : UInt8, a ||| (b &&& 0) = a := fun a b => by
              apply UInt8.toBitVec_inj.mp; rw [UInt8.toBitVec_or, UInt8.toBitVec_and]
              change a.toBitVec ||| (b.toBitVec &&& 0#8) = a.toBitVec
              rw [BitVec.and_zero, BitVec.or_zero]
            rw [h0and]
            by_cases hlt : jU.toNat < i + r
            · rw [if_pos hlt, if_pos (by omega)]
            · rw [if_neg hlt, if_neg (by omega)]
        refine ⟨hm.1.trans hlen, hm.2.1.trans hoff, hm.2.2.trans hsz, hpjStep, ?_⟩
        intro m hmlt
        by_cases hmr : m = i + r
        · subst hmr
          rw [sGet_sSet_same' _ ((i + r : Nat) : Int) _ (by omega) (by rw [hlen]; omega) (by rw [hoff, hlen, hsz]; exact hpermB)]
          rw [eqMaskU8_eq, selectU8_eq, hget (i + r) hmlt]
          by_cases hir : i + r = jU.toNat
          · have h255 : (255 : UInt8) ≠ 0 := by decide
            rw [if_pos ((hu8Nat jU (i + r) (by omega)).mpr hir), if_neg h255, if_pos ⟨by omega, by omega, hir⟩]
          · rw [if_neg (mt (hu8Nat jU (i + r) (by omega)).mp hir), if_pos rfl, if_neg (by omega), if_neg (by omega)]
        · rw [sGet_sSet_other _ ((i + r : Nat) : Int) (m : Int) _ (by omega), hget m hmlt]
          by_cases hc : i ≤ m ∧ m < i + r ∧ m = jU.toNat
          · rw [if_pos hc, if_pos ⟨hc.1, by omega, hc.2.2⟩]
          · rw [if_neg hc, if_neg (by omega)]
    have hfin := hloop (perm.len - i) (by omega)
    have hlenEq : ((i + (perm.len - i) : Nat) : Int) = sLen perm := by
      unfold sLen; simp only [Int.ofNat_eq_coe]; omega
    rw [hlenEq] at hfin
    rcases hfin with ⟨hlen, hoff, hsz, hpj, hget⟩
    let pRes := forRange (i : Int) (sLen perm) (perm, (0 : UInt8)) swBody
    change (sSet pRes.1 (i : Int) pRes.2).len = perm.len ∧
      ∀ k : Nat, k < perm.len →
        sGet (sSet pRes.1 (i : Int) pRes.2) (k : Int) =
          Spec.ExpSigs.swapAt (fun idx => sGet perm (idx : Int)) i jU.toNat k
    have hmFinal := sSet_meta pRes.1 (i : Int) pRes.2
    refine ⟨hmFinal.1.trans hlen, ?_⟩
    intro k hk
    unfold Spec.ExpSigs.swapAt
    by_cases hki : k = i
    · subst hki
      rw [if_pos rfl, sGet_sSet_same' _ (k : Int) _ (by omega) (by rw [hlen]; omega) (by rw [hoff, hlen, hsz]; exact hpermB)]
      rw [hpj, if_pos (by omega)]
    · rw [if_neg hki, sGet_sSet_other _ (i : Int) (k : Int) _ (by omega), hget k hk]
      by_cases hkj : k = jU.toNat
      · rw [if_pos hkj, if_pos ⟨by omega, by omega, hkj⟩]
      · rw [if_neg hkj, if_neg (fun c => hkj c.2.2)]

#print axioms Spec.Refinement.ExpSigs.sdith_evalPoint_scatter_and_perm_refines

theorem sdith_params_layout_and_probabilisticCT_refines (p : Spec.ExpSigs.SDitHParam)
    (b : UInt8) (step : Nat) (x : UInt16) (T : Nat) (hstep : step < p.t) :
    let (spec, okId) := Spec.GoModel.SDitH.sdithParamSpecForID (UInt8.ofNat p.id)
    let (lay, okLay) := Spec.GoModel.SDitH.sdithComputeLayout spec
    let vSpec : Spec.GoModel.VoleITH.voleConfigSpec :=
      { deg := Int32.ofInt (p.secBytes * 8), words := Int32.ofInt (p.secBytes / 8),
        witnessBits := lay.witnessBits, numTrees := spec.numTrees,
        sumDepths := Int32.ofInt (p.secBytes * 8) }
    okId = true ∧
    Spec.GoModel.SDitH.validSDitHParamSpec spec = true ∧
    okLay = true ∧
    lay.m.toInt = p.m ∧ lay.blockLen.toInt = p.blockLen ∧
    lay.hMatBytes.toInt = p.hMatBytes ∧ lay.locBytes.toInt = p.locBytes ∧
    lay.witnessBytes.toInt = p.witnessBytes ∧ lay.witnessBits.toInt = p.witnessBits ∧
    lay.totalVoleBytes.toInt = p.totalVoleBytes ∧ lay.pkSize.toInt = p.pkSize ∧
    lay.skSize.toInt = p.skSize ∧ lay.sigSize.toInt = p.sigSize ∧
    Spec.GoModel.SDitH.sdithValidateKeySigLens spec lay.pkSize.toInt lay.skSize.toInt lay.sigSize.toInt = true ∧
    Spec.GoModel.SDitH.sdithVerifyBlockCoverage spec = ((p.n : Int), true) ∧
    (Spec.GoModel.VoleITH.voleComputeProofLayout vSpec).2 = true ∧
    (Spec.GoModel.VoleITH.voleComputeProofLayout vSpec).1.proofSize = lay.sigSize ∧
    ((Spec.GoModel.SubtleExt.IsNonZeroU8 b == 1) = Spec.ProbabilisticCT.sdithByteNonzero b.toNat) ∧
    Spec.ProbabilisticCT.countRange 256 Spec.ProbabilisticCT.sdithByteNonzero = 255 ∧
    255 * Spec.ProbabilisticCT.acceptWithin 256 255 T + 1 = 256 ^ (T + 1) ∧
    (let (mod, okM) := Spec.GoModel.SDitH.sdithShuffleModulus spec (step : Int)
     okM = true ∧
     mod.toNat = p.blockLen - step ∧
     Spec.GoModel.SDitH.barrettModU16 x mod = ((x.toNat % (p.blockLen - step) : Nat) : Int)) := by
  have hlay : let (spec, okId) := Spec.GoModel.SDitH.sdithParamSpecForID (UInt8.ofNat p.id)
      let (lay, okLay) := Spec.GoModel.SDitH.sdithComputeLayout spec
      let vSpec : Spec.GoModel.VoleITH.voleConfigSpec :=
        { deg := Int32.ofInt (p.secBytes * 8), words := Int32.ofInt (p.secBytes / 8),
          witnessBits := lay.witnessBits, numTrees := spec.numTrees,
          sumDepths := Int32.ofInt (p.secBytes * 8) }
      okId = true ∧
      Spec.GoModel.SDitH.validSDitHParamSpec spec = true ∧
      okLay = true ∧
      lay.m.toInt = p.m ∧ lay.blockLen.toInt = p.blockLen ∧
      lay.hMatBytes.toInt = p.hMatBytes ∧ lay.locBytes.toInt = p.locBytes ∧
      lay.witnessBytes.toInt = p.witnessBytes ∧ lay.witnessBits.toInt = p.witnessBits ∧
      lay.totalVoleBytes.toInt = p.totalVoleBytes ∧ lay.pkSize.toInt = p.pkSize ∧
      lay.skSize.toInt = p.skSize ∧ lay.sigSize.toInt = p.sigSize ∧
      Spec.GoModel.SDitH.sdithValidateKeySigLens spec lay.pkSize.toInt lay.skSize.toInt lay.sigSize.toInt = true ∧
      Spec.GoModel.SDitH.sdithVerifyBlockCoverage spec = ((p.n : Int), true) ∧
      (Spec.GoModel.VoleITH.voleComputeProofLayout vSpec).2 = true ∧
      (Spec.GoModel.VoleITH.voleComputeProofLayout vSpec).1.proofSize = lay.sigSize := by
    cases p <;> decide
  have hnz : (Spec.GoModel.SubtleExt.IsNonZeroU8 b == 1) = Spec.ProbabilisticCT.sdithByteNonzero b.toNat := by
    rw [isNonZeroU8_eq]
    unfold Spec.ProbabilisticCT.sdithByteNonzero
    by_cases hb0 : b = 0
    · subst hb0; decide
    · have hnat0 : b.toNat ≠ 0 := by
        intro h; apply hb0; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
      rw [if_neg hb0, if_neg hnat0]; decide
  have hpct := Spec.ProbabilisticCT.sdith_nonzero_byte_rejection_independent T
  have hshuf : let (spec, _) := Spec.GoModel.SDitH.sdithParamSpecForID (UInt8.ofNat p.id)
      let (mod, okM) := Spec.GoModel.SDitH.sdithShuffleModulus spec (step : Int)
      okM = true ∧
      mod.toNat = p.blockLen - step ∧
      Spec.GoModel.SDitH.barrettModU16 x mod = ((x.toNat % (p.blockLen - step) : Nat) : Int) := by
    have hspec : (Spec.GoModel.SDitH.sdithParamSpecForID (UInt8.ofNat p.id)).1.blockLen.toInt = (p.blockLen : Int) ∧
        (Spec.GoModel.SDitH.sdithParamSpecForID (UInt8.ofNat p.id)).1.t.toInt = (p.t : Int) ∧
        p.t < p.blockLen ∧ p.blockLen ≤ 240 := by
      cases p <;> decide
    rcases hspec with ⟨hbl, ht, htLt, hblLe⟩
    have hvalS : Spec.GoModel.SDitH.validSDitHParamSpec (Spec.GoModel.SDitH.sdithParamSpecForID (UInt8.ofNat p.id)).1 = true := hlay.2.1
    dsimp only
    unfold Spec.GoModel.SDitH.sdithShuffleModulus i32ToInt
    rw [hvalS, hbl, ht]
    have hnf : ((false || decide ((step : Int) < 0)) || decide ((p.t : Int) ≤ step)) = false := by
      cases h : ((false || decide ((step : Int) < 0)) || decide ((p.t : Int) ≤ step))
      · rfl
      · simp only [Bool.or_eq_true, Bool.false_eq_true, false_or, decide_eq_true_eq] at h; omega
    simp only [Bool.not_true, hnf, Bool.false_eq_true, ↓reduceIte]
    have hmodNat : (u16 ((p.blockLen : Int) - (step : Int))).toNat = p.blockLen - step := by
      unfold u16
      have heq : (p.blockLen : Int) - (step : Int) = ((p.blockLen - step : Nat) : Int) := by omega
      rw [heq]
      change (BitVec.ofInt 16 ((p.blockLen - step : Nat) : Int)).toNat = p.blockLen - step
      rw [BitVec.toNat_ofInt]
      have hm : ((p.blockLen - step : Nat) : Int) % ((2 ^ 16 : Nat) : Int) = ((p.blockLen - step : Nat) : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm]; rfl
    have hbar := (sdith_barrett_exact_all_moduli_refines x (u16 ((p.blockLen : Int) - (step : Int)))
      (by omega) (by omega)).2.2.2
    rw [hmodNat] at hbar
    exact ⟨trivial, hmodNat, hbar⟩
  rcases hlay with ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17⟩
  exact ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17,
    hnz, hpct.1, hpct.2.2.2, hshuf⟩

#print axioms Spec.Refinement.ExpSigs.sdith_params_layout_and_probabilisticCT_refines

end Spec.Refinement.ExpSigs
