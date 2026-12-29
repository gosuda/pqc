import Std.Tactic.BVDecide
import Spec.Scalar
import Spec.MLKEM
import Spec.MLDSA
import Spec.Keccak
import Spec.SLHDSA
import Spec.SubtleExt
import Spec.ProbabilisticCT
import Spec.GoModel.Runtime
import Spec.GoModel.SubtleExt
import Spec.GoModel.Kernels
import Spec.GoModel.Keccak
import Spec.GoModel.MLKEM
import Spec.GoModel.MLDSA
import Spec.GoModel.SLHDSA

set_option autoImplicit false

namespace Spec.Refinement.RootKEMSign

open Spec.GoModel.Runtime

-- =============================================================================
-- 0. Private Runtime / BitVec / Array / Slice / Loop Bridge Lemmas
-- =============================================================================

private theorem forall_fin_of_range_all (n : Nat) (p : Nat → Bool)
    (h : (List.range n).all p = true) (i : Fin n) : p i.val = true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

private theorem array_getD_eq {α : Type} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  unfold Array.getD
  rw [dif_pos h]
  rfl

private theorem getArr_ofNat {α : Type} [Inhabited α] (a : Array α) (i : Nat) :
    getArr a (i : Int) = a.getD i default := by
  unfold getArr
  have h : ¬ ((i : Int) < 0) := by omega
  rw [if_neg h]
  rfl

private theorem setArr_ofNat {α : Type} (a : Array α) (i : Nat) (v : α) :
    setArr a (i : Int) v = a.setIfInBounds i v := by
  unfold setArr
  have h : ¬ ((i : Int) < 0) := by omega
  rw [if_neg h]
  rfl

private theorem size_setArr {α : Type} (a : Array α) (i : Int) (v : α) :
    (setArr a i v).size = a.size := by
  unfold setArr
  split
  · rfl
  · exact Array.size_setIfInBounds a i.toNat v

private theorem getD_setIfInBounds_self {α : Type} (a : Array α) (i : Nat) (v d : α)
    (hi : i < a.size) :
    (a.setIfInBounds i v).getD i d = v := by
  have hs : i < (a.setIfInBounds i v).size := by
    rw [Array.size_setIfInBounds]; exact hi
  rw [array_getD_eq _ i d hs]
  exact Array.getElem_setIfInBounds_self a v hs

private theorem getD_setIfInBounds_ne {α : Type} (a : Array α) (i j : Nat) (v d : α)
    (hne : i ≠ j) :
    (a.setIfInBounds i v).getD j d = a.getD j d := by
  unfold Array.getD
  by_cases hj : j < a.size
  · have hs : j < (a.setIfInBounds i v).size := by
      rw [Array.size_setIfInBounds]; exact hj
    rw [dif_pos hs, dif_pos hj]
    exact Array.getElem_setIfInBounds_ne a v hs hne
  · have hs : ¬ (j < (a.setIfInBounds i v).size) := by
      rw [Array.size_setIfInBounds]; exact hj
    rw [dif_neg hs, dif_neg hj]

private theorem getArr_setArr_same {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < a.size) :
    getArr (setArr a (i : Int) v) (i : Int) = v := by
  rw [getArr_ofNat, setArr_ofNat]
  exact getD_setIfInBounds_self a i v default hi

private theorem getArr_setArr_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hne : i ≠ j) :
    getArr (setArr a (i : Int) v) (j : Int) = getArr a (j : Int) := by
  rw [getArr_ofNat, setArr_ofNat, getArr_ofNat]
  exact getD_setIfInBounds_ne a i j v default hne

private theorem vec_ext {α : Type} {n : Nat} {u v : Vector α n}
    (h : ∀ i : Nat, (hi : i < n) → u[i] = v[i]) : u = v := by
  cases u with
  | mk ua hua =>
    cases v with
    | mk va hva =>
      congr 1
      apply Array.ext
      · omega
      · intro i hi1 _
        exact h i (by omega)

private theorem vec_getElem_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (hi : i < n) :
    (Vector.ofFn f)[i] = f ⟨i, hi⟩ := by
  change (Array.ofFn f)[i]'(by rw [Array.size_ofFn]; exact hi) = f ⟨i, hi⟩
  exact Array.getElem_ofFn f i _

private theorem sSet_len {α : Type} (s : GoSlice α) (i : Int) (v : α) :
    (sSet s i v).len = s.len := by
  unfold sSet
  split
  · rfl
  · dsimp only
    split <;> rfl

private theorem sSet_off {α : Type} (s : GoSlice α) (i : Int) (v : α) :
    (sSet s i v).off = s.off := by
  unfold sSet
  split
  · rfl
  · dsimp only
    split <;> rfl

private theorem sSet_data_size {α : Type} (s : GoSlice α) (i : Int) (v : α) :
    (sSet s i v).data.size = s.data.size := by
  unfold sSet
  split
  · rfl
  · dsimp only
    split
    · exact Array.size_setIfInBounds s.data (s.off + i.toNat) v
    · rfl

private theorem int8_toBitVec_inj {a b : Int8} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a with
  | mk ua =>
    cases b with
    | mk ub =>
      congr 1
      exact UInt8.toBitVec_inj.mp h

private theorem int16_toBitVec_inj {a b : Int16} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a with
  | mk ua =>
    cases b with
    | mk ub =>
      congr 1
      exact UInt16.toBitVec_inj.mp h

private theorem int32_toBitVec_inj {a b : Int32} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a with
  | mk ua =>
    cases b with
    | mk ub =>
      congr 1
      exact UInt32.toBitVec_inj.mp h

private theorem int64_toBitVec_inj {a b : Int64} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a with
  | mk ua =>
    cases b with
    | mk ub =>
      congr 1
      exact UInt64.toBitVec_inj.mp h

private theorem shrU8_toBitVec (x : UInt8) (n : Nat) (hn : n < 8) :
    (shrU8 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU8
  have hnot : ¬ (n ≥ 8) := by omega
  rw [if_neg hnot, UInt8.toBitVec_shiftRight]
  have hm : ((UInt8.ofNat n).toBitVec % 8).toNat = n := by
    rw [BitVec.toNat_umod]
    change (n % 256) % 8 = n
    omega
  change x.toBitVec >>> ((UInt8.ofNat n).toBitVec % 8).toNat = x.toBitVec >>> n
  rw [hm]

private theorem shlU8_toBitVec (x : UInt8) (n : Nat) (hn : n < 8) :
    (shlU8 x n).toBitVec = x.toBitVec <<< n := by
  unfold shlU8
  have hnot : ¬ (n ≥ 8) := by omega
  rw [if_neg hnot, UInt8.toBitVec_shiftLeft]
  have hm : ((UInt8.ofNat n).toBitVec % 8).toNat = n := by
    rw [BitVec.toNat_umod]
    change (n % 256) % 8 = n
    omega
  change x.toBitVec <<< ((UInt8.ofNat n).toBitVec % 8).toNat = x.toBitVec <<< n
  rw [hm]

private theorem shrU16_toBitVec (x : UInt16) (n : Nat) (hn : n < 16) :
    (shrU16 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU16
  have hnot : ¬ (n ≥ 16) := by omega
  rw [if_neg hnot, UInt16.toBitVec_shiftRight]
  have hm : ((UInt16.ofNat n).toBitVec % 16).toNat = n := by
    rw [BitVec.toNat_umod]
    change (n % 65536) % 16 = n
    omega
  change x.toBitVec >>> ((UInt16.ofNat n).toBitVec % 16).toNat = x.toBitVec >>> n
  rw [hm]

private theorem shlU16_toBitVec (x : UInt16) (n : Nat) (hn : n < 16) :
    (shlU16 x n).toBitVec = x.toBitVec <<< n := by
  unfold shlU16
  have hnot : ¬ (n ≥ 16) := by omega
  rw [if_neg hnot, UInt16.toBitVec_shiftLeft]
  have hm : ((UInt16.ofNat n).toBitVec % 16).toNat = n := by
    rw [BitVec.toNat_umod]
    change (n % 65536) % 16 = n
    omega
  change x.toBitVec <<< ((UInt16.ofNat n).toBitVec % 16).toNat = x.toBitVec <<< n
  rw [hm]

private theorem shrU32_toBitVec (x : UInt32) (n : Nat) (hn : n < 32) :
    (shrU32 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU32
  have hnot : ¬ (n ≥ 32) := by omega
  rw [if_neg hnot, UInt32.toBitVec_shiftRight]
  have hm : ((UInt32.ofNat n).toBitVec % 32).toNat = n := by
    rw [BitVec.toNat_umod]
    change (n % 4294967296) % 32 = n
    omega
  change x.toBitVec >>> ((UInt32.ofNat n).toBitVec % 32).toNat = x.toBitVec >>> n
  rw [hm]

private theorem shlU32_toBitVec (x : UInt32) (n : Nat) (hn : n < 32) :
    (shlU32 x n).toBitVec = x.toBitVec <<< n := by
  unfold shlU32
  have hnot : ¬ (n ≥ 32) := by omega
  rw [if_neg hnot, UInt32.toBitVec_shiftLeft]
  have hm : ((UInt32.ofNat n).toBitVec % 32).toNat = n := by
    rw [BitVec.toNat_umod]
    change (n % 4294967296) % 32 = n
    omega
  change x.toBitVec <<< ((UInt32.ofNat n).toBitVec % 32).toNat = x.toBitVec <<< n
  rw [hm]

private theorem shrU64_toBitVec (x : UInt64) (n : Nat) (hn : n < 64) :
    (shrU64 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU64
  have hnot : ¬ (n ≥ 64) := by omega
  rw [if_neg hnot, UInt64.toBitVec_shiftRight]
  have hm : ((UInt64.ofNat n).toBitVec % 64).toNat = n := by
    rw [BitVec.toNat_umod]
    change (n % 18446744073709551616) % 64 = n
    omega
  change x.toBitVec >>> ((UInt64.ofNat n).toBitVec % 64).toNat = x.toBitVec >>> n
  rw [hm]

private theorem shlU64_toBitVec (x : UInt64) (n : Nat) (hn : n < 64) :
    (shlU64 x n).toBitVec = x.toBitVec <<< n := by
  unfold shlU64
  have hnot : ¬ (n ≥ 64) := by omega
  rw [if_neg hnot, UInt64.toBitVec_shiftLeft]
  have hm : ((UInt64.ofNat n).toBitVec % 64).toNat = n := by
    rw [BitVec.toNat_umod]
    change (n % 18446744073709551616) % 64 = n
    omega
  change x.toBitVec <<< ((UInt64.ofNat n).toBitVec % 64).toNat = x.toBitVec <<< n
  rw [hm]

private theorem sarI32_toBitVec (x : Int32) (n : Nat) (hn : n < 32) :
    (sarI32 x n).toBitVec = x.toBitVec.sshiftRight n := by
  unfold sarI32
  have hnot : ¬ (n ≥ 32) := by omega
  rw [if_neg hnot]
  rfl

private theorem sarI64_toBitVec (x : Int64) (n : Nat) (hn : n < 64) :
    (sarI64 x n).toBitVec = x.toBitVec.sshiftRight n := by
  unfold sarI64
  have hnot : ¬ (n ≥ 64) := by omega
  rw [if_neg hnot]
  rfl

private theorem shlI64_toBitVec (x : Int64) (n : Nat) (hn : n < 64) :
    (shlI64 x n).toBitVec = x.toBitVec <<< n := by
  unfold shlI64
  exact shlU64_toBitVec x.toUInt64 n hn

private theorem u8ToU16_toBitVec (x : UInt8) : (u8ToU16 x).toBitVec = x.toBitVec.zeroExtend 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toNat = x.toNat % 65536
  have hx : x.toNat < 256 := x.toBitVec.isLt
  omega

private theorem u8ToU32_toBitVec (x : UInt8) : (u8ToU32 x).toBitVec = x.toBitVec.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toNat = x.toNat % 4294967296
  have hx : x.toNat < 256 := x.toBitVec.isLt
  omega

private theorem u8ToU64_toBitVec (x : UInt8) : (u8ToU64 x).toBitVec = x.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toNat = x.toNat % 18446744073709551616
  have hx : x.toNat < 256 := x.toBitVec.isLt
  omega

private theorem u16ToU32_toBitVec (x : UInt16) : (u16ToU32 x).toBitVec = x.toBitVec.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toNat = x.toNat % 4294967296
  have hx : x.toNat < 65536 := x.toBitVec.isLt
  omega

private theorem u16ToU64_toBitVec (x : UInt16) : (u16ToU64 x).toBitVec = x.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toNat = x.toNat % 18446744073709551616
  have hx : x.toNat < 65536 := x.toBitVec.isLt
  omega

private theorem u32ToU64_toBitVec (x : UInt32) : (u32ToU64 x).toBitVec = x.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toNat = x.toNat % 18446744073709551616
  have hx : x.toNat < 4294967296 := x.toBitVec.isLt
  omega

private theorem u16ToU8_toBitVec (x : UInt16) : (u16ToU8 x).toBitVec = x.toBitVec.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  rfl

private theorem u32ToU8_toBitVec (x : UInt32) : (u32ToU8 x).toBitVec = x.toBitVec.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  rfl

private theorem u32ToU16_toBitVec (x : UInt32) : (u32ToU16 x).toBitVec = x.toBitVec.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  rfl

private theorem u64ToU8_toBitVec (x : UInt64) : (u64ToU8 x).toBitVec = x.toBitVec.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  rfl

private theorem u64ToU16_toBitVec (x : UInt64) : (u64ToU16 x).toBitVec = x.toBitVec.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  rfl

private theorem u64ToU32_toBitVec (x : UInt64) : (u64ToU32 x).toBitVec = x.toBitVec.truncate 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  rfl

private theorem i16ToI32_toBitVec (x : Int16) :
    (i32 (i16ToInt x)).toBitVec = x.toBitVec.signExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 32 x.toBitVec.toInt).toNat = (x.toBitVec.signExtend 32).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have hx : x.toBitVec.toNat < 65536 := x.toBitVec.isLt
  split
  · have hmsb : x.toBitVec.msb = false := by
      rw [BitVec.msb_eq_decide]
      change decide (32768 ≤ x.toBitVec.toNat) = false
      exact decide_eq_false (by omega)
    rw [hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  · have hmsb : x.toBitVec.msb = true := by
      rw [BitVec.msb_eq_decide]
      change decide (32768 ≤ x.toBitVec.toNat) = true
      exact decide_eq_true (by omega)
    rw [hmsb]
    simp only [↓reduceIte]
    omega

private theorem i32ToI64_toBitVec (x : Int32) :
    (i64 (i32ToInt x)).toBitVec = x.toBitVec.signExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 64 x.toBitVec.toInt).toNat = (x.toBitVec.signExtend 64).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_signExtend, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have hx : x.toBitVec.toNat < 4294967296 := x.toBitVec.isLt
  split
  · have hmsb : x.toBitVec.msb = false := by
      rw [BitVec.msb_eq_decide]
      change decide (2147483648 ≤ x.toBitVec.toNat) = false
      exact decide_eq_false (by omega)
    rw [hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  · have hmsb : x.toBitVec.msb = true := by
      rw [BitVec.msb_eq_decide]
      change decide (2147483648 ≤ x.toBitVec.toNat) = true
      exact decide_eq_true (by omega)
    rw [hmsb]
    simp only [↓reduceIte]
    omega

private theorem i32ToI16_toBitVec (x : Int32) :
    (i16 (i32ToInt x)).toBitVec = x.toBitVec.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 16 x.toBitVec.toInt).toNat = (x.toBitVec.setWidth 16).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have hx : x.toBitVec.toNat < 4294967296 := x.toBitVec.isLt
  split <;> omega

private theorem i32ToU16_toBitVec (x : Int32) :
    (u16 (i32ToInt x)).toBitVec = x.toBitVec.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 16 x.toBitVec.toInt).toNat = (x.toBitVec.setWidth 16).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have hx : x.toBitVec.toNat < 4294967296 := x.toBitVec.isLt
  split <;> omega

private theorem i64ToI32_toBitVec (x : Int64) :
    (i32 (i64ToInt x)).toBitVec = x.toBitVec.truncate 32 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 32 x.toBitVec.toInt).toNat = (x.toBitVec.setWidth 32).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have hx : x.toBitVec.toNat < 18446744073709551616 := x.toBitVec.isLt
  split <;> omega

private theorem i64ToU32_toBitVec (x : Int64) :
    (u32 (i64ToInt x)).toBitVec = x.toBitVec.truncate 32 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 32 x.toBitVec.toInt).toNat = (x.toBitVec.setWidth 32).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have hx : x.toBitVec.toNat < 18446744073709551616 := x.toBitVec.isLt
  split <;> omega

private theorem u32ToI64_toBitVec (x : UInt32) :
    (i64 (u32ToInt x)).toBitVec = x.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 64 (x.toBitVec.toNat : Int)).toNat = (x.toBitVec.setWidth 64).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  have hx : x.toBitVec.toNat < 4294967296 := x.toBitVec.isLt
  omega

private theorem u8ToI64_toBitVec (x : UInt8) :
    (i64 (u8ToInt x)).toBitVec = x.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 64 (x.toBitVec.toNat : Int)).toNat = (x.toBitVec.setWidth 64).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  have hx : x.toBitVec.toNat < 256 := x.toBitVec.isLt
  omega

private theorem i64_add_toBitVec (a b : Int64) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem i64_sub_toBitVec (a b : Int64) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem i64_mul_toBitVec (a b : Int64) : (a * b).toBitVec = a.toBitVec * b.toBitVec := rfl
private theorem i64_and_toBitVec (a b : Int64) : (a &&& b).toBitVec = a.toBitVec &&& b.toBitVec := rfl
private theorem i64_or_toBitVec (a b : Int64) : (a ||| b).toBitVec = a.toBitVec ||| b.toBitVec := rfl
private theorem i64_xor_toBitVec (a b : Int64) : (a ^^^ b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl
private theorem i64_neg_toBitVec (a : Int64) : (-a).toBitVec = -a.toBitVec := rfl
private theorem i64_ofNat_toBitVec (n : Nat) : (OfNat.ofNat n : Int64).toBitVec = BitVec.ofNat 64 n := rfl
private theorem i64ToU64_toBitVec (a : Int64) : (i64ToU64 a).toBitVec = a.toBitVec := rfl

private theorem u32_add_toBitVec (a b : UInt32) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl

private theorem int_bmod_eq_self (x : Int) (m : Nat) (_hm : 0 < m)
    (hlo : -((m / 2 : Nat) : Int) ≤ x) (hhi : x < (((m + 1) / 2 : Nat) : Int)) :
    Int.bmod x m = x := by
  unfold Int.bmod
  have hmod : x % (m : Int) = if 0 ≤ x then x else x + (m : Int) := by
    by_cases hx : 0 ≤ x
    · rw [if_pos hx]; exact Int.emod_eq_of_lt hx (by omega)
    · rw [if_neg hx]
      calc x % (m : Int)
        _ = ((x + (m : Int)) + (m : Int) * (-1)) % (m : Int) := by congr 1; omega
        _ = (x + (m : Int)) % (m : Int) := Int.add_mul_emod_self_left _ _ _
        _ = x + (m : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  dsimp only
  split <;> split <;> omega

private theorem bv16_toInt_signExtend_32 (x : BitVec 16) :
    (x.signExtend 32).toInt = x.toInt := by
  rw [BitVec.toInt_signExtend, show min 32 16 = 16 from rfl]
  rw [BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  split
  · exact int_bmod_eq_self (x.toNat : Int) (2 ^ 16) (by decide) (by omega) (by omega)
  · unfold Int.bmod
    have hmod : (x.toNat : Int) % (2 ^ 16 : Nat) = (x.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    dsimp only
    split <;> omega

private theorem bv32_toInt_signExtend_64 (x : BitVec 32) :
    (x.signExtend 64).toInt = x.toInt := by
  rw [BitVec.toInt_signExtend, show min 64 32 = 32 from rfl]
  rw [BitVec.toInt_eq_toNat_cond]
  have hx := x.isLt
  split
  · exact int_bmod_eq_self (x.toNat : Int) (2 ^ 32) (by decide) (by omega) (by omega)
  · unfold Int.bmod
    have hmod : (x.toNat : Int) % (2 ^ 32 : Nat) = (x.toNat : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    dsimp only
    split <;> omega

private theorem rotl64_eq_spec (x : UInt64) (k : Nat) (hk0 : 0 < k) (hk : k < 64) :
    (Spec.GoModel.Runtime.rotl64 x (k : Int)).toBitVec = Spec.rotl64 x.toBitVec k := by
  unfold Spec.GoModel.Runtime.rotl64 Spec.rotl64
  have hmod : ((k : Int) % (64 : Int)).toNat = k := by omega
  dsimp only
  rw [hmod]
  have hne : k ≠ 0 := by omega
  rw [if_neg hne]
  rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
  have hm1 : ((UInt64.ofNat k).toBitVec % 64).toNat = k := by
    rw [BitVec.toNat_umod]
    change (k % 18446744073709551616) % 64 = k
    omega
  have hm2 : ((UInt64.ofNat (64 - k)).toBitVec % 64).toNat = 64 - k := by
    rw [BitVec.toNat_umod]
    change ((64 - k) % 18446744073709551616) % 64 = 64 - k
    omega
  change (x.toBitVec <<< ((UInt64.ofNat k).toBitVec % 64).toNat) |||
         (x.toBitVec >>> ((UInt64.ofNat (64 - k)).toBitVec % 64).toNat) =
         BitVec.rotateLeft x.toBitVec k
  rw [hm1, hm2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_rotateLeft]
  have hkm : k % 64 = k := Nat.mod_eq_of_lt hk
  rw [hkm]
  by_cases hik : i < k
  · simp [hi, hik]
  · have hge : 64 ≤ 64 - k + i := by omega
    have hfalse : x.toBitVec.getLsbD (64 - k + i) = false := BitVec.getLsbD_ge x.toBitVec _ hge
    simp [hi, hik, hfalse]

-- =============================================================================
-- 1. SubtleExt Refinement (Spec.GoModel.SubtleExt vs Spec.SubtleExt)
-- =============================================================================

theorem subtleExt_selectMaskU8_refines (cond : UInt8) :
    Spec.GoModel.SubtleExt.SelectMaskU8 cond = Spec.SubtleExt.ctMaskU8 cond := by
  unfold Spec.GoModel.SubtleExt.SelectMaskU8 Spec.SubtleExt.ctMaskU8
  apply UInt8.toBitVec_inj.mp
  by_cases hc : cond = 0
  · subst hc
    decide
  · rw [if_neg hc]
    have hbv : cond.toBitVec ≠ 0#8 := fun h => hc (UInt8.toBitVec_inj.mp h)
    dsimp only
    change (0#8 - (shrU8 (cond ||| ((bitNotU8 cond) + (1 : UInt8))) 7).toBitVec) = 0xFF#8
    rw [shrU8_toBitVec _ 7 (by decide)]
    change (0#8 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#8)) >>> 7)) = 0xFF#8
    bv_decide

#print axioms subtleExt_selectMaskU8_refines

theorem subtleExt_selectMaskU16_refines (cond : UInt16) :
    Spec.GoModel.SubtleExt.SelectMaskU16 cond = Spec.SubtleExt.ctMaskU16 cond := by
  unfold Spec.GoModel.SubtleExt.SelectMaskU16 Spec.SubtleExt.ctMaskU16
  apply UInt16.toBitVec_inj.mp
  by_cases hc : cond = 0
  · subst hc
    decide
  · rw [if_neg hc]
    have hbv : cond.toBitVec ≠ 0#16 := fun h => hc (UInt16.toBitVec_inj.mp h)
    dsimp only
    change (0#16 - (shrU16 (cond ||| ((bitNotU16 cond) + (1 : UInt16))) 15).toBitVec) = 0xFFFF#16
    rw [shrU16_toBitVec _ 15 (by decide)]
    change (0#16 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#16)) >>> 15)) = 0xFFFF#16
    bv_decide

#print axioms subtleExt_selectMaskU16_refines

theorem subtleExt_selectMaskU32_refines (cond : UInt32) :
    Spec.GoModel.SubtleExt.SelectMaskU32 cond = Spec.SubtleExt.ctMaskU32 cond := by
  unfold Spec.GoModel.SubtleExt.SelectMaskU32 Spec.SubtleExt.ctMaskU32
  apply UInt32.toBitVec_inj.mp
  by_cases hc : cond = 0
  · subst hc
    decide
  · rw [if_neg hc]
    have hbv : cond.toBitVec ≠ 0#32 := fun h => hc (UInt32.toBitVec_inj.mp h)
    dsimp only
    change (0#32 - (shrU32 (cond ||| ((bitNotU32 cond) + (1 : UInt32))) 31).toBitVec) = 0xFFFFFFFF#32
    rw [shrU32_toBitVec _ 31 (by decide)]
    change (0#32 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#32)) >>> 31)) = 0xFFFFFFFF#32
    bv_decide

#print axioms subtleExt_selectMaskU32_refines

theorem subtleExt_selectU8_refines (cond a b : UInt8) :
    Spec.GoModel.SubtleExt.SelectU8 cond a b = Spec.SubtleExt.ctSelectU8 cond a b := by
  unfold Spec.GoModel.SubtleExt.SelectU8 Spec.SubtleExt.ctSelectU8
  apply UInt8.toBitVec_inj.mp
  dsimp only
  change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&&
    (0#8 - (shrU8 (cond ||| ((bitNotU8 cond) + (1 : UInt8))) 7).toBitVec)) = _
  rw [shrU8_toBitVec _ 7 (by decide)]
  by_cases hc : cond = 0
  · subst hc
    rw [if_pos rfl]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#8 - ((0#8 ||| (~~~0#8 + 1#8)) >>> 7))) = b.toBitVec
    bv_decide
  · rw [if_neg hc]
    have hbv : cond.toBitVec ≠ 0#8 := fun h => hc (UInt8.toBitVec_inj.mp h)
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#8 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#8)) >>> 7))) = a.toBitVec
    bv_decide

#print axioms subtleExt_selectU8_refines

theorem subtleExt_selectU16_refines (cond a b : UInt16) :
    Spec.GoModel.SubtleExt.SelectU16 cond a b = Spec.SubtleExt.ctSelectU16 cond a b := by
  unfold Spec.GoModel.SubtleExt.SelectU16 Spec.SubtleExt.ctSelectU16
  apply UInt16.toBitVec_inj.mp
  dsimp only
  change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&&
    (0#16 - (shrU16 (cond ||| ((bitNotU16 cond) + (1 : UInt16))) 15).toBitVec)) = _
  rw [shrU16_toBitVec _ 15 (by decide)]
  by_cases hc : cond = 0
  · subst hc
    rw [if_pos rfl]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#16 - ((0#16 ||| (~~~0#16 + 1#16)) >>> 15))) = b.toBitVec
    bv_decide
  · rw [if_neg hc]
    have hbv : cond.toBitVec ≠ 0#16 := fun h => hc (UInt16.toBitVec_inj.mp h)
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#16 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#16)) >>> 15))) = a.toBitVec
    bv_decide

#print axioms subtleExt_selectU16_refines

theorem subtleExt_selectI16_refines (cond : UInt16) (a b : Int16) :
    Spec.GoModel.SubtleExt.SelectI16 cond a b = Spec.SubtleExt.ctSelectI16 cond a b := by
  unfold Spec.GoModel.SubtleExt.SelectI16 Spec.SubtleExt.ctSelectI16
  apply int16_toBitVec_inj
  dsimp only
  change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&&
    (0#16 - (shrU16 (cond ||| ((bitNotU16 cond) + (1 : UInt16))) 15).toBitVec)) = _
  rw [shrU16_toBitVec _ 15 (by decide)]
  by_cases hc : cond = 0
  · subst hc
    rw [if_pos rfl]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#16 - ((0#16 ||| (~~~0#16 + 1#16)) >>> 15))) = b.toBitVec
    bv_decide
  · rw [if_neg hc]
    have hbv : cond.toBitVec ≠ 0#16 := fun h => hc (UInt16.toBitVec_inj.mp h)
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#16 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#16)) >>> 15))) = a.toBitVec
    bv_decide

#print axioms subtleExt_selectI16_refines

theorem subtleExt_selectI32_refines (cond : UInt32) (a b : Int32) :
    Spec.GoModel.SubtleExt.SelectI32 cond a b = Spec.SubtleExt.ctSelectI32 cond a b := by
  unfold Spec.GoModel.SubtleExt.SelectI32 Spec.SubtleExt.ctSelectI32
  apply int32_toBitVec_inj
  dsimp only
  change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&&
    (0#32 - (shrU32 (cond ||| ((bitNotU32 cond) + (1 : UInt32))) 31).toBitVec)) = _
  rw [shrU32_toBitVec _ 31 (by decide)]
  by_cases hc : cond = 0
  · subst hc
    rw [if_pos rfl]
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#32 - ((0#32 ||| (~~~0#32 + 1#32)) >>> 31))) = b.toBitVec
    bv_decide
  · rw [if_neg hc]
    have hbv : cond.toBitVec ≠ 0#32 := fun h => hc (UInt32.toBitVec_inj.mp h)
    change b.toBitVec ^^^ ((a.toBitVec ^^^ b.toBitVec) &&& (0#32 - ((cond.toBitVec ||| (~~~cond.toBitVec + 1#32)) >>> 31))) = a.toBitVec
    bv_decide

#print axioms subtleExt_selectI32_refines

theorem subtleExt_eqMaskU8_refines (a b : UInt8) :
    Spec.GoModel.SubtleExt.EqMaskU8 a b = Spec.SubtleExt.ctEqMaskU8 a b := by
  unfold Spec.GoModel.SubtleExt.EqMaskU8 Spec.SubtleExt.ctEqMaskU8
  apply UInt8.toBitVec_inj.mp
  dsimp only
  change (0#8 - (1#8 ^^^ (shrU8 ((a ^^^ b) ||| ((bitNotU8 (a ^^^ b)) + (1 : UInt8))) 7).toBitVec)) = _
  rw [shrU8_toBitVec _ 7 (by decide)]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    change (0#8 - (1#8 ^^^ (((a.toBitVec ^^^ a.toBitVec) ||| (~~~(a.toBitVec ^^^ a.toBitVec) + 1#8)) >>> 7))) = 0xFF#8
    bv_decide
  · rw [if_neg h]
    have hbv : a.toBitVec ≠ b.toBitVec := fun heq => h (UInt8.toBitVec_inj.mp heq)
    change (0#8 - (1#8 ^^^ (((a.toBitVec ^^^ b.toBitVec) ||| (~~~(a.toBitVec ^^^ b.toBitVec) + 1#8)) >>> 7))) = 0#8
    bv_decide

#print axioms subtleExt_eqMaskU8_refines

theorem subtleExt_eqMaskU16_refines (a b : UInt16) :
    Spec.GoModel.SubtleExt.EqMaskU16 a b = Spec.SubtleExt.ctEqMaskU16 a b := by
  unfold Spec.GoModel.SubtleExt.EqMaskU16 Spec.SubtleExt.ctEqMaskU16
  apply UInt16.toBitVec_inj.mp
  dsimp only
  change (0#16 - (1#16 ^^^ (shrU16 ((a ^^^ b) ||| ((bitNotU16 (a ^^^ b)) + (1 : UInt16))) 15).toBitVec)) = _
  rw [shrU16_toBitVec _ 15 (by decide)]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    change (0#16 - (1#16 ^^^ (((a.toBitVec ^^^ a.toBitVec) ||| (~~~(a.toBitVec ^^^ a.toBitVec) + 1#16)) >>> 15))) = 0xFFFF#16
    bv_decide
  · rw [if_neg h]
    have hbv : a.toBitVec ≠ b.toBitVec := fun heq => h (UInt16.toBitVec_inj.mp heq)
    change (0#16 - (1#16 ^^^ (((a.toBitVec ^^^ b.toBitVec) ||| (~~~(a.toBitVec ^^^ b.toBitVec) + 1#16)) >>> 15))) = 0#16
    bv_decide

#print axioms subtleExt_eqMaskU16_refines

theorem subtleExt_isZeroU8_refines (v : UInt8) :
    Spec.GoModel.SubtleExt.IsZeroU8 v = Spec.SubtleExt.ctIsZeroU8 v := by
  unfold Spec.GoModel.SubtleExt.IsZeroU8 Spec.SubtleExt.ctIsZeroU8
  apply UInt8.toBitVec_inj.mp
  dsimp only
  change (1#8 ^^^ (shrU8 (v ||| ((bitNotU8 v) + (1 : UInt8))) 7).toBitVec) = _
  rw [shrU8_toBitVec _ 7 (by decide)]
  by_cases h : v = 0
  · subst h
    rw [if_pos rfl]
    decide
  · rw [if_neg h]
    have hbv : v.toBitVec ≠ 0#8 := fun heq => h (UInt8.toBitVec_inj.mp heq)
    change (1#8 ^^^ ((v.toBitVec ||| (~~~v.toBitVec + 1#8)) >>> 7)) = 0#8
    bv_decide

#print axioms subtleExt_isZeroU8_refines

theorem subtleExt_isNonZeroU8_refines (v : UInt8) :
    Spec.GoModel.SubtleExt.IsNonZeroU8 v = Spec.SubtleExt.ctIsNonZeroU8 v := by
  unfold Spec.GoModel.SubtleExt.IsNonZeroU8 Spec.SubtleExt.ctIsNonZeroU8
  apply UInt8.toBitVec_inj.mp
  rw [shrU8_toBitVec _ 7 (by decide)]
  by_cases h : v = 0
  · subst h
    rw [if_pos rfl]
    decide
  · rw [if_neg h]
    have hbv : v.toBitVec ≠ 0#8 := fun heq => h (UInt8.toBitVec_inj.mp heq)
    change ((v.toBitVec ||| (~~~v.toBitVec + 1#8)) >>> 7) = 1#8
    bv_decide

#print axioms subtleExt_isNonZeroU8_refines

theorem subtleExt_isNonZeroU32_refines (v : UInt32) :
    Spec.GoModel.SubtleExt.IsNonZeroU32 v = Spec.SubtleExt.ctIsNonZeroU32 v := by
  unfold Spec.GoModel.SubtleExt.IsNonZeroU32 Spec.SubtleExt.ctIsNonZeroU32
  apply UInt8.toBitVec_inj.mp
  rw [u32ToU8_toBitVec, shrU32_toBitVec _ 31 (by decide)]
  by_cases h : v = 0
  · subst h
    rw [if_pos rfl]
    decide
  · rw [if_neg h]
    have hbv : v.toBitVec ≠ 0#32 := fun heq => h (UInt32.toBitVec_inj.mp heq)
    change (((v.toBitVec ||| (~~~v.toBitVec + 1#32)) >>> 31).truncate 8) = 1#8
    bv_decide

#print axioms subtleExt_isNonZeroU32_refines

theorem subtleExt_isNonZeroU64_refines (v : UInt64) :
    Spec.GoModel.SubtleExt.IsNonZeroU64 v = Spec.SubtleExt.ctIsNonZeroU64 v := by
  unfold Spec.GoModel.SubtleExt.IsNonZeroU64 Spec.SubtleExt.ctIsNonZeroU64
  apply UInt8.toBitVec_inj.mp
  rw [u64ToU8_toBitVec, shrU64_toBitVec _ 63 (by decide)]
  by_cases h : v = 0
  · subst h
    rw [if_pos rfl]
    decide
  · rw [if_neg h]
    have hbv : v.toBitVec ≠ 0#64 := fun heq => h (UInt64.toBitVec_inj.mp heq)
    change (((v.toBitVec ||| (~~~v.toBitVec + 1#64)) >>> 63).truncate 8) = 1#8
    bv_decide

#print axioms subtleExt_isNonZeroU64_refines

theorem subtleExt_toI8_toI16_refines (u8v : UInt8) (u16v : UInt16) :
    Spec.GoModel.SubtleExt.ToI8 u8v = Spec.SubtleExt.ctToI8 u8v ∧
    Spec.GoModel.SubtleExt.ToI16 u16v = Spec.SubtleExt.ctToI16 u16v := by
  constructor
  · unfold Spec.GoModel.SubtleExt.ToI8 Spec.SubtleExt.ctToI8
    apply int8_toBitVec_inj
    dsimp only
    change (((u8v.toBitVec &&& 127#8) - (shrU8 (u8v &&& 128) 1).toBitVec) -
      (shrU8 (u8v &&& 128) 1).toBitVec) = u8v.toBitVec
    rw [shrU8_toBitVec _ 1 (by decide)]
    change (((u8v.toBitVec &&& 127#8) - ((u8v.toBitVec &&& 128#8) >>> 1)) -
      ((u8v.toBitVec &&& 128#8) >>> 1)) = u8v.toBitVec
    bv_decide
  · unfold Spec.GoModel.SubtleExt.ToI16 Spec.SubtleExt.ctToI16
    apply int16_toBitVec_inj
    dsimp only
    change (((u16v.toBitVec &&& 32767#16) - (shrU16 (u16v &&& 32768) 1).toBitVec) -
      (shrU16 (u16v &&& 32768) 1).toBitVec) = u16v.toBitVec
    rw [shrU16_toBitVec _ 1 (by decide)]
    change (((u16v.toBitVec &&& 32767#16) - ((u16v.toBitVec &&& 32768#16) >>> 1)) -
      ((u16v.toBitVec &&& 32768#16) >>> 1)) = u16v.toBitVec
    bv_decide

#print axioms subtleExt_toI8_toI16_refines

private theorem u8_or_xor_eq_zero_iff (d x y : UInt8) :
    (d ||| (x ^^^ y)) = 0 ↔ d = 0 ∧ x = y := by
  constructor
  · intro h
    have hbv : (d.toBitVec ||| (x.toBitVec ^^^ y.toBitVec)) = 0#8 := congrArg UInt8.toBitVec h
    have hd : d.toBitVec = 0#8 := by bv_decide
    have hxy : x.toBitVec = y.toBitVec := by bv_decide
    exact ⟨UInt8.toBitVec_inj.mp hd, UInt8.toBitVec_inj.mp hxy⟩
  · intro ⟨hd, hxy⟩
    subst hd; subst hxy
    apply UInt8.toBitVec_inj.mp
    change (0#8 ||| (x.toBitVec ^^^ x.toBitVec)) = 0#8
    bv_decide

private theorem forRange_or_xor_zero_iff (f g : Int → UInt8) :
    ∀ (n : Nat) (acc : UInt8),
      forRange (0 : Int) (n : Int) acc (fun i d => d ||| (f i ^^^ g i)) = 0 ↔
        acc = 0 ∧ ∀ i : Nat, i < n → f (i : Int) = g (i : Int)
  | 0, acc => by
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 acc _ (by omega)]
    exact ⟨fun h => ⟨h, fun _ hi => by omega⟩, fun h => h.1⟩
  | n + 1, acc => by
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) acc _ (by omega)]
    rw [u8_or_xor_eq_zero_iff, forRange_or_xor_zero_iff f g n acc]
    constructor
    · intro ⟨⟨hacc, hall⟩, hlast⟩
      refine ⟨hacc, ?_⟩
      intro i hi
      by_cases hin : i = n
      · subst hin; exact hlast
      · exact hall i (by omega)
    · intro ⟨hacc, hall⟩
      exact ⟨⟨hacc, fun i hi => hall i (by omega)⟩, hall n (by omega)⟩

private theorem u8_or_eq_zero_iff (d x : UInt8) :
    (d ||| x) = 0 ↔ d = 0 ∧ x = 0 := by
  constructor
  · intro h
    have hbv : (d.toBitVec ||| x.toBitVec) = 0#8 := congrArg UInt8.toBitVec h
    have hd : d.toBitVec = 0#8 := by bv_decide
    have hx : x.toBitVec = 0#8 := by bv_decide
    exact ⟨UInt8.toBitVec_inj.mp hd, UInt8.toBitVec_inj.mp hx⟩
  · intro ⟨hd, hx⟩
    subst hd; subst hx
    rfl

private theorem forRange_or_zero_iff (f : Int → UInt8) :
    ∀ (n : Nat) (acc : UInt8),
      forRange (0 : Int) (n : Int) acc (fun i d => d ||| f i) = 0 ↔
        acc = 0 ∧ ∀ i : Nat, i < n → f (i : Int) = 0
  | 0, acc => by
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 acc _ (by omega)]
    exact ⟨fun h => ⟨h, fun _ hi => by omega⟩, fun h => h.1⟩
  | n + 1, acc => by
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) acc _ (by omega)]
    rw [u8_or_eq_zero_iff, forRange_or_zero_iff f n acc]
    constructor
    · intro ⟨⟨hacc, hall⟩, hlast⟩
      refine ⟨hacc, ?_⟩
      intro i hi
      by_cases hin : i = n
      · subst hin; exact hlast
      · exact hall i (by omega)
    · intro ⟨hacc, hall⟩
      exact ⟨⟨hacc, fun i hi => hall i (by omega)⟩, hall n (by omega)⟩

theorem subtleExt_equal32_refines (a b : Array UInt8) :
    Spec.GoModel.SubtleExt.Equal32 a b =
      Spec.SubtleExt.ctEqualPrefix 32 (fun i => a.getD i 0) (fun i => b.getD i 0) := by
  unfold Spec.GoModel.SubtleExt.Equal32
  dsimp only
  rw [subtleExt_isZeroU8_refines]
  unfold Spec.SubtleExt.ctIsZeroU8
  have hiff := forRange_or_xor_zero_iff (fun i => getArr a i) (fun i => getArr b i) 32 0
  by_cases hz : forRange (0 : Int) ((31 : Int) + (1 : Int)) (0 : UInt8)
      (fun i diff => diff ||| (getArr a i ^^^ getArr b i)) = 0
  · rw [if_pos hz]
    have hall : Spec.SubtleExt.allEqualPrefix 32 (fun i => a.getD i 0) (fun i => b.getD i 0) := by
      intro i hi
      have h := (hiff.mp hz).2 i hi
      rw [getArr_ofNat, getArr_ofNat] at h
      exact h
    exact ((Spec.SubtleExt.ctEqualPrefix_eq_one_iff 32 _ _).mpr hall).symm
  · rw [if_neg hz]
    have hnot : ¬ Spec.SubtleExt.allEqualPrefix 32 (fun i => a.getD i 0) (fun i => b.getD i 0) := by
      intro hall
      apply hz
      apply hiff.mpr
      refine ⟨rfl, ?_⟩
      intro i hi
      rw [getArr_ofNat, getArr_ofNat]
      exact hall i hi
    exact ((Spec.SubtleExt.ctEqualPrefix_eq_zero_iff 32 _ _).mpr hnot).symm

#print axioms subtleExt_equal32_refines

theorem subtleExt_equal56_refines (a b : Array UInt8) :
    Spec.GoModel.SubtleExt.Equal56 a b =
      Spec.SubtleExt.ctEqualPrefix 56 (fun i => a.getD i 0) (fun i => b.getD i 0) := by
  unfold Spec.GoModel.SubtleExt.Equal56
  dsimp only
  rw [subtleExt_isZeroU8_refines]
  unfold Spec.SubtleExt.ctIsZeroU8
  have hiff := forRange_or_xor_zero_iff (fun i => getArr a i) (fun i => getArr b i) 56 0
  by_cases hz : forRange (0 : Int) ((55 : Int) + (1 : Int)) (0 : UInt8)
      (fun i diff => diff ||| (getArr a i ^^^ getArr b i)) = 0
  · rw [if_pos hz]
    have hall : Spec.SubtleExt.allEqualPrefix 56 (fun i => a.getD i 0) (fun i => b.getD i 0) := by
      intro i hi
      have h := (hiff.mp hz).2 i hi
      rw [getArr_ofNat, getArr_ofNat] at h
      exact h
    exact ((Spec.SubtleExt.ctEqualPrefix_eq_one_iff 56 _ _).mpr hall).symm
  · rw [if_neg hz]
    have hnot : ¬ Spec.SubtleExt.allEqualPrefix 56 (fun i => a.getD i 0) (fun i => b.getD i 0) := by
      intro hall
      apply hz
      apply hiff.mpr
      refine ⟨rfl, ?_⟩
      intro i hi
      rw [getArr_ofNat, getArr_ofNat]
      exact hall i hi
    exact ((Spec.SubtleExt.ctEqualPrefix_eq_zero_iff 56 _ _).mpr hnot).symm

#print axioms subtleExt_equal56_refines

theorem subtleExt_equalBytes_refines (a b : GoSlice UInt8) :
    Spec.GoModel.SubtleExt.EqualBytes a b =
      if a.len = b.len then
        Spec.SubtleExt.ctEqualPrefix a.len (fun i => sGet a (i : Int)) (fun i => sGet b (i : Int))
      else 0 := by
  unfold Spec.GoModel.SubtleExt.EqualBytes
  dsimp only
  by_cases hlen : a.len = b.len
  · have hne : (sLen a != sLen b) = false := by
      unfold sLen
      rw [hlen]
      exact bne_self_eq_false _
    rw [if_pos hlen, hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [subtleExt_isZeroU8_refines]
    unfold Spec.SubtleExt.ctIsZeroU8 sLen
    rw [Int.ofNat_eq_coe]
    have hiff := forRange_or_xor_zero_iff (fun i => sGet a i) (fun i => sGet b i) a.len 0
    by_cases hz : forRange (0 : Int) (a.len : Int) (0 : UInt8)
        (fun i diff => diff ||| (sGet a i ^^^ sGet b i)) = 0
    · rw [if_pos hz]
      have hall : Spec.SubtleExt.allEqualPrefix a.len
          (fun i => sGet a (i : Int)) (fun i => sGet b (i : Int)) := (hiff.mp hz).2
      exact ((Spec.SubtleExt.ctEqualPrefix_eq_one_iff a.len _ _).mpr hall).symm
    · rw [if_neg hz]
      have hnot : ¬ Spec.SubtleExt.allEqualPrefix a.len
          (fun i => sGet a (i : Int)) (fun i => sGet b (i : Int)) := by
        intro hall
        exact hz (hiff.mpr ⟨rfl, hall⟩)
      exact ((Spec.SubtleExt.ctEqualPrefix_eq_zero_iff a.len _ _).mpr hnot).symm
  · have hne : (sLen a != sLen b) = true := by
      unfold sLen
      simp only [bne_iff_ne, ne_eq]
      intro heq
      exact hlen (Int.ofNat.inj heq)
    rw [if_neg hlen, hne, if_pos rfl]

#print axioms subtleExt_equalBytes_refines

theorem subtleExt_isZero56_refines (a : Array UInt8) :
    Spec.GoModel.SubtleExt.IsZero56 a =
      Spec.SubtleExt.ctIsZeroPrefix 56 (fun i => a.getD i 0) := by
  unfold Spec.GoModel.SubtleExt.IsZero56
  dsimp only
  rw [subtleExt_isZeroU8_refines]
  unfold Spec.SubtleExt.ctIsZeroU8
  have hiff := forRange_or_zero_iff (fun i => getArr a i) 56 0
  by_cases hz : forRange (0 : Int) ((55 : Int) + (1 : Int)) (0 : UInt8)
      (fun i diff => diff ||| getArr a i) = 0
  · rw [if_pos hz]
    have hall : Spec.SubtleExt.isZeroized 0 56 (fun i => a.getD i 0) := by
      intro i hi
      have h := (hiff.mp hz).2 i hi
      rw [getArr_ofNat] at h
      exact h
    exact ((Spec.SubtleExt.ctIsZeroPrefix_eq_one_iff 56 _).mpr hall).symm
  · rw [if_neg hz]
    have hnot : ¬ Spec.SubtleExt.isZeroized 0 56 (fun i => a.getD i 0) := by
      intro hall
      apply hz
      apply hiff.mpr
      refine ⟨rfl, ?_⟩
      intro i hi
      rw [getArr_ofNat]
      exact hall i hi
    unfold Spec.SubtleExt.ctIsZeroPrefix
    by_cases hallb : ((List.range 56).all fun i => a.getD i 0 == 0) = true
    · exfalso
      apply hnot
      intro i hi
      exact beq_iff_eq.mp ((List.all_eq_true.mp hallb) i (List.mem_range.mpr hi))
    · rw [if_neg hallb]

#print axioms subtleExt_isZero56_refines

private theorem forRange_clearBytes_loop (b : GoSlice UInt8) (hb : b.off + b.len ≤ b.data.size) :
    ∀ (n : Nat), n ≤ b.len →
      let r := forRange (0 : Int) (n : Int) b (fun k s => sSet s k (0 : UInt8))
      r.len = b.len ∧ r.off = b.off ∧ r.data.size = b.data.size ∧
      ∀ i : Nat, i < n → sGet r (i : Int) = 0
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 b _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := forRange_clearBytes_loop b hb n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) b _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) b (fun k s => sSet s k (0 : UInt8))
    change (sSet prev (n : Int) 0).len = b.len ∧ (sSet prev (n : Int) 0).off = b.off ∧
      (sSet prev (n : Int) 0).data.size = b.data.size ∧
      ∀ i : Nat, i < n + 1 → sGet (sSet prev (n : Int) 0) (i : Int) = 0
    refine ⟨by rw [sSet_len, ih.1], by rw [sSet_off, ih.2.1], by rw [sSet_data_size, ih.2.2.1], ?_⟩
    intro i hi
    by_cases hin : i = n
    · subst hin
      apply sGet_sSet_same prev (i : Int) 0 (by omega)
      · unfold sLen; rw [Int.ofNat_eq_coe, ih.1]; omega
      · rw [ih.2.1, ih.2.2.1]; omega
    · rw [sGet_sSet_other prev (n : Int) (i : Int) 0 (by omega)]
      exact ih.2.2.2 i (by omega)

theorem subtleExt_clearBytes_refines (b : GoSlice UInt8) (hb : b.off + b.len ≤ b.data.size) :
    let res := Spec.GoModel.SubtleExt.ClearBytes b
    res.len = b.len ∧
    Spec.SubtleExt.isZeroized (0 : UInt8) b.len (fun i => sGet res (i : Int)) := by
  unfold Spec.GoModel.SubtleExt.ClearBytes sLen
  rw [Int.ofNat_eq_coe]
  dsimp only
  have hloop := forRange_clearBytes_loop b hb b.len (Nat.le_refl _)
  exact ⟨hloop.1, hloop.2.2.2⟩

#print axioms subtleExt_clearBytes_refines

private theorem u8_blend_mask_eq (cond a b : UInt8) :
    let mask := Spec.GoModel.SubtleExt.SelectMaskU8 cond
    let inv := (255 : UInt8) ^^^ mask
    ((a &&& mask) ||| (b &&& inv)) = if cond ≠ 0 then a else b := by
  dsimp only
  rw [subtleExt_selectMaskU8_refines]
  unfold Spec.SubtleExt.ctMaskU8
  apply UInt8.toBitVec_inj.mp
  by_cases hc : cond = 0
  · subst hc
    simp only [↓reduceIte, ne_eq, not_true_eq_false]
    change ((a.toBitVec &&& 0#8) ||| (b.toBitVec &&& (255#8 ^^^ 0#8))) = b.toBitVec
    bv_decide
  · simp only [hc, ↓reduceIte, ne_eq, not_false_eq_true]
    change ((a.toBitVec &&& 0xFF#8) ||| (b.toBitVec &&& (255#8 ^^^ 0xFF#8))) = a.toBitVec
    bv_decide

private theorem forRange_copy_arr (cond : UInt8) (dst src : Array UInt8) :
    ∀ (n : Nat), n ≤ dst.size →
      let mask := Spec.GoModel.SubtleExt.SelectMaskU8 cond
      let inv := (255 : UInt8) ^^^ mask
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        setArr d i (((getArr src i) &&& mask) ||| ((getArr d i) &&& inv)))
      r.size = dst.size ∧
      ∀ i : Nat, r.getD i 0 =
        Spec.SubtleExt.ctCopyPrefix cond n (fun j => dst.getD j 0) (fun j => src.getD j 0) i
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    refine ⟨rfl, ?_⟩
    intro i
    unfold Spec.SubtleExt.ctCopyPrefix
    have hnot : ¬ (i < 0 ∧ cond ≠ 0) := by omega
    rw [if_neg hnot]
  | n + 1, hn => by
    have ih := forRange_copy_arr cond dst src n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    let mask := Spec.GoModel.SubtleExt.SelectMaskU8 cond
    let inv := (255 : UInt8) ^^^ mask
    let prev := forRange (0 : Int) (n : Int) dst (fun i d =>
      setArr d i (((getArr src i) &&& mask) ||| ((getArr d i) &&& inv)))
    change (setArr prev (n : Int) (((getArr src (n : Int)) &&& mask) ||| ((getArr prev (n : Int)) &&& inv))).size = dst.size ∧ _
    refine ⟨by rw [size_setArr, ih.1], ?_⟩
    intro i
    rw [setArr_ofNat]
    by_cases hin : i = n
    · subst hin
      rw [getD_setIfInBounds_self prev i _ 0 (by rw [ih.1]; omega)]
      rw [getArr_ofNat, getArr_ofNat]
      have hp : prev.getD i 0 = dst.getD i 0 := by
        have h := ih.2 i
        unfold Spec.SubtleExt.ctCopyPrefix at h
        have hnot : ¬ (i < i ∧ cond ≠ 0) := by omega
        rw [if_neg hnot] at h
        exact h
      change ((src.getD i 0 &&& mask) ||| (prev.getD i 0 &&& inv)) = _
      rw [hp, u8_blend_mask_eq]
      unfold Spec.SubtleExt.ctCopyPrefix
      have hlt : i < i + 1 := by omega
      by_cases hc : cond ≠ 0 <;> simp [hlt, hc]
    · rw [getD_setIfInBounds_ne prev n i _ 0 (by omega)]
      rw [ih.2 i]
      unfold Spec.SubtleExt.ctCopyPrefix
      by_cases hilt : i < n
      · have hilt1 : i < n + 1 := by omega
        by_cases hc : cond ≠ 0 <;> simp [hilt, hilt1, hc]
      · have hnot1 : ¬ (i < n + 1) := by omega
        simp [hilt, hnot1]

theorem subtleExt_copy32_refines (cond : UInt8) (dst src : Array UInt8) (hd : dst.size = 32) :
    let res := Spec.GoModel.SubtleExt.Copy32 cond dst src
    res.size = 32 ∧
    ∀ i : Nat, i < 32 →
      res.getD i 0 =
        Spec.SubtleExt.ctCopyPrefix cond 32 (fun j => dst.getD j 0) (fun j => src.getD j 0) i := by
  unfold Spec.GoModel.SubtleExt.Copy32
  dsimp only
  have h32 : ((31 : Int) + (1 : Int)) = ((32 : Nat) : Int) := rfl
  rw [h32]
  have h := forRange_copy_arr cond dst src 32 (by omega)
  exact ⟨by rw [h.1, hd], fun i _ => h.2 i⟩

#print axioms subtleExt_copy32_refines

theorem subtleExt_copy56_refines (cond : UInt8) (dst src : Array UInt8) (hd : dst.size = 56) :
    let res := Spec.GoModel.SubtleExt.Copy56 cond dst src
    res.size = 56 ∧
    ∀ i : Nat, i < 56 →
      res.getD i 0 =
        Spec.SubtleExt.ctCopyPrefix cond 56 (fun j => dst.getD j 0) (fun j => src.getD j 0) i := by
  unfold Spec.GoModel.SubtleExt.Copy56
  dsimp only
  have h56 : ((55 : Int) + (1 : Int)) = ((56 : Nat) : Int) := rfl
  rw [h56]
  have h := forRange_copy_arr cond dst src 56 (by omega)
  exact ⟨by rw [h.1, hd], fun i _ => h.2 i⟩

#print axioms subtleExt_copy56_refines

-- =============================================================================
-- 2. Keccak Refinement (Spec.GoModel.Keccak / Kernels vs Spec.Keccak / Spec.Scalar)
-- =============================================================================

theorem keccak_constants_refines :
    Spec.GoModel.Keccak.RateSHA3256 = (Spec.Keccak.rateSHA3_256 : Int) ∧
    Spec.GoModel.Keccak.RateSHA3512 = (Spec.Keccak.rateSHA3_512 : Int) ∧
    Spec.GoModel.Keccak.RateSHAKE128 = (Spec.Keccak.rateSHAKE128 : Int) ∧
    Spec.GoModel.Keccak.RateSHAKE256 = (Spec.Keccak.rateSHAKE256 : Int) ∧
    Spec.GoModel.Keccak.dsSHA3 = Spec.Keccak.dsSHA3 ∧
    Spec.GoModel.Keccak.dsSHAKE = Spec.Keccak.dsSHAKE ∧
    Spec.GoModel.Keccak.dsTurboSHAKE = Spec.Keccak.dsTurboSHAKEDefault := by
  unfold Spec.GoModel.Keccak.RateSHA3256 Spec.GoModel.Keccak.RateSHA3512
  unfold Spec.GoModel.Keccak.RateSHAKE128 Spec.GoModel.Keccak.RateSHAKE256
  unfold Spec.GoModel.Keccak.dsSHA3 Spec.GoModel.Keccak.dsSHAKE Spec.GoModel.Keccak.dsTurboSHAKE
  unfold Spec.Keccak.rateSHA3_256 Spec.Keccak.rateSHA3_512 Spec.Keccak.rateSHAKE128
  unfold Spec.Keccak.rateSHAKE256 Spec.Keccak.dsSHA3 Spec.Keccak.dsSHAKE Spec.Keccak.dsTurboSHAKEDefault
  decide

#print axioms keccak_constants_refines

theorem keccak_roundConstants_refines_fips202 :
    Spec.GoModel.Keccak.roundConstants.size = 24 ∧
    Spec.GoModel.Keccak.roundConstants.toList.map UInt64.toBitVec =
      (List.range 24).map Spec.Keccak.keccakRC ∧
    ∀ i : Fin 24,
      (getArr Spec.GoModel.Keccak.roundConstants (i.val : Int)).toBitVec =
        Spec.Keccak.keccakRC i.val := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [Spec.Keccak.keccakRC_table_fips202]
    decide
  · intro i
    have hall : (List.range 24).all (fun k =>
        (getArr Spec.GoModel.Keccak.roundConstants (k : Int)).toBitVec == Spec.Keccak.keccakRC k) = true := by
      decide
    exact beq_iff_eq.mp (forall_fin_of_range_all 24 _ hall i)

#print axioms keccak_roundConstants_refines_fips202

private theorem keccakF1600Round_size (a : Array UInt64) (rc : UInt64) (ha : a.size = 25) :
    (Spec.GoModel.Kernels.KeccakF1600Round a rc).size = 25 := by
  unfold Spec.GoModel.Kernels.KeccakF1600Round
  dsimp only
  simp only [size_setArr, ha]

private theorem lanesToVec_getElem (a : Array UInt64) (i : Nat) (hi : i < 25) :
    (Spec.Keccak.lanesToVec a)[i] = (getArr a (i : Int)).toBitVec := by
  unfold Spec.Keccak.lanesToVec
  rw [vec_getElem_ofFn, getArr_ofNat]
  rfl

private theorem getArr_setArr_int {α : Type} [Inhabited α] (a : Array α) (k j : Int) (v : α)
    (hk0 : 0 ≤ k) (hk : k.toNat < a.size) :
    getArr (setArr a k v) j = if j = k then v else getArr a j := by
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    have heq : j = (j.toNat : Int) := by omega
    have h := getArr_setArr_same a j.toNat v hk
    rw [← heq] at h
    exact h
  · rw [if_neg hjk]
    by_cases hj0 : j < 0
    · unfold getArr; rw [if_pos hj0, if_pos hj0]
    · have hk_eq : k = (k.toNat : Int) := by omega
      have hj_eq : j = (j.toNat : Int) := by omega
      have hne : k.toNat ≠ j.toNat := by omega
      rw [hk_eq, hj_eq]
      exact getArr_setArr_ne a k.toNat j.toNat v hne

private theorem set25_lanesToVec (a : Array UInt64) (ha : a.size = 25)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : UInt64) :
    let r :=
      setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr
      (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr
      (setArr (setArr (setArr (setArr (setArr a (0 : Int) v0) (1 : Int) v1) (2 : Int) v2) (3 : Int) v3) (4 : Int) v4)
      (5 : Int) v5) (6 : Int) v6) (7 : Int) v7) (8 : Int) v8) (9 : Int) v9) (10 : Int) v10)
      (11 : Int) v11) (12 : Int) v12) (13 : Int) v13) (14 : Int) v14) (15 : Int) v15)
      (16 : Int) v16) (17 : Int) v17) (18 : Int) v18) (19 : Int) v19) (20 : Int) v20)
      (21 : Int) v21) (22 : Int) v22) (23 : Int) v23) (24 : Int) v24
    Spec.Keccak.lanesToVec r = Vector.mk #[
      v0.toBitVec, v1.toBitVec, v2.toBitVec, v3.toBitVec, v4.toBitVec,
      v5.toBitVec, v6.toBitVec, v7.toBitVec, v8.toBitVec, v9.toBitVec,
      v10.toBitVec, v11.toBitVec, v12.toBitVec, v13.toBitVec, v14.toBitVec,
      v15.toBitVec, v16.toBitVec, v17.toBitVec, v18.toBitVec, v19.toBitVec,
      v20.toBitVec, v21.toBitVec, v22.toBitVec, v23.toBitVec, v24.toBitVec
    ] rfl := by
  dsimp only
  apply vec_ext
  intro i hi
  rw [lanesToVec_getElem _ i hi]
  rw [getArr_setArr_int _ 24 (i : Int) v24 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 23 (i : Int) v23 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 22 (i : Int) v22 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 21 (i : Int) v21 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 20 (i : Int) v20 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 19 (i : Int) v19 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 18 (i : Int) v18 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 17 (i : Int) v17 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 16 (i : Int) v16 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 15 (i : Int) v15 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 14 (i : Int) v14 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 13 (i : Int) v13 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 12 (i : Int) v12 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 11 (i : Int) v11 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 10 (i : Int) v10 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 9 (i : Int) v9 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 8 (i : Int) v8 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 7 (i : Int) v7 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 6 (i : Int) v6 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 5 (i : Int) v5 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 4 (i : Int) v4 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 3 (i : Int) v3 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 2 (i : Int) v2 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 1 (i : Int) v1 (by decide) (by simp only [size_setArr, ha]; decide)]
  rw [getArr_setArr_int _ 0 (i : Int) v0 (by decide) (by simp only [size_setArr, ha]; decide)]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ => rfl
  | n + 25, hn => omega

theorem keccak_round_refines (a : Array UInt64) (rc : UInt64) (ha : a.size = 25) :
    (Spec.GoModel.Keccak.permuteRoundPureGo a rc).size = 25 ∧
    Spec.Keccak.lanesToVec (Spec.GoModel.Keccak.permuteRoundPureGo a rc) =
      Spec.keccakF1600Round (Spec.Keccak.lanesToVec a) rc.toBitVec := by
  unfold Spec.GoModel.Keccak.permuteRoundPureGo
  dsimp only
  refine ⟨keccakF1600Round_size a rc ha, ?_⟩
  unfold Spec.GoModel.Kernels.KeccakF1600Round Spec.keccakF1600Round
  dsimp only
  rw [set25_lanesToVec a ha]
  have ha_get : ∀ k : Nat, (hk : k < 25) →
      (Spec.Keccak.lanesToVec a)[k] = (getArr a (k : Int)).toBitVec :=
    fun k hk => lanesToVec_getElem a k hk
  simp only [ha_get 0 (by decide), ha_get 1 (by decide), ha_get 2 (by decide), ha_get 3 (by decide),
    ha_get 4 (by decide), ha_get 5 (by decide), ha_get 6 (by decide), ha_get 7 (by decide),
    ha_get 8 (by decide), ha_get 9 (by decide), ha_get 10 (by decide), ha_get 11 (by decide),
    ha_get 12 (by decide), ha_get 13 (by decide), ha_get 14 (by decide), ha_get 15 (by decide),
    ha_get 16 (by decide), ha_get 17 (by decide), ha_get 18 (by decide), ha_get 19 (by decide),
    ha_get 20 (by decide), ha_get 21 (by decide), ha_get 22 (by decide), ha_get 23 (by decide),
    ha_get 24 (by decide),
    UInt64.toBitVec_xor, UInt64.toBitVec_and, bitNotU64,
    rotl64_eq_spec _ 1 (by decide) (by decide),
    rotl64_eq_spec _ 2 (by decide) (by decide),
    rotl64_eq_spec _ 3 (by decide) (by decide),
    rotl64_eq_spec _ 6 (by decide) (by decide),
    rotl64_eq_spec _ 8 (by decide) (by decide),
    rotl64_eq_spec _ 10 (by decide) (by decide),
    rotl64_eq_spec _ 14 (by decide) (by decide),
    rotl64_eq_spec _ 15 (by decide) (by decide),
    rotl64_eq_spec _ 18 (by decide) (by decide),
    rotl64_eq_spec _ 20 (by decide) (by decide),
    rotl64_eq_spec _ 21 (by decide) (by decide),
    rotl64_eq_spec _ 25 (by decide) (by decide),
    rotl64_eq_spec _ 27 (by decide) (by decide),
    rotl64_eq_spec _ 28 (by decide) (by decide),
    rotl64_eq_spec _ 36 (by decide) (by decide),
    rotl64_eq_spec _ 39 (by decide) (by decide),
    rotl64_eq_spec _ 41 (by decide) (by decide),
    rotl64_eq_spec _ 43 (by decide) (by decide),
    rotl64_eq_spec _ 44 (by decide) (by decide),
    rotl64_eq_spec _ 45 (by decide) (by decide),
    rotl64_eq_spec _ 55 (by decide) (by decide),
    rotl64_eq_spec _ 56 (by decide) (by decide),
    rotl64_eq_spec _ 61 (by decide) (by decide),
    rotl64_eq_spec _ 62 (by decide) (by decide)]
  rfl

#print axioms keccak_round_refines

private theorem keccak_forRange_rounds (start count : Nat) (hbound : start + count ≤ 24) :
    ∀ (a : Array UInt64), a.size = 25 →
      let res := forRange (start : Int) ((start + count : Nat) : Int) a
        (fun i st => Spec.GoModel.Keccak.permuteRoundPureGo st (getArr Spec.GoModel.Keccak.roundConstants i))
      res.size = 25 ∧
      Spec.Keccak.lanesToVec res = Spec.Keccak.keccakRounds start count (Spec.Keccak.lanesToVec a) := by
  induction count generalizing start with
  | zero =>
    intro a ha
    dsimp only
    rw [Nat.add_zero, forRange_empty _ _ _ _ (by omega)]
    exact ⟨ha, rfl⟩
  | succ k ih =>
    intro a ha
    dsimp only
    have hlt : (start : Int) < ((start + (k + 1) : Nat) : Int) := by omega
    rw [forRange_step _ _ _ _ hlt]
    have h1 : (start : Int) + 1 = ((start + 1 : Nat) : Int) := by omega
    have h2 : start + (k + 1) = (start + 1) + k := by omega
    rw [h1, h2]
    have hr := keccak_round_refines a (getArr Spec.GoModel.Keccak.roundConstants (start : Int)) ha
    have hrc := keccak_roundConstants_refines_fips202.2.2 ⟨start, by omega⟩
    have hih := ih (start + 1) (by omega)
      (Spec.GoModel.Keccak.permuteRoundPureGo a (getArr Spec.GoModel.Keccak.roundConstants (start : Int)))
      hr.1
    refine ⟨hih.1, ?_⟩
    rw [hih.2, hr.2, hrc]
    rfl

theorem keccak_permute24_refines (a : Array UInt64) (ha : a.size = 25) :
    (Spec.GoModel.Keccak.Permute24 a).size = 25 ∧
    Spec.Keccak.lanesToVec (Spec.GoModel.Keccak.Permute24 a) =
      Spec.Keccak.keccakF1600_24 (Spec.Keccak.lanesToVec a) := by
  unfold Spec.GoModel.Keccak.Permute24 Spec.GoModel.Keccak.permute24Arch
  unfold Spec.GoModel.Keccak.permute24PureGo Spec.Keccak.keccakF1600_24
  dsimp only
  exact keccak_forRange_rounds 0 24 (by decide) a ha

#print axioms keccak_permute24_refines

theorem keccak_permute12_refines (a : Array UInt64) (ha : a.size = 25) :
    (Spec.GoModel.Keccak.Permute12 a).size = 25 ∧
    Spec.Keccak.lanesToVec (Spec.GoModel.Keccak.Permute12 a) =
      Spec.Keccak.keccakF1600_12 (Spec.Keccak.lanesToVec a) := by
  unfold Spec.GoModel.Keccak.Permute12 Spec.GoModel.Keccak.permute12Arch
  unfold Spec.GoModel.Keccak.permute12PureGo Spec.Keccak.keccakF1600_12
  dsimp only
  exact keccak_forRange_rounds 12 12 (by decide) a ha

#print axioms keccak_permute12_refines

theorem keccak_permute24x4_refines (s0 s1 s2 s3 : Array UInt64)
    (h0 : s0.size = 25) (h1 : s1.size = 25) (h2 : s2.size = 25) (h3 : s3.size = 25) :
    let (r0, r1, r2, r3) := Spec.GoModel.Keccak.Permute24x4 s0 s1 s2 s3
    Spec.Keccak.lanesToVec r0 = Spec.Keccak.keccakF1600_24 (Spec.Keccak.lanesToVec s0) ∧
    Spec.Keccak.lanesToVec r1 = Spec.Keccak.keccakF1600_24 (Spec.Keccak.lanesToVec s1) ∧
    Spec.Keccak.lanesToVec r2 = Spec.Keccak.keccakF1600_24 (Spec.Keccak.lanesToVec s2) ∧
    Spec.Keccak.lanesToVec r3 = Spec.Keccak.keccakF1600_24 (Spec.Keccak.lanesToVec s3) := by
  unfold Spec.GoModel.Keccak.Permute24x4 Spec.GoModel.Keccak.permute24x4Arch
  dsimp only
  have p0 := (keccak_permute24_refines s0 h0).2
  have p1 := (keccak_permute24_refines s1 h1).2
  have p2 := (keccak_permute24_refines s2 h2).2
  have p3 := (keccak_permute24_refines s3 h3).2
  exact ⟨p0, p1, p2, p3⟩

#print axioms keccak_permute24x4_refines

theorem keccak_resolveTurboDS_refines (ds : UInt8) :
    let (res, ok) := Spec.GoModel.Keccak.resolveTurboDS ds
    match Spec.Keccak.resolveTurboDSSpec ds with
    | some want => ok = true ∧ res = want
    | none => ok = false ∧ res = 0 := by
  unfold Spec.GoModel.Keccak.resolveTurboDS Spec.Keccak.resolveTurboDSSpec Spec.Keccak.validTurboDS
  unfold Spec.Keccak.dsTurboSHAKEDefault u8ToInt
  rw [Int.ofNat_eq_coe]
  by_cases h0 : ds == 0
  · simp only [h0, ↓reduceIte]
    exact ⟨trivial, trivial⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : ds.toNat < 1
    · have h1 : ¬ (1 ≤ ds.toNat) := by omega
      have h2 : (ds.toNat : Int) < 1 := by omega
      simp only [h1, h2, decide_true, decide_false, Bool.true_or, Bool.false_and, ↓reduceIte]
      exact ⟨trivial, trivial⟩
    · by_cases hgt : 127 < ds.toNat
      · have h1 : ¬ (ds.toNat ≤ 127) := by omega
        have h2 : (127 : Int) < (ds.toNat : Int) := by omega
        simp only [h1, h2, decide_true, decide_false, Bool.or_true, Bool.and_false, ↓reduceIte]
        exact ⟨trivial, trivial⟩
      · have h1 : 1 ≤ ds.toNat := by omega
        have h2 : ds.toNat ≤ 127 := by omega
        have hn1 : ¬ ((ds.toNat : Int) < 1) := by omega
        have hn2 : ¬ ((127 : Int) < (ds.toNat : Int)) := by omega
        simp only [h1, h2, hn1, hn2, decide_true, decide_false, Bool.false_or, Bool.and_self,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial⟩

#print axioms keccak_resolveTurboDS_refines

private theorem remInt_ofNat (a b : Nat) (hb : 0 < b) :
    remInt (a : Int) (b : Int) = ((a % b : Nat) : Int) := by
  unfold remInt
  have hne : ((b : Int) == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; omega
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem divInt_ofNat (a b : Nat) (hb : 0 < b) :
    divInt (a : Int) (b : Int) = ((a / b : Nat) : Int) := by
  unfold divInt
  have hne : ((b : Int) == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; omega
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rfl

theorem keccak_validSpongeRate_and_lanes_refines (rate : Nat) :
    (Spec.GoModel.Keccak.validSpongeRate (rate : Int) = true ↔
      Spec.Keccak.isValidRateBytes rate) ∧
    (Spec.GoModel.Keccak.validSponge4xRate (rate : Int) = true ↔
      Spec.Keccak.isValid4xRateBytes rate) ∧
    (Spec.Keccak.isValidRateBytes rate →
      Spec.GoModel.Keccak.spongeRateLanes (rate : Int) =
        ((Spec.Keccak.rateLanes rate : Int), true)) := by
  have hrem : remInt (rate : Int) 8 = ((rate % 8 : Nat) : Int) := remInt_ofNat rate 8 (by decide)
  have hdiv : divInt (rate : Int) 8 = ((rate / 8 : Nat) : Int) := divInt_ofNat rate 8 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · unfold Spec.GoModel.Keccak.validSpongeRate Spec.Keccak.isValidRateBytes
    rw [hrem]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor <;> intro h <;> omega
  · unfold Spec.GoModel.Keccak.validSponge4xRate Spec.Keccak.isValid4xRateBytes
    unfold Spec.Keccak.rateSHAKE128 Spec.Keccak.rateSHAKE256
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor <;> intro h <;> omega
  · intro hvalid
    unfold Spec.GoModel.Keccak.spongeRateLanes Spec.Keccak.rateLanes Spec.Keccak.keccakLaneBytes
    have hv : Spec.GoModel.Keccak.validSpongeRate (rate : Int) = true := by
      unfold Spec.GoModel.Keccak.validSpongeRate
      rw [hrem]
      unfold Spec.Keccak.isValidRateBytes at hvalid
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdiv]

#print axioms keccak_validSpongeRate_and_lanes_refines

theorem keccak_validSpongeState_refines (rate pos : Nat) (squeezing : Bool) :
    Spec.GoModel.Keccak.validSpongeState (rate : Int) (pos : Int) squeezing = true ↔
      Spec.Keccak.spongeStateValid rate pos squeezing := by
  unfold Spec.GoModel.Keccak.validSpongeState Spec.Keccak.spongeStateValid
  have hrate := (keccak_validSpongeRate_and_lanes_refines rate).1
  cases squeezing
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.false_and, false_or,
      Bool.not_false, Bool.true_and, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, hrate]
    constructor
    · intro ⟨h1, _, h2⟩; exact ⟨h1, by omega⟩
    · intro ⟨h1, h2⟩; exact ⟨h1, by omega, by omega⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.true_and, Bool.not_true,
      Bool.false_and, or_false, decide_eq_true_eq, ↓reduceIte, hrate]
    constructor
    · intro ⟨h1, h2⟩
      cases h2 with
      | inl hle => exact ⟨h1, by omega⟩
      | inr hf => cases hf
    · intro ⟨h1, h2⟩; exact ⟨h1, Or.inl ⟨by omega, by omega⟩⟩

#print axioms keccak_validSpongeState_refines

private theorem forRange_zero_arr_range (buf : Array UInt8) (lo : Nat) :
    ∀ (k : Nat), lo + k ≤ buf.size →
      let r := forRange (lo : Int) ((lo + k : Nat) : Int) buf (fun i b => setArr b i (0 : UInt8))
      r.size = buf.size ∧
      ∀ i : Nat, r.getD i 0 = if lo ≤ i ∧ i < lo + k then 0 else buf.getD i 0
  | 0, _ => by
    dsimp only
    rw [Nat.add_zero, forRange_empty _ _ _ _ (by omega)]
    refine ⟨rfl, ?_⟩
    intro i
    have hnot : ¬ (lo ≤ i ∧ i < lo) := by omega
    rw [if_neg hnot]
  | k + 1, hk => by
    have ih := forRange_zero_arr_range buf lo k (by omega)
    dsimp only at ih ⊢
    have hsucc : ((lo + (k + 1) : Nat) : Int) = ((lo + k : Nat) : Int) + 1 := by omega
    rw [hsucc, forRange_succ _ _ _ _ (by omega)]
    let prev := forRange (lo : Int) ((lo + k : Nat) : Int) buf (fun i b => setArr b i (0 : UInt8))
    change (setArr prev ((lo + k : Nat) : Int) 0).size = buf.size ∧ _
    refine ⟨by rw [size_setArr, ih.1], ?_⟩
    intro i
    rw [setArr_ofNat]
    by_cases hi : i = lo + k
    · subst hi
      rw [getD_setIfInBounds_self prev (lo + k) 0 0 (by rw [ih.1]; omega)]
      have hcond : lo ≤ lo + k ∧ lo + k < lo + (k + 1) := by omega
      rw [if_pos hcond]
    · rw [getD_setIfInBounds_ne prev (lo + k) i 0 0 (by omega), ih.2 i]
      by_cases h1 : lo ≤ i ∧ i < lo + k
      · have h2 : lo ≤ i ∧ i < lo + (k + 1) := by omega
        rw [if_pos h1, if_pos h2]
      · have h2 : ¬ (lo ≤ i ∧ i < lo + (k + 1)) := by omega
        rw [if_neg h1, if_neg h2]

theorem keccak_spongePadBlock_refines (buf : Array UInt8) (rate pos : Nat) (ds : UInt8)
    (hbuf : rate ≤ buf.size) (hrate : Spec.Keccak.isValidRateBytes rate) (hpos : pos < rate) :
    let (out, ok) := Spec.GoModel.Keccak.spongePadBlock buf (rate : Int) (pos : Int) ds
    ok = true ∧ out.size = buf.size ∧
    ∀ i : Nat, out.getD i 0 =
      Spec.Keccak.pad10star1ByteAt (fun j => buf.getD j 0) rate pos ds i := by
  unfold Spec.GoModel.Keccak.spongePadBlock
  have hvr : Spec.GoModel.Keccak.validSpongeRate (rate : Int) = true :=
    (keccak_validSpongeRate_and_lanes_refines rate).1.mpr hrate
  have hn1 : ¬ ((pos : Int) < 0) := by omega
  have hn2 : ¬ ((rate : Int) ≤ (pos : Int)) := by omega
  simp only [hvr, Bool.not_true, hn1, hn2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  have hsplit : rate = pos + (rate - pos) := by omega
  have hzero := forRange_zero_arr_range buf pos (rate - pos) (by omega)
  rw [← hsplit] at hzero
  let b0 := forRange (pos : Int) (rate : Int) buf (fun i b => setArr b i 0)
  have hrsub : (rate : Int) - 1 = ((rate - 1 : Nat) : Int) := by omega
  change True ∧
    (setArr (setArr b0 (pos : Int) (getArr b0 (pos : Int) ^^^ ds)) ((rate : Int) - 1)
      (getArr (setArr b0 (pos : Int) (getArr b0 (pos : Int) ^^^ ds)) ((rate : Int) - 1) ^^^ 128)).size = buf.size ∧ _
  rw [hrsub]
  refine ⟨trivial, by rw [size_setArr, size_setArr, hzero.1], ?_⟩
  intro i
  rw [setArr_ofNat, setArr_ofNat]
  unfold Spec.Keccak.pad10star1ByteAt
  have hb0_pos : getArr b0 (pos : Int) = 0 := by
    rw [getArr_ofNat]
    change b0.getD pos 0 = 0
    rw [hzero.2 pos]
    exact if_pos ⟨Nat.le_refl _, hpos⟩
  have hxor0 : (0 : UInt8) ^^^ ds = ds := by
    apply UInt8.toBitVec_inj.mp
    change 0#8 ^^^ ds.toBitVec = ds.toBitVec
    bv_decide
  have hxorR0 : ds ^^^ (0 : UInt8) = ds := by
    apply UInt8.toBitVec_inj.mp
    change ds.toBitVec ^^^ 0#8 = ds.toBitVec
    bv_decide
  by_cases hiLast : i = rate - 1
  · subst hiLast
    rw [getD_setIfInBounds_self _ (rate - 1) _ 0 (by rw [Array.size_setIfInBounds, hzero.1]; omega)]
    rw [getArr_ofNat]
    change (b0.setIfInBounds pos (getArr b0 (pos : Int) ^^^ ds)).getD (rate - 1) 0 ^^^ 128 = _
    by_cases hsame : pos = rate - 1
    · rw [← hsame]
      rw [getD_setIfInBounds_self b0 pos _ 0 (by rw [hzero.1]; omega)]
      rw [hb0_pos, hxor0]
      have h1 : ¬ (pos < pos) := by omega
      simp only [h1, hpos, ↓reduceIte]
    · rw [getD_setIfInBounds_ne b0 pos (rate - 1) _ 0 hsame]
      rw [hzero.2 (rate - 1)]
      have hcond : pos ≤ rate - 1 ∧ rate - 1 < rate := by omega
      rw [if_pos hcond]
      have h1 : ¬ (rate - 1 < pos) := by omega
      have h2 : rate - 1 < rate := by omega
      have h3 : rate - 1 ≠ pos := fun h => hsame h.symm
      simp only [h1, h2, h3, ↓reduceIte]
  · rw [getD_setIfInBounds_ne _ (rate - 1) i _ 0 (by omega)]
    by_cases hiPos : i = pos
    · subst hiPos
      rw [getD_setIfInBounds_self b0 i _ 0 (by rw [hzero.1]; omega)]
      rw [hb0_pos, hxor0]
      have h1 : ¬ (i < i) := by omega
      simp only [h1, hpos, hiLast, ↓reduceIte]
      exact hxorR0.symm
    · rw [getD_setIfInBounds_ne b0 pos i _ 0 (by omega)]
      rw [hzero.2 i]
      by_cases hiltPos : i < pos
      · have hnot : ¬ (pos ≤ i ∧ i < rate) := by omega
        rw [if_neg hnot, if_pos hiltPos]
      · by_cases hiltRate : i < rate
        · have hcond : pos ≤ i ∧ i < rate := by omega
          rw [if_pos hcond, if_neg hiltPos, if_pos hiltRate, if_neg hiPos, if_neg hiLast]
          rfl
        · have hnot : ¬ (pos ≤ i ∧ i < rate) := by omega
          rw [if_neg hnot, if_neg hiltPos, if_neg hiltRate]

#print axioms keccak_spongePadBlock_refines

theorem keccak_spongeAbsorbPlan_and_squeezePlan_refines (rate pos len : Nat) :
    (let (take, perm, nextPos, ok) :=
       Spec.GoModel.Keccak.spongeAbsorbPlan (rate : Int) (pos : Int) (len : Int)
     match Spec.Keccak.absorbStepSpec rate pos len with
     | some p => ok = true ∧ take = (p.take : Int) ∧ perm = p.permute ∧ nextPos = (p.nextPos : Int)
     | none => ok = false ∧ take = 0 ∧ perm = false ∧ nextPos = 0) ∧
    (let (needP, startPos, take, nextPos, ok) :=
       Spec.GoModel.Keccak.spongeSqueezePlan (rate : Int) (pos : Int) (len : Int)
     match Spec.Keccak.squeezeStepSpec rate pos len with
     | some p => ok = true ∧ needP = p.needPermute ∧ startPos = (p.startPos : Int) ∧
         take = (p.take : Int) ∧ nextPos = (p.nextPos : Int)
     | none => ok = false ∧ needP = false ∧ startPos = 0 ∧ take = 0 ∧ nextPos = 0) := by
  have hrate := (keccak_validSpongeRate_and_lanes_refines rate).1
  have hrb := Spec.Keccak.isValidRateBytesBool_iff rate
  constructor
  · unfold Spec.GoModel.Keccak.spongeAbsorbPlan Spec.Keccak.absorbStepSpec
    by_cases hvalid : Spec.Keccak.isValidRateBytes rate ∧ pos < rate ∧ 0 < len
    · have hv1 : Spec.GoModel.Keccak.validSpongeRate (rate : Int) = true := hrate.mpr hvalid.1
      have hv2 : Spec.Keccak.isValidRateBytesBool rate = true := hrb.mpr hvalid.1
      have hp : pos < rate := hvalid.2.1
      have hl : 0 < len := hvalid.2.2
      simp only [hv1, hv2, Bool.not_true, Bool.false_or, Bool.true_and,
        show ¬ ((pos : Int) < 0) by omega,
        show ¬ ((rate : Int) ≤ (pos : Int)) by omega,
        show ¬ ((len : Int) ≤ 0) by omega,
        hp, hl, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hfull : pos = 0 ∧ rate ≤ len
      · rcases hfull with ⟨hpos0, hle⟩
        subst hpos0
        simp only [show ((0 : Nat) : Int) = 0 from rfl, beq_self_eq_true, hle,
          show ((rate : Int) ≤ (len : Int)) by omega,
          decide_true, Bool.and_self, ↓reduceIte]
        exact ⟨trivial, trivial, trivial, trivial⟩
      · have hf1 : (((pos : Int) == 0) && decide ((rate : Int) ≤ (len : Int))) = false := by
          cases h : (((pos : Int) == 0) && decide ((rate : Int) ≤ (len : Int)))
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            exact absurd ⟨by omega, by omega⟩ hfull
        have hf2 : ((pos == 0) && decide (rate ≤ len)) = false := by
          cases h : ((pos == 0) && decide (rate ≤ len))
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            exact absurd h hfull
        rw [hf1, hf2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub : (rate : Int) - (pos : Int) = ((rate - pos : Nat) : Int) := by omega
        by_cases hlt : len < rate - pos
        · simp only [hlt, show (len : Int) < (rate : Int) - (pos : Int) by omega,
            decide_true, ↓reduceIte]
          exact ⟨trivial, trivial, trivial, by omega⟩
        · have hge : ¬ ((len : Int) < (rate : Int) - (pos : Int)) := by omega
          rw [if_neg hlt, if_neg (by simp [hge])]
          exact ⟨rfl, hsub, rfl, rfl⟩
    · have hbad1 : (((!(Spec.GoModel.Keccak.validSpongeRate (rate : Int)) ||
          decide ((pos : Int) < 0)) || decide ((rate : Int) ≤ (pos : Int))) ||
          decide ((len : Int) ≤ 0)) = true := by
        by_cases hr : Spec.Keccak.isValidRateBytes rate
        · by_cases hp : pos < rate
          · have hl : len = 0 := by
              by_cases h0 : 0 < len
              · exact absurd ⟨hr, hp, h0⟩ hvalid
              · omega
            subst hl; simp
          · have hge : (rate : Int) ≤ (pos : Int) := by omega
            simp [hge]
        · have hrf : Spec.GoModel.Keccak.validSpongeRate (rate : Int) = false := by
            cases h : Spec.GoModel.Keccak.validSpongeRate (rate : Int)
            · rfl
            · exact absurd (hrate.mp h) hr
          simp [hrf]
      have hbad2 : ((Spec.Keccak.isValidRateBytesBool rate && decide (pos < rate)) &&
          decide (0 < len)) = false := by
        cases h : ((Spec.Keccak.isValidRateBytesBool rate && decide (pos < rate)) && decide (0 < len))
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact absurd ⟨hrb.mp h.1.1, h.1.2, h.2⟩ hvalid
      rw [hbad1, hbad2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial⟩
  · unfold Spec.GoModel.Keccak.spongeSqueezePlan Spec.Keccak.squeezeStepSpec
    by_cases hvalid : Spec.Keccak.isValidRateBytes rate ∧ pos ≤ rate ∧ 0 < len
    · have hv1 : Spec.GoModel.Keccak.validSpongeRate (rate : Int) = true := hrate.mpr hvalid.1
      have hv2 : Spec.Keccak.isValidRateBytesBool rate = true := hrb.mpr hvalid.1
      have hp : pos ≤ rate := hvalid.2.1
      have hl : 0 < len := hvalid.2.2
      simp only [hv1, hv2, Bool.not_true, Bool.false_or, Bool.true_and,
        show ¬ ((pos : Int) < 0) by omega,
        show ¬ ((rate : Int) < (pos : Int)) by omega,
        show ¬ ((len : Int) ≤ 0) by omega,
        hp, hl, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hpr : pos = rate
      · subst hpr
        simp only [beq_self_eq_true, ↓reduceIte, decide_true, Int.sub_zero, Nat.sub_zero]
        by_cases hlt : len < pos
        · simp only [hlt, show (len : Int) < (pos : Int) by omega, decide_true, ↓reduceIte]
          exact ⟨trivial, trivial, rfl, trivial, by omega⟩
        · simp only [hlt, show ¬ ((len : Int) < (pos : Int)) by omega, decide_false,
            Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, trivial, rfl, trivial, trivial⟩
      · have hne : ((pos : Int) == (rate : Int)) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; omega
        rw [hne]
        simp only [hpr, Bool.false_eq_true, ↓reduceIte, decide_false]
        have hsub : (rate : Int) - (pos : Int) = ((rate - pos : Nat) : Int) := by omega
        by_cases hlt : len < rate - pos
        · simp only [hlt, show (len : Int) < (rate : Int) - (pos : Int) by omega,
            decide_true, ↓reduceIte]
          exact ⟨trivial, trivial, trivial, trivial, by omega⟩
        · have hge : ¬ ((len : Int) < (rate : Int) - (pos : Int)) := by omega
          rw [if_neg hlt, if_neg (by simp [hge])]
          exact ⟨rfl, rfl, rfl, hsub, rfl⟩
    · have hbad1 : (((!(Spec.GoModel.Keccak.validSpongeRate (rate : Int)) ||
          decide ((pos : Int) < 0)) || decide ((rate : Int) < (pos : Int))) ||
          decide ((len : Int) ≤ 0)) = true := by
        by_cases hr : Spec.Keccak.isValidRateBytes rate
        · by_cases hp : pos ≤ rate
          · have hl : len = 0 := by
              by_cases h0 : 0 < len
              · exact absurd ⟨hr, hp, h0⟩ hvalid
              · omega
            subst hl; simp
          · have hgt : (rate : Int) < (pos : Int) := by omega
            simp [hgt]
        · have hrf : Spec.GoModel.Keccak.validSpongeRate (rate : Int) = false := by
            cases h : Spec.GoModel.Keccak.validSpongeRate (rate : Int)
            · rfl
            · exact absurd (hrate.mp h) hr
          simp [hrf]
      have hbad2 : ((Spec.Keccak.isValidRateBytesBool rate && decide (pos ≤ rate)) &&
          decide (0 < len)) = false := by
        cases h : ((Spec.Keccak.isValidRateBytesBool rate && decide (pos ≤ rate)) && decide (0 < len))
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact absurd ⟨hrb.mp h.1.1, h.1.2, h.2⟩ hvalid
      rw [hbad1, hbad2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩

#print axioms keccak_spongeAbsorbPlan_and_squeezePlan_refines

-- =============================================================================
-- 3. Kernels Refinement (Spec.GoModel.Kernels vs Spec.Scalar / MLKEM / MLDSA)
-- =============================================================================

theorem kernels_constants_refines :
    Spec.GoModel.Kernels.MLKEMQ.toInt = Spec.MLKEM.qInt ∧
    Spec.GoModel.Kernels.MLDSAQ.toInt = Spec.MLDSA.qInt := by
  unfold Spec.GoModel.Kernels.MLKEMQ Spec.GoModel.Kernels.MLDSAQ
  unfold Spec.MLKEM.qInt Spec.MLDSA.qInt
  decide

#print axioms kernels_constants_refines

theorem kernels_mlkem_montgomeryReduce_refines (a : Int32) :
    (Spec.GoModel.Kernels.MontgomeryReduce a).toBitVec = Spec.montgomeryReduce a.toBitVec := by
  unfold Spec.GoModel.Kernels.MontgomeryReduce Spec.montgomeryReduce Spec.mlkemQInv
  dsimp only
  rw [i32ToI16_toBitVec, sarI32_toBitVec _ 16 (by decide)]
  change ((a.toBitVec - ((i32 (i16ToInt (i16 (i32ToInt a) * (-3327 : Int16)))).toBitVec *
    (3329 : Int32).toBitVec)).sshiftRight 16).truncate 16 = _
  rw [i16ToI32_toBitVec]
  change ((a.toBitVec - ((((i16 (i32ToInt a)).toBitVec * (-3327 : Int16).toBitVec).signExtend 32) *
    (3329 : Int32).toBitVec)).sshiftRight 16).truncate 16 = _
  rw [i32ToI16_toBitVec]
  rfl

#print axioms kernels_mlkem_montgomeryReduce_refines

private theorem int16_toInt_eq_bv (x : Int16) : x.toInt = x.toBitVec.toInt := rfl
private theorem int32_toInt_eq_bv (x : Int32) : x.toInt = x.toBitVec.toInt := rfl
private theorem int64_toInt_eq_bv (x : Int64) : x.toInt = x.toBitVec.toInt := rfl
private theorem uint16_toNat_eq_bv (x : UInt16) : x.toNat = x.toBitVec.toNat := rfl
private theorem uint32_toNat_eq_bv (x : UInt32) : x.toNat = x.toBitVec.toNat := rfl

private theorem bv16_slt_iff (a b : BitVec 16) : BitVec.slt a b = true ↔ a.toInt < b.toInt := by
  simp only [BitVec.slt, decide_eq_true_eq]

private theorem bv16_sle_iff (a b : BitVec 16) : BitVec.sle a b = true ↔ a.toInt ≤ b.toInt := by
  simp only [BitVec.sle, decide_eq_true_eq]

private theorem bv32_slt_iff (a b : BitVec 32) : BitVec.slt a b = true ↔ a.toInt < b.toInt := by
  simp only [BitVec.slt, decide_eq_true_eq]

private theorem bv32_sle_iff (a b : BitVec 32) : BitVec.sle a b = true ↔ a.toInt ≤ b.toInt := by
  simp only [BitVec.sle, decide_eq_true_eq]

private theorem bv64_slt_iff (a b : BitVec 64) : BitVec.slt a b = true ↔ a.toInt < b.toInt := by
  simp only [BitVec.slt, decide_eq_true_eq]

private theorem bv64_sle_iff (a b : BitVec 64) : BitVec.sle a b = true ↔ a.toInt ≤ b.toInt := by
  simp only [BitVec.sle, decide_eq_true_eq]

private theorem bv16_ult_iff (a b : BitVec 16) : BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq]

private theorem bv32_ult_iff (a b : BitVec 32) : BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq]

private theorem bv8_ult_iff (a b : BitVec 8) : BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq]

private theorem barrett_quot_bound (a : BitVec 16) :
    let t := ((BitVec.ofNat 32 20159) * a.signExtend 32 + ((BitVec.ofNat 32 1) <<< 25)).sshiftRight 26
    (-10 : Int) ≤ t.toInt ∧ t.toInt ≤ (10 : Int) := by
  let t := ((BitVec.ofNat 32 20159) * a.signExtend 32 + ((BitVec.ofNat 32 1) <<< 25)).sshiftRight 26
  have h1 : BitVec.sle (BitVec.ofInt 32 (-10)) t = true := by bv_decide
  have h2 : BitVec.sle t (BitVec.ofNat 32 10) = true := by bv_decide
  have hi1 := (bv32_sle_iff _ _).mp h1
  have hi2 := (bv32_sle_iff _ _).mp h2
  have hc1 : (BitVec.ofInt 32 (-10)).toInt = -10 := by decide
  have hc2 : (BitVec.ofNat 32 10).toInt = 10 := by decide
  rw [hc1] at hi1
  rw [hc2] at hi2
  exact ⟨hi1, hi2⟩

theorem kernels_mlkem_montgomeryReduce_algebraic (a : Int32)
    (hlo : -109084672 ≤ a.toInt) (hhi : a.toInt < 109084672) :
    let r := Spec.GoModel.Kernels.MontgomeryReduce a;
    -3328 ≤ r.toInt ∧ r.toInt ≤ 3328 ∧
    (r.toInt * 65536) % Spec.MLKEM.qInt = a.toInt % Spec.MLKEM.qInt := by
  have hbv := kernels_mlkem_montgomeryReduce_refines a
  have hloBv : BitVec.sle (BitVec.ofInt 32 (-109084672)) a.toBitVec = true := by
    rw [bv32_sle_iff]
    have hc : (BitVec.ofInt 32 (-109084672)).toInt = -109084672 := by decide
    rw [hc]; exact hlo
  have hhiBv : BitVec.slt a.toBitVec (BitVec.ofNat 32 109084672) = true := by
    rw [bv32_slt_iff]
    have hc : (BitVec.ofNat 32 109084672).toInt = 109084672 := by decide
    rw [hc]; exact hhi
  have hcorr := Spec.montgomeryReduce_correct a.toBitVec hloBv hhiBv
  dsimp only at hcorr
  simp only [Bool.and_eq_true, beq_iff_eq] at hcorr
  have hrlo : (-3329 : Int) < (Spec.montgomeryReduce a.toBitVec).toInt := by
    have h := (bv16_slt_iff _ _).mp hcorr.1.1
    have hc : (BitVec.ofInt 16 (-3329)).toInt = -3329 := by decide
    rw [hc] at h; exact h
  have hrhi : (Spec.montgomeryReduce a.toBitVec).toInt < 3329 := by
    have h := (bv16_slt_iff _ _).mp hcorr.1.2
    have hc : (BitVec.ofNat 16 3329).toInt = 3329 := by decide
    rw [hc] at h; exact h
  have heqBv := hcorr.2
  dsimp only
  rw [int16_toInt_eq_bv, hbv]
  refine ⟨by omega, by omega, ?_⟩
  have hr32 : ((Spec.montgomeryReduce a.toBitVec).signExtend 32).toInt =
      (Spec.montgomeryReduce a.toBitVec).toInt := bv16_toInt_signExtend_32 _
  have hsh : (((Spec.montgomeryReduce a.toBitVec).signExtend 32) <<< 16).toInt =
      (Spec.montgomeryReduce a.toBitVec).toInt * 65536 := by
    have h1 : ∀ (r : BitVec 16),
        ((r.signExtend 32) <<< 16) = r.signExtend 32 * BitVec.ofNat 32 65536 := by
      intro r; bv_decide
    rw [h1 _, BitVec.toInt_mul, hr32]
    have hc : (BitVec.ofNat 32 65536).toInt = 65536 := by decide
    rw [hc]
    exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
  let ht := (a.toBitVec.truncate 16) * Spec.mlkemQInv
  have ht32 : (ht.signExtend 32).toInt = ht.toInt := bv16_toInt_signExtend_32 ht
  have htrng : -32768 ≤ ht.toInt ∧ ht.toInt < 32768 := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt := ht.isLt
    split <;> omega
  have hdiff : (((Spec.montgomeryReduce a.toBitVec).signExtend 32 <<< 16) - a.toBitVec).toInt =
      (Spec.montgomeryReduce a.toBitVec).toInt * 65536 - a.toInt := by
    rw [BitVec.toInt_sub, hsh, ← int32_toInt_eq_bv a]
    exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
  have hrhsMul : (ht.signExtend 32 * BitVec.ofNat 32 3329).toInt = ht.toInt * 3329 := by
    rw [BitVec.toInt_mul, ht32]
    have hc : (BitVec.ofNat 32 3329).toInt = 3329 := by decide
    rw [hc]
    exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
  have hrhs : (-(ht.signExtend 32 * BitVec.ofNat 32 3329)).toInt = -(ht.toInt * 3329) := by
    rw [BitVec.toInt_neg, hrhsMul]
    exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
  have hEqInt : (Spec.montgomeryReduce a.toBitVec).toInt * 65536 - a.toInt = -(ht.toInt * 3329) := by
    rw [← hdiff, ← hrhs]
    exact congrArg BitVec.toInt heqBv
  have hmul : (Spec.montgomeryReduce a.toBitVec).toInt * 65536 =
      a.toInt + Spec.MLKEM.qInt * (-ht.toInt) := by
    unfold Spec.MLKEM.qInt
    rw [Int.mul_neg, Int.mul_comm 3329 ht.toInt]
    omega
  rw [hmul, Int.add_mul_emod_self_left]

#print axioms kernels_mlkem_montgomeryReduce_algebraic

theorem kernels_mlkem_barrettReduce_refines (a : Int16) :
    let r := Spec.GoModel.Kernels.BarrettReduce a
    r.toBitVec = Spec.barrettReduce a.toBitVec ∧
    -1664 ≤ r.toInt ∧ r.toInt ≤ 1664 ∧
    r.toInt % Spec.MLKEM.qInt = a.toInt % Spec.MLKEM.qInt := by
  have hbv : (Spec.GoModel.Kernels.BarrettReduce a).toBitVec = Spec.barrettReduce a.toBitVec := by
    unfold Spec.GoModel.Kernels.BarrettReduce Spec.barrettReduce
    dsimp only
    rw [i32ToI16_toBitVec]
    change ((i32 (i16ToInt a)).toBitVec -
      ((sarI32 ((20159 : Int32) * (i32 (i16ToInt a)) + (33554432 : Int32)) 26).toBitVec *
        (3329 : Int32).toBitVec)).truncate 16 = _
    rw [sarI32_toBitVec _ 26 (by decide)]
    change ((i32 (i16ToInt a)).toBitVec -
      ((((20159 : Int32).toBitVec * (i32 (i16ToInt a)).toBitVec + (33554432 : Int32).toBitVec).sshiftRight 26) *
        (3329 : Int32).toBitVec)).truncate 16 = _
    rw [i16ToI32_toBitVec]
    rfl
  have hcorr := Spec.barrettReduce_correct a.toBitVec
  dsimp only at hcorr
  simp only [Bool.and_eq_true, beq_iff_eq] at hcorr
  have hlo : (-1664 : Int) ≤ (Spec.barrettReduce a.toBitVec).toInt := by
    have h := (bv16_sle_iff _ _).mp hcorr.1.1
    have hc : (BitVec.ofInt 16 (-1664)).toInt = -1664 := by decide
    rw [hc] at h; exact h
  have hhi : (Spec.barrettReduce a.toBitVec).toInt ≤ 1664 := by
    have h := (bv16_sle_iff _ _).mp hcorr.1.2
    have hc : (BitVec.ofNat 16 1664).toInt = 1664 := by decide
    rw [hc] at h; exact h
  dsimp only
  refine ⟨hbv, ?_, ?_, ?_⟩
  · rw [int16_toInt_eq_bv, hbv]; exact hlo
  · rw [int16_toInt_eq_bv, hbv]; exact hhi
  · rw [int16_toInt_eq_bv, hbv]
    let t := ((BitVec.ofNat 32 20159) * a.toBitVec.signExtend 32 + ((BitVec.ofNat 32 1) <<< 25)).sshiftRight 26
    have ht_rng : -10 ≤ t.toInt ∧ t.toInt ≤ 10 := barrett_quot_bound a.toBitVec
    have ha_rng : -32768 ≤ a.toInt ∧ a.toInt < 32768 := by
      rw [int16_toInt_eq_bv, BitVec.toInt_eq_toNat_cond]
      have hlt := a.toBitVec.isLt
      split <;> omega
    have ha32 : (a.toBitVec.signExtend 32).toInt = a.toInt := bv16_toInt_signExtend_32 a.toBitVec
    have hr32 : ((Spec.barrettReduce a.toBitVec).signExtend 32).toInt = (Spec.barrettReduce a.toBitVec).toInt :=
      bv16_toInt_signExtend_32 _
    have hlhs : (a.toBitVec.signExtend 32 - (Spec.barrettReduce a.toBitVec).signExtend 32).toInt =
        a.toInt - (Spec.barrettReduce a.toBitVec).toInt := by
      rw [BitVec.toInt_sub, ha32, hr32]
      exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
    have hrhs : (t * BitVec.ofNat 32 3329).toInt = t.toInt * 3329 := by
      rw [BitVec.toInt_mul]
      have hc : (BitVec.ofNat 32 3329).toInt = 3329 := by decide
      rw [hc]
      exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
    have hEqInt : a.toInt - (Spec.barrettReduce a.toBitVec).toInt = t.toInt * 3329 := by
      rw [← hlhs, ← hrhs]
      exact congrArg BitVec.toInt hcorr.2
    have hsum : a.toInt = (Spec.barrettReduce a.toBitVec).toInt + Spec.MLKEM.qInt * t.toInt := by
      unfold Spec.MLKEM.qInt
      rw [Int.mul_comm 3329 t.toInt]
      omega
    rw [hsum, Int.add_mul_emod_self_left]

#print axioms kernels_mlkem_barrettReduce_refines

theorem kernels_mlkem_canonicalize_refines (a : Int16) :
    let r := Spec.GoModel.Kernels.MLKEMCanonicalize a
    r.toBitVec = Spec.mlkemCanonicalize a.toBitVec ∧
    r.toNat < 3329 ∧
    (r.toNat : Int) % Spec.MLKEM.qInt = a.toInt % Spec.MLKEM.qInt := by
  have hbv : (Spec.GoModel.Kernels.MLKEMCanonicalize a).toBitVec = Spec.mlkemCanonicalize a.toBitVec := by
    unfold Spec.GoModel.Kernels.MLKEMCanonicalize Spec.mlkemCanonicalize
    dsimp only
    rw [i32ToU16_toBitVec]
    change (((i32 (i16ToInt a)).toBitVec -
        (sarI32 ((20159 : Int32) * (i32 (i16ToInt a)) + (33554432 : Int32)) 26).toBitVec * (3329 : Int32).toBitVec) +
        ((sarI32 ((i32 (i16ToInt a)) - (sarI32 ((20159 : Int32) * (i32 (i16ToInt a)) + (33554432 : Int32)) 26) * (3329 : Int32)) 31).toBitVec &&&
          (3329 : Int32).toBitVec)).truncate 16 = _
    rw [sarI32_toBitVec _ 31 (by decide), sarI32_toBitVec _ 26 (by decide)]
    change (((i32 (i16ToInt a)).toBitVec -
        (((20159 : Int32).toBitVec * (i32 (i16ToInt a)).toBitVec + (33554432 : Int32).toBitVec).sshiftRight 26) * (3329 : Int32).toBitVec) +
        ((((i32 (i16ToInt a)).toBitVec -
          (((20159 : Int32).toBitVec * (i32 (i16ToInt a)).toBitVec + (33554432 : Int32).toBitVec).sshiftRight 26) * (3329 : Int32).toBitVec).sshiftRight 31) &&&
          (3329 : Int32).toBitVec)).truncate 16 = _
    rw [i16ToI32_toBitVec]
    rfl
  have hcorr := Spec.mlkemCanonicalize_correct a.toBitVec
  dsimp only at hcorr
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcorr
  have hlt : (Spec.mlkemCanonicalize a.toBitVec).toNat < 3329 := (bv16_ult_iff _ _).mp hcorr.1
  dsimp only
  refine ⟨hbv, ?_, ?_⟩
  · rw [uint16_toNat_eq_bv, hbv]; exact hlt
  · rw [uint16_toNat_eq_bv, hbv]
    let t := ((BitVec.ofNat 32 20159) * a.toBitVec.signExtend 32 + ((BitVec.ofNat 32 1) <<< 25)).sshiftRight 26
    have ht_rng : -10 ≤ t.toInt ∧ t.toInt ≤ 10 := barrett_quot_bound a.toBitVec
    have ha_rng : -32768 ≤ a.toInt ∧ a.toInt < 32768 := by
      rw [int16_toInt_eq_bv, BitVec.toInt_eq_toNat_cond]
      have hltA := a.toBitVec.isLt
      split <;> omega
    have ha32 : (a.toBitVec.signExtend 32).toInt = a.toInt := bv16_toInt_signExtend_32 a.toBitVec
    have hr32 : ((Spec.mlkemCanonicalize a.toBitVec).zeroExtend 32).toInt =
        ((Spec.mlkemCanonicalize a.toBitVec).toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
      have hm : (Spec.mlkemCanonicalize a.toBitVec).toNat % 2 ^ 32 = (Spec.mlkemCanonicalize a.toBitVec).toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hlt2 : 2 * (Spec.mlkemCanonicalize a.toBitVec).toNat < 2 ^ 32 := by omega
      rw [if_pos hlt2]
    have hlhs : (a.toBitVec.signExtend 32 - (Spec.mlkemCanonicalize a.toBitVec).zeroExtend 32).toInt =
        a.toInt - ((Spec.mlkemCanonicalize a.toBitVec).toNat : Int) := by
      rw [BitVec.toInt_sub, ha32, hr32]
      exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
    cases hcorr.2 with
    | inl heq =>
      have hrhs : (t * BitVec.ofNat 32 3329).toInt = t.toInt * 3329 := by
        rw [BitVec.toInt_mul]
        have hc : (BitVec.ofNat 32 3329).toInt = 3329 := by decide
        rw [hc]
        exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
      have hEqInt : a.toInt - ((Spec.mlkemCanonicalize a.toBitVec).toNat : Int) = t.toInt * 3329 := by
        rw [← hlhs, ← hrhs]
        exact congrArg BitVec.toInt heq
      have hsum : a.toInt = ((Spec.mlkemCanonicalize a.toBitVec).toNat : Int) + Spec.MLKEM.qInt * t.toInt := by
        unfold Spec.MLKEM.qInt; rw [Int.mul_comm 3329 t.toInt]; omega
      rw [hsum, Int.add_mul_emod_self_left]
    | inr heq =>
      have ht1 : (t - BitVec.ofNat 32 1).toInt = t.toInt - 1 := by
        rw [BitVec.toInt_sub]
        have hc : (BitVec.ofNat 32 1).toInt = 1 := by decide
        rw [hc]
        exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
      have hrhs : ((t - BitVec.ofNat 32 1) * BitVec.ofNat 32 3329).toInt = (t.toInt - 1) * 3329 := by
        rw [BitVec.toInt_mul, ht1]
        have hc : (BitVec.ofNat 32 3329).toInt = 3329 := by decide
        rw [hc]
        exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)
      have hEqInt : a.toInt - ((Spec.mlkemCanonicalize a.toBitVec).toNat : Int) = (t.toInt - 1) * 3329 := by
        rw [← hlhs, ← hrhs]
        exact congrArg BitVec.toInt heq
      have hsum : a.toInt = ((Spec.mlkemCanonicalize a.toBitVec).toNat : Int) + Spec.MLKEM.qInt * (t.toInt - 1) := by
        unfold Spec.MLKEM.qInt; rw [Int.mul_comm 3329 (t.toInt - 1)]; omega
      rw [hsum, Int.add_mul_emod_self_left]

#print axioms kernels_mlkem_canonicalize_refines

theorem kernels_mlkem_pack12Pair_refines (t0 t1 : UInt16) :
    (Spec.GoModel.Kernels.MLKEMPack12Pair t0 t1).toBitVec =
      Spec.mlkemPack12Pair t0.toBitVec t1.toBitVec := by
  unfold Spec.GoModel.Kernels.MLKEMPack12Pair Spec.mlkemPack12Pair
  dsimp only
  rw [UInt32.toBitVec_or, UInt32.toBitVec_and, shlU32_toBitVec _ 12 (by decide),
    UInt32.toBitVec_and, u16ToU32_toBitVec, u16ToU32_toBitVec]
  rfl

#print axioms kernels_mlkem_pack12Pair_refines

theorem kernels_mlkem_compress_decompress_1_refines (x : UInt16) (y : UInt8)
    (hx : x.toNat < 3329) (hy : y.toNat < 2) :
    (Spec.GoModel.Kernels.Compress1 x).toBitVec = Spec.compress1 x.toBitVec ∧
    (Spec.GoModel.Kernels.Compress1 x).toBitVec = Spec.compress1Reference x.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress1 y).toBitVec = Spec.decompress1 y.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress1 y).toBitVec = Spec.decompress1Reference y.toBitVec := by
  have hc : (Spec.GoModel.Kernels.Compress1 x).toBitVec = Spec.compress1 x.toBitVec := by
    unfold Spec.GoModel.Kernels.Compress1 Spec.compress1
    dsimp only
    rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 27 (by decide)]
    change (((((shlU32 (u16ToU32 x) 1).toBitVec + 1665#32) * 40317#32) >>> 27) &&& 1#32).truncate 8 = _
    rw [shlU32_toBitVec _ 1 (by decide), u16ToU32_toBitVec]
  have hd : (Spec.GoModel.Kernels.Decompress1 y).toBitVec = Spec.decompress1 y.toBitVec := by
    unfold Spec.GoModel.Kernels.Decompress1 Spec.decompress1
    dsimp only
    change ((u8ToU16 y).toBitVec &&& 1#16) * 1665#16 = _
    rw [u8ToU16_toBitVec]
  have hcRef := Spec.compress1_correct x.toBitVec ((bv16_ult_iff _ _).mpr hx)
  have hdRef := Spec.decompress1_correct y.toBitVec ((bv8_ult_iff _ _).mpr hy)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcRef hdRef
  exact ⟨hc, hc.trans hcRef.2, hd, hd.trans hdRef.2⟩

#print axioms kernels_mlkem_compress_decompress_1_refines

theorem kernels_mlkem_compress_decompress_4_refines (x : UInt16) (y : UInt8)
    (hx : x.toNat < 3329) (hy : y.toNat < 16) :
    (Spec.GoModel.Kernels.Compress4 x).toBitVec = Spec.compress4 x.toBitVec ∧
    (Spec.GoModel.Kernels.Compress4 x).toBitVec = Spec.compress4Reference x.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress4 y).toBitVec = Spec.decompress4 y.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress4 y).toBitVec = Spec.decompress4Reference y.toBitVec := by
  have hc : (Spec.GoModel.Kernels.Compress4 x).toBitVec = Spec.compress4 x.toBitVec := by
    unfold Spec.GoModel.Kernels.Compress4 Spec.compress4
    dsimp only
    rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 27 (by decide)]
    change (((((shlU32 (u16ToU32 x) 4).toBitVec + 1665#32) * 40317#32) >>> 27) &&& 15#32).truncate 8 = _
    rw [shlU32_toBitVec _ 4 (by decide), u16ToU32_toBitVec]
  have hd : (Spec.GoModel.Kernels.Decompress4 y).toBitVec = Spec.decompress4 y.toBitVec := by
    unfold Spec.GoModel.Kernels.Decompress4 Spec.decompress4
    dsimp only
    rw [u32ToU16_toBitVec, shrU32_toBitVec _ 4 (by decide)]
    change ((((u8ToU32 y).toBitVec * 3329#32 + 8#32) >>> 4)).truncate 16 = _
    rw [u8ToU32_toBitVec]
  have hcRef := Spec.compress4_correct x.toBitVec ((bv16_ult_iff _ _).mpr hx)
  have hdRef := Spec.decompress4_correct y.toBitVec ((bv8_ult_iff _ _).mpr hy)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcRef hdRef
  exact ⟨hc, hc.trans hcRef.2, hd, hd.trans hdRef.2⟩

#print axioms kernels_mlkem_compress_decompress_4_refines

theorem kernels_mlkem_compress_decompress_5_refines (x : UInt16) (y : UInt8)
    (hx : x.toNat < 3329) (hy : y.toNat < 32) :
    (Spec.GoModel.Kernels.Compress5 x).toBitVec = Spec.compress5 x.toBitVec ∧
    (Spec.GoModel.Kernels.Compress5 x).toBitVec = Spec.compress5Reference x.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress5 y).toBitVec = Spec.decompress5 y.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress5 y).toBitVec = Spec.decompress5Reference y.toBitVec := by
  have hc : (Spec.GoModel.Kernels.Compress5 x).toBitVec = Spec.compress5 x.toBitVec := by
    unfold Spec.GoModel.Kernels.Compress5 Spec.compress5
    dsimp only
    rw [u64ToU8_toBitVec, UInt64.toBitVec_and, shrU64_toBitVec _ 28 (by decide)]
    change (((((shlU64 (u16ToU64 x) 5).toBitVec + 1665#64) * 80635#64) >>> 28) &&& 31#64).truncate 8 = _
    rw [shlU64_toBitVec _ 5 (by decide), u16ToU64_toBitVec]
  have hd : (Spec.GoModel.Kernels.Decompress5 y).toBitVec = Spec.decompress5 y.toBitVec := by
    unfold Spec.GoModel.Kernels.Decompress5 Spec.decompress5
    dsimp only
    rw [u32ToU16_toBitVec, shrU32_toBitVec _ 5 (by decide)]
    change ((((u8ToU32 y).toBitVec * 3329#32 + 16#32) >>> 5)).truncate 16 = _
    rw [u8ToU32_toBitVec]
  have hcRef := Spec.compress5_correct x.toBitVec ((bv16_ult_iff _ _).mpr hx)
  have hdRef := Spec.decompress5_correct y.toBitVec ((bv8_ult_iff _ _).mpr hy)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcRef hdRef
  exact ⟨hc, hc.trans hcRef.2, hd, hd.trans hdRef.2⟩

#print axioms kernels_mlkem_compress_decompress_5_refines

theorem kernels_mlkem_compress_decompress_10_refines (x y : UInt16)
    (hx : x.toNat < 3329) (hy : y.toNat < 1024) :
    (Spec.GoModel.Kernels.Compress10 x).toBitVec = Spec.compress10 x.toBitVec ∧
    (Spec.GoModel.Kernels.Compress10 x).toBitVec = Spec.compress10Reference x.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress10 y).toBitVec = Spec.decompress10 y.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress10 y).toBitVec = Spec.decompress10Reference y.toBitVec := by
  have hc : (Spec.GoModel.Kernels.Compress10 x).toBitVec = Spec.compress10 x.toBitVec := by
    unfold Spec.GoModel.Kernels.Compress10 Spec.compress10
    dsimp only
    rw [u64ToU16_toBitVec, UInt64.toBitVec_and, shrU64_toBitVec _ 32 (by decide)]
    change (((((shlU64 (u16ToU64 x) 10).toBitVec + 1665#64) * 1290167#64) >>> 32) &&& 1023#64).truncate 16 = _
    rw [shlU64_toBitVec _ 10 (by decide), u16ToU64_toBitVec]
  have hd : (Spec.GoModel.Kernels.Decompress10 y).toBitVec = Spec.decompress10 y.toBitVec := by
    unfold Spec.GoModel.Kernels.Decompress10 Spec.decompress10
    dsimp only
    rw [u32ToU16_toBitVec, shrU32_toBitVec _ 10 (by decide)]
    change ((((u16ToU32 y).toBitVec * 3329#32 + 512#32) >>> 10)).truncate 16 = _
    rw [u16ToU32_toBitVec]
  have hcRef := Spec.compress10_correct x.toBitVec ((bv16_ult_iff _ _).mpr hx)
  have hdRef := Spec.decompress10_correct y.toBitVec ((bv16_ult_iff _ _).mpr hy)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcRef hdRef
  exact ⟨hc, hc.trans hcRef.2, hd, hd.trans hdRef.2⟩

#print axioms kernels_mlkem_compress_decompress_10_refines

theorem kernels_mlkem_compress_decompress_11_refines (x y : UInt16)
    (hx : x.toNat < 3329) (hy : y.toNat < 2048) :
    (Spec.GoModel.Kernels.Compress11 x).toBitVec = Spec.compress11 x.toBitVec ∧
    (Spec.GoModel.Kernels.Compress11 x).toBitVec = Spec.compress11Reference x.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress11 y).toBitVec = Spec.decompress11 y.toBitVec ∧
    (Spec.GoModel.Kernels.Decompress11 y).toBitVec = Spec.decompress11Reference y.toBitVec := by
  have hc : (Spec.GoModel.Kernels.Compress11 x).toBitVec = Spec.compress11 x.toBitVec := by
    unfold Spec.GoModel.Kernels.Compress11 Spec.compress11
    dsimp only
    rw [u64ToU16_toBitVec, UInt64.toBitVec_and, shrU64_toBitVec _ 34 (by decide)]
    change (((((shlU64 (u16ToU64 x) 11).toBitVec + 1665#64) * 5160669#64) >>> 34) &&& 2047#64).truncate 16 = _
    rw [shlU64_toBitVec _ 11 (by decide), u16ToU64_toBitVec]
  have hd : (Spec.GoModel.Kernels.Decompress11 y).toBitVec = Spec.decompress11 y.toBitVec := by
    unfold Spec.GoModel.Kernels.Decompress11 Spec.decompress11
    dsimp only
    rw [u32ToU16_toBitVec, shrU32_toBitVec _ 11 (by decide)]
    change ((((u16ToU32 y).toBitVec * 3329#32 + 1024#32) >>> 11)).truncate 16 = _
    rw [u16ToU32_toBitVec]
  have hcRef := Spec.compress11_correct x.toBitVec ((bv16_ult_iff _ _).mpr hx)
  have hdRef := Spec.decompress11_correct y.toBitVec ((bv16_ult_iff _ _).mpr hy)
  simp only [Bool.and_eq_true, beq_iff_eq] at hcRef hdRef
  exact ⟨hc, hc.trans hcRef.2, hd, hd.trans hdRef.2⟩

#print axioms kernels_mlkem_compress_decompress_11_refines

set_option maxRecDepth 2048 in
theorem kernels_mlkemZetas_refines :
    Spec.GoModel.Kernels.mlkemZetas.size = 128 ∧
    ∀ k : Fin 128,
      let z := (getArr Spec.GoModel.Kernels.mlkemZetas (k.val : Int)).toInt
      z % Spec.MLKEM.qInt = (Spec.MLKEM.nttZeta k.val * 65536) % Spec.MLKEM.qInt ∧
      -1664 ≤ z ∧ z ≤ 1664 := by
  refine ⟨by decide, ?_⟩
  exact Spec.MLKEM.checkPow2_fin 7 (fun i =>
      let z := (getArr Spec.GoModel.Kernels.mlkemZetas (i : Int)).toInt
      z % Spec.MLKEM.qInt = (Spec.MLKEM.nttZeta i * 65536) % Spec.MLKEM.qInt ∧
      -1664 ≤ z ∧ z ≤ 1664) (by decide)

#print axioms kernels_mlkemZetas_refines

theorem kernels_mldsa_montgomeryReduce_refines (a : Int64) :
    (Spec.GoModel.Kernels.MLDSAMontgomeryReduce a).toBitVec = Spec.mldsaMontgomeryReduce a.toBitVec := by
  unfold Spec.GoModel.Kernels.MLDSAMontgomeryReduce Spec.mldsaMontgomeryReduce
  dsimp only
  rw [i64ToI32_toBitVec, sarI64_toBitVec _ 32 (by decide)]
  change ((a.toBitVec - ((i64 (i32ToInt (i32 (i64ToInt a) * (58728449 : Int32)))).toBitVec *
    (8380417 : Int64).toBitVec)).sshiftRight 32).truncate 32 = _
  rw [i32ToI64_toBitVec]
  change ((a.toBitVec - ((((i32 (i64ToInt a)).toBitVec * (58728449 : Int32).toBitVec).signExtend 64) *
    (8380417 : Int64).toBitVec)).sshiftRight 32).truncate 32 = _
  rw [i64ToI32_toBitVec]
  rfl

#print axioms kernels_mldsa_montgomeryReduce_refines

theorem kernels_mldsa_montgomeryReduce_algebraic (a : Int64)
    (hlo : -17996808470921216 ≤ a.toInt) (hhi : a.toInt < 17996808470921216) :
    let r := Spec.GoModel.Kernels.MLDSAMontgomeryReduce a;
    -8380416 ≤ r.toInt ∧ r.toInt ≤ 8380416 ∧
    (r.toInt * 4294967296) % Spec.MLDSA.qInt = a.toInt % Spec.MLDSA.qInt := by
  have hbv := kernels_mldsa_montgomeryReduce_refines a
  have hloBv : BitVec.sle (BitVec.ofInt 64 (-17996808470921216)) a.toBitVec = true := by
    rw [bv64_sle_iff]
    have hc : (BitVec.ofInt 64 (-17996808470921216)).toInt = -17996808470921216 := by decide
    rw [hc]; exact hlo
  have hhiBv : BitVec.slt a.toBitVec (BitVec.ofNat 64 17996808470921216) = true := by
    rw [bv64_slt_iff]
    have hc : (BitVec.ofNat 64 17996808470921216).toInt = 17996808470921216 := by decide
    rw [hc]; exact hhi
  have hcorr := Spec.mldsaMontgomeryReduce_correct a.toBitVec hloBv hhiBv
  dsimp only at hcorr
  simp only [Bool.and_eq_true, beq_iff_eq] at hcorr
  have hrlo : (-8380417 : Int) < (Spec.mldsaMontgomeryReduce a.toBitVec).toInt := by
    have h := (bv32_slt_iff _ _).mp hcorr.1.1
    have hc : (BitVec.ofInt 32 (-8380417)).toInt = -8380417 := by decide
    rw [hc] at h; exact h
  have hrhi : (Spec.mldsaMontgomeryReduce a.toBitVec).toInt < 8380417 := by
    have h := (bv32_slt_iff _ _).mp hcorr.1.2
    have hc : (BitVec.ofNat 32 8380417).toInt = 8380417 := by decide
    rw [hc] at h; exact h
  dsimp only
  rw [int32_toInt_eq_bv, hbv]
  refine ⟨by omega, by omega, ?_⟩
  have hr64 : ((Spec.mldsaMontgomeryReduce a.toBitVec).signExtend 64).toInt =
      (Spec.mldsaMontgomeryReduce a.toBitVec).toInt := bv32_toInt_signExtend_64 _
  have hsh : (((Spec.mldsaMontgomeryReduce a.toBitVec).signExtend 64) <<< 32).toInt =
      (Spec.mldsaMontgomeryReduce a.toBitVec).toInt * 4294967296 := by
    have h1 : ∀ (r : BitVec 32),
        ((r.signExtend 64) <<< 32) = r.signExtend 64 * BitVec.ofNat 64 4294967296 := by
      intro r; bv_decide
    rw [h1 _, BitVec.toInt_mul, hr64]
    have hc : (BitVec.ofNat 64 4294967296).toInt = 4294967296 := by decide
    rw [hc]
    exact int_bmod_eq_self _ (2 ^ 64) (by decide) (by omega) (by omega)
  let t := (a.toBitVec.truncate 32) * BitVec.ofNat 32 58728449
  have ht64 : (t.signExtend 64).toInt = t.toInt := bv32_toInt_signExtend_64 t
  have htrng : -2147483648 ≤ t.toInt ∧ t.toInt < 2147483648 := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt := t.isLt
    split <;> omega
  have hdiff : (((Spec.mldsaMontgomeryReduce a.toBitVec).signExtend 64 <<< 32) - a.toBitVec).toInt =
      (Spec.mldsaMontgomeryReduce a.toBitVec).toInt * 4294967296 - a.toInt := by
    rw [BitVec.toInt_sub, hsh, ← int64_toInt_eq_bv a]
    exact int_bmod_eq_self _ (2 ^ 64) (by decide) (by omega) (by omega)
  have hrhsMul : (t.signExtend 64 * BitVec.ofNat 64 8380417).toInt = t.toInt * 8380417 := by
    rw [BitVec.toInt_mul, ht64]
    have hc : (BitVec.ofNat 64 8380417).toInt = 8380417 := by decide
    rw [hc]
    exact int_bmod_eq_self _ (2 ^ 64) (by decide) (by omega) (by omega)
  have hrhs : (-(t.signExtend 64 * BitVec.ofNat 64 8380417)).toInt = -(t.toInt * 8380417) := by
    rw [BitVec.toInt_neg, hrhsMul]
    exact int_bmod_eq_self _ (2 ^ 64) (by decide) (by omega) (by omega)
  have hEqInt : (Spec.mldsaMontgomeryReduce a.toBitVec).toInt * 4294967296 - a.toInt = -(t.toInt * 8380417) := by
    rw [← hdiff, ← hrhs]
    exact congrArg BitVec.toInt hcorr.2
  have hmul : (Spec.mldsaMontgomeryReduce a.toBitVec).toInt * 4294967296 =
      a.toInt + Spec.MLDSA.qInt * (-t.toInt) := by
    unfold Spec.MLDSA.qInt
    rw [Int.mul_neg, Int.mul_comm 8380417 t.toInt]
    omega
  rw [hmul, Int.add_mul_emod_self_left]

#print axioms kernels_mldsa_montgomeryReduce_algebraic

theorem kernels_mldsa_reduce32_and_freeze_refines (a : Int32) :
    (Spec.GoModel.Kernels.MLDSAReduce32 a).toBitVec = Spec.mldsaReduce32 a.toBitVec ∧
    (Spec.GoModel.Kernels.MLDSAFreeze a).toBitVec = Spec.mldsaFreeze a.toBitVec := by
  constructor
  · unfold Spec.GoModel.Kernels.MLDSAReduce32 Spec.mldsaReduce32
    dsimp only
    rw [i64ToI32_toBitVec]
    change ((i64 (i32ToInt a)).toBitVec -
      (i64 (i32ToInt (sarI32 (a + (4194304 : Int32)) 23))).toBitVec * (8380417 : Int64).toBitVec).truncate 32 = _
    rw [i32ToI64_toBitVec, i32ToI64_toBitVec, sarI32_toBitVec _ 23 (by decide)]
    rfl
  · unfold Spec.GoModel.Kernels.MLDSAFreeze Spec.mldsaFreeze
    dsimp only
    rw [i64ToU32_toBitVec]
    change (((i64 (i32ToInt a)).toBitVec -
        (i64 (i32ToInt (sarI32 (a + (4194304 : Int32)) 23))).toBitVec * (8380417 : Int64).toBitVec) +
        ((sarI64 ((i64 (i32ToInt a)) - (i64 (i32ToInt (sarI32 (a + (4194304 : Int32)) 23))) * (8380417 : Int64)) 63).toBitVec &&&
          (8380417 : Int64).toBitVec)).truncate 32 = _
    rw [sarI64_toBitVec _ 63 (by decide)]
    change (((i64 (i32ToInt a)).toBitVec -
        (i64 (i32ToInt (sarI32 (a + (4194304 : Int32)) 23))).toBitVec * (8380417 : Int64).toBitVec) +
        ((((i64 (i32ToInt a)).toBitVec -
          (i64 (i32ToInt (sarI32 (a + (4194304 : Int32)) 23))).toBitVec * (8380417 : Int64).toBitVec).sshiftRight 63) &&&
          (8380417 : Int64).toBitVec)).truncate 32 = _
    rw [i32ToI64_toBitVec, i32ToI64_toBitVec, sarI32_toBitVec _ 23 (by decide)]
    rfl

#print axioms kernels_mldsa_reduce32_and_freeze_refines

theorem kernels_mldsa_power2Round_refines (a : UInt32) (ha : a.toNat < 8380417) :
    (Spec.GoModel.Kernels.MLDSAPower2RoundPacked a).toBitVec = Spec.mldsaPower2RoundPacked a.toBitVec ∧
    let (a1, a0) := Spec.GoModel.Kernels.MLDSAPower2Round a
    let (s1, s0) := Spec.MLDSA.power2RoundSpec a.toBitVec
    a1.toBitVec = s1 ∧ a0.toBitVec = s0 ∧
    a1.toNat < 1024 ∧ -4095 ≤ a0.toInt ∧ a0.toInt ≤ 4096 ∧
    (a1.toNat : Int) * 8192 + a0.toInt = (a.toNat : Int) := by
  have hp : (Spec.GoModel.Kernels.MLDSAPower2RoundPacked a).toBitVec = Spec.mldsaPower2RoundPacked a.toBitVec := by
    unfold Spec.GoModel.Kernels.MLDSAPower2RoundPacked Spec.mldsaPower2RoundPacked
    dsimp only
    rw [UInt64.toBitVec_or, shlU64_toBitVec _ 32 (by decide), u32ToU64_toBitVec, u32ToU64_toBitVec,
      i64ToU32_toBitVec]
    change ((shrU32 (a + 4095) 13).toBitVec.zeroExtend 64 <<< 32) |||
      ((((i64 (u32ToInt a)).toBitVec - (shlI64 (i64 (u32ToInt (shrU32 (a + 4095) 13))) 13).toBitVec).truncate 32).zeroExtend 64) = _
    rw [shlI64_toBitVec _ 13 (by decide), u32ToI64_toBitVec, u32ToI64_toBitVec,
      shrU32_toBitVec _ 13 (by decide), u32_add_toBitVec]
    rfl
  have hcorr := Spec.mldsaPower2RoundPacked_correct a.toBitVec ((bv32_ult_iff _ _).mpr ha)
  dsimp only at hcorr
  simp only [Bool.and_eq_true, beq_iff_eq] at hcorr
  have ha1_eq : (Spec.GoModel.Kernels.MLDSAPower2Round a).1.toBitVec =
      (Spec.MLDSA.power2RoundSpec a.toBitVec).1 := by
    unfold Spec.GoModel.Kernels.MLDSAPower2Round Spec.MLDSA.power2RoundSpec
    dsimp only
    rw [u64ToU32_toBitVec, shrU64_toBitVec _ 32 (by decide), hp]
    unfold Spec.mldsaPower2RoundPacked
    bv_decide
  have ha0_eq : (Spec.GoModel.Kernels.MLDSAPower2Round a).2.toBitVec =
      (Spec.MLDSA.power2RoundSpec a.toBitVec).2 := by
    unfold Spec.GoModel.Kernels.MLDSAPower2Round Spec.MLDSA.power2RoundSpec
    dsimp only
    change (u64ToU32 (Spec.GoModel.Kernels.MLDSAPower2RoundPacked a)).toBitVec = _
    rw [u64ToU32_toBitVec, hp]
    unfold Spec.mldsaPower2RoundPacked
    bv_decide
  have h1 : (Spec.GoModel.Kernels.MLDSAPower2Round a).1.toBitVec =
      (Spec.mldsaPower2RoundPacked a.toBitVec >>> 32).truncate 32 := by
    unfold Spec.GoModel.Kernels.MLDSAPower2Round
    dsimp only
    rw [u64ToU32_toBitVec, shrU64_toBitVec _ 32 (by decide), hp]
  have h0 : (Spec.GoModel.Kernels.MLDSAPower2Round a).2.toBitVec =
      (Spec.mldsaPower2RoundPacked a.toBitVec).truncate 32 := by
    unfold Spec.GoModel.Kernels.MLDSAPower2Round
    dsimp only
    change (u64ToU32 (Spec.GoModel.Kernels.MLDSAPower2RoundPacked a)).toBitVec = _
    rw [u64ToU32_toBitVec, hp]
  have ha1_lt : (Spec.GoModel.Kernels.MLDSAPower2Round a).1.toNat < 1024 := by
    rw [uint32_toNat_eq_bv, h1]
    exact (bv32_ult_iff _ _).mp hcorr.1.1.2
  have ha0_lo : -4095 ≤ (Spec.GoModel.Kernels.MLDSAPower2Round a).2.toInt := by
    rw [int32_toInt_eq_bv, h0]
    have h := (bv32_sle_iff _ _).mp hcorr.1.2
    have hc : (BitVec.ofInt 32 (-4095)).toInt = -4095 := by decide
    rw [hc] at h; exact h
  have ha0_hi : (Spec.GoModel.Kernels.MLDSAPower2Round a).2.toInt ≤ 4096 := by
    rw [int32_toInt_eq_bv, h0]
    have h := (bv32_sle_iff _ _).mp hcorr.2
    have hc : (BitVec.ofNat 32 4096).toInt = 4096 := by decide
    rw [hc] at h; exact h
  have hrec : ((Spec.GoModel.Kernels.MLDSAPower2Round a).1.toNat : Int) * 8192 +
      (Spec.GoModel.Kernels.MLDSAPower2Round a).2.toInt = (a.toNat : Int) := by
    have hrecBv : ((Spec.GoModel.Kernels.MLDSAPower2Round a).1.toBitVec <<< 13) +
        (Spec.GoModel.Kernels.MLDSAPower2Round a).2.toBitVec = a.toBitVec := by
      rw [h1, h0]; exact hcorr.1.1.1
    have hsh : ((Spec.GoModel.Kernels.MLDSAPower2Round a).1.toBitVec <<< 13).toInt =
        ((Spec.GoModel.Kernels.MLDSAPower2Round a).1.toNat : Int) * 8192 := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hm : (Spec.GoModel.Kernels.MLDSAPower2Round a).1.toBitVec.toNat * 2 ^ 13 % 2 ^ 32 =
          (Spec.GoModel.Kernels.MLDSAPower2Round a).1.toNat * 8192 := by
        change (Spec.GoModel.Kernels.MLDSAPower2Round a).1.toNat * 8192 % 4294967296 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm, if_pos (by omega)]
      omega
    have haInt : a.toBitVec.toInt = (a.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      change (if 2 * a.toNat < 2 ^ 32 then (a.toNat : Int) else _) = _
      rw [if_pos (by omega)]
    have hadd := congrArg BitVec.toInt hrecBv
    rw [BitVec.toInt_add, hsh, haInt] at hadd
    change Int.bmod (((Spec.GoModel.Kernels.MLDSAPower2Round a).1.toNat : Int) * 8192 +
      (Spec.GoModel.Kernels.MLDSAPower2Round a).2.toInt) (2 ^ 32) = (a.toNat : Int) at hadd
    rw [int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)] at hadd
    exact hadd
  exact ⟨hp, ha1_eq, ha0_eq, ha1_lt, ha0_lo, ha0_hi, hrec⟩

#print axioms kernels_mldsa_power2Round_refines

private theorem mldsaDecompose261888Packed_bv (r : UInt32) :
    (Spec.GoModel.Kernels.MLDSADecompose261888Packed r).toBitVec =
      Spec.mldsaDecompose261888Packed r.toBitVec := by
  unfold Spec.GoModel.Kernels.MLDSADecompose261888Packed Spec.mldsaDecompose261888Packed
  dsimp only
  simp only [UInt64.toBitVec_or, shlU64_toBitVec _ 32 (by decide), u32ToU64_toBitVec,
    i64ToU64_toBitVec, i64ToU32_toBitVec,
    i64_add_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, i64_and_toBitVec,
    sarI64_toBitVec _ 63 (by decide), sarI64_toBitVec _ 22 (by decide),
    sarI64_toBitVec _ 7 (by decide), u32ToI64_toBitVec,
    show (127 : Int64).toBitVec = 127#64 from rfl,
    show (1025 : Int64).toBitVec = 1025#64 from rfl,
    show (2097152 : Int64).toBitVec = 2097152#64 from rfl,
    show (15 : Int64).toBitVec = 15#64 from rfl,
    show (523776 : Int64).toBitVec = 523776#64 from rfl,
    show (4190208 : Int64).toBitVec = 4190208#64 from rfl,
    show (8380417 : Int64).toBitVec = 8380417#64 from rfl]
  bv_decide

private theorem mldsaDecompose95232Packed_bv (r : UInt32)
    (hrBv : BitVec.ult r.toBitVec (BitVec.ofNat 32 8380417) = true) :
    (Spec.GoModel.Kernels.MLDSADecompose95232Packed r).toBitVec =
      Spec.mldsaDecompose95232Packed r.toBitVec := by
  unfold Spec.GoModel.Kernels.MLDSADecompose95232Packed Spec.mldsaDecompose95232Packed
  dsimp only
  simp only [UInt64.toBitVec_or, shlU64_toBitVec _ 32 (by decide), u32ToU64_toBitVec,
    i64ToU64_toBitVec, i64ToU32_toBitVec,
    i64_add_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, i64_and_toBitVec, i64_xor_toBitVec,
    sarI64_toBitVec _ 63 (by decide), sarI64_toBitVec _ 24 (by decide),
    sarI64_toBitVec _ 7 (by decide), u32ToI64_toBitVec,
    show (127 : Int64).toBitVec = 127#64 from rfl,
    show (11275 : Int64).toBitVec = 11275#64 from rfl,
    show (8388608 : Int64).toBitVec = 8388608#64 from rfl,
    show (43 : Int64).toBitVec = 43#64 from rfl,
    show (63 : Int64).toBitVec = 63#64 from rfl,
    show (190464 : Int64).toBitVec = 190464#64 from rfl,
    show (4190208 : Int64).toBitVec = 4190208#64 from rfl,
    show (8380417 : Int64).toBitVec = 8380417#64 from rfl]
  bv_decide

theorem kernels_mldsa_decompose_refines (r : UInt32) (hr : r.toNat < 8380417) :
    (Spec.GoModel.Kernels.MLDSADecompose95232Packed r).toBitVec = Spec.mldsaDecompose95232Packed r.toBitVec ∧
    (Spec.GoModel.Kernels.MLDSADecompose95232Packed r).toBitVec =
      Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232) ∧
    (Spec.GoModel.Kernels.MLDSADecompose261888Packed r).toBitVec = Spec.mldsaDecompose261888Packed r.toBitVec ∧
    (Spec.GoModel.Kernels.MLDSADecompose261888Packed r).toBitVec =
      Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888) := by
  have hrBv : BitVec.ult r.toBitVec (BitVec.ofNat 32 8380417) = true := (bv32_ult_iff _ _).mpr hr
  have h261 := mldsaDecompose261888Packed_bv r
  have h95 := mldsaDecompose95232Packed_bv r hrBv
  have hc95 := Spec.mldsaDecompose95232Packed_correct r.toBitVec hrBv
  have hc261 := Spec.mldsaDecompose261888Packed_correct r.toBitVec hrBv
  dsimp only at hc95 hc261
  simp only [Bool.and_eq_true, beq_iff_eq] at hc95 hc261
  exact ⟨h95, h95.trans hc95.1.1.1.1.1, h261, h261.trans hc261.1.1.1.1.1⟩

#print axioms kernels_mldsa_decompose_refines

private theorem mldsaUseHint261888_bv (hint : UInt8) (r : UInt32)
    (hhBv : BitVec.ult hint.toBitVec (BitVec.ofNat 8 2) = true)
    (hrBv : BitVec.ult r.toBitVec (BitVec.ofNat 32 8380417) = true) :
    (Spec.GoModel.Kernels.MLDSAUseHint261888 hint r).toBitVec =
      Spec.mldsaUseHint261888 hint.toBitVec r.toBitVec := by
  unfold Spec.GoModel.Kernels.MLDSAUseHint261888 Spec.mldsaUseHint261888 Spec.mldsaDecompose261888Packed
  dsimp only
  simp only [i64ToU32_toBitVec,
    i64_add_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, i64_and_toBitVec,
    i64_or_toBitVec, i64_xor_toBitVec, i64_neg_toBitVec,
    sarI64_toBitVec _ 63 (by decide), sarI64_toBitVec _ 22 (by decide),
    sarI64_toBitVec _ 7 (by decide), u32ToI64_toBitVec, u8ToI64_toBitVec,
    show (0 : Int64).toBitVec = 0#64 from rfl,
    show (1 : Int64).toBitVec = 1#64 from rfl,
    show (15 : Int64).toBitVec = 15#64 from rfl,
    show (127 : Int64).toBitVec = 127#64 from rfl,
    show (1025 : Int64).toBitVec = 1025#64 from rfl,
    show (523776 : Int64).toBitVec = 523776#64 from rfl,
    show (2097152 : Int64).toBitVec = 2097152#64 from rfl,
    show (4190208 : Int64).toBitVec = 4190208#64 from rfl,
    show (8380417 : Int64).toBitVec = 8380417#64 from rfl]
  bv_decide

private theorem mldsaUseHint95232_bv (hint : UInt8) (r : UInt32)
    (hhBv : BitVec.ult hint.toBitVec (BitVec.ofNat 8 2) = true)
    (hrBv : BitVec.ult r.toBitVec (BitVec.ofNat 32 8380417) = true) :
    (Spec.GoModel.Kernels.MLDSAUseHint95232 hint r).toBitVec =
      Spec.mldsaUseHint95232 hint.toBitVec r.toBitVec := by
  unfold Spec.GoModel.Kernels.MLDSAUseHint95232 Spec.mldsaUseHint95232 Spec.mldsaDecompose95232Packed
  dsimp only
  simp only [i64ToU32_toBitVec,
    i64_add_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, i64_and_toBitVec,
    i64_or_toBitVec, i64_xor_toBitVec, i64_neg_toBitVec,
    sarI64_toBitVec _ 63 (by decide), sarI64_toBitVec _ 24 (by decide),
    sarI64_toBitVec _ 7 (by decide), u32ToI64_toBitVec, u8ToI64_toBitVec,
    show (0 : Int64).toBitVec = 0#64 from rfl,
    show (1 : Int64).toBitVec = 1#64 from rfl,
    show (43 : Int64).toBitVec = 43#64 from rfl,
    show (44 : Int64).toBitVec = 44#64 from rfl,
    show (63 : Int64).toBitVec = 63#64 from rfl,
    show (127 : Int64).toBitVec = 127#64 from rfl,
    show (11275 : Int64).toBitVec = 11275#64 from rfl,
    show (190464 : Int64).toBitVec = 190464#64 from rfl,
    show (4190208 : Int64).toBitVec = 4190208#64 from rfl,
    show (8380417 : Int64).toBitVec = 8380417#64 from rfl,
    show (8388608 : Int64).toBitVec = 8388608#64 from rfl]
  bv_decide

theorem kernels_mldsa_useHint_refines (hint : UInt8) (r : UInt32)
    (hh : hint.toNat < 2) (hr : r.toNat < 8380417) :
    (Spec.GoModel.Kernels.MLDSAUseHint95232 hint r).toBitVec = Spec.mldsaUseHint95232 hint.toBitVec r.toBitVec ∧
    (Spec.GoModel.Kernels.MLDSAUseHint95232 hint r).toBitVec =
      Spec.mldsaUseHintReference hint.toBitVec r.toBitVec (BitVec.ofNat 32 95232) (BitVec.ofNat 32 44) ∧
    (Spec.GoModel.Kernels.MLDSAUseHint261888 hint r).toBitVec = Spec.mldsaUseHint261888 hint.toBitVec r.toBitVec ∧
    (Spec.GoModel.Kernels.MLDSAUseHint261888 hint r).toBitVec =
      Spec.mldsaUseHintReference hint.toBitVec r.toBitVec (BitVec.ofNat 32 261888) (BitVec.ofNat 32 16) := by
  have hhBv : BitVec.ult hint.toBitVec (BitVec.ofNat 8 2) = true := (bv8_ult_iff _ _).mpr hh
  have hrBv : BitVec.ult r.toBitVec (BitVec.ofNat 32 8380417) = true := (bv32_ult_iff _ _).mpr hr
  have h261 := mldsaUseHint261888_bv hint r hhBv hrBv
  have h95 := mldsaUseHint95232_bv hint r hhBv hrBv
  have hc95 := Spec.mldsaUseHint95232_correct hint.toBitVec r.toBitVec hhBv hrBv
  have hc261 := Spec.mldsaUseHint261888_correct hint.toBitVec r.toBitVec hhBv hrBv
  simp only [Bool.and_eq_true, beq_iff_eq] at hc95 hc261
  exact ⟨h95, h95.trans hc95.2, h261, h261.trans hc261.2⟩

#print axioms kernels_mldsa_useHint_refines

set_option maxRecDepth 4096 in
theorem kernels_mldsaZetas_refines :
    Spec.GoModel.Kernels.mldsaZetas.size = 256 ∧
    (getArr Spec.GoModel.Kernels.mldsaZetas 0).toInt = 0 ∧
    ∀ k : Fin 256, 0 < k.val →
      let z := (getArr Spec.GoModel.Kernels.mldsaZetas (k.val : Int)).toInt
      z % Spec.MLDSA.qInt = (Spec.MLDSA.nttZeta k.val * 4294967296) % Spec.MLDSA.qInt ∧
      -4190208 ≤ z ∧ z ≤ 4190208 := by
  refine ⟨by decide, by decide, ?_⟩
  have hall : ∀ k : Fin 256,
      0 < k.val →
      let z := (getArr Spec.GoModel.Kernels.mldsaZetas (k.val : Int)).toInt
      z % Spec.MLDSA.qInt = (Spec.MLDSA.nttZeta k.val * 4294967296) % Spec.MLDSA.qInt ∧
      -4190208 ≤ z ∧ z ≤ 4190208 :=
    Spec.MLDSA.checkPow2_fin 8 (fun i =>
      0 < i →
      let z := (getArr Spec.GoModel.Kernels.mldsaZetas (i : Int)).toInt
      z % Spec.MLDSA.qInt = (Spec.MLDSA.nttZeta i * 4294967296) % Spec.MLDSA.qInt ∧
      -4190208 ≤ z ∧ z ≤ 4190208) (by decide)
  exact hall

#print axioms kernels_mldsaZetas_refines

-- =============================================================================
-- 3b. Kernels Array / Codec / NTT / INTT / Multiplication Refinements
-- =============================================================================

private theorem i32_of_i16_toInt (x : Int16) : (i32 (i16ToInt x)).toInt = x.toInt := by
  rw [int32_toInt_eq_bv, i16ToI32_toBitVec, bv16_toInt_signExtend_32]
  rfl

private theorem i64_of_i32_toInt (x : Int32) : (i64 (i32ToInt x)).toInt = x.toInt := by
  rw [int64_toInt_eq_bv, i32ToI64_toBitVec, bv32_toInt_signExtend_64]
  rfl

private theorem int16_add_toInt (a b : Int16)
    (hlo : -32768 ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 32768) :
    (a + b).toInt = a.toInt + b.toInt := by
  change (a.toBitVec + b.toBitVec).toInt = a.toBitVec.toInt + b.toBitVec.toInt
  rw [BitVec.toInt_add]
  exact int_bmod_eq_self _ (2 ^ 16) (by decide) hlo hhi

private theorem int16_sub_toInt (a b : Int16)
    (hlo : -32768 ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 32768) :
    (a - b).toInt = a.toInt - b.toInt := by
  change (a.toBitVec - b.toBitVec).toInt = a.toBitVec.toInt - b.toBitVec.toInt
  rw [BitVec.toInt_sub]
  exact int_bmod_eq_self _ (2 ^ 16) (by decide) hlo hhi

private theorem int32_add_toInt (a b : Int32)
    (hlo : -2147483648 ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2147483648) :
    (a + b).toInt = a.toInt + b.toInt := by
  change (a.toBitVec + b.toBitVec).toInt = a.toBitVec.toInt + b.toBitVec.toInt
  rw [BitVec.toInt_add]
  exact int_bmod_eq_self _ (2 ^ 32) (by decide) hlo hhi

private theorem int32_sub_toInt (a b : Int32)
    (hlo : -2147483648 ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2147483648) :
    (a - b).toInt = a.toInt - b.toInt := by
  change (a.toBitVec - b.toBitVec).toInt = a.toBitVec.toInt - b.toBitVec.toInt
  rw [BitVec.toInt_sub]
  exact int_bmod_eq_self _ (2 ^ 32) (by decide) hlo hhi

private theorem int32_mul_toInt (a b : Int32)
    (hlo : -2147483648 ≤ a.toInt * b.toInt) (hhi : a.toInt * b.toInt < 2147483648) :
    (a * b).toInt = a.toInt * b.toInt := by
  change (a.toBitVec * b.toBitVec).toInt = a.toBitVec.toInt * b.toBitVec.toInt
  rw [BitVec.toInt_mul]
  exact int_bmod_eq_self _ (2 ^ 32) (by decide) hlo hhi

private theorem int32_neg_toInt (a : Int32) (hlo : -2147483647 ≤ a.toInt) :
    (-a).toInt = -a.toInt := by
  rw [int32_toInt_eq_bv] at hlo
  change (-a.toBitVec).toInt = -a.toBitVec.toInt
  rw [BitVec.toInt_neg]
  have ha : a.toBitVec.toInt < 2147483648 := by
    rw [BitVec.toInt_eq_toNat_cond]; have := a.toBitVec.isLt; split <;> omega
  exact int_bmod_eq_self _ (2 ^ 32) (by decide) (by omega) (by omega)

private theorem int64_mul_toInt (a b : Int64)
    (hlo : -9223372036854775808 ≤ a.toInt * b.toInt)
    (hhi : a.toInt * b.toInt < 9223372036854775808) :
    (a * b).toInt = a.toInt * b.toInt := by
  change (a.toBitVec * b.toBitVec).toInt = a.toBitVec.toInt * b.toBitVec.toInt
  rw [BitVec.toInt_mul]
  exact int_bmod_eq_self _ (2 ^ 64) (by decide) hlo hhi

private theorem int64_neg_toInt (a : Int64) (hlo : -9223372036854775807 ≤ a.toInt) :
    (-a).toInt = -a.toInt := by
  rw [int64_toInt_eq_bv] at hlo
  change (-a.toBitVec).toInt = -a.toBitVec.toInt
  rw [BitVec.toInt_neg]
  have ha : a.toBitVec.toInt < 9223372036854775808 := by
    rw [BitVec.toInt_eq_toNat_cond]; have := a.toBitVec.isLt; split <;> omega
  exact int_bmod_eq_self _ (2 ^ 64) (by decide) (by omega) (by omega)

private theorem int_mul_abs_bound (x y Bx By : Int)
    (hx : -Bx ≤ x ∧ x ≤ Bx) (hy : -By ≤ y ∧ y ≤ By) :
    -(Bx * By) ≤ x * y ∧ x * y ≤ Bx * By := by
  have h1 := Int.mul_le_mul_of_nonneg_left hy.1 (by omega : 0 ≤ x + Bx)
  have h2 := Int.mul_le_mul_of_nonneg_left hy.2 (by omega : 0 ≤ x + Bx)
  have h3 := Int.mul_le_mul_of_nonneg_left hy.1 (by omega : 0 ≤ Bx - x)
  have h4 := Int.mul_le_mul_of_nonneg_left hy.2 (by omega : 0 ≤ Bx - x)
  rw [Int.add_mul, Int.add_mul, Int.mul_neg, Int.mul_neg] at h1
  rw [Int.add_mul, Int.add_mul] at h2
  rw [Int.sub_mul, Int.sub_mul, Int.mul_neg, Int.mul_neg] at h3
  rw [Int.sub_mul, Int.sub_mul] at h4
  omega

private theorem int_neg_emod_congr (a b m : Int) (h : a % m = b % m) :
    (-a) % m = (-b) % m := by
  have h1 : -a = 0 - a := by omega
  have h2 : -b = 0 - b := by omega
  rw [h1, h2]
  rw [Int.sub_emod 0 a m, Int.sub_emod 0 b m, h]

private theorem bv64_and_255_eq (x : BitVec 64) (hx : BitVec.ult x (BitVec.ofNat 64 256) = true) :
    x &&& BitVec.ofNat 64 255 = x := by
  bv_decide

private theorem bv64_and_127_eq (x : BitVec 64) (hx : BitVec.ult x (BitVec.ofNat 64 128) = true) :
    x &&& BitVec.ofNat 64 127 = x := by
  bv_decide

private theorem i64_mask255_eq (x : Nat) (hx : x < 256) :
    i64ToInt ((i64 (x : Int)) &&& (i64 (255 : Int))) = (x : Int) := by
  change ((BitVec.ofInt 64 (x : Int)) &&& BitVec.ofNat 64 255).toInt = (x : Int)
  have hult : BitVec.ult (BitVec.ofInt 64 (x : Int)) (BitVec.ofNat 64 256) = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofInt]
    change ((x : Int) % (2 ^ 64 : Nat)).toNat < 256
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [bv64_and_255_eq _ hult, BitVec.toInt_ofInt]
  exact int_bmod_eq_self (x : Int) (2 ^ 64) (by decide) (by omega) (by omega)

private theorem i64_mask127_eq (x : Nat) (hx : x < 128) :
    i64ToInt ((i64 (x : Int)) &&& (i64 (127 : Int))) = (x : Int) := by
  change ((BitVec.ofInt 64 (x : Int)) &&& BitVec.ofNat 64 127).toInt = (x : Int)
  have hult : BitVec.ult (BitVec.ofInt 64 (x : Int)) (BitVec.ofNat 64 128) = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofInt]
    change ((x : Int) % (2 ^ 64 : Nat)).toNat < 128
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [bv64_and_127_eq _ hult, BitVec.toInt_ofInt]
  exact int_bmod_eq_self (x : Int) (2 ^ 64) (by decide) (by omega) (by omega)

private theorem int16_range (x : Int16) : -32768 ≤ x.toInt ∧ x.toInt < 32768 := by
  rw [int16_toInt_eq_bv, BitVec.toInt_eq_toNat_cond]
  have h := x.toBitVec.isLt
  split <;> omega

private theorem mlkem_mont_cancel (r x : Int)
    (h : (r * 65536) % Spec.MLKEM.qInt = x % Spec.MLKEM.qInt) :
    r % Spec.MLKEM.qInt = (x * 169) % Spec.MLKEM.qInt := by
  have hinv : ((65536 : Int) * 169) % Spec.MLKEM.qInt = 1 := by decide
  calc r % Spec.MLKEM.qInt
    _ = (r * 1) % Spec.MLKEM.qInt := by rw [Int.mul_one]
    _ = (r * ((65536 * 169) % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [hinv]
    _ = (r * (65536 * 169)) % Spec.MLKEM.qInt := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    _ = ((r * 65536) * 169) % Spec.MLKEM.qInt := by rw [Int.mul_assoc]
    _ = (((r * 65536) % Spec.MLKEM.qInt) * (169 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [Int.mul_emod]
    _ = ((x % Spec.MLKEM.qInt) * (169 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [h]
    _ = (x * 169) % Spec.MLKEM.qInt := by rw [← Int.mul_emod]

private theorem mldsa_mont_cancel (r x : Int)
    (h : (r * 4294967296) % Spec.MLDSA.qInt = x % Spec.MLDSA.qInt) :
    r % Spec.MLDSA.qInt = (x * 8265825) % Spec.MLDSA.qInt := by
  have hinv : ((4294967296 : Int) * 8265825) % Spec.MLDSA.qInt = 1 := by decide
  calc r % Spec.MLDSA.qInt
    _ = (r * 1) % Spec.MLDSA.qInt := by rw [Int.mul_one]
    _ = (r * ((4294967296 * 8265825) % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by rw [hinv]
    _ = (r * (4294967296 * 8265825)) % Spec.MLDSA.qInt := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    _ = ((r * 4294967296) * 8265825) % Spec.MLDSA.qInt := by rw [Int.mul_assoc]
    _ = (((r * 4294967296) % Spec.MLDSA.qInt) * (8265825 % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by rw [Int.mul_emod]
    _ = ((x % Spec.MLDSA.qInt) * (8265825 % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by rw [h]
    _ = (x * 8265825) % Spec.MLDSA.qInt := by rw [← Int.mul_emod]

private theorem mlkem_mont_mul_zeta (zIdx : Fin 128) (v : Int16) :
    let z : Int32 := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int)))
    let r := Spec.GoModel.Kernels.MontgomeryReduce (z * i32 (i16ToInt v));
    -3328 ≤ r.toInt ∧ r.toInt ≤ 3328 ∧
    r.toInt % Spec.MLKEM.qInt = (Spec.MLKEM.nttZeta zIdx.val * v.toInt) % Spec.MLKEM.qInt := by
  have hz := kernels_mlkemZetas_refines.2 zIdx
  dsimp only at hz ⊢
  generalize hza : getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int) = za at hz ⊢
  have hv := int16_range v
  have hzInt : (i32 (i16ToInt za)).toInt = za.toInt := i32_of_i16_toInt za
  have hvInt : (i32 (i16ToInt v)).toInt = v.toInt := i32_of_i16_toInt v
  have hprodBnd := int_mul_abs_bound za.toInt v.toInt 1664 32768 ⟨hz.2.1, hz.2.2⟩ ⟨hv.1, by omega⟩
  have hprod : ((i32 (i16ToInt za)) * (i32 (i16ToInt v))).toInt = za.toInt * v.toInt := by
    rw [int32_mul_toInt _ _ (by rw [hzInt, hvInt]; omega) (by rw [hzInt, hvInt]; omega), hzInt, hvInt]
  have halg := kernels_mlkem_montgomeryReduce_algebraic (i32 (i16ToInt za) * i32 (i16ToInt v))
    (by rw [hprod]; omega) (by rw [hprod]; omega)
  dsimp only at halg
  refine ⟨halg.1, halg.2.1, ?_⟩
  have hmod := halg.2.2
  rw [hprod] at hmod
  have h1 := mlkem_mont_cancel _ _ hmod
  rw [h1]
  have hinv : ((65536 : Int) * 169) % Spec.MLKEM.qInt = 1 := by decide
  generalize Spec.MLKEM.nttZeta zIdx.val = zn at hz ⊢
  have hrearr : (zn * 65536) * (v.toInt * 169) = (zn * v.toInt) * (65536 * 169) := by
    rw [Int.mul_assoc zn 65536 (v.toInt * 169), ← Int.mul_assoc 65536 v.toInt 169, Int.mul_comm 65536 v.toInt,
      Int.mul_assoc v.toInt 65536 169, ← Int.mul_assoc zn v.toInt (65536 * 169)]
  calc ((za.toInt * v.toInt) * 169) % Spec.MLKEM.qInt
    _ = ((za.toInt % Spec.MLKEM.qInt) * (v.toInt * 169 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by
        rw [Int.mul_assoc, Int.mul_emod]
    _ = (((zn * 65536) % Spec.MLKEM.qInt) *
          (v.toInt * 169 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [hz.1]
    _ = ((zn * 65536) * (v.toInt * 169)) % Spec.MLKEM.qInt := by
        rw [← Int.mul_emod]
    _ = ((zn * v.toInt) * (65536 * 169)) % Spec.MLKEM.qInt := by rw [hrearr]
    _ = (((zn * v.toInt) % Spec.MLKEM.qInt) * ((65536 * 169) % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by
        rw [Int.mul_emod]
    _ = (zn * v.toInt) % Spec.MLKEM.qInt := by
        rw [hinv, Int.mul_one, Int.emod_emod]

private theorem mlkem_toMont_loop (f : Array Int16) (hf : f.size = 256) :
    ∀ (n : Nat), n ≤ 256 →
      let r := forRange (0 : Int) (n : Int) f (fun i a =>
        setArr a i (Spec.GoModel.Kernels.MontgomeryReduce ((i32 (i16ToInt (getArr a i))) * (1353 : Int32))))
      r.size = 256 ∧
      (∀ i : Nat, i < n →
        -3328 ≤ (getArr r (i : Int)).toInt ∧ (getArr r (i : Int)).toInt ≤ 3328 ∧
        (getArr r (i : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr f (i : Int)).toInt * 65536) % Spec.MLKEM.qInt) ∧
      (∀ i : Nat, n ≤ i → getArr r (i : Int) = getArr f (i : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun _ hi => by omega, fun _ _ => rfl⟩
  | n + 1, hn => by
    have ih := mlkem_toMont_loop f hf n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) f _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) f (fun i a =>
      setArr a i (Spec.GoModel.Kernels.MontgomeryReduce ((i32 (i16ToInt (getArr a i))) * (1353 : Int32))))
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [getArr_setArr_same prev i _ (by rw [ih.1]; omega)]
        rw [ih.2.2 i (Nat.le_refl i)]
        have hv := int16_range (getArr f (i : Int))
        have hvInt : (i32 (i16ToInt (getArr f (i : Int)))).toInt = (getArr f (i : Int)).toInt := i32_of_i16_toInt _
        have hc : (1353 : Int32).toInt = 1353 := by decide
        have hmul : ((i32 (i16ToInt (getArr f (i : Int)))) * (1353 : Int32)).toInt =
            (getArr f (i : Int)).toInt * 1353 := by
          rw [int32_mul_toInt _ _ (by rw [hvInt, hc]; omega) (by rw [hvInt, hc]; omega), hvInt, hc]
        have halg := kernels_mlkem_montgomeryReduce_algebraic
          ((i32 (i16ToInt (getArr f (i : Int)))) * (1353 : Int32))
          (by rw [hmul]; omega) (by rw [hmul]; omega)
        dsimp only at halg
        refine ⟨halg.1, halg.2.1, ?_⟩
        have hmod := halg.2.2
        rw [hmul] at hmod
        have hcan := mlkem_mont_cancel _ _ hmod
        rw [hcan, Int.mul_assoc]
        have h1353 : ((1353 : Int) * 169) % Spec.MLKEM.qInt = (65536 : Int) % Spec.MLKEM.qInt := by decide
        rw [Int.mul_emod _ (1353 * 169), h1353, ← Int.mul_emod]
      · rw [getArr_setArr_ne prev n i _ (by omega)]
        exact ih.2.1 i (by omega)
    · intro i hi
      rw [getArr_setArr_ne prev n i _ (by omega)]
      exact ih.2.2 i (by omega)

theorem kernels_mlkem_toMont_refines (f : Array Int16) (hf : f.size = 256) :
    let r := Spec.GoModel.Kernels.MLKEMToMont f
    r.size = 256 ∧
    ∀ i : Fin 256,
      -3328 ≤ (getArr r (i.val : Int)).toInt ∧ (getArr r (i.val : Int)).toInt ≤ 3328 ∧
      (getArr r (i.val : Int)).toInt % Spec.MLKEM.qInt =
        ((getArr f (i.val : Int)).toInt * 65536) % Spec.MLKEM.qInt := by
  unfold Spec.GoModel.Kernels.MLKEMToMont
  have h := mlkem_toMont_loop f hf 256 (Nat.le_refl 256)
  exact ⟨h.1, fun i => h.2.1 i.val i.isLt⟩

#print axioms kernels_mlkem_toMont_refines

private theorem mlkem_decode12_step_bv (b0 b1 b2 : BitVec 8) :
    let t0 : BitVec 16 := b0.zeroExtend 16 ||| ((b1.zeroExtend 16 &&& 15#16) <<< 8)
    let t1 : BitVec 16 := (b1.zeroExtend 16 >>> 4) ||| (b2.zeroExtend 16 <<< 4)
    let inv0 : BitVec 32 := (3328#32 - t0.zeroExtend 32) >>> 31
    let inv1 : BitVec 32 := (3328#32 - t1.zeroExtend 32) >>> 31
    (inv0 = 0#32 ↔ BitVec.ult t0 3329#16 = true) ∧
    (inv1 = 0#32 ↔ BitVec.ult t1 3329#16 = true) ∧
    (inv0 = 0#32 ∨ inv0 = 1#32) ∧
    (inv1 = 0#32 ∨ inv1 = 1#32) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> bv_decide

private theorem mlkem_pack12_bytes_unpack_bv (t0 t1 : BitVec 16)
    (h0 : BitVec.ult t0 3329#16 = true) (h1 : BitVec.ult t1 3329#16 = true) :
    let p := Spec.mlkemPack12Pair t0 t1
    let b0 : BitVec 8 := (p &&& 255#32).truncate 8
    let b1 : BitVec 8 := ((p >>> 8) &&& 255#32).truncate 8
    let b2 : BitVec 8 := ((p >>> 16) &&& 255#32).truncate 8
    (b0.zeroExtend 16 ||| ((b1.zeroExtend 16 &&& 15#16) <<< 8)) = t0 ∧
    ((b1.zeroExtend 16 >>> 4) ||| (b2.zeroExtend 16 <<< 4)) = t1 := by
  unfold Spec.mlkemPack12Pair
  constructor <;> bv_decide

private theorem mlkem_polyEncode12_loop (dst : Array UInt8) (a : Array Int16) (hd : dst.size = 384) :
    ∀ (n : Nat), n ≤ 128 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let t0 := Spec.GoModel.Kernels.MLKEMCanonicalize (getArr a (i64ToInt ((i64 (2 * i)) &&& (i64 255))))
        let t1 := Spec.GoModel.Kernels.MLKEMCanonicalize (getArr a (i64ToInt ((i64 (2 * i + 1)) &&& (i64 255))))
        let packed := Spec.GoModel.Kernels.MLKEMPack12Pair t0 t1
        let off := 3 * i
        let d := setArr d off (u32ToU8 (packed &&& 255))
        let d := setArr d (off + 1) (u32ToU8 ((shrU32 packed 8) &&& 255))
        setArr d (off + 2) (u32ToU8 ((shrU32 packed 16) &&& 255)))
      r.size = 384 ∧
      ∀ i : Nat, i < n →
        let p := Spec.mlkemPack12Pair
          (Spec.mlkemCanonicalize (getArr a ((2 * i : Nat) : Int)).toBitVec)
          (Spec.mlkemCanonicalize (getArr a ((2 * i + 1 : Nat) : Int)).toBitVec)
        (getArr r ((3 * i : Nat) : Int)).toBitVec = (p &&& 255#32).truncate 8 ∧
        (getArr r ((3 * i + 1 : Nat) : Int)).toBitVec = ((p >>> 8) &&& 255#32).truncate 8 ∧
        (getArr r ((3 * i + 2 : Nat) : Int)).toBitVec = ((p >>> 16) &&& 255#32).truncate 8
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_polyEncode12_loop dst a hd n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) dst (fun i d =>
      let t0 := Spec.GoModel.Kernels.MLKEMCanonicalize (getArr a (i64ToInt ((i64 (2 * i)) &&& (i64 255))))
      let t1 := Spec.GoModel.Kernels.MLKEMCanonicalize (getArr a (i64ToInt ((i64 (2 * i + 1)) &&& (i64 255))))
      let packed := Spec.GoModel.Kernels.MLKEMPack12Pair t0 t1
      let off := 3 * i
      let d := setArr d off (u32ToU8 (packed &&& 255))
      let d := setArr d (off + 1) (u32ToU8 ((shrU32 packed 8) &&& 255))
      setArr d (off + 2) (u32ToU8 ((shrU32 packed 16) &&& 255)))
    have hm0 : i64ToInt ((i64 (2 * (n : Int))) &&& (i64 255)) = ((2 * n : Nat) : Int) := by
      have hcast : 2 * (n : Int) = ((2 * n : Nat) : Int) := by omega
      rw [hcast]
      exact i64_mask255_eq (2 * n) (by omega)
    have hm1 : i64ToInt ((i64 (2 * (n : Int) + 1)) &&& (i64 255)) = ((2 * n + 1 : Nat) : Int) := by
      have hcast : 2 * (n : Int) + 1 = ((2 * n + 1 : Nat) : Int) := by omega
      rw [hcast]
      exact i64_mask255_eq (2 * n + 1) (by omega)
    have ho0 : (3 : Int) * (n : Int) = ((3 * n : Nat) : Int) := by omega
    have ho1 : (3 : Int) * (n : Int) + 1 = ((3 * n + 1 : Nat) : Int) := by omega
    have ho2 : (3 : Int) * (n : Int) + 2 = ((3 * n + 2 : Nat) : Int) := by omega
    refine ⟨by rw [size_setArr, size_setArr, size_setArr, ih.1], ?_⟩
    intro i hi
    by_cases hin : i = n
    · subst hin
      rw [ho2, ho1, ho0]
      rw [getArr_setArr_ne _ (3 * i + 2) (3 * i) _ (by omega),
        getArr_setArr_ne _ (3 * i + 1) (3 * i) _ (by omega),
        getArr_setArr_same prev (3 * i) _ (by rw [ih.1]; omega)]
      rw [getArr_setArr_ne _ (3 * i + 2) (3 * i + 1) _ (by omega),
        getArr_setArr_same _ (3 * i + 1) _ (by rw [size_setArr, ih.1]; omega)]
      rw [getArr_setArr_same _ (3 * i + 2) _ (by rw [size_setArr, size_setArr, ih.1]; omega)]
      rw [hm0, hm1]
      have hp : (Spec.GoModel.Kernels.MLKEMPack12Pair
          (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr a ((2 * i : Nat) : Int)))
          (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr a ((2 * i + 1 : Nat) : Int)))).toBitVec =
          Spec.mlkemPack12Pair
            (Spec.mlkemCanonicalize (getArr a ((2 * i : Nat) : Int)).toBitVec)
            (Spec.mlkemCanonicalize (getArr a ((2 * i + 1 : Nat) : Int)).toBitVec) := by
        rw [kernels_mlkem_pack12Pair_refines,
          (kernels_mlkem_canonicalize_refines _).1,
          (kernels_mlkem_canonicalize_refines _).1]
      refine ⟨?_, ?_, ?_⟩
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, hp]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 8 (by decide), hp]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 16 (by decide), hp]; rfl
    · rw [ho2, ho1, ho0]
      rw [getArr_setArr_ne _ (3 * n + 2) (3 * i) _ (by omega),
        getArr_setArr_ne _ (3 * n + 1) (3 * i) _ (by omega),
        getArr_setArr_ne _ (3 * n) (3 * i) _ (by omega)]
      rw [getArr_setArr_ne _ (3 * n + 2) (3 * i + 1) _ (by omega),
        getArr_setArr_ne _ (3 * n + 1) (3 * i + 1) _ (by omega),
        getArr_setArr_ne _ (3 * n) (3 * i + 1) _ (by omega)]
      rw [getArr_setArr_ne _ (3 * n + 2) (3 * i + 2) _ (by omega),
        getArr_setArr_ne _ (3 * n + 1) (3 * i + 2) _ (by omega),
        getArr_setArr_ne _ (3 * n) (3 * i + 2) _ (by omega)]
      exact ih.2 i (by omega)

private theorem mlkem_polyDecode12_loop (dst : Array Int16) (src : Array UInt8) (hd : dst.size = 256) :
    ∀ (n : Nat), n ≤ 128 →
      let (r, inv) := forRange (0 : Int) (n : Int) (dst, (0 : UInt32)) (fun i (d, inv) =>
        let off := 3 * i
        let b0 := u8ToU16 (getArr src off)
        let b1 := u8ToU16 (getArr src (off + 1))
        let b2 := u8ToU16 (getArr src (off + 2))
        let t0 := b0 ||| (shlU16 (b1 &&& 15) 8)
        let t1 := (shrU16 b1 4) ||| (shlU16 b2 4)
        let inv := inv ||| (shrU32 (i32ToU32 ((3328 : Int32) - (i32 (u16ToInt t0)))) 31)
        let inv := inv ||| (shrU32 (i32ToU32 ((3328 : Int32) - (i32 (u16ToInt t1)))) 31)
        let d := setArr d (i64ToInt ((i64 (2 * i)) &&& (i64 255))) (u16ToI16 t0)
        let d := setArr d (i64ToInt ((i64 (2 * i + 1)) &&& (i64 255))) (u16ToI16 t1)
        (d, inv))
      r.size = 256 ∧
      (inv = 0 ∨ inv = 1) ∧
      (inv = 0 ↔ ∀ i : Nat, i < n →
        let b0 := (getArr src ((3 * i : Nat) : Int)).toBitVec
        let b1 := (getArr src ((3 * i + 1 : Nat) : Int)).toBitVec
        let b2 := (getArr src ((3 * i + 2 : Nat) : Int)).toBitVec
        BitVec.ult (b0.zeroExtend 16 ||| ((b1.zeroExtend 16 &&& 15#16) <<< 8)) 3329#16 = true ∧
        BitVec.ult ((b1.zeroExtend 16 >>> 4) ||| (b2.zeroExtend 16 <<< 4)) 3329#16 = true) ∧
      (∀ i : Nat, i < n →
        let b0 := (getArr src ((3 * i : Nat) : Int)).toBitVec
        let b1 := (getArr src ((3 * i + 1 : Nat) : Int)).toBitVec
        let b2 := (getArr src ((3 * i + 2 : Nat) : Int)).toBitVec
        (getArr r ((2 * i : Nat) : Int)).toBitVec = (b0.zeroExtend 16 ||| ((b1.zeroExtend 16 &&& 15#16) <<< 8)) ∧
        (getArr r ((2 * i + 1 : Nat) : Int)).toBitVec = ((b1.zeroExtend 16 >>> 4) ||| (b2.zeroExtend 16 <<< 4)))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 (dst, (0 : UInt32)) _ (by omega)]
    exact ⟨hd, Or.inl rfl, ⟨fun _ _ hi => by omega, fun _ => rfl⟩, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_polyDecode12_loop dst src hd n (by omega)
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) (dst, (0 : UInt32)) _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) (dst, (0 : UInt32)) _ = st at ih ⊢
    rcases st with ⟨prev, pinv⟩
    dsimp only at ih ⊢
    have ho0 : (3 : Int) * (n : Int) = ((3 * n : Nat) : Int) := by omega
    have ho1 : (3 : Int) * (n : Int) + 1 = ((3 * n + 1 : Nat) : Int) := by omega
    have ho2 : (3 : Int) * (n : Int) + 2 = ((3 * n + 2 : Nat) : Int) := by omega
    have hm0 : i64ToInt ((i64 (2 * (n : Int))) &&& (i64 255)) = ((2 * n : Nat) : Int) := by
      have hcast : 2 * (n : Int) = ((2 * n : Nat) : Int) := by omega
      rw [hcast]; exact i64_mask255_eq (2 * n) (by omega)
    have hm1 : i64ToInt ((i64 (2 * (n : Int) + 1)) &&& (i64 255)) = ((2 * n + 1 : Nat) : Int) := by
      have hcast : 2 * (n : Int) + 1 = ((2 * n + 1 : Nat) : Int) := by omega
      rw [hcast]; exact i64_mask255_eq (2 * n + 1) (by omega)
    rw [ho2, ho1, ho0, hm0, hm1]
    let t0U : UInt16 := u8ToU16 (getArr src ((3 * n : Nat) : Int)) |||
      shlU16 (u8ToU16 (getArr src ((3 * n + 1 : Nat) : Int)) &&& 15) 8
    let t1U : UInt16 := shrU16 (u8ToU16 (getArr src ((3 * n + 1 : Nat) : Int))) 4 |||
      shlU16 (u8ToU16 (getArr src ((3 * n + 2 : Nat) : Int))) 4
    have ht0Bv : t0U.toBitVec = (getArr src ((3 * n : Nat) : Int)).toBitVec.zeroExtend 16 |||
        (((getArr src ((3 * n + 1 : Nat) : Int)).toBitVec.zeroExtend 16 &&& 15#16) <<< 8) := by
      change (u8ToU16 _).toBitVec ||| (shlU16 ((u8ToU16 _) &&& 15) 8).toBitVec = _
      rw [shlU16_toBitVec _ 8 (by decide), UInt16.toBitVec_and, u8ToU16_toBitVec, u8ToU16_toBitVec]
      rfl
    have ht1Bv : t1U.toBitVec = ((getArr src ((3 * n + 1 : Nat) : Int)).toBitVec.zeroExtend 16 >>> 4) |||
        ((getArr src ((3 * n + 2 : Nat) : Int)).toBitVec.zeroExtend 16 <<< 4) := by
      change (shrU16 (u8ToU16 _) 4).toBitVec ||| (shlU16 (u8ToU16 _) 4).toBitVec = _
      rw [shrU16_toBitVec _ 4 (by decide), shlU16_toBitVec _ 4 (by decide), u8ToU16_toBitVec, u8ToU16_toBitVec]
    have hu16ToI32 : ∀ x : UInt16, (i32 (u16ToInt x)).toBitVec = x.toBitVec.zeroExtend 32 := by
      intro x
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofInt 32 (x.toBitVec.toNat : Int)).toNat = (x.toBitVec.setWidth 32).toNat
      rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
      have hx := x.toBitVec.isLt
      omega
    have hinv0Bv : (shrU32 (i32ToU32 ((3328 : Int32) - (i32 (u16ToInt t0U)))) 31).toBitVec =
        (3328#32 - t0U.toBitVec.zeroExtend 32) >>> 31 := by
      rw [shrU32_toBitVec _ 31 (by decide)]
      change (3328#32 - (i32 (u16ToInt t0U)).toBitVec) >>> 31 = _
      rw [hu16ToI32]
    have hinv1Bv : (shrU32 (i32ToU32 ((3328 : Int32) - (i32 (u16ToInt t1U)))) 31).toBitVec =
        (3328#32 - t1U.toBitVec.zeroExtend 32) >>> 31 := by
      rw [shrU32_toBitVec _ 31 (by decide)]
      change (3328#32 - (i32 (u16ToInt t1U)).toBitVec) >>> 31 = _
      rw [hu16ToI32]
    have hstep := mlkem_decode12_step_bv
      (getArr src ((3 * n : Nat) : Int)).toBitVec
      (getArr src ((3 * n + 1 : Nat) : Int)).toBitVec
      (getArr src ((3 * n + 2 : Nat) : Int)).toBitVec
    dsimp only at hstep
    rw [← ht0Bv, ← ht1Bv, ← hinv0Bv, ← hinv1Bv] at hstep
    have hbit0 : shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t0U))) 31 = 0 ∨
        shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t0U))) 31 = 1 := by
      rcases hstep.2.2.1 with h0 | h1
      · exact Or.inl (UInt32.toBitVec_inj.mp h0)
      · exact Or.inr (UInt32.toBitVec_inj.mp h1)
    have hbit1 : shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t1U))) 31 = 0 ∨
        shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t1U))) 31 = 1 := by
      rcases hstep.2.2.2 with h0 | h1
      · exact Or.inl (UInt32.toBitVec_inj.mp h0)
      · exact Or.inr (UInt32.toBitVec_inj.mp h1)
    refine ⟨by rw [size_setArr, size_setArr, ih.1], ?_, ?_, ?_⟩
    · rcases ih.2.1 with hp | hp <;> rcases hbit0 with h0 | h0 <;> rcases hbit1 with h1 | h1 <;>
        (dsimp only [t0U, t1U] at h0 h1; rw [hp, h0, h1]; decide)
    · constructor
      · intro hzero i hi
        have hparts : pinv = 0 ∧
            shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t0U))) 31 = 0 ∧
            shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t1U))) 31 = 0 := by
          rcases ih.2.1 with hp | hp <;> rcases hbit0 with h0 | h0 <;> rcases hbit1 with h1 | h1 <;>
            (dsimp only [t0U, t1U] at h0 h1 ⊢; rw [hp, h0, h1] at hzero ⊢;
             first | exact ⟨rfl, rfl, rfl⟩ | exact absurd hzero (by decide))
        by_cases hin : i = n
        · subst hin
          rw [← ht0Bv, ← ht1Bv]
          exact ⟨hstep.1.mp (congrArg UInt32.toBitVec hparts.2.1),
            hstep.2.1.mp (congrArg UInt32.toBitVec hparts.2.2)⟩
        · exact ih.2.2.1.mp hparts.1 i (by omega)
      · intro hall
        have hp0 : pinv = 0 := ih.2.2.1.mpr (fun i hi => hall i (by omega))
        have hlast := hall n (by omega)
        rw [← ht0Bv, ← ht1Bv] at hlast
        have hb0 : shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t0U))) 31 = 0 :=
          UInt32.toBitVec_inj.mp (hstep.1.mpr hlast.1)
        have hb1 : shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t1U))) 31 = 0 :=
          UInt32.toBitVec_inj.mp (hstep.2.1.mpr hlast.2)
        change ((pinv ||| shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t0U))) 31) |||
          shrU32 (i32ToU32 ((3328 : Int32) - i32 (u16ToInt t1U))) 31) = 0
        rw [hp0, hb0, hb1]
        rfl
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [getArr_setArr_ne _ (2 * i + 1) (2 * i) _ (by omega),
          getArr_setArr_same prev (2 * i) _ (by rw [ih.1]; omega)]
        rw [getArr_setArr_same _ (2 * i + 1) _ (by rw [size_setArr, ih.1]; omega)]
        exact ⟨ht0Bv, ht1Bv⟩
      · rw [getArr_setArr_ne _ (2 * n + 1) (2 * i) _ (by omega),
          getArr_setArr_ne _ (2 * n) (2 * i) _ (by omega)]
        rw [getArr_setArr_ne _ (2 * n + 1) (2 * i + 1) _ (by omega),
          getArr_setArr_ne _ (2 * n) (2 * i + 1) _ (by omega)]
        exact ih.2.2.2 i (by omega)

theorem kernels_mlkem_polyEncode12_decode12_refines
    (encBuf : Array UInt8) (decBuf a : Array Int16)
    (he : encBuf.size = 384) (hd : decBuf.size = 256) :
    let enc := Spec.GoModel.Kernels.MLKEMPolyEncode12 encBuf a
    let (dec, ok) := Spec.GoModel.Kernels.MLKEMPolyDecode12 decBuf enc
    enc.size = 384 ∧ dec.size = 256 ∧ ok = 1 ∧
    ∀ j : Fin 256,
      (getArr dec (j.val : Int)).toBitVec = Spec.mlkemCanonicalize (getArr a (j.val : Int)).toBitVec ∧
      (getArr dec (j.val : Int)).toInt % Spec.MLKEM.qInt =
        (getArr a (j.val : Int)).toInt % Spec.MLKEM.qInt := by
  unfold Spec.GoModel.Kernels.MLKEMPolyEncode12 Spec.GoModel.Kernels.MLKEMPolyDecode12
  dsimp only
  have henc := mlkem_polyEncode12_loop encBuf a he 128 (Nat.le_refl 128)
  dsimp only at henc
  let enc := forRange (0 : Int) ((128 : Nat) : Int) encBuf (fun i d =>
    let t0 := Spec.GoModel.Kernels.MLKEMCanonicalize (getArr a (i64ToInt ((i64 (2 * i)) &&& (i64 255))))
    let t1 := Spec.GoModel.Kernels.MLKEMCanonicalize (getArr a (i64ToInt ((i64 (2 * i + 1)) &&& (i64 255))))
    let packed := Spec.GoModel.Kernels.MLKEMPack12Pair t0 t1
    let off := 3 * i
    let d := setArr d off (u32ToU8 (packed &&& 255))
    let d := setArr d (off + 1) (u32ToU8 ((shrU32 packed 8) &&& 255))
    setArr d (off + 2) (u32ToU8 ((shrU32 packed 16) &&& 255)))
  have hdec := mlkem_polyDecode12_loop decBuf enc hd 128 (Nat.le_refl 128)
  change enc.size = 384 ∧ _
  generalize hpair : forRange (0 : Int) ((128 : Nat) : Int) (decBuf, (0 : UInt32)) _ = st at hdec ⊢
  rcases st with ⟨dec, inv⟩
  dsimp only at hdec ⊢
  have hpairEq : ∀ i : Nat, i < 128 →
      (getArr dec ((2 * i : Nat) : Int)).toBitVec =
        Spec.mlkemCanonicalize (getArr a ((2 * i : Nat) : Int)).toBitVec ∧
      (getArr dec ((2 * i + 1 : Nat) : Int)).toBitVec =
        Spec.mlkemCanonicalize (getArr a ((2 * i + 1 : Nat) : Int)).toBitVec ∧
      BitVec.ult ((getArr dec ((2 * i : Nat) : Int)).toBitVec) 3329#16 = true ∧
      BitVec.ult ((getArr dec ((2 * i + 1 : Nat) : Int)).toBitVec) 3329#16 = true := by
    intro i hi
    have heI := henc.2 i hi
    have hdI := hdec.2.2.2 i hi
    have hc0 := (kernels_mlkem_canonicalize_refines (getArr a ((2 * i : Nat) : Int)))
    have hc1 := (kernels_mlkem_canonicalize_refines (getArr a ((2 * i + 1 : Nat) : Int)))
    dsimp only at hc0 hc1
    have hlt0 : BitVec.ult (Spec.mlkemCanonicalize (getArr a ((2 * i : Nat) : Int)).toBitVec) 3329#16 = true := by
      rw [bv16_ult_iff, ← hc0.1]; exact hc0.2.1
    have hlt1 : BitVec.ult (Spec.mlkemCanonicalize (getArr a ((2 * i + 1 : Nat) : Int)).toBitVec) 3329#16 = true := by
      rw [bv16_ult_iff, ← hc1.1]; exact hc1.2.1
    have hrt := mlkem_pack12_bytes_unpack_bv
      (Spec.mlkemCanonicalize (getArr a ((2 * i : Nat) : Int)).toBitVec)
      (Spec.mlkemCanonicalize (getArr a ((2 * i + 1 : Nat) : Int)).toBitVec) hlt0 hlt1
    dsimp only at hrt
    rw [heI.1, heI.2.1, heI.2.2] at hdI
    rw [hdI.1, hdI.2, hrt.1, hrt.2]
    exact ⟨rfl, rfl, hlt0, hlt1⟩
  have hinv0 : inv = 0 := by
    apply hdec.2.2.1.mpr
    intro i hi
    have hp := hpairEq i hi
    have hdI := hdec.2.2.2 i hi
    rw [← hdI.1, ← hdI.2]
    exact ⟨hp.2.2.1, hp.2.2.2⟩
  refine ⟨henc.1, hdec.1, by rw [hinv0]; decide, ?_⟩
  intro j
  have hp := hpairEq (j.val / 2) (by omega)
  have hcanon := kernels_mlkem_canonicalize_refines (getArr a (j.val : Int))
  dsimp only at hcanon
  have hbv : (getArr dec (j.val : Int)).toBitVec = Spec.mlkemCanonicalize (getArr a (j.val : Int)).toBitVec := by
    by_cases hev : j.val % 2 = 0
    · have hj : 2 * (j.val / 2) = j.val := by omega
      have h := hp.1; rw [hj] at h; exact h
    · have hj : 2 * (j.val / 2) + 1 = j.val := by omega
      have h := hp.2.1; rw [hj] at h; exact h
  refine ⟨hbv, ?_⟩
  have hlt : (Spec.mlkemCanonicalize (getArr a (j.val : Int)).toBitVec).toNat < 3329 := by
    rw [← hcanon.1]; exact hcanon.2.1
  have htoInt : (getArr dec (j.val : Int)).toInt =
      ((Spec.GoModel.Kernels.MLKEMCanonicalize (getArr a (j.val : Int))).toNat : Int) := by
    rw [int16_toInt_eq_bv, hbv, BitVec.toInt_eq_toNat_cond, if_pos (by omega), ← hcanon.1]
    rfl
  rw [htoInt]
  exact hcanon.2.2

#print axioms kernels_mlkem_polyEncode12_decode12_refines

-- Parametric CT butterfly loop lemma for ML-KEM NTT layers 64..2
private theorem mlkem_ct_inner_loop (len base : Nat) (zIdx : Fin 128) (f : Array Int16)
    (hf : f.size = 256) (B : Int) (hB : 0 ≤ B) (hBmax : B + 3328 < 32768)
    (hBase : base + 2 * len ≤ 256)
    (hfBnd : ∀ k : Nat, base ≤ k → k < base + 2 * len → -B ≤ (getArr f (k : Int)).toInt ∧ (getArr f (k : Int)).toInt ≤ B) :
    ∀ (m : Nat), m ≤ len →
      let z : Int32 := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int)))
      let r := forRange (0 : Int) (m : Int) f (fun j a =>
        let i0 := i64ToInt ((i64 ((base : Int) + j)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (((base : Int) + j) + (len : Int))) &&& (i64 255))
        let t := Spec.GoModel.Kernels.MontgomeryReduce (z * (i32 (i16ToInt (getArr a i1))))
        let a := setArr a i1 ((getArr a i0) - t)
        setArr a i0 ((getArr a i0) + t))
      r.size = 256 ∧
      (∀ j : Nat, j < m →
        -(B + 3328) ≤ (getArr r ((base + j : Nat) : Int)).toInt ∧
        (getArr r ((base + j : Nat) : Int)).toInt ≤ B + 3328 ∧
        -(B + 3328) ≤ (getArr r ((base + j + len : Nat) : Int)).toInt ∧
        (getArr r ((base + j + len : Nat) : Int)).toInt ≤ B + 3328 ∧
        (getArr r ((base + j : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr f ((base + j : Nat) : Int)).toInt +
            Spec.MLKEM.nttZeta zIdx.val * (getArr f ((base + j + len : Nat) : Int)).toInt) % Spec.MLKEM.qInt ∧
        (getArr r ((base + j + len : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr f ((base + j : Nat) : Int)).toInt -
            Spec.MLKEM.nttZeta zIdx.val * (getArr f ((base + j + len : Nat) : Int)).toInt) % Spec.MLKEM.qInt) ∧
      (∀ k : Nat, (k < base ∨ base + 2 * len ≤ k ∨ (base + m ≤ k ∧ k < base + len) ∨ (base + len + m ≤ k ∧ k < base + 2 * len)) →
        getArr r (k : Int) = getArr f (k : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun _ hj => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mlkem_ct_inner_loop len base zIdx f hf B hB hBmax hBase hfBnd m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
    let z : Int32 := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int)))
    let prev := forRange (0 : Int) (m : Int) f (fun j a =>
      let i0 := i64ToInt ((i64 ((base : Int) + j)) &&& (i64 255))
      let i1 := i64ToInt ((i64 (((base : Int) + j) + (len : Int))) &&& (i64 255))
      let t := Spec.GoModel.Kernels.MontgomeryReduce (z * (i32 (i16ToInt (getArr a i1))))
      let a := setArr a i1 ((getArr a i0) - t)
      setArr a i0 ((getArr a i0) + t))
    have hm0 : i64ToInt ((i64 ((base : Int) + (m : Int))) &&& (i64 255)) = ((base + m : Nat) : Int) := by
      have hc : (base : Int) + (m : Int) = ((base + m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (base + m) (by omega)
    have hm1 : i64ToInt ((i64 (((base : Int) + (m : Int)) + (len : Int))) &&& (i64 255)) = ((base + m + len : Nat) : Int) := by
      have hc : (base : Int) + (m : Int) + (len : Int) = ((base + m + len : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (base + m + len) (by omega)
    rw [hm0, hm1]
    have hprev0 : getArr prev ((base + m : Nat) : Int) = getArr f ((base + m : Nat) : Int) :=
      ih.2.2 (base + m) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hprev1 : getArr prev ((base + m + len : Nat) : Int) = getArr f ((base + m + len : Nat) : Int) :=
      ih.2.2 (base + m + len) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    have ht := mlkem_mont_mul_zeta zIdx (getArr prev ((base + m + len : Nat) : Int))
    dsimp only at ht
    have hb0 := hfBnd (base + m) (by omega) (by omega)
    refine ⟨by rw [size_setArr, size_setArr, ih.1], ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        rw [getArr_setArr_same _ (base + j) _ (by rw [size_setArr, ih.1]; omega)]
        rw [getArr_setArr_ne _ (base + j) (base + j + len) _ (by omega),
          getArr_setArr_same _ (base + j + len) _ (by rw [ih.1]; omega)]
        rw [getArr_setArr_ne _ (base + j + len) (base + j) _ (by omega)]
        rw [hprev1] at ht
        rw [hprev0, hprev1]
        have hadd := int16_add_toInt (getArr f ((base + j : Nat) : Int))
          (Spec.GoModel.Kernels.MontgomeryReduce (z * i32 (i16ToInt (getArr f ((base + j + len : Nat) : Int)))))
          (by dsimp only [z]; omega) (by dsimp only [z]; omega)
        have hsub := int16_sub_toInt (getArr f ((base + j : Nat) : Int))
          (Spec.GoModel.Kernels.MontgomeryReduce (z * i32 (i16ToInt (getArr f ((base + j + len : Nat) : Int)))))
          (by dsimp only [z]; omega) (by dsimp only [z]; omega)
        refine ⟨by rw [hadd]; dsimp only [z]; omega, by rw [hadd]; dsimp only [z]; omega,
          by rw [hsub]; dsimp only [z]; omega, by rw [hsub]; dsimp only [z]; omega, ?_, ?_⟩
        · rw [hadd, Int.add_emod, ht.2.2, ← Int.add_emod]
        · rw [hsub, Int.sub_emod, ht.2.2, ← Int.sub_emod]
      · rw [getArr_setArr_ne _ (base + m) (base + j) _ (by omega),
          getArr_setArr_ne _ (base + m + len) (base + j) _ (by omega)]
        rw [getArr_setArr_ne _ (base + m) (base + j + len) _ (by omega),
          getArr_setArr_ne _ (base + m + len) (base + j + len) _ (by omega)]
        exact ih.2.1 j (by omega)
    · intro k hk
      have hne0 : base + m ≠ k := by omega
      have hne1 : base + m + len ≠ k := by omega
      rw [getArr_setArr_ne _ (base + m) k _ hne0, getArr_setArr_ne _ (base + m + len) k _ hne1]
      exact ih.2.2 k (by omega)

private theorem mlkem_ct_outer_loop (len blocks : Nat) (hbl : blocks * (2 * len) = 256) (hbl2 : 2 * blocks ≤ 128)
    (hlen : 0 < len) (f : Array Int16) (hf : f.size = 256)
    (B : Int) (hB : 0 ≤ B) (hBmax : B + 3328 < 32768)
    (hfBnd : ∀ k : Fin 256, -B ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ B) :
    ∀ (m : Nat), m ≤ blocks →
      let r := forRange (0 : Int) (m : Int) f (fun b a =>
        let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (i64ToInt ((i64 ((blocks : Int) + b)) &&& (i64 127)))))
        let base := b * ((2 * len : Nat) : Int)
        forRange (0 : Int) (len : Int) a (fun j a =>
          let i0 := i64ToInt ((i64 (base + j)) &&& (i64 255))
          let i1 := i64ToInt ((i64 ((base + j) + (len : Int))) &&& (i64 255))
          let t := Spec.GoModel.Kernels.MontgomeryReduce (z * (i32 (i16ToInt (getArr a i1))))
          let a := setArr a i1 ((getArr a i0) - t)
          setArr a i0 ((getArr a i0) + t)))
      r.size = 256 ∧
      (∀ k : Fin 256, k.val < m * (2 * len) →
        -(B + 3328) ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ B + 3328 ∧
        (getArr r (k.val : Int)).toInt % Spec.MLKEM.qInt =
          Spec.MLKEM.ctLayerFn len (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLKEM.qInt) ∧
      (∀ k : Fin 256, m * (2 * len) ≤ k.val → getArr r (k.val : Int) = getArr f (k.val : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun k hk => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mlkem_ct_outer_loop len blocks hbl hbl2 hlen f hf B hB hBmax hfBnd m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
    let prev := forRange (0 : Int) (m : Int) f (fun b a =>
      let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (i64ToInt ((i64 ((blocks : Int) + b)) &&& (i64 127)))))
      let base := b * ((2 * len : Nat) : Int)
      forRange (0 : Int) (len : Int) a (fun j a =>
        let i0 := i64ToInt ((i64 (base + j)) &&& (i64 255))
        let i1 := i64ToInt ((i64 ((base + j) + (len : Int))) &&& (i64 255))
        let t := Spec.GoModel.Kernels.MontgomeryReduce (z * (i32 (i16ToInt (getArr a i1))))
        let a := setArr a i1 ((getArr a i0) - t)
        setArr a i0 ((getArr a i0) + t)))
    have hzIdx : i64ToInt ((i64 ((blocks : Int) + (m : Int))) &&& (i64 127)) = ((blocks + m : Nat) : Int) := by
      have hc : (blocks : Int) + (m : Int) = ((blocks + m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask127_eq (blocks + m) (by omega)
    have hbaseEq : (m : Int) * ((2 * len : Nat) : Int) = ((m * (2 * len) : Nat) : Int) :=
      (Int.ofNat_mul m (2 * len)).symm
    rw [hzIdx, hbaseEq]
    have hBaseBound : m * (2 * len) + 2 * len ≤ 256 := by
      have h1 : (m + 1) * (2 * len) ≤ blocks * (2 * len) := Nat.mul_le_mul_right (2 * len) hm
      rw [Nat.succ_mul] at h1
      omega
    have hinner := mlkem_ct_inner_loop len (m * (2 * len)) ⟨blocks + m, by omega⟩ prev ih.1 B hB hBmax hBaseBound
      (fun k hk0 hk1 => by
        rw [ih.2.2 ⟨k, by omega⟩ hk0]
        exact hfBnd ⟨k, by omega⟩) len (Nat.le_refl len)
    dsimp only at hinner
    have hblocksEq : 128 / len = blocks := by
      have h1 : blocks * len = 128 := by
        have h2 : blocks * (2 * len) = 2 * (blocks * len) := by
          rw [Nat.mul_left_comm]
        omega
      rw [← h1, Nat.mul_div_cancel blocks hlen]
    refine ⟨hinner.1, ?_, ?_⟩
    · intro k hk
      have hkLt := k.isLt
      have hstepM : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
      by_cases hltM : k.val < m * (2 * len)
      · have hpres := hinner.2.2 k.val (Or.inl hltM)
        rw [hpres]
        exact ih.2.1 k hltM
      · have hblk : k.val / (2 * len) = m := by
          have hlo : m * (2 * len) ≤ k.val := by omega
          have hhi : k.val < (m + 1) * (2 * len) := by omega
          have h1 : k.val = (2 * len) * m + (k.val - m * (2 * len)) := by rw [Nat.mul_comm]; omega
          have h2 : k.val - m * (2 * len) < 2 * len := by omega
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]
        have hrem : k.val % (2 * len) = k.val - m * (2 * len) := by
          have hdm := Nat.div_add_mod k.val (2 * len)
          rw [hblk, Nat.mul_comm] at hdm
          omega
        by_cases hloHalf : k.val % (2 * len) < len
        · let j := k.val % (2 * len)
          have hkj : m * (2 * len) + j = k.val := by omega
          have hkj2 : m * (2 * len) + j + len = (k.val + len) % 256 := by
            have hlt256 : k.val + len < 256 := by omega
            rw [Nat.mod_eq_of_lt hlt256]; omega
          have hh := hinner.2.1 j hloHalf
          rw [hkj2, hkj] at hh
          have hp0 : getArr prev (k.val : Int) = getArr f (k.val : Int) := ih.2.2 k (by omega)
          have hp1 : getArr prev (((k.val + len) % 256 : Nat) : Int) =
              getArr f (((k.val + len) % 256 : Nat) : Int) :=
            ih.2.2 ⟨(k.val + len) % 256, Nat.mod_lt _ (by decide)⟩ (by
              dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          refine ⟨hh.1, hh.2.1, ?_⟩
          rw [hh.2.2.2.2.1, hp0, hp1]
          unfold Spec.MLKEM.ctLayerFn
          simp only [hblocksEq, hblk, hloHalf, ↓reduceIte, Int.emod_emod]
        · let j := k.val % (2 * len) - len
          have hjlt : j < len := by omega
          have hkj : m * (2 * len) + j + len = k.val := by omega
          have hkj0 : m * (2 * len) + j = k.val - len := by omega
          have hh := hinner.2.1 j hjlt
          rw [hkj, hkj0] at hh
          have hp0 : getArr prev ((k.val - len : Nat) : Int) = getArr f ((k.val - len : Nat) : Int) :=
            ih.2.2 ⟨k.val - len, by omega⟩ (by dsimp only; omega)
          have hp1 : getArr prev (k.val : Int) = getArr f (k.val : Int) := ih.2.2 k (by omega)
          refine ⟨hh.2.2.1, hh.2.2.2.1, ?_⟩
          rw [hh.2.2.2.2.2, hp0, hp1]
          unfold Spec.MLKEM.ctLayerFn
          simp only [hblocksEq, hblk, hloHalf, ↓reduceIte, Int.emod_emod]
    · intro k hk
      have hstepM : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
      rw [hinner.2.2 k.val (Or.inr (Or.inl (by omega)))]
      exact ih.2.2 k (by omega)

private theorem mlkem_nttLayer128_refines (f : Array Int16) (hf : f.size = 256)
    (B : Int) (hB : 0 ≤ B) (hBmax : B + 3328 < 32768)
    (hfBnd : ∀ k : Fin 256, -B ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ B) :
    let r := Spec.GoModel.Kernels.mlkemNTTLayer128 f
    r.size = 256 ∧
    ∀ k : Fin 256,
      -(B + 3328) ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ B + 3328 ∧
      (getArr r (k.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.ctLayerFn 128 (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLKEM.qInt := by
  have hloop : ∀ (m : Nat), m ≤ 128 →
      let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas 1))
      let r := forRange (0 : Int) (m : Int) f (fun j a =>
        let t := Spec.GoModel.Kernels.MontgomeryReduce (z * i32 (i16ToInt (getArr a (j + 128))))
        let a := setArr a (j + 128) ((getArr a j) - t)
        setArr a j ((getArr a j) + t))
      r.size = 256 ∧
      (∀ j : Nat, j < m →
        -(B + 3328) ≤ (getArr r (j : Int)).toInt ∧ (getArr r (j : Int)).toInt ≤ B + 3328 ∧
        -(B + 3328) ≤ (getArr r ((j + 128 : Nat) : Int)).toInt ∧ (getArr r ((j + 128 : Nat) : Int)).toInt ≤ B + 3328 ∧
        (getArr r (j : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr f (j : Int)).toInt + Spec.MLKEM.nttZeta 1 * (getArr f ((j + 128 : Nat) : Int)).toInt) % Spec.MLKEM.qInt ∧
        (getArr r ((j + 128 : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr f (j : Int)).toInt - Spec.MLKEM.nttZeta 1 * (getArr f ((j + 128 : Nat) : Int)).toInt) % Spec.MLKEM.qInt) ∧
      (∀ k : Nat, ((m ≤ k ∧ k < 128) ∨ (128 + m ≤ k ∧ k < 256)) → getArr r (k : Int) = getArr f (k : Int)) := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0, forRange_empty 0 0 f _ (by omega)]
      exact ⟨hf, fun _ hj => by omega, fun _ _ => rfl⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      dsimp only at ih' ⊢
      have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
      rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
      let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas 1))
      let prev := forRange (0 : Int) (m : Int) f (fun j a =>
        let t := Spec.GoModel.Kernels.MontgomeryReduce (z * i32 (i16ToInt (getArr a (j + 128))))
        let a := setArr a (j + 128) ((getArr a j) - t)
        setArr a j ((getArr a j) + t))
      have hm128 : (m : Int) + 128 = ((m + 128 : Nat) : Int) := by omega
      rw [hm128]
      have hp0 : getArr prev (m : Int) = getArr f (m : Int) := ih'.2.2 m (Or.inl ⟨by omega, by omega⟩)
      have hp1 : getArr prev ((m + 128 : Nat) : Int) = getArr f ((m + 128 : Nat) : Int) :=
        ih'.2.2 (m + 128) (Or.inr ⟨by omega, by omega⟩)
      have ht := mlkem_mont_mul_zeta ⟨1, by decide⟩ (getArr prev ((m + 128 : Nat) : Int))
      dsimp only at ht
      have h1eq : ((1 : Nat) : Int) = (1 : Int) := rfl
      rw [h1eq] at ht
      have hb0 := hfBnd ⟨m, by omega⟩
      dsimp only at hb0
      refine ⟨by rw [size_setArr, size_setArr, ih'.1], ?_, ?_⟩
      · intro j hj
        by_cases hjm : j = m
        · subst hjm
          rw [getArr_setArr_same _ j _ (by rw [size_setArr, ih'.1]; omega)]
          rw [getArr_setArr_ne _ j (j + 128) _ (by omega),
            getArr_setArr_same _ (j + 128) _ (by rw [ih'.1]; omega)]
          rw [getArr_setArr_ne _ (j + 128) j _ (by omega)]
          rw [hp1] at ht
          rw [hp0, hp1]
          have hadd := int16_add_toInt (getArr f (j : Int))
            (Spec.GoModel.Kernels.MontgomeryReduce (z * i32 (i16ToInt (getArr f ((j + 128 : Nat) : Int)))))
            (by dsimp only [z]; omega) (by dsimp only [z]; omega)
          have hsub := int16_sub_toInt (getArr f (j : Int))
            (Spec.GoModel.Kernels.MontgomeryReduce (z * i32 (i16ToInt (getArr f ((j + 128 : Nat) : Int)))))
            (by dsimp only [z]; omega) (by dsimp only [z]; omega)
          refine ⟨by rw [hadd]; dsimp only [z]; omega, by rw [hadd]; dsimp only [z]; omega,
            by rw [hsub]; dsimp only [z]; omega, by rw [hsub]; dsimp only [z]; omega, ?_, ?_⟩
          · rw [hadd, Int.add_emod]; dsimp only [z]; rw [ht.2.2, ← Int.add_emod]
          · rw [hsub, Int.sub_emod]; dsimp only [z]; rw [ht.2.2, ← Int.sub_emod]
        · rw [getArr_setArr_ne _ m j _ (by omega), getArr_setArr_ne _ (m + 128) j _ (by omega)]
          rw [getArr_setArr_ne _ m (j + 128) _ (by omega), getArr_setArr_ne _ (m + 128) (j + 128) _ (by omega)]
          exact ih'.2.1 j (by omega)
      · intro k hk
        rw [getArr_setArr_ne _ m k _ (by omega), getArr_setArr_ne _ (m + 128) k _ (by omega)]
        exact ih'.2.2 k (by omega)
  have hrEq : Spec.GoModel.Kernels.mlkemNTTLayer128 f =
      forRange (0 : Int) ((128 : Nat) : Int) f (fun j a =>
        let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas 1))
        let t := Spec.GoModel.Kernels.MontgomeryReduce (z * i32 (i16ToInt (getArr a (j + 128))))
        let a := setArr a (j + 128) ((getArr a j) - t)
        setArr a j ((getArr a j) + t)) := rfl
  dsimp only
  rw [hrEq]
  have h128 := hloop 128 (Nat.le_refl 128)
  refine ⟨h128.1, ?_⟩
  intro k
  unfold Spec.MLKEM.ctLayerFn
  have hdiv : k.val / 256 = 0 := Nat.div_eq_of_lt k.isLt
  have hmod : k.val % 256 = k.val := Nat.mod_eq_of_lt k.isLt
  by_cases hlt : k.val < 128
  · have hh := h128.2.1 k.val hlt
    refine ⟨hh.1, hh.2.1, ?_⟩
    rw [hh.2.2.2.2.1]
    simp only [hdiv, hmod, hlt, ↓reduceIte, Int.emod_emod]
    have haddM : (k.val + 128) % 256 = k.val + 128 := Nat.mod_eq_of_lt (by omega)
    simp only [haddM]
  · have hh := h128.2.1 (k.val - 128) (by omega)
    have hk : k.val - 128 + 128 = k.val := by omega
    rw [hk] at hh
    refine ⟨hh.2.2.1, hh.2.2.2.1, ?_⟩
    rw [hh.2.2.2.2.2]
    simp only [hdiv, hmod, hlt, ↓reduceIte, Int.emod_emod]

private theorem mlkem_barrett_loop (f : Array Int16) (hf : f.size = 256) :
    ∀ (n : Nat), n ≤ 256 →
      let r := forRange (0 : Int) (n : Int) f (fun i a =>
        setArr a i (Spec.GoModel.Kernels.BarrettReduce (getArr a i)))
      r.size = 256 ∧
      (∀ i : Nat, i < n →
        -1664 ≤ (getArr r (i : Int)).toInt ∧ (getArr r (i : Int)).toInt ≤ 1664 ∧
        (getArr r (i : Int)).toInt % Spec.MLKEM.qInt = (getArr f (i : Int)).toInt % Spec.MLKEM.qInt) ∧
      (∀ i : Nat, n ≤ i → getArr r (i : Int) = getArr f (i : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun _ hi => by omega, fun _ _ => rfl⟩
  | n + 1, hn => by
    have ih := mlkem_barrett_loop f hf n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) f _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) f (fun i a =>
      setArr a i (Spec.GoModel.Kernels.BarrettReduce (getArr a i)))
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [getArr_setArr_same prev i _ (by rw [ih.1]; omega), ih.2.2 i (Nat.le_refl i)]
        have hb := kernels_mlkem_barrettReduce_refines (getArr f (i : Int))
        exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2⟩
      · rw [getArr_setArr_ne prev n i _ (by omega)]
        exact ih.2.1 i (by omega)
    · intro i hi
      rw [getArr_setArr_ne prev n i _ (by omega)]
      exact ih.2.2 i (by omega)

theorem kernels_mlkem_ntt_refines (f : Array Int16) (hf : f.size = 256)
    (hfBnd : ∀ k : Fin 256, -3328 ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ 3328) :
    let r := Spec.GoModel.Kernels.MLKEMNTT f
    r.size = 256 ∧
    ∀ k : Fin 256,
      -1664 ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 1664 ∧
      (getArr r (k.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.ntt256SpecFn (fun j => (getArr f (j.val : Int)).toInt) k % Spec.MLKEM.qInt := by
  unfold Spec.GoModel.Kernels.MLKEMNTT Spec.GoModel.Kernels.mlkemNTTArch Spec.GoModel.Kernels.mlkemNTTPureGo
  dsimp only
  let f1 := Spec.GoModel.Kernels.mlkemNTTLayer128 f
  let f2 := Spec.GoModel.Kernels.mlkemNTTLayer64 f1
  let f3 := Spec.GoModel.Kernels.mlkemNTTLayer32 f2
  let f4 := Spec.GoModel.Kernels.mlkemNTTLayer16 f3
  let f5 := Spec.GoModel.Kernels.mlkemNTTLayer8 f4
  let f6 := Spec.GoModel.Kernels.mlkemNTTLayer4 f5
  let f7 := Spec.GoModel.Kernels.mlkemNTTLayer2 f6
  let fn0 : Fin 256 → Int := fun j => (getArr f (j.val : Int)).toInt
  have h1 := mlkem_nttLayer128_refines f hf 3328 (by decide) (by decide) hfBnd
  have h2 := mlkem_ct_outer_loop 64 2 (by decide) (by decide) (by decide) f1 h1.1 6656 (by decide) (by decide)
    (fun k => ⟨(h1.2 k).1, (h1.2 k).2.1⟩) 2 (Nat.le_refl 2)
  have h3 := mlkem_ct_outer_loop 32 4 (by decide) (by decide) (by decide) f2 h2.1 9984 (by decide) (by decide)
    (fun k => ⟨(h2.2.1 k k.isLt).1, (h2.2.1 k k.isLt).2.1⟩) 4 (Nat.le_refl 4)
  have h4 := mlkem_ct_outer_loop 16 8 (by decide) (by decide) (by decide) f3 h3.1 13312 (by decide) (by decide)
    (fun k => ⟨(h3.2.1 k k.isLt).1, (h3.2.1 k k.isLt).2.1⟩) 8 (Nat.le_refl 8)
  have h5 := mlkem_ct_outer_loop 8 16 (by decide) (by decide) (by decide) f4 h4.1 16640 (by decide) (by decide)
    (fun k => ⟨(h4.2.1 k k.isLt).1, (h4.2.1 k k.isLt).2.1⟩) 16 (Nat.le_refl 16)
  have h6 := mlkem_ct_outer_loop 4 32 (by decide) (by decide) (by decide) f5 h5.1 19968 (by decide) (by decide)
    (fun k => ⟨(h5.2.1 k k.isLt).1, (h5.2.1 k k.isLt).2.1⟩) 32 (Nat.le_refl 32)
  have h7 := mlkem_ct_outer_loop 2 64 (by decide) (by decide) (by decide) f6 h6.1 23296 (by decide) (by decide)
    (fun k => ⟨(h6.2.1 k k.isLt).1, (h6.2.1 k k.isLt).2.1⟩) 64 (Nat.le_refl 64)
  have hm1 : ∀ k : Fin 256, (getArr f1 (k.val : Int)).toInt % Spec.MLKEM.qInt = Spec.MLKEM.ctLayerFn 128 fn0 k % Spec.MLKEM.qInt :=
    fun k => (h1.2 k).2.2
  have hm2 : ∀ k : Fin 256, (getArr f2 (k.val : Int)).toInt % Spec.MLKEM.qInt =
      Spec.MLKEM.ctLayerFn 64 (Spec.MLKEM.ctLayerFn 128 fn0) k % Spec.MLKEM.qInt := fun k =>
    (h2.2.1 k k.isLt).2.2.trans (Spec.MLKEM.ctLayerFn_mod 64 _ _ hm1 k)
  have hm3 : ∀ k : Fin 256, (getArr f3 (k.val : Int)).toInt % Spec.MLKEM.qInt =
      Spec.MLKEM.ctLayerFn 32 (Spec.MLKEM.ctLayerFn 64 (Spec.MLKEM.ctLayerFn 128 fn0)) k % Spec.MLKEM.qInt := fun k =>
    (h3.2.1 k k.isLt).2.2.trans (Spec.MLKEM.ctLayerFn_mod 32 _ _ hm2 k)
  have hm4 : ∀ k : Fin 256, (getArr f4 (k.val : Int)).toInt % Spec.MLKEM.qInt =
      Spec.MLKEM.ctLayerFn 16 (Spec.MLKEM.ctLayerFn 32 (Spec.MLKEM.ctLayerFn 64 (Spec.MLKEM.ctLayerFn 128 fn0))) k % Spec.MLKEM.qInt := fun k =>
    (h4.2.1 k k.isLt).2.2.trans (Spec.MLKEM.ctLayerFn_mod 16 _ _ hm3 k)
  have hm5 : ∀ k : Fin 256, (getArr f5 (k.val : Int)).toInt % Spec.MLKEM.qInt =
      Spec.MLKEM.ctLayerFn 8 (Spec.MLKEM.ctLayerFn 16 (Spec.MLKEM.ctLayerFn 32 (Spec.MLKEM.ctLayerFn 64 (Spec.MLKEM.ctLayerFn 128 fn0)))) k % Spec.MLKEM.qInt := fun k =>
    (h5.2.1 k k.isLt).2.2.trans (Spec.MLKEM.ctLayerFn_mod 8 _ _ hm4 k)
  have hm6 : ∀ k : Fin 256, (getArr f6 (k.val : Int)).toInt % Spec.MLKEM.qInt =
      Spec.MLKEM.ctLayerFn 4 (Spec.MLKEM.ctLayerFn 8 (Spec.MLKEM.ctLayerFn 16 (Spec.MLKEM.ctLayerFn 32 (Spec.MLKEM.ctLayerFn 64 (Spec.MLKEM.ctLayerFn 128 fn0))))) k % Spec.MLKEM.qInt := fun k =>
    (h6.2.1 k k.isLt).2.2.trans (Spec.MLKEM.ctLayerFn_mod 4 _ _ hm5 k)
  have hm7 : ∀ k : Fin 256, (getArr f7 (k.val : Int)).toInt % Spec.MLKEM.qInt =
      Spec.MLKEM.ntt256SpecFn fn0 k % Spec.MLKEM.qInt := fun k => by
    have hstep := (h7.2.1 k k.isLt).2.2.trans (Spec.MLKEM.ctLayerFn_mod 2 _ _ hm6 k)
    exact hstep.trans (Spec.MLKEM.ntt256Fn_eq_spec fn0 k)
  have hbar := mlkem_barrett_loop f7 h7.1 256 (Nat.le_refl 256)
  refine ⟨hbar.1, ?_⟩
  intro k
  have hk := hbar.2.1 k.val k.isLt
  exact ⟨hk.1, hk.2.1, hk.2.2.trans (hm7 k)⟩

#print axioms kernels_mlkem_ntt_refines

-- Parametric GS butterfly loop lemma for ML-KEM INTT layers 2..64
private theorem mlkem_gs_inner_loop (len base : Nat) (zIdx : Fin 128) (f : Array Int16)
    (hf : f.size = 256) (hBase : base + 2 * len ≤ 256)
    (hfBnd : ∀ k : Nat, base ≤ k → k < base + 2 * len → -3328 ≤ (getArr f (k : Int)).toInt ∧ (getArr f (k : Int)).toInt ≤ 3328) :
    ∀ (m : Nat), m ≤ len →
      let z : Int32 := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int)))
      let r := forRange (0 : Int) (m : Int) f (fun j a =>
        let i0 := i64ToInt ((i64 ((base : Int) + j)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (((base : Int) + j) + (len : Int))) &&& (i64 255))
        let t := getArr a i0
        let a := setArr a i0 (Spec.GoModel.Kernels.BarrettReduce (t + (getArr a i1)))
        setArr a i1 (Spec.GoModel.Kernels.MontgomeryReduce (z * ((i32 (i16ToInt (getArr a i1))) - (i32 (i16ToInt t))))))
      r.size = 256 ∧
      (∀ j : Nat, j < m →
        -3328 ≤ (getArr r ((base + j : Nat) : Int)).toInt ∧
        (getArr r ((base + j : Nat) : Int)).toInt ≤ 3328 ∧
        -3328 ≤ (getArr r ((base + j + len : Nat) : Int)).toInt ∧
        (getArr r ((base + j + len : Nat) : Int)).toInt ≤ 3328 ∧
        (getArr r ((base + j : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr f ((base + j : Nat) : Int)).toInt +
            (getArr f ((base + j + len : Nat) : Int)).toInt) % Spec.MLKEM.qInt ∧
        (getArr r ((base + j + len : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          (((getArr f ((base + j + len : Nat) : Int)).toInt -
            (getArr f ((base + j : Nat) : Int)).toInt) * Spec.MLKEM.nttZeta zIdx.val) % Spec.MLKEM.qInt) ∧
      (∀ k : Nat, (k < base ∨ base + 2 * len ≤ k ∨ (base + m ≤ k ∧ k < base + len) ∨ (base + len + m ≤ k ∧ k < base + 2 * len)) →
        getArr r (k : Int) = getArr f (k : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun _ hj => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mlkem_gs_inner_loop len base zIdx f hf hBase hfBnd m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
    let z : Int32 := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int)))
    let prev := forRange (0 : Int) (m : Int) f (fun j a =>
      let i0 := i64ToInt ((i64 ((base : Int) + j)) &&& (i64 255))
      let i1 := i64ToInt ((i64 (((base : Int) + j) + (len : Int))) &&& (i64 255))
      let t := getArr a i0
      let a := setArr a i0 (Spec.GoModel.Kernels.BarrettReduce (t + (getArr a i1)))
      setArr a i1 (Spec.GoModel.Kernels.MontgomeryReduce (z * ((i32 (i16ToInt (getArr a i1))) - (i32 (i16ToInt t))))))
    have hm0 : i64ToInt ((i64 ((base : Int) + (m : Int))) &&& (i64 255)) = ((base + m : Nat) : Int) := by
      have hc : (base : Int) + (m : Int) = ((base + m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (base + m) (by omega)
    have hm1 : i64ToInt ((i64 (((base : Int) + (m : Int)) + (len : Int))) &&& (i64 255)) = ((base + m + len : Nat) : Int) := by
      have hc : (base : Int) + (m : Int) + (len : Int) = ((base + m + len : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (base + m + len) (by omega)
    rw [hm0, hm1]
    have hp0 : getArr prev ((base + m : Nat) : Int) = getArr f ((base + m : Nat) : Int) :=
      ih.2.2 (base + m) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hp1 : getArr prev ((base + m + len : Nat) : Int) = getArr f ((base + m + len : Nat) : Int) :=
      ih.2.2 (base + m + len) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    have hb0 := hfBnd (base + m) (by omega) (by omega)
    have hb1 := hfBnd (base + m + len) (by omega) (by omega)
    refine ⟨by rw [size_setArr, size_setArr, ih.1], ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        rw [getArr_setArr_ne _ (base + j + len) (base + j) _ (by omega),
          getArr_setArr_same prev (base + j) _ (by rw [ih.1]; omega)]
        rw [getArr_setArr_same _ (base + j + len) _ (by rw [size_setArr, ih.1]; omega)]
        rw [getArr_setArr_ne prev (base + j) (base + j + len) _ (by omega)]
        rw [hp0, hp1]
        have hbar := kernels_mlkem_barrettReduce_refines
          (getArr f ((base + j : Nat) : Int) + getArr f ((base + j + len : Nat) : Int))
        dsimp only at hbar
        have hadd := int16_add_toInt (getArr f ((base + j : Nat) : Int)) (getArr f ((base + j + len : Nat) : Int))
          (by omega) (by omega)
        have hdiff16 : (i32 (i16ToInt (getArr f ((base + j + len : Nat) : Int))) -
            i32 (i16ToInt (getArr f ((base + j : Nat) : Int)))) =
            i32 (i16ToInt (getArr f ((base + j + len : Nat) : Int) - getArr f ((base + j : Nat) : Int))) := by
          apply int32_toBitVec_inj
          rw [i16ToI32_toBitVec]
          have hsub16 := int16_sub_toInt (getArr f ((base + j + len : Nat) : Int)) (getArr f ((base + j : Nat) : Int))
            (by omega) (by omega)
          have hsub32 := int32_sub_toInt (i32 (i16ToInt (getArr f ((base + j + len : Nat) : Int))))
            (i32 (i16ToInt (getArr f ((base + j : Nat) : Int))))
            (by rw [i32_of_i16_toInt, i32_of_i16_toInt]; omega)
            (by rw [i32_of_i16_toInt, i32_of_i16_toInt]; omega)
          rw [i32_of_i16_toInt, i32_of_i16_toInt] at hsub32
          apply BitVec.eq_of_toInt_eq
          rw [← int32_toInt_eq_bv, hsub32, bv16_toInt_signExtend_32, ← int16_toInt_eq_bv, hsub16]
        rw [hdiff16]
        have hmul := mlkem_mont_mul_zeta zIdx
          (getArr f ((base + j + len : Nat) : Int) - getArr f ((base + j : Nat) : Int))
        dsimp only at hmul
        have hsub16 := int16_sub_toInt (getArr f ((base + j + len : Nat) : Int)) (getArr f ((base + j : Nat) : Int))
          (by omega) (by omega)
        refine ⟨by omega, by omega, hmul.1, hmul.2.1, by rw [hbar.2.2.2, hadd], ?_⟩
        rw [hmul.2.2, hsub16, Int.mul_comm]
      · rw [getArr_setArr_ne _ (base + m + len) (base + j) _ (by omega),
          getArr_setArr_ne _ (base + m) (base + j) _ (by omega)]
        rw [getArr_setArr_ne _ (base + m + len) (base + j + len) _ (by omega),
          getArr_setArr_ne _ (base + m) (base + j + len) _ (by omega)]
        exact ih.2.1 j (by omega)
    · intro k hk
      rw [getArr_setArr_ne _ (base + m + len) k _ (by omega),
        getArr_setArr_ne _ (base + m) k _ (by omega)]
      exact ih.2.2 k (by omega)

private theorem mlkem_gs_outer_loop (len blocks : Nat) (hbl : blocks * (2 * len) = 256) (hbl2 : 2 * blocks ≤ 128)
    (hlen : 0 < len) (f : Array Int16) (hf : f.size = 256)
    (hfBnd : ∀ k : Fin 256, -3328 ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ 3328) :
    ∀ (m : Nat), m ≤ blocks →
      let r := forRange (0 : Int) (m : Int) f (fun b a =>
        let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (i64ToInt ((i64 (((2 * blocks - 1 : Nat) : Int) - b)) &&& (i64 127)))))
        let base := b * ((2 * len : Nat) : Int)
        forRange (0 : Int) (len : Int) a (fun j a =>
          let i0 := i64ToInt ((i64 (base + j)) &&& (i64 255))
          let i1 := i64ToInt ((i64 ((base + j) + (len : Int))) &&& (i64 255))
          let t := getArr a i0
          let a := setArr a i0 (Spec.GoModel.Kernels.BarrettReduce (t + (getArr a i1)))
          setArr a i1 (Spec.GoModel.Kernels.MontgomeryReduce (z * ((i32 (i16ToInt (getArr a i1))) - (i32 (i16ToInt t)))))))
      r.size = 256 ∧
      (∀ k : Fin 256, k.val < m * (2 * len) →
        -3328 ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 3328 ∧
        (getArr r (k.val : Int)).toInt % Spec.MLKEM.qInt =
          Spec.MLKEM.gsLayerFn len (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLKEM.qInt) ∧
      (∀ k : Fin 256, m * (2 * len) ≤ k.val → getArr r (k.val : Int) = getArr f (k.val : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun k hk => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mlkem_gs_outer_loop len blocks hbl hbl2 hlen f hf hfBnd m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
    let prev := forRange (0 : Int) (m : Int) f (fun b a =>
      let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (i64ToInt ((i64 (((2 * blocks - 1 : Nat) : Int) - b)) &&& (i64 127)))))
      let base := b * ((2 * len : Nat) : Int)
      forRange (0 : Int) (len : Int) a (fun j a =>
        let i0 := i64ToInt ((i64 (base + j)) &&& (i64 255))
        let i1 := i64ToInt ((i64 ((base + j) + (len : Int))) &&& (i64 255))
        let t := getArr a i0
        let a := setArr a i0 (Spec.GoModel.Kernels.BarrettReduce (t + (getArr a i1)))
        setArr a i1 (Spec.GoModel.Kernels.MontgomeryReduce (z * ((i32 (i16ToInt (getArr a i1))) - (i32 (i16ToInt t)))))))
    have hzIdx : i64ToInt ((i64 (((2 * blocks - 1 : Nat) : Int) - (m : Int))) &&& (i64 127)) =
        ((2 * blocks - 1 - m : Nat) : Int) := by
      have hc : ((2 * blocks - 1 : Nat) : Int) - (m : Int) = ((2 * blocks - 1 - m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask127_eq (2 * blocks - 1 - m) (by omega)
    have hbaseEq : (m : Int) * ((2 * len : Nat) : Int) = ((m * (2 * len) : Nat) : Int) :=
      (Int.ofNat_mul m (2 * len)).symm
    rw [hzIdx, hbaseEq]
    have hBaseBound : m * (2 * len) + 2 * len ≤ 256 := by
      have h1 : (m + 1) * (2 * len) ≤ blocks * (2 * len) := Nat.mul_le_mul_right (2 * len) hm
      rw [Nat.succ_mul] at h1
      omega
    have hinner := mlkem_gs_inner_loop len (m * (2 * len)) ⟨2 * blocks - 1 - m, by omega⟩ prev ih.1 hBaseBound
      (fun k hk0 hk1 => by
        rw [ih.2.2 ⟨k, by omega⟩ hk0]
        exact hfBnd ⟨k, by omega⟩) len (Nat.le_refl len)
    dsimp only at hinner
    have hblocksEq : 128 / len = blocks := by
      have h1 : blocks * len = 128 := by
        have h2 : blocks * (2 * len) = 2 * (blocks * len) := by rw [Nat.mul_left_comm]
        omega
      rw [← h1, Nat.mul_div_cancel blocks hlen]
    refine ⟨hinner.1, ?_, ?_⟩
    · intro k hk
      have hkLt := k.isLt
      have hstepM : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
      by_cases hltM : k.val < m * (2 * len)
      · rw [hinner.2.2 k.val (Or.inl hltM)]
        exact ih.2.1 k hltM
      · have hblk : k.val / (2 * len) = m := by
          have hlo : m * (2 * len) ≤ k.val := by omega
          have hhi : k.val < (m + 1) * (2 * len) := by omega
          have h1 : k.val = (2 * len) * m + (k.val - m * (2 * len)) := by rw [Nat.mul_comm]; omega
          have h2 : k.val - m * (2 * len) < 2 * len := by omega
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]
        have hrem : k.val % (2 * len) = k.val - m * (2 * len) := by
          have hdm := Nat.div_add_mod k.val (2 * len)
          rw [hblk, Nat.mul_comm] at hdm
          omega
        by_cases hloHalf : k.val % (2 * len) < len
        · let j := k.val % (2 * len)
          have hkj : m * (2 * len) + j = k.val := by omega
          have hkj2 : m * (2 * len) + j + len = (k.val + len) % 256 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hh := hinner.2.1 j hloHalf
          rw [hkj2, hkj] at hh
          have hp0 : getArr prev (k.val : Int) = getArr f (k.val : Int) := ih.2.2 k (by omega)
          have hp1 : getArr prev (((k.val + len) % 256 : Nat) : Int) =
              getArr f (((k.val + len) % 256 : Nat) : Int) :=
            ih.2.2 ⟨(k.val + len) % 256, Nat.mod_lt _ (by decide)⟩ (by
              dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          refine ⟨hh.1, hh.2.1, ?_⟩
          rw [hh.2.2.2.2.1, hp0, hp1]
          unfold Spec.MLKEM.gsLayerFn
          simp only [hblocksEq, hblk, hloHalf, ↓reduceIte, Int.emod_emod]
        · let j := k.val % (2 * len) - len
          have hjlt : j < len := by omega
          have hkj : m * (2 * len) + j + len = k.val := by omega
          have hkj0 : m * (2 * len) + j = k.val - len := by omega
          have hh := hinner.2.1 j hjlt
          rw [hkj, hkj0] at hh
          have hp0 : getArr prev ((k.val - len : Nat) : Int) = getArr f ((k.val - len : Nat) : Int) :=
            ih.2.2 ⟨k.val - len, by omega⟩ (by dsimp only; omega)
          have hp1 : getArr prev (k.val : Int) = getArr f (k.val : Int) := ih.2.2 k (by omega)
          refine ⟨hh.2.2.1, hh.2.2.2.1, ?_⟩
          rw [hh.2.2.2.2.2, hp0, hp1]
          unfold Spec.MLKEM.gsLayerFn
          simp only [hblocksEq, hblk, hloHalf, ↓reduceIte, Int.emod_emod]
    · intro k hk
      have hstepM : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
      rw [hinner.2.2 k.val (Or.inr (Or.inl (by omega)))]
      exact ih.2.2 k (by omega)

private theorem mlkem_inttLayer128_refines (f : Array Int16) (hf : f.size = 256)
    (hfBnd : ∀ k : Fin 256, -3328 ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ 3328) :
    let r := Spec.GoModel.Kernels.mlkemINTTLayer128 f
    r.size = 256 ∧
    ∀ k : Fin 256,
      -3328 ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 3328 ∧
      (getArr r (k.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.gsLayerFn 128 (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLKEM.qInt := by
  have hloop : ∀ (m : Nat), m ≤ 128 →
      let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas 1))
      let r := forRange (0 : Int) (m : Int) f (fun j a =>
        let t := getArr a j
        let a := setArr a j (Spec.GoModel.Kernels.BarrettReduce (t + (getArr a (j + 128))))
        setArr a (j + 128) (Spec.GoModel.Kernels.MontgomeryReduce (z * ((i32 (i16ToInt (getArr a (j + 128)))) - (i32 (i16ToInt t))))))
      r.size = 256 ∧
      (∀ j : Nat, j < m →
        -3328 ≤ (getArr r (j : Int)).toInt ∧ (getArr r (j : Int)).toInt ≤ 3328 ∧
        -3328 ≤ (getArr r ((j + 128 : Nat) : Int)).toInt ∧ (getArr r ((j + 128 : Nat) : Int)).toInt ≤ 3328 ∧
        (getArr r (j : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr f (j : Int)).toInt + (getArr f ((j + 128 : Nat) : Int)).toInt) % Spec.MLKEM.qInt ∧
        (getArr r ((j + 128 : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          (((getArr f ((j + 128 : Nat) : Int)).toInt - (getArr f (j : Int)).toInt) * Spec.MLKEM.nttZeta 1) % Spec.MLKEM.qInt) ∧
      (∀ k : Nat, ((m ≤ k ∧ k < 128) ∨ (128 + m ≤ k ∧ k < 256)) → getArr r (k : Int) = getArr f (k : Int)) := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0, forRange_empty 0 0 f _ (by omega)]
      exact ⟨hf, fun _ hj => by omega, fun _ _ => rfl⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      dsimp only at ih' ⊢
      have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
      rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
      let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas 1))
      let prev := forRange (0 : Int) (m : Int) f (fun j a =>
        let t := getArr a j
        let a := setArr a j (Spec.GoModel.Kernels.BarrettReduce (t + (getArr a (j + 128))))
        setArr a (j + 128) (Spec.GoModel.Kernels.MontgomeryReduce (z * ((i32 (i16ToInt (getArr a (j + 128)))) - (i32 (i16ToInt t))))))
      have hm128 : (m : Int) + 128 = ((m + 128 : Nat) : Int) := by omega
      rw [hm128]
      have hp0 : getArr prev (m : Int) = getArr f (m : Int) := ih'.2.2 m (Or.inl ⟨by omega, by omega⟩)
      have hp1 : getArr prev ((m + 128 : Nat) : Int) = getArr f ((m + 128 : Nat) : Int) :=
        ih'.2.2 (m + 128) (Or.inr ⟨by omega, by omega⟩)
      have hb0 := hfBnd ⟨m, by omega⟩
      have hb1 := hfBnd ⟨m + 128, by omega⟩
      dsimp only at hb0 hb1
      refine ⟨by rw [size_setArr, size_setArr, ih'.1], ?_, ?_⟩
      · intro j hj
        by_cases hjm : j = m
        · subst hjm
          rw [getArr_setArr_ne _ (j + 128) j _ (by omega), getArr_setArr_same prev j _ (by rw [ih'.1]; omega)]
          rw [getArr_setArr_same _ (j + 128) _ (by rw [size_setArr, ih'.1]; omega)]
          rw [getArr_setArr_ne prev j (j + 128) _ (by omega)]
          rw [hp0, hp1]
          have hbar := kernels_mlkem_barrettReduce_refines (getArr f (j : Int) + getArr f ((j + 128 : Nat) : Int))
          dsimp only at hbar
          have hadd := int16_add_toInt (getArr f (j : Int)) (getArr f ((j + 128 : Nat) : Int)) (by omega) (by omega)
          have hsub16 := int16_sub_toInt (getArr f ((j + 128 : Nat) : Int)) (getArr f (j : Int)) (by omega) (by omega)
          have hdiff16 : (i32 (i16ToInt (getArr f ((j + 128 : Nat) : Int))) - i32 (i16ToInt (getArr f (j : Int)))) =
              i32 (i16ToInt (getArr f ((j + 128 : Nat) : Int) - getArr f (j : Int))) := by
            apply int32_toBitVec_inj
            rw [i16ToI32_toBitVec]
            have hsub32 := int32_sub_toInt (i32 (i16ToInt (getArr f ((j + 128 : Nat) : Int))))
              (i32 (i16ToInt (getArr f (j : Int))))
              (by rw [i32_of_i16_toInt, i32_of_i16_toInt]; omega)
              (by rw [i32_of_i16_toInt, i32_of_i16_toInt]; omega)
            rw [i32_of_i16_toInt, i32_of_i16_toInt] at hsub32
            apply BitVec.eq_of_toInt_eq
            rw [← int32_toInt_eq_bv, hsub32, bv16_toInt_signExtend_32, ← int16_toInt_eq_bv, hsub16]
          rw [hdiff16]
          have hmul := mlkem_mont_mul_zeta ⟨1, by decide⟩ (getArr f ((j + 128 : Nat) : Int) - getArr f (j : Int))
          dsimp only at hmul
          have h1eq : ((1 : Nat) : Int) = (1 : Int) := rfl
          rw [h1eq] at hmul
          refine ⟨by omega, by omega, hmul.1, hmul.2.1, by rw [hbar.2.2.2, hadd], ?_⟩
          rw [hmul.2.2, hsub16, Int.mul_comm]
        · rw [getArr_setArr_ne _ (m + 128) j _ (by omega), getArr_setArr_ne _ m j _ (by omega)]
          rw [getArr_setArr_ne _ (m + 128) (j + 128) _ (by omega), getArr_setArr_ne _ m (j + 128) _ (by omega)]
          exact ih'.2.1 j (by omega)
      · intro k hk
        rw [getArr_setArr_ne _ (m + 128) k _ (by omega), getArr_setArr_ne _ m k _ (by omega)]
        exact ih'.2.2 k (by omega)
  have hrEq : Spec.GoModel.Kernels.mlkemINTTLayer128 f =
      forRange (0 : Int) ((128 : Nat) : Int) f (fun j a =>
        let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas 1))
        let t := getArr a j
        let a := setArr a j (Spec.GoModel.Kernels.BarrettReduce (t + (getArr a (j + 128))))
        setArr a (j + 128) (Spec.GoModel.Kernels.MontgomeryReduce (z * ((i32 (i16ToInt (getArr a (j + 128)))) - (i32 (i16ToInt t)))))) := rfl
  dsimp only
  rw [hrEq]
  have h128 := hloop 128 (Nat.le_refl 128)
  refine ⟨h128.1, ?_⟩
  intro k
  unfold Spec.MLKEM.gsLayerFn
  have hdiv : k.val / 256 = 0 := Nat.div_eq_of_lt k.isLt
  have hmod : k.val % 256 = k.val := Nat.mod_eq_of_lt k.isLt
  by_cases hlt : k.val < 128
  · have hh := h128.2.1 k.val hlt
    refine ⟨hh.1, hh.2.1, ?_⟩
    rw [hh.2.2.2.2.1]
    simp only [hdiv, hmod, hlt, ↓reduceIte, Int.emod_emod]
    have haddM : (k.val + 128) % 256 = k.val + 128 := Nat.mod_eq_of_lt (by omega)
    simp only [haddM]
  · have hh := h128.2.1 (k.val - 128) (by omega)
    have hk : k.val - 128 + 128 = k.val := by omega
    rw [hk] at hh
    refine ⟨hh.2.2.1, hh.2.2.2.1, ?_⟩
    rw [hh.2.2.2.2.2]
    simp only [hdiv, hmod, hlt, ↓reduceIte, Int.emod_emod]

private theorem mlkem_intt_scale_loop (f : Array Int16) (hf : f.size = 256) :
    ∀ (n : Nat), n ≤ 256 →
      let r := forRange (0 : Int) (n : Int) f (fun i a =>
        setArr a i (Spec.GoModel.Kernels.MontgomeryReduce ((1441 : Int32) * i32 (i16ToInt (getArr a i)))))
      r.size = 256 ∧
      (∀ i : Nat, i < n →
        -3328 ≤ (getArr r (i : Int)).toInt ∧ (getArr r (i : Int)).toInt ≤ 3328 ∧
        (getArr r (i : Int)).toInt % Spec.MLKEM.qInt =
          (((getArr f (i : Int)).toInt * 3303) * 65536) % Spec.MLKEM.qInt) ∧
      (∀ i : Nat, n ≤ i → getArr r (i : Int) = getArr f (i : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun _ hi => by omega, fun _ _ => rfl⟩
  | n + 1, hn => by
    have ih := mlkem_intt_scale_loop f hf n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) f _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) f (fun i a =>
      setArr a i (Spec.GoModel.Kernels.MontgomeryReduce ((1441 : Int32) * i32 (i16ToInt (getArr a i)))))
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [getArr_setArr_same prev i _ (by rw [ih.1]; omega), ih.2.2 i (Nat.le_refl i)]
        have hv := int16_range (getArr f (i : Int))
        have hvInt : (i32 (i16ToInt (getArr f (i : Int)))).toInt = (getArr f (i : Int)).toInt := i32_of_i16_toInt _
        have hc : (1441 : Int32).toInt = 1441 := by decide
        have hmul : ((1441 : Int32) * i32 (i16ToInt (getArr f (i : Int)))).toInt =
            1441 * (getArr f (i : Int)).toInt := by
          rw [int32_mul_toInt _ _ (by rw [hvInt, hc]; omega) (by rw [hvInt, hc]; omega), hvInt, hc]
        have halg := kernels_mlkem_montgomeryReduce_algebraic
          ((1441 : Int32) * i32 (i16ToInt (getArr f (i : Int))))
          (by rw [hmul]; omega) (by rw [hmul]; omega)
        dsimp only at halg
        refine ⟨halg.1, halg.2.1, ?_⟩
        have hmod := halg.2.2
        rw [hmul] at hmod
        have hcan := mlkem_mont_cancel _ _ hmod
        rw [hcan]
        have hf1441 : ((1441 : Int) * 169) % Spec.MLKEM.qInt = ((3303 : Int) * 65536) % Spec.MLKEM.qInt := by decide
        calc ((1441 * (getArr f (i : Int)).toInt) * 169) % Spec.MLKEM.qInt
          _ = ((getArr f (i : Int)).toInt * (1441 * 169)) % Spec.MLKEM.qInt := by
              congr 1; rw [Int.mul_comm 1441, Int.mul_assoc]
          _ = ((getArr f (i : Int)).toInt * (3303 * 65536)) % Spec.MLKEM.qInt := by
              rw [Int.mul_emod _ (1441 * 169), hf1441, ← Int.mul_emod]
          _ = (((getArr f (i : Int)).toInt * 3303) * 65536) % Spec.MLKEM.qInt := by
              rw [Int.mul_assoc]
      · rw [getArr_setArr_ne prev n i _ (by omega)]
        exact ih.2.1 i (by omega)
    · intro i hi
      rw [getArr_setArr_ne prev n i _ (by omega)]
      exact ih.2.2 i (by omega)

theorem kernels_mlkem_intt_refines (f : Array Int16) (hf : f.size = 256)
    (hfBnd : ∀ k : Fin 256, -3328 ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ 3328) :
    let r := Spec.GoModel.Kernels.MLKEMINTT f
    let rt := Spec.GoModel.Kernels.MLKEMINTT (Spec.GoModel.Kernels.MLKEMNTT f)
    r.size = 256 ∧
    (∀ k : Fin 256,
      -3328 ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 3328 ∧
      (getArr r (k.val : Int)).toInt % Spec.MLKEM.qInt =
        (Spec.MLKEM.intt256Fn (fun j => (getArr f (j.val : Int)).toInt) k * 65536) % Spec.MLKEM.qInt) ∧
    (∀ k : Fin 256,
      (getArr rt (k.val : Int)).toInt % Spec.MLKEM.qInt =
        ((getArr f (k.val : Int)).toInt * 65536) % Spec.MLKEM.qInt) := by
  have hcore : ∀ (g : Array Int16), g.size = 256 →
      (∀ k : Fin 256, -3328 ≤ (getArr g (k.val : Int)).toInt ∧ (getArr g (k.val : Int)).toInt ≤ 3328) →
      (Spec.GoModel.Kernels.MLKEMINTT g).size = 256 ∧
      ∀ k : Fin 256,
        -3328 ≤ (getArr (Spec.GoModel.Kernels.MLKEMINTT g) (k.val : Int)).toInt ∧
        (getArr (Spec.GoModel.Kernels.MLKEMINTT g) (k.val : Int)).toInt ≤ 3328 ∧
        (getArr (Spec.GoModel.Kernels.MLKEMINTT g) (k.val : Int)).toInt % Spec.MLKEM.qInt =
          (Spec.MLKEM.intt256Fn (fun j => (getArr g (j.val : Int)).toInt) k * 65536) % Spec.MLKEM.qInt := by
    intro g hg hgBnd
    unfold Spec.GoModel.Kernels.MLKEMINTT Spec.GoModel.Kernels.mlkemINTTArch Spec.GoModel.Kernels.mlkemINTTPureGo
    dsimp only
    let g1 := Spec.GoModel.Kernels.mlkemINTTLayer2 g
    let g2 := Spec.GoModel.Kernels.mlkemINTTLayer4 g1
    let g3 := Spec.GoModel.Kernels.mlkemINTTLayer8 g2
    let g4 := Spec.GoModel.Kernels.mlkemINTTLayer16 g3
    let g5 := Spec.GoModel.Kernels.mlkemINTTLayer32 g4
    let g6 := Spec.GoModel.Kernels.mlkemINTTLayer64 g5
    let g7 := Spec.GoModel.Kernels.mlkemINTTLayer128 g6
    let fn0 : Fin 256 → Int := fun j => (getArr g (j.val : Int)).toInt
    have h1 := mlkem_gs_outer_loop 2 64 (by decide) (by decide) (by decide) g hg hgBnd 64 (Nat.le_refl 64)
    have h2 := mlkem_gs_outer_loop 4 32 (by decide) (by decide) (by decide) g1 h1.1
      (fun k => ⟨(h1.2.1 k k.isLt).1, (h1.2.1 k k.isLt).2.1⟩) 32 (Nat.le_refl 32)
    have h3 := mlkem_gs_outer_loop 8 16 (by decide) (by decide) (by decide) g2 h2.1
      (fun k => ⟨(h2.2.1 k k.isLt).1, (h2.2.1 k k.isLt).2.1⟩) 16 (Nat.le_refl 16)
    have h4 := mlkem_gs_outer_loop 16 8 (by decide) (by decide) (by decide) g3 h3.1
      (fun k => ⟨(h3.2.1 k k.isLt).1, (h3.2.1 k k.isLt).2.1⟩) 8 (Nat.le_refl 8)
    have h5 := mlkem_gs_outer_loop 32 4 (by decide) (by decide) (by decide) g4 h4.1
      (fun k => ⟨(h4.2.1 k k.isLt).1, (h4.2.1 k k.isLt).2.1⟩) 4 (Nat.le_refl 4)
    have h6 := mlkem_gs_outer_loop 64 2 (by decide) (by decide) (by decide) g5 h5.1
      (fun k => ⟨(h5.2.1 k k.isLt).1, (h5.2.1 k k.isLt).2.1⟩) 2 (Nat.le_refl 2)
    have h7 := mlkem_inttLayer128_refines g6 h6.1 (fun k => ⟨(h6.2.1 k k.isLt).1, (h6.2.1 k k.isLt).2.1⟩)
    have hm1 : ∀ k : Fin 256, (getArr g1 (k.val : Int)).toInt % Spec.MLKEM.qInt = Spec.MLKEM.gsLayerFn 2 fn0 k % Spec.MLKEM.qInt :=
      fun k => (h1.2.1 k k.isLt).2.2
    have hm2 : ∀ k : Fin 256, (getArr g2 (k.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.gsLayerFn 4 (Spec.MLKEM.gsLayerFn 2 fn0) k % Spec.MLKEM.qInt := fun k =>
      (h2.2.1 k k.isLt).2.2.trans (Spec.MLKEM.gsLayerFn_mod 4 _ _ hm1 k)
    have hm3 : ∀ k : Fin 256, (getArr g3 (k.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.gsLayerFn 8 (Spec.MLKEM.gsLayerFn 4 (Spec.MLKEM.gsLayerFn 2 fn0)) k % Spec.MLKEM.qInt := fun k =>
      (h3.2.1 k k.isLt).2.2.trans (Spec.MLKEM.gsLayerFn_mod 8 _ _ hm2 k)
    have hm4 : ∀ k : Fin 256, (getArr g4 (k.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.gsLayerFn 16 (Spec.MLKEM.gsLayerFn 8 (Spec.MLKEM.gsLayerFn 4 (Spec.MLKEM.gsLayerFn 2 fn0))) k % Spec.MLKEM.qInt := fun k =>
      (h4.2.1 k k.isLt).2.2.trans (Spec.MLKEM.gsLayerFn_mod 16 _ _ hm3 k)
    have hm5 : ∀ k : Fin 256, (getArr g5 (k.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.gsLayerFn 32 (Spec.MLKEM.gsLayerFn 16 (Spec.MLKEM.gsLayerFn 8 (Spec.MLKEM.gsLayerFn 4 (Spec.MLKEM.gsLayerFn 2 fn0)))) k % Spec.MLKEM.qInt := fun k =>
      (h5.2.1 k k.isLt).2.2.trans (Spec.MLKEM.gsLayerFn_mod 32 _ _ hm4 k)
    have hm6 : ∀ k : Fin 256, (getArr g6 (k.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.gsLayerFn 64 (Spec.MLKEM.gsLayerFn 32 (Spec.MLKEM.gsLayerFn 16 (Spec.MLKEM.gsLayerFn 8 (Spec.MLKEM.gsLayerFn 4 (Spec.MLKEM.gsLayerFn 2 fn0))))) k % Spec.MLKEM.qInt := fun k =>
      (h6.2.1 k k.isLt).2.2.trans (Spec.MLKEM.gsLayerFn_mod 64 _ _ hm5 k)
    have hm7 : ∀ k : Fin 256, (getArr g7 (k.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.gsLayerFn 128 (Spec.MLKEM.gsLayerFn 64 (Spec.MLKEM.gsLayerFn 32 (Spec.MLKEM.gsLayerFn 16 (Spec.MLKEM.gsLayerFn 8 (Spec.MLKEM.gsLayerFn 4 (Spec.MLKEM.gsLayerFn 2 fn0)))))) k % Spec.MLKEM.qInt := fun k =>
      (h7.2 k).2.2.trans (Spec.MLKEM.gsLayerFn_mod 128 _ _ hm6 k)
    have hsc := mlkem_intt_scale_loop g7 h7.1 256 (Nat.le_refl 256)
    refine ⟨hsc.1, ?_⟩
    intro k
    have hk := hsc.2.1 k.val k.isLt
    refine ⟨hk.1, hk.2.1, ?_⟩
    change (getArr (forRange (0 : Int) ((256 : Nat) : Int) g7 _) (k.val : Int)).toInt % Spec.MLKEM.qInt = _
    rw [hk.2.2]
    unfold Spec.MLKEM.intt256Fn
    let gs7 := Spec.MLKEM.gsLayerFn 128 (Spec.MLKEM.gsLayerFn 64 (Spec.MLKEM.gsLayerFn 32 (Spec.MLKEM.gsLayerFn 16 (Spec.MLKEM.gsLayerFn 8 (Spec.MLKEM.gsLayerFn 4 (Spec.MLKEM.gsLayerFn 2 fn0)))))) k
    calc ((getArr g7 (k.val : Int)).toInt * 3303 * 65536) % Spec.MLKEM.qInt
      _ = (((getArr g7 (k.val : Int)).toInt * 3303) % Spec.MLKEM.qInt * (65536 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [Int.mul_emod]
      _ = (((getArr g7 (k.val : Int)).toInt % Spec.MLKEM.qInt * (3303 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt * (65536 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by
          rw [Int.mul_emod (getArr g7 (k.val : Int)).toInt 3303]
      _ = ((gs7 % Spec.MLKEM.qInt * (3303 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt * (65536 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [hm7 k]
      _ = ((gs7 * 3303) % Spec.MLKEM.qInt * (65536 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [← Int.mul_emod gs7 3303]
      _ = (((gs7 * 3303) % Spec.MLKEM.qInt % Spec.MLKEM.qInt) * (65536 % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [Int.emod_emod]
      _ = ((gs7 * 3303) % Spec.MLKEM.qInt * 65536) % Spec.MLKEM.qInt := by rw [← Int.mul_emod]
  have hdirect := hcore f hf hfBnd
  have hntt := kernels_mlkem_ntt_refines f hf hfBnd
  have hrt := hcore (Spec.GoModel.Kernels.MLKEMNTT f) hntt.1
    (fun k => ⟨by have := (hntt.2 k).1; omega, by have := (hntt.2 k).2.1; omega⟩)
  refine ⟨hdirect.1, hdirect.2, ?_⟩
  intro k
  rw [(hrt.2 k).2.2]
  have hnttEq : ∀ j : Fin 256,
      (getArr (Spec.GoModel.Kernels.MLKEMNTT f) (j.val : Int)).toInt % Spec.MLKEM.qInt =
        Spec.MLKEM.ntt256Fn (fun idx => (getArr f (idx.val : Int)).toInt) j % Spec.MLKEM.qInt := fun j =>
    (hntt.2 j).2.2.trans (Spec.MLKEM.ntt256Fn_eq_spec _ j).symm
  have hinttMod : Spec.MLKEM.intt256Fn (fun j => (getArr (Spec.GoModel.Kernels.MLKEMNTT f) (j.val : Int)).toInt) k % Spec.MLKEM.qInt =
      Spec.MLKEM.intt256Fn (Spec.MLKEM.ntt256Fn (fun idx => (getArr f (idx.val : Int)).toInt)) k % Spec.MLKEM.qInt := by
    unfold Spec.MLKEM.intt256Fn
    rw [Int.emod_emod, Int.emod_emod, Int.mul_emod _ 3303, Int.mul_emod _ 3303]
    have h2 := fun j => Spec.MLKEM.gsLayerFn_mod 2 _ _ hnttEq j
    have h4 := fun j => Spec.MLKEM.gsLayerFn_mod 4 _ _ h2 j
    have h8 := fun j => Spec.MLKEM.gsLayerFn_mod 8 _ _ h4 j
    have h16 := fun j => Spec.MLKEM.gsLayerFn_mod 16 _ _ h8 j
    have h32 := fun j => Spec.MLKEM.gsLayerFn_mod 32 _ _ h16 j
    have h64 := fun j => Spec.MLKEM.gsLayerFn_mod 64 _ _ h32 j
    have h128 := Spec.MLKEM.gsLayerFn_mod 128 _ _ h64 k
    rw [h128]
  rw [Int.mul_emod _ 65536, hinttMod, Spec.MLKEM.intt256Fn_ntt256Fn, ← Int.mul_emod]

#print axioms kernels_mlkem_intt_refines

private theorem mlkem_mont_mul_pair (x y : Int16)
    (hx : -3328 ≤ x.toInt ∧ x.toInt ≤ 3328) (hy : -3328 ≤ y.toInt ∧ y.toInt ≤ 3328) :
    let r := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt x) * i32 (i16ToInt y));
    -3328 ≤ r.toInt ∧ r.toInt ≤ 3328 ∧
    r.toInt % Spec.MLKEM.qInt = ((x.toInt * y.toInt) * 169) % Spec.MLKEM.qInt := by
  have hx32 := i32_of_i16_toInt x
  have hy32 := i32_of_i16_toInt y
  have hprodBnd := int_mul_abs_bound x.toInt y.toInt 3328 3328 hx hy
  have hprod : (i32 (i16ToInt x) * i32 (i16ToInt y)).toInt = x.toInt * y.toInt := by
    rw [int32_mul_toInt _ _ (by rw [hx32, hy32]; omega) (by rw [hx32, hy32]; omega), hx32, hy32]
  have halg := kernels_mlkem_montgomeryReduce_algebraic (i32 (i16ToInt x) * i32 (i16ToInt y))
    (by rw [hprod]; omega) (by rw [hprod]; omega)
  dsimp only at halg
  refine ⟨halg.1, halg.2.1, ?_⟩
  have hmod := halg.2.2; rw [hprod] at hmod
  exact mlkem_mont_cancel _ _ hmod

private theorem mlkem_mont_mul_neg_zeta (zIdx : Fin 128) (v : Int16) :
    let z : Int32 := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int)))
    let r := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt v) * (-z));
    -3328 ≤ r.toInt ∧ r.toInt ≤ 3328 ∧
    r.toInt % Spec.MLKEM.qInt = (-(Spec.MLKEM.nttZeta zIdx.val * v.toInt)) % Spec.MLKEM.qInt := by
  have hz := kernels_mlkemZetas_refines.2 zIdx
  dsimp only at hz ⊢
  generalize hza : getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int) = za at hz ⊢
  have hv := int16_range v
  have hzInt : (i32 (i16ToInt za)).toInt = za.toInt := i32_of_i16_toInt za
  have hnzInt : (-(i32 (i16ToInt za))).toInt = -za.toInt := by
    rw [int32_neg_toInt _ (by rw [hzInt]; omega), hzInt]
  have hvInt : (i32 (i16ToInt v)).toInt = v.toInt := i32_of_i16_toInt v
  have hpb := int_mul_abs_bound v.toInt (-za.toInt) 32768 1664 ⟨hv.1, by omega⟩ ⟨by omega, by omega⟩
  have hpr : (i32 (i16ToInt v) * (-(i32 (i16ToInt za)))).toInt = v.toInt * (-za.toInt) := by
    rw [int32_mul_toInt _ _ (by rw [hvInt, hnzInt]; omega) (by rw [hvInt, hnzInt]; omega), hvInt, hnzInt]
  have halg := kernels_mlkem_montgomeryReduce_algebraic _ (by rw [hpr]; omega) (by rw [hpr]; omega)
  dsimp only at halg
  refine ⟨halg.1, halg.2.1, ?_⟩
  have hmod := halg.2.2; rw [hpr] at hmod
  have hcan := mlkem_mont_cancel _ _ hmod
  rw [hcan]
  have hinv : ((65536 : Int) * 169) % Spec.MLKEM.qInt = 1 := by decide
  generalize Spec.MLKEM.nttZeta zIdx.val = zn at hz ⊢
  have hrearr1 : (zn * 65536) * (v.toInt * 169) = (zn * v.toInt) * (65536 * 169) := by
    rw [Int.mul_assoc zn 65536 (v.toInt * 169), ← Int.mul_assoc 65536 v.toInt 169, Int.mul_comm 65536 v.toInt,
      Int.mul_assoc v.toInt 65536 169, ← Int.mul_assoc zn v.toInt (65536 * 169)]
  have hposZ : (za.toInt * (v.toInt * 169)) % Spec.MLKEM.qInt = (zn * v.toInt) % Spec.MLKEM.qInt := by
    calc (za.toInt * (v.toInt * 169)) % Spec.MLKEM.qInt
      _ = ((za.toInt % Spec.MLKEM.qInt) * ((v.toInt * 169) % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [Int.mul_emod]
      _ = (((zn * 65536) % Spec.MLKEM.qInt) * ((v.toInt * 169) % Spec.MLKEM.qInt)) % Spec.MLKEM.qInt := by rw [hz.1]
      _ = ((zn * 65536) * (v.toInt * 169)) % Spec.MLKEM.qInt := by rw [← Int.mul_emod]
      _ = ((zn * v.toInt) * (65536 * 169)) % Spec.MLKEM.qInt := by rw [hrearr1]
      _ = (zn * v.toInt) % Spec.MLKEM.qInt := by
          rw [Int.mul_emod _ (65536 * 169), hinv, Int.mul_one, Int.emod_emod]
  have hrearr : (v.toInt * (-za.toInt)) * 169 = -(za.toInt * (v.toInt * 169)) := by
    rw [Int.mul_neg, Int.neg_mul, Int.mul_comm v.toInt, Int.mul_assoc]
  rw [hrearr]
  exact int_neg_emod_congr _ _ Spec.MLKEM.qInt hposZ

private theorem int16_add3_toInt (c x y : Int16)
    (hc : -3328 ≤ c.toInt ∧ c.toInt ≤ 3328)
    (hx : -3328 ≤ x.toInt ∧ x.toInt ≤ 3328)
    (hy : -3328 ≤ y.toInt ∧ y.toInt ≤ 3328) :
    (c + (x + y)).toInt = c.toInt + (x.toInt + y.toInt) := by
  have h1 := int16_add_toInt x y (by omega) (by omega)
  have h2 := int16_add_toInt c (x + y) (by rw [h1]; omega) (by rw [h1]; omega)
  rw [h2, h1]

private theorem mlkem_mod_add_pair (c x y u v : Int)
    (hx : x % Spec.MLKEM.qInt = (u * 169) % Spec.MLKEM.qInt)
    (hy : y % Spec.MLKEM.qInt = (v * 169) % Spec.MLKEM.qInt) :
    (c + (x + y)) % Spec.MLKEM.qInt = (c + ((u + v) % Spec.MLKEM.qInt) * 169) % Spec.MLKEM.qInt := by
  have h1 : (x + y) % Spec.MLKEM.qInt = ((u + v) * 169) % Spec.MLKEM.qInt := by
    rw [Int.add_emod x y, hx, hy, ← Int.add_emod, ← Int.add_mul]
  have h2 : (((u + v) % Spec.MLKEM.qInt) * 169) % Spec.MLKEM.qInt = ((u + v) * 169) % Spec.MLKEM.qInt := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [Int.add_emod c (x + y), h1, ← h2, ← Int.add_emod]

private theorem mlkem_baseMul_quad_step (zIdx : Fin 128) (acc0 acc1 acc2 acc3 a0 a1 a2 a3 b0 b1 b2 b3 : Int16)
    (hacc0 : -3328 ≤ acc0.toInt ∧ acc0.toInt ≤ 3328) (hacc1 : -3328 ≤ acc1.toInt ∧ acc1.toInt ≤ 3328)
    (hacc2 : -3328 ≤ acc2.toInt ∧ acc2.toInt ≤ 3328) (hacc3 : -3328 ≤ acc3.toInt ∧ acc3.toInt ≤ 3328)
    (ha0 : -3328 ≤ a0.toInt ∧ a0.toInt ≤ 3328) (ha1 : -3328 ≤ a1.toInt ∧ a1.toInt ≤ 3328)
    (ha2 : -3328 ≤ a2.toInt ∧ a2.toInt ≤ 3328) (ha3 : -3328 ≤ a3.toInt ∧ a3.toInt ≤ 3328)
    (hb0 : -3328 ≤ b0.toInt ∧ b0.toInt ≤ 3328) (hb1 : -3328 ≤ b1.toInt ∧ b1.toInt ≤ 3328)
    (hb2 : -3328 ≤ b2.toInt ∧ b2.toInt ≤ 3328) (hb3 : -3328 ≤ b3.toInt ∧ b3.toInt ≤ 3328) :
    let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int)))
    let r0 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a1) * i32 (i16ToInt b1)))) * z) +
      Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a0) * i32 (i16ToInt b0))
    let r1 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a0) * i32 (i16ToInt b1)) +
      Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a1) * i32 (i16ToInt b0))
    let r2 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a3) * i32 (i16ToInt b3)))) * (-z)) +
      Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a2) * i32 (i16ToInt b2))
    let r3 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a2) * i32 (i16ToInt b3)) +
      Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a3) * i32 (i16ToInt b2))
    let o0 := Spec.GoModel.Kernels.BarrettReduce (acc0 + r0)
    let o1 := Spec.GoModel.Kernels.BarrettReduce (acc1 + r1)
    let o2 := Spec.GoModel.Kernels.BarrettReduce (acc2 + r2)
    let o3 := Spec.GoModel.Kernels.BarrettReduce (acc3 + r3)
    let p0 := Spec.MLKEM.baseMulSpec a0.toInt a1.toInt b0.toInt b1.toInt (Spec.MLKEM.nttZeta zIdx.val)
    let p1 := Spec.MLKEM.baseMulSpec a2.toInt a3.toInt b2.toInt b3.toInt (-Spec.MLKEM.nttZeta zIdx.val);
    -1664 ≤ o0.toInt ∧ o0.toInt ≤ 1664 ∧ -1664 ≤ o1.toInt ∧ o1.toInt ≤ 1664 ∧
    -1664 ≤ o2.toInt ∧ o2.toInt ≤ 1664 ∧ -1664 ≤ o3.toInt ∧ o3.toInt ≤ 1664 ∧
    o0.toInt % Spec.MLKEM.qInt = (acc0.toInt + p0.1 * 169) % Spec.MLKEM.qInt ∧
    o1.toInt % Spec.MLKEM.qInt = (acc1.toInt + p0.2 * 169) % Spec.MLKEM.qInt ∧
    o2.toInt % Spec.MLKEM.qInt = (acc2.toInt + p1.1 * 169) % Spec.MLKEM.qInt ∧
    o3.toInt % Spec.MLKEM.qInt = (acc3.toInt + p1.2 * 169) % Spec.MLKEM.qInt := by
  have hp00 := mlkem_mont_mul_pair a0 b0 ha0 hb0
  have hp11 := mlkem_mont_mul_pair a1 b1 ha1 hb1
  have hp01 := mlkem_mont_mul_pair a0 b1 ha0 hb1
  have hp10 := mlkem_mont_mul_pair a1 b0 ha1 hb0
  have hp22 := mlkem_mont_mul_pair a2 b2 ha2 hb2
  have hp33 := mlkem_mont_mul_pair a3 b3 ha3 hb3
  have hp23 := mlkem_mont_mul_pair a2 b3 ha2 hb3
  have hp32 := mlkem_mont_mul_pair a3 b2 ha3 hb2
  have hz1 := mlkem_mont_mul_zeta zIdx (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a1) * i32 (i16ToInt b1)))
  have hz2 := mlkem_mont_mul_neg_zeta zIdx (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a3) * i32 (i16ToInt b3)))
  dsimp only at hp00 hp11 hp01 hp10 hp22 hp33 hp23 hp32 hz1 hz2 ⊢
  generalize hza : getArr Spec.GoModel.Kernels.mlkemZetas (zIdx.val : Int) = za at hz1 hz2 ⊢
  have hcomm : i32 (i16ToInt (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a1) * i32 (i16ToInt b1)))) * i32 (i16ToInt za) =
      i32 (i16ToInt za) * i32 (i16ToInt (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a1) * i32 (i16ToInt b1)))) := by
    apply int32_toBitVec_inj; exact BitVec.mul_comm _ _
  have hbar0 := kernels_mlkem_barrettReduce_refines (acc0 +
    (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a1) * i32 (i16ToInt b1)))) * i32 (i16ToInt za)) +
     Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a0) * i32 (i16ToInt b0))))
  have hbar1 := kernels_mlkem_barrettReduce_refines (acc1 +
    (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a0) * i32 (i16ToInt b1)) +
     Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a1) * i32 (i16ToInt b0))))
  have hbar2 := kernels_mlkem_barrettReduce_refines (acc2 +
    (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a3) * i32 (i16ToInt b3)))) * (-i32 (i16ToInt za))) +
     Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a2) * i32 (i16ToInt b2))))
  have hbar3 := kernels_mlkem_barrettReduce_refines (acc3 +
    (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a2) * i32 (i16ToInt b3)) +
     Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a3) * i32 (i16ToInt b2))))
  dsimp only at hbar0 hbar1 hbar2 hbar3
  generalize Spec.MLKEM.nttZeta zIdx.val = zn at hz1 hz2 ⊢
  refine ⟨hbar0.2.1, hbar0.2.2.1, hbar1.2.1, hbar1.2.2.1, hbar2.2.1, hbar2.2.2.1, hbar3.2.1, hbar3.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hbar0.2.2.2, hcomm]
    let t0a := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt za) * i32 (i16ToInt (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a1) * i32 (i16ToInt b1)))))
    let t0b := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a0) * i32 (i16ToInt b0))
    have hadd3 := int16_add3_toInt acc0 t0a t0b hacc0 ⟨hz1.1, hz1.2.1⟩ ⟨hp00.1, hp00.2.1⟩
    change (acc0 + (t0a + t0b)).toInt % Spec.MLKEM.qInt = _
    rw [hadd3]; unfold Spec.MLKEM.baseMulSpec
    have ht0a : t0a.toInt % Spec.MLKEM.qInt = (a1.toInt * b1.toInt * zn * 169) % Spec.MLKEM.qInt := by
      dsimp only [t0a]
      rw [hz1.2.2, Int.mul_emod zn, hp11.2.2, ← Int.mul_emod]
      apply congrArg (· % Spec.MLKEM.qInt)
      have h1 : zn * (a1.toInt * b1.toInt * 169) = (a1.toInt * b1.toInt * 169) * zn := Int.mul_comm _ _
      have h2 : (a1.toInt * b1.toInt) * 169 * zn = (a1.toInt * b1.toInt) * zn * 169 := by
        rw [Int.mul_assoc (a1.toInt * b1.toInt) 169 zn, Int.mul_comm 169 zn, ← Int.mul_assoc (a1.toInt * b1.toInt) zn 169]
      exact h1.trans h2
    have hswap : t0a.toInt + t0b.toInt = t0b.toInt + t0a.toInt := Int.add_comm _ _
    rw [hswap]
    exact mlkem_mod_add_pair acc0.toInt t0b.toInt t0a.toInt (a0.toInt * b0.toInt) (a1.toInt * b1.toInt * zn) hp00.2.2 ht0a
  · rw [hbar1.2.2.2]
    let t1a := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a0) * i32 (i16ToInt b1))
    let t1b := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a1) * i32 (i16ToInt b0))
    have hadd3 := int16_add3_toInt acc1 t1a t1b hacc1 ⟨hp01.1, hp01.2.1⟩ ⟨hp10.1, hp10.2.1⟩
    change (acc1 + (t1a + t1b)).toInt % Spec.MLKEM.qInt = _
    rw [hadd3]; unfold Spec.MLKEM.baseMulSpec
    exact mlkem_mod_add_pair acc1.toInt t1a.toInt t1b.toInt (a0.toInt * b1.toInt) (a1.toInt * b0.toInt) hp01.2.2 hp10.2.2
  · rw [hbar2.2.2.2]
    let t2a := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a3) * i32 (i16ToInt b3)))) * (-i32 (i16ToInt za)))
    let t2b := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a2) * i32 (i16ToInt b2))
    have hadd3 := int16_add3_toInt acc2 t2a t2b hacc2 ⟨hz2.1, hz2.2.1⟩ ⟨hp22.1, hp22.2.1⟩
    change (acc2 + (t2a + t2b)).toInt % Spec.MLKEM.qInt = _
    rw [hadd3]; unfold Spec.MLKEM.baseMulSpec
    have ht2a : t2a.toInt % Spec.MLKEM.qInt = (a3.toInt * b3.toInt * (-zn) * 169) % Spec.MLKEM.qInt := by
      dsimp only [t2a]
      rw [hz2.2.2, ← Int.neg_mul, Int.mul_emod (-zn), hp33.2.2, ← Int.mul_emod]
      apply congrArg (· % Spec.MLKEM.qInt)
      have h1 : (-zn) * (a3.toInt * b3.toInt * 169) = (a3.toInt * b3.toInt * 169) * (-zn) := Int.mul_comm _ _
      have h2 : (a3.toInt * b3.toInt) * 169 * (-zn) = (a3.toInt * b3.toInt) * (-zn) * 169 := by
        rw [Int.mul_assoc (a3.toInt * b3.toInt) 169 (-zn), Int.mul_comm 169 (-zn), ← Int.mul_assoc (a3.toInt * b3.toInt) (-zn) 169]
      exact h1.trans h2
    have hswap : t2a.toInt + t2b.toInt = t2b.toInt + t2a.toInt := Int.add_comm _ _
    rw [hswap]
    exact mlkem_mod_add_pair acc2.toInt t2b.toInt t2a.toInt (a2.toInt * b2.toInt) (a3.toInt * b3.toInt * (-zn)) hp22.2.2 ht2a
  · rw [hbar3.2.2.2]
    let t3a := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a2) * i32 (i16ToInt b3))
    let t3b := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt a3) * i32 (i16ToInt b2))
    have hadd3 := int16_add3_toInt acc3 t3a t3b hacc3 ⟨hp23.1, hp23.2.1⟩ ⟨hp32.1, hp32.2.1⟩
    change (acc3 + (t3a + t3b)).toInt % Spec.MLKEM.qInt = _
    rw [hadd3]; unfold Spec.MLKEM.baseMulSpec
    exact mlkem_mod_add_pair acc3.toInt t3a.toInt t3b.toInt (a2.toInt * b3.toInt) (a3.toInt * b2.toInt) hp23.2.2 hp32.2.2

private theorem mlkem_baseMulAccum_loop (acc a b : Array Int16) (hacc : acc.size = 256)
    (haccB : ∀ k : Fin 256, -3328 ≤ (getArr acc (k.val : Int)).toInt ∧ (getArr acc (k.val : Int)).toInt ≤ 3328)
    (haB : ∀ k : Fin 256, -3328 ≤ (getArr a (k.val : Int)).toInt ∧ (getArr a (k.val : Int)).toInt ≤ 3328)
    (hbB : ∀ k : Fin 256, -3328 ≤ (getArr b (k.val : Int)).toInt ∧ (getArr b (k.val : Int)).toInt ≤ 3328) :
    ∀ (m : Nat), m ≤ 64 →
      let r := forRange (0 : Int) (m : Int) acc (fun i cur =>
        let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (i64ToInt ((i64 (64 + i)) &&& (i64 127)))))
        let j0 := i64ToInt ((i64 (4 * i)) &&& (i64 255))
        let j1 := i64ToInt ((i64 (4 * i + 1)) &&& (i64 255))
        let j2 := i64ToInt ((i64 (4 * i + 2)) &&& (i64 255))
        let j3 := i64ToInt ((i64 (4 * i + 3)) &&& (i64 255))
        let r0 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j1)) * i32 (i16ToInt (getArr b j1)))
        let r0 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt r0) * z)
        let r0 := r0 + Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j0)) * i32 (i16ToInt (getArr b j0)))
        let r1 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j0)) * i32 (i16ToInt (getArr b j1))) +
          Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j1)) * i32 (i16ToInt (getArr b j0)))
        let cur := setArr cur j0 (Spec.GoModel.Kernels.BarrettReduce (getArr cur j0 + r0))
        let cur := setArr cur j1 (Spec.GoModel.Kernels.BarrettReduce (getArr cur j1 + r1))
        let r2 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j3)) * i32 (i16ToInt (getArr b j3)))
        let r2 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt r2) * (-z))
        let r2 := r2 + Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j2)) * i32 (i16ToInt (getArr b j2)))
        let r3 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j2)) * i32 (i16ToInt (getArr b j3))) +
          Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j3)) * i32 (i16ToInt (getArr b j2)))
        let cur := setArr cur j2 (Spec.GoModel.Kernels.BarrettReduce (getArr cur j2 + r2))
        setArr cur j3 (Spec.GoModel.Kernels.BarrettReduce (getArr cur j3 + r3)))
      r.size = 256 ∧
      (∀ i : Nat, i < m →
        let z := Spec.MLKEM.nttZeta (64 + i)
        let p0 := Spec.MLKEM.baseMulSpec (getArr a ((4 * i : Nat) : Int)).toInt (getArr a ((4 * i + 1 : Nat) : Int)).toInt
          (getArr b ((4 * i : Nat) : Int)).toInt (getArr b ((4 * i + 1 : Nat) : Int)).toInt z
        let p1 := Spec.MLKEM.baseMulSpec (getArr a ((4 * i + 2 : Nat) : Int)).toInt (getArr a ((4 * i + 3 : Nat) : Int)).toInt
          (getArr b ((4 * i + 2 : Nat) : Int)).toInt (getArr b ((4 * i + 3 : Nat) : Int)).toInt (-z);
        -1664 ≤ (getArr r ((4 * i : Nat) : Int)).toInt ∧ (getArr r ((4 * i : Nat) : Int)).toInt ≤ 1664 ∧
        -1664 ≤ (getArr r ((4 * i + 1 : Nat) : Int)).toInt ∧ (getArr r ((4 * i + 1 : Nat) : Int)).toInt ≤ 1664 ∧
        -1664 ≤ (getArr r ((4 * i + 2 : Nat) : Int)).toInt ∧ (getArr r ((4 * i + 2 : Nat) : Int)).toInt ≤ 1664 ∧
        -1664 ≤ (getArr r ((4 * i + 3 : Nat) : Int)).toInt ∧ (getArr r ((4 * i + 3 : Nat) : Int)).toInt ≤ 1664 ∧
        (getArr r ((4 * i : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr acc ((4 * i : Nat) : Int)).toInt + p0.1 * 169) % Spec.MLKEM.qInt ∧
        (getArr r ((4 * i + 1 : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr acc ((4 * i + 1 : Nat) : Int)).toInt + p0.2 * 169) % Spec.MLKEM.qInt ∧
        (getArr r ((4 * i + 2 : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr acc ((4 * i + 2 : Nat) : Int)).toInt + p1.1 * 169) % Spec.MLKEM.qInt ∧
        (getArr r ((4 * i + 3 : Nat) : Int)).toInt % Spec.MLKEM.qInt =
          ((getArr acc ((4 * i + 3 : Nat) : Int)).toInt + p1.2 * 169) % Spec.MLKEM.qInt) ∧
      (∀ k : Nat, 4 * m ≤ k → k < 256 → getArr r (k : Int) = getArr acc (k : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 acc _ (by omega)]
    exact ⟨hacc, fun _ hi => by omega, fun _ _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mlkem_baseMulAccum_loop acc a b hacc haccB haB hbB m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) acc _ (by omega)]
    let prev := forRange (0 : Int) (m : Int) acc (fun i cur =>
      let z := i32 (i16ToInt (getArr Spec.GoModel.Kernels.mlkemZetas (i64ToInt ((i64 (64 + i)) &&& (i64 127)))))
      let j0 := i64ToInt ((i64 (4 * i)) &&& (i64 255))
      let j1 := i64ToInt ((i64 (4 * i + 1)) &&& (i64 255))
      let j2 := i64ToInt ((i64 (4 * i + 2)) &&& (i64 255))
      let j3 := i64ToInt ((i64 (4 * i + 3)) &&& (i64 255))
      let r0 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j1)) * i32 (i16ToInt (getArr b j1)))
      let r0 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt r0) * z)
      let r0 := r0 + Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j0)) * i32 (i16ToInt (getArr b j0)))
      let r1 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j0)) * i32 (i16ToInt (getArr b j1))) +
        Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j1)) * i32 (i16ToInt (getArr b j0)))
      let cur := setArr cur j0 (Spec.GoModel.Kernels.BarrettReduce (getArr cur j0 + r0))
      let cur := setArr cur j1 (Spec.GoModel.Kernels.BarrettReduce (getArr cur j1 + r1))
      let r2 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j3)) * i32 (i16ToInt (getArr b j3)))
      let r2 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt r2) * (-z))
      let r2 := r2 + Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j2)) * i32 (i16ToInt (getArr b j2)))
      let r3 := Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j2)) * i32 (i16ToInt (getArr b j3))) +
        Spec.GoModel.Kernels.MontgomeryReduce (i32 (i16ToInt (getArr a j3)) * i32 (i16ToInt (getArr b j2)))
      let cur := setArr cur j2 (Spec.GoModel.Kernels.BarrettReduce (getArr cur j2 + r2))
      setArr cur j3 (Spec.GoModel.Kernels.BarrettReduce (getArr cur j3 + r3)))
    have hzM : i64ToInt ((i64 (64 + (m : Int))) &&& (i64 127)) = ((64 + m : Nat) : Int) := by
      have hc : (64 : Int) + (m : Int) = ((64 + m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask127_eq (64 + m) (by omega)
    have hj0 : i64ToInt ((i64 (4 * (m : Int))) &&& (i64 255)) = ((4 * m : Nat) : Int) := by
      have hc : (4 : Int) * (m : Int) = ((4 * m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (4 * m) (by omega)
    have hj1 : i64ToInt ((i64 (4 * (m : Int) + 1)) &&& (i64 255)) = ((4 * m + 1 : Nat) : Int) := by
      have hc : (4 : Int) * (m : Int) + 1 = ((4 * m + 1 : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (4 * m + 1) (by omega)
    have hj2 : i64ToInt ((i64 (4 * (m : Int) + 2)) &&& (i64 255)) = ((4 * m + 2 : Nat) : Int) := by
      have hc : (4 : Int) * (m : Int) + 2 = ((4 * m + 2 : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (4 * m + 2) (by omega)
    have hj3 : i64ToInt ((i64 (4 * (m : Int) + 3)) &&& (i64 255)) = ((4 * m + 3 : Nat) : Int) := by
      have hc : (4 : Int) * (m : Int) + 3 = ((4 * m + 3 : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (4 * m + 3) (by omega)
    rw [hzM, hj0, hj1, hj2, hj3]
    refine ⟨by rw [size_setArr, size_setArr, size_setArr, size_setArr, ih.1], ?_, ?_⟩
    · intro i hi
      by_cases him : i = m
      · subst him
        rw [getArr_setArr_ne _ (4 * i + 3) (4 * i) _ (by omega),
          getArr_setArr_ne _ (4 * i + 2) (4 * i) _ (by omega),
          getArr_setArr_ne _ (4 * i + 1) (4 * i) _ (by omega),
          getArr_setArr_same prev (4 * i) _ (by rw [ih.1]; omega)]
        rw [getArr_setArr_ne _ (4 * i + 3) (4 * i + 1) _ (by omega),
          getArr_setArr_ne _ (4 * i + 2) (4 * i + 1) _ (by omega),
          getArr_setArr_same _ (4 * i + 1) _ (by rw [size_setArr, ih.1]; omega),
          getArr_setArr_ne prev (4 * i) (4 * i + 1) _ (by omega)]
        rw [getArr_setArr_ne _ (4 * i + 3) (4 * i + 2) _ (by omega),
          getArr_setArr_same _ (4 * i + 2) _ (by rw [size_setArr, size_setArr, ih.1]; omega),
          getArr_setArr_ne _ (4 * i + 1) (4 * i + 2) _ (by omega),
          getArr_setArr_ne prev (4 * i) (4 * i + 2) _ (by omega)]
        rw [getArr_setArr_same _ (4 * i + 3) _ (by rw [size_setArr, size_setArr, size_setArr, ih.1]; omega),
          getArr_setArr_ne _ (4 * i + 2) (4 * i + 3) _ (by omega),
          getArr_setArr_ne _ (4 * i + 1) (4 * i + 3) _ (by omega),
          getArr_setArr_ne prev (4 * i) (4 * i + 3) _ (by omega)]
        rw [ih.2.2 (4 * i) (by omega) (by omega), ih.2.2 (4 * i + 1) (by omega) (by omega),
          ih.2.2 (4 * i + 2) (by omega) (by omega), ih.2.2 (4 * i + 3) (by omega) (by omega)]
        exact mlkem_baseMul_quad_step ⟨64 + i, by omega⟩
          (getArr acc ((4 * i : Nat) : Int)) (getArr acc ((4 * i + 1 : Nat) : Int))
          (getArr acc ((4 * i + 2 : Nat) : Int)) (getArr acc ((4 * i + 3 : Nat) : Int))
          (getArr a ((4 * i : Nat) : Int)) (getArr a ((4 * i + 1 : Nat) : Int))
          (getArr a ((4 * i + 2 : Nat) : Int)) (getArr a ((4 * i + 3 : Nat) : Int))
          (getArr b ((4 * i : Nat) : Int)) (getArr b ((4 * i + 1 : Nat) : Int))
          (getArr b ((4 * i + 2 : Nat) : Int)) (getArr b ((4 * i + 3 : Nat) : Int))
          (haccB ⟨4 * i, by omega⟩) (haccB ⟨4 * i + 1, by omega⟩)
          (haccB ⟨4 * i + 2, by omega⟩) (haccB ⟨4 * i + 3, by omega⟩)
          (haB ⟨4 * i, by omega⟩) (haB ⟨4 * i + 1, by omega⟩)
          (haB ⟨4 * i + 2, by omega⟩) (haB ⟨4 * i + 3, by omega⟩)
          (hbB ⟨4 * i, by omega⟩) (hbB ⟨4 * i + 1, by omega⟩)
          (hbB ⟨4 * i + 2, by omega⟩) (hbB ⟨4 * i + 3, by omega⟩)
      · rw [getArr_setArr_ne _ (4 * m + 3) (4 * i) _ (by omega),
          getArr_setArr_ne _ (4 * m + 2) (4 * i) _ (by omega),
          getArr_setArr_ne _ (4 * m + 1) (4 * i) _ (by omega),
          getArr_setArr_ne _ (4 * m) (4 * i) _ (by omega)]
        rw [getArr_setArr_ne _ (4 * m + 3) (4 * i + 1) _ (by omega),
          getArr_setArr_ne _ (4 * m + 2) (4 * i + 1) _ (by omega),
          getArr_setArr_ne _ (4 * m + 1) (4 * i + 1) _ (by omega),
          getArr_setArr_ne _ (4 * m) (4 * i + 1) _ (by omega)]
        rw [getArr_setArr_ne _ (4 * m + 3) (4 * i + 2) _ (by omega),
          getArr_setArr_ne _ (4 * m + 2) (4 * i + 2) _ (by omega),
          getArr_setArr_ne _ (4 * m + 1) (4 * i + 2) _ (by omega),
          getArr_setArr_ne _ (4 * m) (4 * i + 2) _ (by omega)]
        rw [getArr_setArr_ne _ (4 * m + 3) (4 * i + 3) _ (by omega),
          getArr_setArr_ne _ (4 * m + 2) (4 * i + 3) _ (by omega),
          getArr_setArr_ne _ (4 * m + 1) (4 * i + 3) _ (by omega),
          getArr_setArr_ne _ (4 * m) (4 * i + 3) _ (by omega)]
        exact ih.2.1 i (by omega)
    · intro k hk1 hk2
      rw [getArr_setArr_ne _ (4 * m + 3) k _ (by omega),
        getArr_setArr_ne _ (4 * m + 2) k _ (by omega),
        getArr_setArr_ne _ (4 * m + 1) k _ (by omega),
        getArr_setArr_ne _ (4 * m) k _ (by omega)]
      exact ih.2.2 k (by omega) hk2

theorem kernels_mlkem_baseMulAccum_refines (acc a b : Array Int16) (hacc : acc.size = 256)
    (haccB : ∀ k : Fin 256, -3328 ≤ (getArr acc (k.val : Int)).toInt ∧ (getArr acc (k.val : Int)).toInt ≤ 3328)
    (haB : ∀ k : Fin 256, -3328 ≤ (getArr a (k.val : Int)).toInt ∧ (getArr a (k.val : Int)).toInt ≤ 3328)
    (hbB : ∀ k : Fin 256, -3328 ≤ (getArr b (k.val : Int)).toInt ∧ (getArr b (k.val : Int)).toInt ≤ 3328) :
    let r := Spec.GoModel.Kernels.MLKEMBaseMulAccum acc a b
    r.size = 256 ∧
    ∀ i : Fin 64,
      let z := Spec.MLKEM.nttZeta (64 + i.val)
      let p0 := Spec.MLKEM.baseMulSpec (getArr a ((4 * i.val : Nat) : Int)).toInt (getArr a ((4 * i.val + 1 : Nat) : Int)).toInt
        (getArr b ((4 * i.val : Nat) : Int)).toInt (getArr b ((4 * i.val + 1 : Nat) : Int)).toInt z
      let p1 := Spec.MLKEM.baseMulSpec (getArr a ((4 * i.val + 2 : Nat) : Int)).toInt (getArr a ((4 * i.val + 3 : Nat) : Int)).toInt
        (getArr b ((4 * i.val + 2 : Nat) : Int)).toInt (getArr b ((4 * i.val + 3 : Nat) : Int)).toInt (-z);
      -1664 ≤ (getArr r ((4 * i.val : Nat) : Int)).toInt ∧ (getArr r ((4 * i.val : Nat) : Int)).toInt ≤ 1664 ∧
      -1664 ≤ (getArr r ((4 * i.val + 1 : Nat) : Int)).toInt ∧ (getArr r ((4 * i.val + 1 : Nat) : Int)).toInt ≤ 1664 ∧
      -1664 ≤ (getArr r ((4 * i.val + 2 : Nat) : Int)).toInt ∧ (getArr r ((4 * i.val + 2 : Nat) : Int)).toInt ≤ 1664 ∧
      -1664 ≤ (getArr r ((4 * i.val + 3 : Nat) : Int)).toInt ∧ (getArr r ((4 * i.val + 3 : Nat) : Int)).toInt ≤ 1664 ∧
      (getArr r ((4 * i.val : Nat) : Int)).toInt % Spec.MLKEM.qInt =
        ((getArr acc ((4 * i.val : Nat) : Int)).toInt + p0.1 * 169) % Spec.MLKEM.qInt ∧
      (getArr r ((4 * i.val + 1 : Nat) : Int)).toInt % Spec.MLKEM.qInt =
        ((getArr acc ((4 * i.val + 1 : Nat) : Int)).toInt + p0.2 * 169) % Spec.MLKEM.qInt ∧
      (getArr r ((4 * i.val + 2 : Nat) : Int)).toInt % Spec.MLKEM.qInt =
        ((getArr acc ((4 * i.val + 2 : Nat) : Int)).toInt + p1.1 * 169) % Spec.MLKEM.qInt ∧
      (getArr r ((4 * i.val + 3 : Nat) : Int)).toInt % Spec.MLKEM.qInt =
        ((getArr acc ((4 * i.val + 3 : Nat) : Int)).toInt + p1.2 * 169) % Spec.MLKEM.qInt := by
  unfold Spec.GoModel.Kernels.MLKEMBaseMulAccum Spec.GoModel.Kernels.mlkemBaseMulAccumArch
    Spec.GoModel.Kernels.mlkemBaseMulAccumPureGo
  have h := mlkem_baseMulAccum_loop acc a b hacc haccB haB hbB 64 (Nat.le_refl 64)
  exact ⟨h.1, fun i => h.2.1 i.val i.isLt⟩

#print axioms kernels_mlkem_baseMulAccum_refines

-- ML-DSA NTT / INTT / Pointwise helpers and full arbitrary-polynomial refinement
private theorem mldsa_mont_mul_zeta (zIdx : Fin 256) (hzPos : 0 < zIdx.val) (v : Int32)
    (hvlo : -2147483647 ≤ v.toInt) (hvhi : v.toInt ≤ 2147483647) :
    let z : Int64 := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (zIdx.val : Int)))
    let r := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt v))
    let rNeg := Spec.GoModel.Kernels.MLDSAMontgomeryReduce ((-z) * i64 (i32ToInt v));
    -8380416 ≤ r.toInt ∧ r.toInt ≤ 8380416 ∧
    r.toInt % Spec.MLDSA.qInt = (Spec.MLDSA.nttZeta zIdx.val * v.toInt) % Spec.MLDSA.qInt ∧
    -8380416 ≤ rNeg.toInt ∧ rNeg.toInt ≤ 8380416 ∧
    rNeg.toInt % Spec.MLDSA.qInt = (v.toInt * (-Spec.MLDSA.nttZeta zIdx.val)) % Spec.MLDSA.qInt := by
  have hz := kernels_mldsaZetas_refines.2.2 zIdx hzPos
  dsimp only at hz ⊢
  generalize hza : getArr Spec.GoModel.Kernels.mldsaZetas (zIdx.val : Int) = za at hz ⊢
  have hzInt : (i64 (i32ToInt za)).toInt = za.toInt := i64_of_i32_toInt za
  have hvInt : (i64 (i32ToInt v)).toInt = v.toInt := i64_of_i32_toInt v
  have hnzInt : (-(i64 (i32ToInt za))).toInt = -za.toInt := by
    rw [int64_neg_toInt _ (by rw [hzInt]; omega), hzInt]
  have hpb := int_mul_abs_bound za.toInt v.toInt 4190208 2147483647 ⟨hz.2.1, hz.2.2⟩ ⟨hvlo, hvhi⟩
  have hprod : ((i64 (i32ToInt za)) * i64 (i32ToInt v)).toInt = za.toInt * v.toInt := by
    rw [int64_mul_toInt _ _ (by rw [hzInt, hvInt]; omega) (by rw [hzInt, hvInt]; omega), hzInt, hvInt]
  have hprodNeg : ((-(i64 (i32ToInt za))) * i64 (i32ToInt v)).toInt = -(za.toInt * v.toInt) := by
    rw [int64_mul_toInt _ _ (by rw [hnzInt, hvInt, Int.neg_mul]; omega) (by rw [hnzInt, hvInt, Int.neg_mul]; omega),
      hnzInt, hvInt, Int.neg_mul]
  have halg := kernels_mldsa_montgomeryReduce_algebraic _ (by rw [hprod]; omega) (by rw [hprod]; omega)
  have halgN := kernels_mldsa_montgomeryReduce_algebraic _ (by rw [hprodNeg]; omega) (by rw [hprodNeg]; omega)
  dsimp only at halg halgN
  have hinv : ((4294967296 : Int) * 8265825) % Spec.MLDSA.qInt = 1 := by decide
  generalize Spec.MLDSA.nttZeta zIdx.val = zn at hz ⊢
  have hrearr : (zn * 4294967296) * (v.toInt * 8265825) = (zn * v.toInt) * (4294967296 * 8265825) := by
    rw [Int.mul_assoc zn 4294967296 (v.toInt * 8265825), ← Int.mul_assoc 4294967296 v.toInt 8265825,
      Int.mul_comm 4294967296 v.toInt, Int.mul_assoc v.toInt 4294967296 8265825,
      ← Int.mul_assoc zn v.toInt (4294967296 * 8265825)]
  have hposMod : ((za.toInt * v.toInt) * 8265825) % Spec.MLDSA.qInt =
      (zn * v.toInt) % Spec.MLDSA.qInt := by
    calc ((za.toInt * v.toInt) * 8265825) % Spec.MLDSA.qInt
      _ = ((za.toInt % Spec.MLDSA.qInt) * ((v.toInt * 8265825) % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by rw [Int.mul_assoc, Int.mul_emod]
      _ = (((zn * 4294967296) % Spec.MLDSA.qInt) *
            ((v.toInt * 8265825) % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by rw [hz.1]
      _ = ((zn * 4294967296) * (v.toInt * 8265825)) % Spec.MLDSA.qInt := by rw [← Int.mul_emod]
      _ = ((zn * v.toInt) * (4294967296 * 8265825)) % Spec.MLDSA.qInt := by rw [hrearr]
      _ = (zn * v.toInt) % Spec.MLDSA.qInt := by
          rw [Int.mul_emod _ (4294967296 * 8265825), hinv, Int.mul_one, Int.emod_emod]
  refine ⟨halg.1, halg.2.1, ?_, halgN.1, halgN.2.1, ?_⟩
  · have hm := halg.2.2; rw [hprod] at hm
    exact (mldsa_mont_cancel _ _ hm).trans hposMod
  · have hm := halgN.2.2; rw [hprodNeg] at hm
    rw [mldsa_mont_cancel _ _ hm, Int.neg_mul, Int.mul_neg, Int.mul_comm v.toInt]
    exact int_neg_emod_congr _ _ Spec.MLDSA.qInt hposMod

private theorem mldsa_ct_inner_loop (len base : Nat) (zIdx : Fin 256) (hzPos : 0 < zIdx.val) (f : Array Int32)
    (hf : f.size = 256) (B : Int) (hB : 0 ≤ B) (hBmax : B + 8380416 < 2147483647)
    (hBase : base + 2 * len ≤ 256)
    (hfBnd : ∀ k : Nat, base ≤ k → k < base + 2 * len → -B ≤ (getArr f (k : Int)).toInt ∧ (getArr f (k : Int)).toInt ≤ B) :
    ∀ (m : Nat), m ≤ len →
      let z : Int64 := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (zIdx.val : Int)))
      let r := forRange (0 : Int) (m : Int) f (fun j a =>
        let i0 := i64ToInt ((i64 ((base : Int) + j)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (((base : Int) + j) + (len : Int))) &&& (i64 255))
        let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * (i64 (i32ToInt (getArr a i1))))
        let a := setArr a i1 ((getArr a i0) - t)
        setArr a i0 ((getArr a i0) + t))
      r.size = 256 ∧
      (∀ j : Nat, j < m →
        -(B + 8380416) ≤ (getArr r ((base + j : Nat) : Int)).toInt ∧
        (getArr r ((base + j : Nat) : Int)).toInt ≤ B + 8380416 ∧
        -(B + 8380416) ≤ (getArr r ((base + j + len : Nat) : Int)).toInt ∧
        (getArr r ((base + j + len : Nat) : Int)).toInt ≤ B + 8380416 ∧
        (getArr r ((base + j : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr f ((base + j : Nat) : Int)).toInt +
            Spec.MLDSA.nttZeta zIdx.val * (getArr f ((base + j + len : Nat) : Int)).toInt) % Spec.MLDSA.qInt ∧
        (getArr r ((base + j + len : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr f ((base + j : Nat) : Int)).toInt -
            Spec.MLDSA.nttZeta zIdx.val * (getArr f ((base + j + len : Nat) : Int)).toInt) % Spec.MLDSA.qInt) ∧
      (∀ k : Nat, (k < base ∨ base + 2 * len ≤ k ∨ (base + m ≤ k ∧ k < base + len) ∨ (base + len + m ≤ k ∧ k < base + 2 * len)) →
        getArr r (k : Int) = getArr f (k : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun _ hj => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mldsa_ct_inner_loop len base zIdx hzPos f hf B hB hBmax hBase hfBnd m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
    let z : Int64 := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (zIdx.val : Int)))
    let prev := forRange (0 : Int) (m : Int) f (fun j a =>
      let i0 := i64ToInt ((i64 ((base : Int) + j)) &&& (i64 255))
      let i1 := i64ToInt ((i64 (((base : Int) + j) + (len : Int))) &&& (i64 255))
      let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * (i64 (i32ToInt (getArr a i1))))
      let a := setArr a i1 ((getArr a i0) - t)
      setArr a i0 ((getArr a i0) + t))
    have hm0 : i64ToInt ((i64 ((base : Int) + (m : Int))) &&& (i64 255)) = ((base + m : Nat) : Int) := by
      have hc : (base : Int) + (m : Int) = ((base + m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (base + m) (by omega)
    have hm1 : i64ToInt ((i64 (((base : Int) + (m : Int)) + (len : Int))) &&& (i64 255)) = ((base + m + len : Nat) : Int) := by
      have hc : (base : Int) + (m : Int) + (len : Int) = ((base + m + len : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (base + m + len) (by omega)
    rw [hm0, hm1]
    have hp0 : getArr prev ((base + m : Nat) : Int) = getArr f ((base + m : Nat) : Int) :=
      ih.2.2 (base + m) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hp1 : getArr prev ((base + m + len : Nat) : Int) = getArr f ((base + m + len : Nat) : Int) :=
      ih.2.2 (base + m + len) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    have hb0 := hfBnd (base + m) (by omega) (by omega)
    have hb1 := hfBnd (base + m + len) (by omega) (by omega)
    have ht := mldsa_mont_mul_zeta zIdx hzPos (getArr f ((base + m + len : Nat) : Int)) (by omega) (by omega)
    dsimp only at ht
    refine ⟨by rw [size_setArr, size_setArr, ih.1], ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        rw [getArr_setArr_same _ (base + j) _ (by rw [size_setArr, ih.1]; omega)]
        rw [getArr_setArr_ne _ (base + j) (base + j + len) _ (by omega),
          getArr_setArr_same _ (base + j + len) _ (by rw [ih.1]; omega)]
        rw [getArr_setArr_ne _ (base + j + len) (base + j) _ (by omega)]
        rw [hp0, hp1]
        have hadd := int32_add_toInt (getArr f ((base + j : Nat) : Int))
          (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr f ((base + j + len : Nat) : Int)))))
          (by dsimp only [z]; omega) (by dsimp only [z]; omega)
        have hsub := int32_sub_toInt (getArr f ((base + j : Nat) : Int))
          (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr f ((base + j + len : Nat) : Int)))))
          (by dsimp only [z]; omega) (by dsimp only [z]; omega)
        refine ⟨by rw [hadd]; dsimp only [z]; omega, by rw [hadd]; dsimp only [z]; omega,
          by rw [hsub]; dsimp only [z]; omega, by rw [hsub]; dsimp only [z]; omega, ?_, ?_⟩
        · rw [hadd, Int.add_emod, ht.2.2.1, ← Int.add_emod]
        · rw [hsub, Int.sub_emod, ht.2.2.1, ← Int.sub_emod]
      · rw [getArr_setArr_ne _ (base + m) (base + j) _ (by omega),
          getArr_setArr_ne _ (base + m + len) (base + j) _ (by omega)]
        rw [getArr_setArr_ne _ (base + m) (base + j + len) _ (by omega),
          getArr_setArr_ne _ (base + m + len) (base + j + len) _ (by omega)]
        exact ih.2.1 j (by omega)
    · intro k hk
      rw [getArr_setArr_ne _ (base + m) k _ (by omega), getArr_setArr_ne _ (base + m + len) k _ (by omega)]
      exact ih.2.2 k (by omega)

private theorem mldsa_ct_outer_loop (len blocks : Nat) (hbl : blocks * (2 * len) = 256) (hbl2 : 2 * blocks ≤ 256)
    (hlen : 0 < len) (hblPos : 0 < blocks) (f : Array Int32) (hf : f.size = 256)
    (B : Int) (hB : 0 ≤ B) (hBmax : B + 8380416 < 2147483647)
    (hfBnd : ∀ k : Fin 256, -B ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ B) :
    ∀ (m : Nat), m ≤ blocks →
      let r := forRange (0 : Int) (m : Int) f (fun b a =>
        let z := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 ((blocks : Int) + b)) &&& (i64 255)))))
        let base := b * ((2 * len : Nat) : Int)
        forRange (0 : Int) (len : Int) a (fun j a =>
          let i0 := i64ToInt ((i64 (base + j)) &&& (i64 255))
          let i1 := i64ToInt ((i64 ((base + j) + (len : Int))) &&& (i64 255))
          let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * (i64 (i32ToInt (getArr a i1))))
          let a := setArr a i1 ((getArr a i0) - t)
          setArr a i0 ((getArr a i0) + t)))
      r.size = 256 ∧
      (∀ k : Fin 256, k.val < m * (2 * len) →
        -(B + 8380416) ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ B + 8380416 ∧
        (getArr r (k.val : Int)).toInt % Spec.MLDSA.qInt =
          Spec.MLDSA.ctLayerFn len (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLDSA.qInt) ∧
      (∀ k : Fin 256, m * (2 * len) ≤ k.val → getArr r (k.val : Int) = getArr f (k.val : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun k hk => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mldsa_ct_outer_loop len blocks hbl hbl2 hlen hblPos f hf B hB hBmax hfBnd m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
    let prev := forRange (0 : Int) (m : Int) f (fun b a =>
      let z := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 ((blocks : Int) + b)) &&& (i64 255)))))
      let base := b * ((2 * len : Nat) : Int)
      forRange (0 : Int) (len : Int) a (fun j a =>
        let i0 := i64ToInt ((i64 (base + j)) &&& (i64 255))
        let i1 := i64ToInt ((i64 ((base + j) + (len : Int))) &&& (i64 255))
        let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * (i64 (i32ToInt (getArr a i1))))
        let a := setArr a i1 ((getArr a i0) - t)
        setArr a i0 ((getArr a i0) + t)))
    have hzIdx : i64ToInt ((i64 ((blocks : Int) + (m : Int))) &&& (i64 255)) = ((blocks + m : Nat) : Int) := by
      have hc : (blocks : Int) + (m : Int) = ((blocks + m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (blocks + m) (by omega)
    have hbaseEq : (m : Int) * ((2 * len : Nat) : Int) = ((m * (2 * len) : Nat) : Int) :=
      (Int.ofNat_mul m (2 * len)).symm
    rw [hzIdx, hbaseEq]
    have hBaseBound : m * (2 * len) + 2 * len ≤ 256 := by
      have h1 : (m + 1) * (2 * len) ≤ blocks * (2 * len) := Nat.mul_le_mul_right (2 * len) hm
      rw [Nat.succ_mul] at h1; omega
    have hinner := mldsa_ct_inner_loop len (m * (2 * len)) ⟨blocks + m, by omega⟩ (by dsimp only; omega) prev ih.1 B hB hBmax hBaseBound
      (fun k hk0 hk1 => by rw [ih.2.2 ⟨k, by omega⟩ hk0]; exact hfBnd ⟨k, by omega⟩) len (Nat.le_refl len)
    dsimp only at hinner
    have hblocksEq : 128 / len = blocks := by
      have h1 : blocks * len = 128 := by
        have h2 : blocks * (2 * len) = 2 * (blocks * len) := by rw [Nat.mul_left_comm]
        omega
      rw [← h1, Nat.mul_div_cancel blocks hlen]
    refine ⟨hinner.1, ?_, ?_⟩
    · intro k hk
      have hkLt := k.isLt
      have hstepM : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
      by_cases hltM : k.val < m * (2 * len)
      · rw [hinner.2.2 k.val (Or.inl hltM)]; exact ih.2.1 k hltM
      · have hblk : k.val / (2 * len) = m := by
          have h1 : k.val = (2 * len) * m + (k.val - m * (2 * len)) := by rw [Nat.mul_comm]; omega
          have h2 : k.val - m * (2 * len) < 2 * len := by omega
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]
        have hrem : k.val % (2 * len) = k.val - m * (2 * len) := by
          have hdm := Nat.div_add_mod k.val (2 * len); rw [hblk, Nat.mul_comm] at hdm; omega
        by_cases hloHalf : k.val % (2 * len) < len
        · let j := k.val % (2 * len)
          have hkj : m * (2 * len) + j = k.val := by omega
          have hkj2 : m * (2 * len) + j + len = (k.val + len) % 256 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hh := hinner.2.1 j hloHalf
          rw [hkj2, hkj] at hh
          have hp0 : getArr prev (k.val : Int) = getArr f (k.val : Int) := ih.2.2 k (by omega)
          have hp1 : getArr prev (((k.val + len) % 256 : Nat) : Int) =
              getArr f (((k.val + len) % 256 : Nat) : Int) :=
            ih.2.2 ⟨(k.val + len) % 256, Nat.mod_lt _ (by decide)⟩ (by
              dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          refine ⟨hh.1, hh.2.1, ?_⟩
          rw [hh.2.2.2.2.1, hp0, hp1]
          unfold Spec.MLDSA.ctLayerFn
          simp only [hblocksEq, hblk, hloHalf, ↓reduceIte, Int.emod_emod]
        · let j := k.val % (2 * len) - len
          have hjlt : j < len := by omega
          have hkj : m * (2 * len) + j + len = k.val := by omega
          have hkj0 : m * (2 * len) + j = k.val - len := by omega
          have hh := hinner.2.1 j hjlt
          rw [hkj, hkj0] at hh
          have hp0 : getArr prev ((k.val - len : Nat) : Int) = getArr f ((k.val - len : Nat) : Int) :=
            ih.2.2 ⟨k.val - len, by omega⟩ (by dsimp only; omega)
          have hp1 : getArr prev (k.val : Int) = getArr f (k.val : Int) := ih.2.2 k (by omega)
          refine ⟨hh.2.2.1, hh.2.2.2.1, ?_⟩
          rw [hh.2.2.2.2.2, hp0, hp1]
          unfold Spec.MLDSA.ctLayerFn
          simp only [hblocksEq, hblk, hloHalf, ↓reduceIte, Int.emod_emod]
    · intro k hk
      have hstepM : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
      rw [hinner.2.2 k.val (Or.inr (Or.inl (by omega)))]
      exact ih.2.2 k (by omega)

private theorem mldsa_nttLayer128_refines (f : Array Int32) (hf : f.size = 256)
    (B : Int) (hB : 0 ≤ B) (hBmax : B + 8380416 < 2147483647)
    (hfBnd : ∀ k : Fin 256, -B ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ B) :
    let r := Spec.GoModel.Kernels.mldsaNTTLayer128 f
    r.size = 256 ∧
    ∀ k : Fin 256,
      -(B + 8380416) ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ B + 8380416 ∧
      (getArr r (k.val : Int)).toInt % Spec.MLDSA.qInt =
        Spec.MLDSA.ctLayerFn 128 (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLDSA.qInt := by
  have hloop : ∀ (m : Nat), m ≤ 128 →
      let z := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas 1))
      let r := forRange (0 : Int) (m : Int) f (fun j a =>
        let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr a (j + 128))))
        let a := setArr a (j + 128) ((getArr a j) - t)
        setArr a j ((getArr a j) + t))
      r.size = 256 ∧
      (∀ j : Nat, j < m →
        -(B + 8380416) ≤ (getArr r (j : Int)).toInt ∧ (getArr r (j : Int)).toInt ≤ B + 8380416 ∧
        -(B + 8380416) ≤ (getArr r ((j + 128 : Nat) : Int)).toInt ∧ (getArr r ((j + 128 : Nat) : Int)).toInt ≤ B + 8380416 ∧
        (getArr r (j : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr f (j : Int)).toInt + Spec.MLDSA.nttZeta 1 * (getArr f ((j + 128 : Nat) : Int)).toInt) % Spec.MLDSA.qInt ∧
        (getArr r ((j + 128 : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr f (j : Int)).toInt - Spec.MLDSA.nttZeta 1 * (getArr f ((j + 128 : Nat) : Int)).toInt) % Spec.MLDSA.qInt) ∧
      (∀ k : Nat, ((m ≤ k ∧ k < 128) ∨ (128 + m ≤ k ∧ k < 256)) → getArr r (k : Int) = getArr f (k : Int)) := by
    intro m
    induction m with
    | zero =>
      intro _; dsimp only
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0, forRange_empty 0 0 f _ (by omega)]
      exact ⟨hf, fun _ hj => by omega, fun _ _ => rfl⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega); dsimp only at ih' ⊢
      have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
      rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
      let z := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas 1))
      let prev := forRange (0 : Int) (m : Int) f (fun j a =>
        let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr a (j + 128))))
        let a := setArr a (j + 128) ((getArr a j) - t)
        setArr a j ((getArr a j) + t))
      have hm128 : (m : Int) + 128 = ((m + 128 : Nat) : Int) := by omega
      rw [hm128]
      have hp0 : getArr prev (m : Int) = getArr f (m : Int) := ih'.2.2 m (Or.inl ⟨by omega, by omega⟩)
      have hp1 : getArr prev ((m + 128 : Nat) : Int) = getArr f ((m + 128 : Nat) : Int) :=
        ih'.2.2 (m + 128) (Or.inr ⟨by omega, by omega⟩)
      have hb0 := hfBnd ⟨m, by omega⟩
      have hb1 := hfBnd ⟨m + 128, by omega⟩
      dsimp only at hb0 hb1
      have ht := mldsa_mont_mul_zeta ⟨1, by decide⟩ (by decide) (getArr f ((m + 128 : Nat) : Int)) (by omega) (by omega)
      dsimp only at ht
      have h1eq : ((1 : Nat) : Int) = (1 : Int) := rfl
      rw [h1eq] at ht
      refine ⟨by rw [size_setArr, size_setArr, ih'.1], ?_, ?_⟩
      · intro j hj
        by_cases hjm : j = m
        · subst hjm
          rw [getArr_setArr_same _ j _ (by rw [size_setArr, ih'.1]; omega)]
          rw [getArr_setArr_ne _ j (j + 128) _ (by omega), getArr_setArr_same _ (j + 128) _ (by rw [ih'.1]; omega)]
          rw [getArr_setArr_ne _ (j + 128) j _ (by omega)]
          rw [hp0, hp1]
          have hadd := int32_add_toInt (getArr f (j : Int))
            (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr f ((j + 128 : Nat) : Int)))))
            (by dsimp only [z]; omega) (by dsimp only [z]; omega)
          have hsub := int32_sub_toInt (getArr f (j : Int))
            (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr f ((j + 128 : Nat) : Int)))))
            (by dsimp only [z]; omega) (by dsimp only [z]; omega)
          refine ⟨by rw [hadd]; dsimp only [z]; omega, by rw [hadd]; dsimp only [z]; omega,
            by rw [hsub]; dsimp only [z]; omega, by rw [hsub]; dsimp only [z]; omega, ?_, ?_⟩
          · rw [hadd, Int.add_emod, ht.2.2.1, ← Int.add_emod]
          · rw [hsub, Int.sub_emod, ht.2.2.1, ← Int.sub_emod]
        · rw [getArr_setArr_ne _ m j _ (by omega), getArr_setArr_ne _ (m + 128) j _ (by omega)]
          rw [getArr_setArr_ne _ m (j + 128) _ (by omega), getArr_setArr_ne _ (m + 128) (j + 128) _ (by omega)]
          exact ih'.2.1 j (by omega)
      · intro k hk
        rw [getArr_setArr_ne _ m k _ (by omega), getArr_setArr_ne _ (m + 128) k _ (by omega)]
        exact ih'.2.2 k (by omega)
  have hrEq : Spec.GoModel.Kernels.mldsaNTTLayer128 f =
      forRange (0 : Int) ((128 : Nat) : Int) f (fun j a =>
        let z := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas 1))
        let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr a (j + 128))))
        let a := setArr a (j + 128) ((getArr a j) - t)
        setArr a j ((getArr a j) + t)) := rfl
  dsimp only
  rw [hrEq]
  have h128 := hloop 128 (Nat.le_refl 128)
  refine ⟨h128.1, ?_⟩
  intro k
  unfold Spec.MLDSA.ctLayerFn
  have hdiv : k.val / 256 = 0 := Nat.div_eq_of_lt k.isLt
  have hmod : k.val % 256 = k.val := Nat.mod_eq_of_lt k.isLt
  by_cases hlt : k.val < 128
  · have hh := h128.2.1 k.val hlt
    refine ⟨hh.1, hh.2.1, ?_⟩
    rw [hh.2.2.2.2.1]
    simp only [hdiv, hmod, hlt, ↓reduceIte, Int.emod_emod]
    have haddM : (k.val + 128) % 256 = k.val + 128 := Nat.mod_eq_of_lt (by omega)
    simp only [haddM]
  · have hh := h128.2.1 (k.val - 128) (by omega)
    have hk : k.val - 128 + 128 = k.val := by omega
    rw [hk] at hh
    refine ⟨hh.2.2.1, hh.2.2.2.1, ?_⟩
    rw [hh.2.2.2.2.2]
    simp only [hdiv, hmod, hlt, ↓reduceIte, Int.emod_emod]

private theorem mldsa_nttLayer1_refines (f : Array Int32) (hf : f.size = 256)
    (B : Int) (hB : 0 ≤ B) (hBmax : B + 8380416 < 2147483647)
    (hfBnd : ∀ k : Fin 256, -B ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ B) :
    let r := Spec.GoModel.Kernels.mldsaNTTLayer1 f
    r.size = 256 ∧
    ∀ k : Fin 256,
      -(B + 8380416) ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ B + 8380416 ∧
      (getArr r (k.val : Int)).toInt % Spec.MLDSA.qInt =
        Spec.MLDSA.ctLayerFn 1 (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLDSA.qInt := by
  have hloop : ∀ (m : Nat), m ≤ 128 →
      let r := forRange (0 : Int) (m : Int) f (fun b a =>
        let z := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 (128 + b)) &&& (i64 255)))))
        let i0 := i64ToInt ((i64 (2 * b)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (2 * b + 1)) &&& (i64 255))
        let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr a i1)))
        let a := setArr a i1 ((getArr a i0) - t)
        setArr a i0 ((getArr a i0) + t))
      r.size = 256 ∧
      (∀ b : Nat, b < m →
        -(B + 8380416) ≤ (getArr r ((2 * b : Nat) : Int)).toInt ∧ (getArr r ((2 * b : Nat) : Int)).toInt ≤ B + 8380416 ∧
        -(B + 8380416) ≤ (getArr r ((2 * b + 1 : Nat) : Int)).toInt ∧ (getArr r ((2 * b + 1 : Nat) : Int)).toInt ≤ B + 8380416 ∧
        (getArr r ((2 * b : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr f ((2 * b : Nat) : Int)).toInt + Spec.MLDSA.nttZeta (128 + b) * (getArr f ((2 * b + 1 : Nat) : Int)).toInt) % Spec.MLDSA.qInt ∧
        (getArr r ((2 * b + 1 : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr f ((2 * b : Nat) : Int)).toInt - Spec.MLDSA.nttZeta (128 + b) * (getArr f ((2 * b + 1 : Nat) : Int)).toInt) % Spec.MLDSA.qInt) ∧
      (∀ k : Nat, 2 * m ≤ k → k < 256 → getArr r (k : Int) = getArr f (k : Int)) := by
    intro m
    induction m with
    | zero =>
      intro _; dsimp only
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0, forRange_empty 0 0 f _ (by omega)]
      exact ⟨hf, fun _ hb => by omega, fun _ _ _ => rfl⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega); dsimp only at ih' ⊢
      have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
      rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
      let prev := forRange (0 : Int) (m : Int) f (fun b a =>
        let z := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 (128 + b)) &&& (i64 255)))))
        let i0 := i64ToInt ((i64 (2 * b)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (2 * b + 1)) &&& (i64 255))
        let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr a i1)))
        let a := setArr a i1 ((getArr a i0) - t)
        setArr a i0 ((getArr a i0) + t))
      have hzM : i64ToInt ((i64 (128 + (m : Int))) &&& (i64 255)) = ((128 + m : Nat) : Int) := by
        have hc : (128 : Int) + (m : Int) = ((128 + m : Nat) : Int) := by omega
        rw [hc]; exact i64_mask255_eq (128 + m) (by omega)
      have hm0 : i64ToInt ((i64 (2 * (m : Int))) &&& (i64 255)) = ((2 * m : Nat) : Int) := by
        have hc : (2 : Int) * (m : Int) = ((2 * m : Nat) : Int) := by omega
        rw [hc]; exact i64_mask255_eq (2 * m) (by omega)
      have hm1 : i64ToInt ((i64 (2 * (m : Int) + 1)) &&& (i64 255)) = ((2 * m + 1 : Nat) : Int) := by
        have hc : (2 : Int) * (m : Int) + 1 = ((2 * m + 1 : Nat) : Int) := by omega
        rw [hc]; exact i64_mask255_eq (2 * m + 1) (by omega)
      rw [hzM, hm0, hm1]
      have hp0 := ih'.2.2 (2 * m) (by omega) (by omega)
      have hp1 := ih'.2.2 (2 * m + 1) (by omega) (by omega)
      have hb0 := hfBnd ⟨2 * m, by omega⟩
      have hb1 := hfBnd ⟨2 * m + 1, by omega⟩
      dsimp only at hb0 hb1
      have ht := mldsa_mont_mul_zeta ⟨128 + m, by omega⟩ (by dsimp only; omega) (getArr f ((2 * m + 1 : Nat) : Int)) (by omega) (by omega)
      dsimp only at ht
      refine ⟨by rw [size_setArr, size_setArr, ih'.1], ?_, ?_⟩
      · intro b hb
        by_cases hbm : b = m
        · subst hbm
          rw [getArr_setArr_same _ (2 * b) _ (by rw [size_setArr, ih'.1]; omega)]
          rw [getArr_setArr_ne _ (2 * b) (2 * b + 1) _ (by omega), getArr_setArr_same _ (2 * b + 1) _ (by rw [ih'.1]; omega)]
          rw [getArr_setArr_ne _ (2 * b + 1) (2 * b) _ (by omega)]
          rw [hp0, hp1]
          let tb := Spec.GoModel.Kernels.MLDSAMontgomeryReduce
            (i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas ((128 + b : Nat) : Int))) *
              i64 (i32ToInt (getArr f ((2 * b + 1 : Nat) : Int))))
          have hadd := int32_add_toInt (getArr f ((2 * b : Nat) : Int)) tb (by dsimp only [tb]; omega) (by dsimp only [tb]; omega)
          have hsub := int32_sub_toInt (getArr f ((2 * b : Nat) : Int)) tb (by dsimp only [tb]; omega) (by dsimp only [tb]; omega)
          refine ⟨by rw [hadd]; dsimp only [tb]; omega, by rw [hadd]; dsimp only [tb]; omega,
            by rw [hsub]; dsimp only [tb]; omega, by rw [hsub]; dsimp only [tb]; omega, ?_, ?_⟩
          · rw [hadd, Int.add_emod, ht.2.2.1, ← Int.add_emod]
          · rw [hsub, Int.sub_emod, ht.2.2.1, ← Int.sub_emod]
        · rw [getArr_setArr_ne _ (2 * m) (2 * b) _ (by omega), getArr_setArr_ne _ (2 * m + 1) (2 * b) _ (by omega)]
          rw [getArr_setArr_ne _ (2 * m) (2 * b + 1) _ (by omega), getArr_setArr_ne _ (2 * m + 1) (2 * b + 1) _ (by omega)]
          exact ih'.2.1 b (by omega)
      · intro k hk1 hk2
        rw [getArr_setArr_ne _ (2 * m) k _ (by omega), getArr_setArr_ne _ (2 * m + 1) k _ (by omega)]
        exact ih'.2.2 k (by omega) hk2
  have hrEq : Spec.GoModel.Kernels.mldsaNTTLayer1 f =
      forRange (0 : Int) ((128 : Nat) : Int) f (fun b a =>
        let z := i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 (128 + b)) &&& (i64 255)))))
        let i0 := i64ToInt ((i64 (2 * b)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (2 * b + 1)) &&& (i64 255))
        let t := Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (getArr a i1)))
        let a := setArr a i1 ((getArr a i0) - t)
        setArr a i0 ((getArr a i0) + t)) := rfl
  dsimp only
  rw [hrEq]
  have h128 := hloop 128 (Nat.le_refl 128)
  refine ⟨h128.1, ?_⟩
  intro k
  unfold Spec.MLDSA.ctLayerFn
  have hb := h128.2.1 (k.val / 2) (by omega)
  by_cases hev : k.val % 2 < 1
  · have hk0 : 2 * (k.val / 2) = k.val := by omega
    have hk1 : 2 * (k.val / 2) + 1 = (k.val + 1) % 256 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hk1, hk0] at hb
    refine ⟨hb.1, hb.2.1, ?_⟩
    rw [hb.2.2.2.2.1]
    simp only [hev, ↓reduceIte, Int.emod_emod]
  · have hk0 : 2 * (k.val / 2) = k.val - 1 := by omega
    have hk1 : 2 * (k.val / 2) + 1 = k.val := by omega
    rw [hk1, hk0] at hb
    refine ⟨hb.2.2.1, hb.2.2.2.1, ?_⟩
    rw [hb.2.2.2.2.2]
    simp only [hev, ↓reduceIte, Int.emod_emod]

theorem kernels_mldsa_ntt_refines (f : Array Int32) (hf : f.size = 256)
    (hfBnd : ∀ k : Fin 256, -8380416 ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ 8380416) :
    let r := Spec.GoModel.Kernels.MLDSANTT f
    r.size = 256 ∧
    ∀ k : Fin 256,
      -75423744 ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 75423744 ∧
      (getArr r (k.val : Int)).toInt % Spec.MLDSA.qInt =
        Spec.MLDSA.ntt256SpecFn (fun j => (getArr f (j.val : Int)).toInt) k % Spec.MLDSA.qInt := by
  unfold Spec.GoModel.Kernels.MLDSANTT Spec.GoModel.Kernels.mldsaNTTArch Spec.GoModel.Kernels.mldsaNTTPureGo
  dsimp only
  let f1 := Spec.GoModel.Kernels.mldsaNTTLayer128 f
  let f2 := Spec.GoModel.Kernels.mldsaNTTLayer64 f1
  let f3 := Spec.GoModel.Kernels.mldsaNTTLayer32 f2
  let f4 := Spec.GoModel.Kernels.mldsaNTTLayer16 f3
  let f5 := Spec.GoModel.Kernels.mldsaNTTLayer8 f4
  let f6 := Spec.GoModel.Kernels.mldsaNTTLayer4 f5
  let f7 := Spec.GoModel.Kernels.mldsaNTTLayer2 f6
  let f8 := Spec.GoModel.Kernels.mldsaNTTLayer1 f7
  let fn0 : Fin 256 → Int := fun j => (getArr f (j.val : Int)).toInt
  have h1 := mldsa_nttLayer128_refines f hf 8380416 (by decide) (by decide) hfBnd
  have h2 := mldsa_ct_outer_loop 64 2 (by decide) (by decide) (by decide) (by decide) f1 h1.1 16760832 (by decide) (by decide)
    (fun k => ⟨(h1.2 k).1, (h1.2 k).2.1⟩) 2 (Nat.le_refl 2)
  have h3 := mldsa_ct_outer_loop 32 4 (by decide) (by decide) (by decide) (by decide) f2 h2.1 25141248 (by decide) (by decide)
    (fun k => ⟨(h2.2.1 k k.isLt).1, (h2.2.1 k k.isLt).2.1⟩) 4 (Nat.le_refl 4)
  have h4 := mldsa_ct_outer_loop 16 8 (by decide) (by decide) (by decide) (by decide) f3 h3.1 33521664 (by decide) (by decide)
    (fun k => ⟨(h3.2.1 k k.isLt).1, (h3.2.1 k k.isLt).2.1⟩) 8 (Nat.le_refl 8)
  have h5 := mldsa_ct_outer_loop 8 16 (by decide) (by decide) (by decide) (by decide) f4 h4.1 41902080 (by decide) (by decide)
    (fun k => ⟨(h4.2.1 k k.isLt).1, (h4.2.1 k k.isLt).2.1⟩) 16 (Nat.le_refl 16)
  have h6 := mldsa_ct_outer_loop 4 32 (by decide) (by decide) (by decide) (by decide) f5 h5.1 50282496 (by decide) (by decide)
    (fun k => ⟨(h5.2.1 k k.isLt).1, (h5.2.1 k k.isLt).2.1⟩) 32 (Nat.le_refl 32)
  have h7 := mldsa_ct_outer_loop 2 64 (by decide) (by decide) (by decide) (by decide) f6 h6.1 58662912 (by decide) (by decide)
    (fun k => ⟨(h6.2.1 k k.isLt).1, (h6.2.1 k k.isLt).2.1⟩) 64 (Nat.le_refl 64)
  have h8 := mldsa_nttLayer1_refines f7 h7.1 67043328 (by decide) (by decide)
    (fun k => ⟨(h7.2.1 k k.isLt).1, (h7.2.1 k k.isLt).2.1⟩)
  have hm1 : ∀ k : Fin 256, (getArr f1 (k.val : Int)).toInt % Spec.MLDSA.qInt = Spec.MLDSA.ctLayerFn 128 fn0 k % Spec.MLDSA.qInt :=
    fun k => (h1.2 k).2.2
  have hm2 : ∀ k : Fin 256, (getArr f2 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.ctLayerFn 64 (Spec.MLDSA.ctLayerFn 128 fn0) k % Spec.MLDSA.qInt := fun k =>
    (h2.2.1 k k.isLt).2.2.trans (Spec.MLDSA.ctLayerFn_mod 64 _ _ hm1 k)
  have hm3 : ∀ k : Fin 256, (getArr f3 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.ctLayerFn 32 (Spec.MLDSA.ctLayerFn 64 (Spec.MLDSA.ctLayerFn 128 fn0)) k % Spec.MLDSA.qInt := fun k =>
    (h3.2.1 k k.isLt).2.2.trans (Spec.MLDSA.ctLayerFn_mod 32 _ _ hm2 k)
  have hm4 : ∀ k : Fin 256, (getArr f4 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.ctLayerFn 16 (Spec.MLDSA.ctLayerFn 32 (Spec.MLDSA.ctLayerFn 64 (Spec.MLDSA.ctLayerFn 128 fn0))) k % Spec.MLDSA.qInt := fun k =>
    (h4.2.1 k k.isLt).2.2.trans (Spec.MLDSA.ctLayerFn_mod 16 _ _ hm3 k)
  have hm5 : ∀ k : Fin 256, (getArr f5 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.ctLayerFn 8 (Spec.MLDSA.ctLayerFn 16 (Spec.MLDSA.ctLayerFn 32 (Spec.MLDSA.ctLayerFn 64 (Spec.MLDSA.ctLayerFn 128 fn0)))) k % Spec.MLDSA.qInt := fun k =>
    (h5.2.1 k k.isLt).2.2.trans (Spec.MLDSA.ctLayerFn_mod 8 _ _ hm4 k)
  have hm6 : ∀ k : Fin 256, (getArr f6 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.ctLayerFn 4 (Spec.MLDSA.ctLayerFn 8 (Spec.MLDSA.ctLayerFn 16 (Spec.MLDSA.ctLayerFn 32 (Spec.MLDSA.ctLayerFn 64 (Spec.MLDSA.ctLayerFn 128 fn0))))) k % Spec.MLDSA.qInt := fun k =>
    (h6.2.1 k k.isLt).2.2.trans (Spec.MLDSA.ctLayerFn_mod 4 _ _ hm5 k)
  have hm7 : ∀ k : Fin 256, (getArr f7 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.ctLayerFn 2 (Spec.MLDSA.ctLayerFn 4 (Spec.MLDSA.ctLayerFn 8 (Spec.MLDSA.ctLayerFn 16 (Spec.MLDSA.ctLayerFn 32 (Spec.MLDSA.ctLayerFn 64 (Spec.MLDSA.ctLayerFn 128 fn0)))))) k % Spec.MLDSA.qInt := fun k =>
    (h7.2.1 k k.isLt).2.2.trans (Spec.MLDSA.ctLayerFn_mod 2 _ _ hm6 k)
  refine ⟨h8.1, ?_⟩
  intro k
  have hk := h8.2 k
  refine ⟨hk.1, hk.2.1, ?_⟩
  exact (hk.2.2.trans (Spec.MLDSA.ctLayerFn_mod 1 _ _ hm7 k)).trans (Spec.MLDSA.ntt256Fn_eq_spec fn0 k)

#print axioms kernels_mldsa_ntt_refines

-- Parametric GS butterfly loop lemmas for ML-DSA INTT layers 1..128
private theorem mldsa_gs_inner_loop (len base : Nat) (zIdx : Fin 256) (hzPos : 0 < zIdx.val) (f : Array Int32)
    (hf : f.size = 256) (B : Int) (hB : 8380416 ≤ B) (hBmax : 2 * B ≤ 2147483647)
    (hBase : base + 2 * len ≤ 256)
    (hfBnd : ∀ k : Nat, base ≤ k → k < base + 2 * len → -B ≤ (getArr f (k : Int)).toInt ∧ (getArr f (k : Int)).toInt ≤ B) :
    ∀ (m : Nat), m ≤ len →
      let z : Int64 := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (zIdx.val : Int))))
      let r := forRange (0 : Int) (m : Int) f (fun j a =>
        let i0 := i64ToInt ((i64 ((base : Int) + j)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (((base : Int) + j) + (len : Int))) &&& (i64 255))
        let t := getArr a i0
        let a := setArr a i0 (t + (getArr a i1))
        setArr a i1 (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * (i64 (i32ToInt (t - (getArr a i1)))))))
      r.size = 256 ∧
      (∀ j : Nat, j < m →
        -(2 * B) ≤ (getArr r ((base + j : Nat) : Int)).toInt ∧ (getArr r ((base + j : Nat) : Int)).toInt ≤ 2 * B ∧
        -(2 * B) ≤ (getArr r ((base + j + len : Nat) : Int)).toInt ∧ (getArr r ((base + j + len : Nat) : Int)).toInt ≤ 2 * B ∧
        (getArr r ((base + j : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr f ((base + j : Nat) : Int)).toInt + (getArr f ((base + j + len : Nat) : Int)).toInt) % Spec.MLDSA.qInt ∧
        (getArr r ((base + j + len : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          (((getArr f ((base + j : Nat) : Int)).toInt - (getArr f ((base + j + len : Nat) : Int)).toInt) *
            (-Spec.MLDSA.nttZeta zIdx.val)) % Spec.MLDSA.qInt) ∧
      (∀ k : Nat, (k < base ∨ base + 2 * len ≤ k ∨ (base + m ≤ k ∧ k < base + len) ∨ (base + len + m ≤ k ∧ k < base + 2 * len)) →
        getArr r (k : Int) = getArr f (k : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun _ hj => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mldsa_gs_inner_loop len base zIdx hzPos f hf B hB hBmax hBase hfBnd m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
    let z : Int64 := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (zIdx.val : Int))))
    let prev := forRange (0 : Int) (m : Int) f (fun j a =>
      let i0 := i64ToInt ((i64 ((base : Int) + j)) &&& (i64 255))
      let i1 := i64ToInt ((i64 (((base : Int) + j) + (len : Int))) &&& (i64 255))
      let t := getArr a i0
      let a := setArr a i0 (t + (getArr a i1))
      setArr a i1 (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * (i64 (i32ToInt (t - (getArr a i1)))))))
    have hm0 : i64ToInt ((i64 ((base : Int) + (m : Int))) &&& (i64 255)) = ((base + m : Nat) : Int) := by
      have hc : (base : Int) + (m : Int) = ((base + m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (base + m) (by omega)
    have hm1 : i64ToInt ((i64 (((base : Int) + (m : Int)) + (len : Int))) &&& (i64 255)) = ((base + m + len : Nat) : Int) := by
      have hc : (base : Int) + (m : Int) + (len : Int) = ((base + m + len : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (base + m + len) (by omega)
    rw [hm0, hm1]
    have hp0 : getArr prev ((base + m : Nat) : Int) = getArr f ((base + m : Nat) : Int) :=
      ih.2.2 (base + m) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hp1 : getArr prev ((base + m + len : Nat) : Int) = getArr f ((base + m + len : Nat) : Int) :=
      ih.2.2 (base + m + len) (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    have hb0 := hfBnd (base + m) (by omega) (by omega)
    have hb1 := hfBnd (base + m + len) (by omega) (by omega)
    refine ⟨by rw [size_setArr, size_setArr, ih.1], ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        rw [getArr_setArr_ne _ (base + j + len) (base + j) _ (by omega),
          getArr_setArr_same prev (base + j) _ (by rw [ih.1]; omega)]
        rw [getArr_setArr_same _ (base + j + len) _ (by rw [size_setArr, ih.1]; omega)]
        rw [getArr_setArr_ne prev (base + j) (base + j + len) _ (by omega)]
        rw [hp0, hp1]
        have hadd := int32_add_toInt (getArr f ((base + j : Nat) : Int)) (getArr f ((base + j + len : Nat) : Int))
          (by omega) (by omega)
        have hsub := int32_sub_toInt (getArr f ((base + j : Nat) : Int)) (getArr f ((base + j + len : Nat) : Int))
          (by omega) (by omega)
        have hmul := mldsa_mont_mul_zeta zIdx hzPos
          (getArr f ((base + j : Nat) : Int) - getArr f ((base + j + len : Nat) : Int))
          (by rw [hsub]; omega) (by rw [hsub]; omega)
        dsimp only at hmul
        refine ⟨by rw [hadd]; omega, by rw [hadd]; omega, by omega, by omega, by rw [hadd], ?_⟩
        rw [hmul.2.2.2.2.2, hsub]
      · rw [getArr_setArr_ne _ (base + m + len) (base + j) _ (by omega),
          getArr_setArr_ne _ (base + m) (base + j) _ (by omega)]
        rw [getArr_setArr_ne _ (base + m + len) (base + j + len) _ (by omega),
          getArr_setArr_ne _ (base + m) (base + j + len) _ (by omega)]
        exact ih.2.1 j (by omega)
    · intro k hk
      rw [getArr_setArr_ne _ (base + m + len) k _ (by omega), getArr_setArr_ne _ (base + m) k _ (by omega)]
      exact ih.2.2 k (by omega)

private theorem mldsa_gs_outer_loop (len blocks : Nat) (hbl : blocks * (2 * len) = 256) (hbl2 : 2 * blocks ≤ 256)
    (hlen : 0 < len) (hblPos : 0 < blocks) (f : Array Int32) (hf : f.size = 256)
    (B : Int) (hB : 8380416 ≤ B) (hBmax : 2 * B ≤ 2147483647)
    (hfBnd : ∀ k : Fin 256, -B ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ B) :
    ∀ (m : Nat), m ≤ blocks →
      let r := forRange (0 : Int) (m : Int) f (fun b a =>
        let z := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 (((2 * blocks - 1 : Nat) : Int) - b)) &&& (i64 255))))))
        let base := b * ((2 * len : Nat) : Int)
        forRange (0 : Int) (len : Int) a (fun j a =>
          let i0 := i64ToInt ((i64 (base + j)) &&& (i64 255))
          let i1 := i64ToInt ((i64 ((base + j) + (len : Int))) &&& (i64 255))
          let t := getArr a i0
          let a := setArr a i0 (t + (getArr a i1))
          setArr a i1 (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * (i64 (i32ToInt (t - (getArr a i1))))))))
      r.size = 256 ∧
      (∀ k : Fin 256, k.val < m * (2 * len) →
        -(2 * B) ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 2 * B ∧
        (getArr r (k.val : Int)).toInt % Spec.MLDSA.qInt =
          Spec.MLDSA.gsLayerFn len (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLDSA.qInt) ∧
      (∀ k : Fin 256, m * (2 * len) ≤ k.val → getArr r (k.val : Int) = getArr f (k.val : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun k hk => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mldsa_gs_outer_loop len blocks hbl hbl2 hlen hblPos f hf B hB hBmax hfBnd m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
    let prev := forRange (0 : Int) (m : Int) f (fun b a =>
      let z := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 (((2 * blocks - 1 : Nat) : Int) - b)) &&& (i64 255))))))
      let base := b * ((2 * len : Nat) : Int)
      forRange (0 : Int) (len : Int) a (fun j a =>
        let i0 := i64ToInt ((i64 (base + j)) &&& (i64 255))
        let i1 := i64ToInt ((i64 ((base + j) + (len : Int))) &&& (i64 255))
        let t := getArr a i0
        let a := setArr a i0 (t + (getArr a i1))
        setArr a i1 (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * (i64 (i32ToInt (t - (getArr a i1))))))))
    have hzIdx : i64ToInt ((i64 (((2 * blocks - 1 : Nat) : Int) - (m : Int))) &&& (i64 255)) =
        ((2 * blocks - 1 - m : Nat) : Int) := by
      have hc : ((2 * blocks - 1 : Nat) : Int) - (m : Int) = ((2 * blocks - 1 - m : Nat) : Int) := by omega
      rw [hc]; exact i64_mask255_eq (2 * blocks - 1 - m) (by omega)
    have hbaseEq : (m : Int) * ((2 * len : Nat) : Int) = ((m * (2 * len) : Nat) : Int) :=
      (Int.ofNat_mul m (2 * len)).symm
    rw [hzIdx, hbaseEq]
    have hBaseBound : m * (2 * len) + 2 * len ≤ 256 := by
      have h1 : (m + 1) * (2 * len) ≤ blocks * (2 * len) := Nat.mul_le_mul_right (2 * len) hm
      rw [Nat.succ_mul] at h1; omega
    have hinner := mldsa_gs_inner_loop len (m * (2 * len)) ⟨2 * blocks - 1 - m, by omega⟩ (by dsimp only; omega) prev ih.1 B hB hBmax hBaseBound
      (fun k hk0 hk1 => by rw [ih.2.2 ⟨k, by omega⟩ hk0]; exact hfBnd ⟨k, by omega⟩) len (Nat.le_refl len)
    dsimp only at hinner
    have hblocksEq : 128 / len = blocks := by
      have h1 : blocks * len = 128 := by
        have h2 : blocks * (2 * len) = 2 * (blocks * len) := by rw [Nat.mul_left_comm]
        omega
      rw [← h1, Nat.mul_div_cancel blocks hlen]
    refine ⟨hinner.1, ?_, ?_⟩
    · intro k hk
      have hkLt := k.isLt
      have hstepM : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
      by_cases hltM : k.val < m * (2 * len)
      · rw [hinner.2.2 k.val (Or.inl hltM)]; exact ih.2.1 k hltM
      · have hblk : k.val / (2 * len) = m := by
          have h1 : k.val = (2 * len) * m + (k.val - m * (2 * len)) := by rw [Nat.mul_comm]; omega
          have h2 : k.val - m * (2 * len) < 2 * len := by omega
          rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]
        have hrem : k.val % (2 * len) = k.val - m * (2 * len) := by
          have hdm := Nat.div_add_mod k.val (2 * len); rw [hblk, Nat.mul_comm] at hdm; omega
        by_cases hloHalf : k.val % (2 * len) < len
        · let j := k.val % (2 * len)
          have hkj : m * (2 * len) + j = k.val := by omega
          have hkj2 : m * (2 * len) + j + len = (k.val + len) % 256 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hh := hinner.2.1 j hloHalf
          rw [hkj2, hkj] at hh
          have hp0 : getArr prev (k.val : Int) = getArr f (k.val : Int) := ih.2.2 k (by omega)
          have hp1 : getArr prev (((k.val + len) % 256 : Nat) : Int) =
              getArr f (((k.val + len) % 256 : Nat) : Int) :=
            ih.2.2 ⟨(k.val + len) % 256, Nat.mod_lt _ (by decide)⟩ (by
              dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          refine ⟨hh.1, hh.2.1, ?_⟩
          rw [hh.2.2.2.2.1, hp0, hp1]
          unfold Spec.MLDSA.gsLayerFn
          simp only [hblocksEq, hblk, hloHalf, ↓reduceIte, Int.emod_emod]
        · let j := k.val % (2 * len) - len
          have hjlt : j < len := by omega
          have hkj : m * (2 * len) + j + len = k.val := by omega
          have hkj0 : m * (2 * len) + j = k.val - len := by omega
          have hh := hinner.2.1 j hjlt
          rw [hkj, hkj0] at hh
          have hp0 : getArr prev ((k.val - len : Nat) : Int) = getArr f ((k.val - len : Nat) : Int) :=
            ih.2.2 ⟨k.val - len, by omega⟩ (by dsimp only; omega)
          have hp1 : getArr prev (k.val : Int) = getArr f (k.val : Int) := ih.2.2 k (by omega)
          refine ⟨hh.2.2.1, hh.2.2.2.1, ?_⟩
          rw [hh.2.2.2.2.2, hp0, hp1]
          unfold Spec.MLDSA.gsLayerFn
          simp only [hblocksEq, hblk, hloHalf, ↓reduceIte, Int.emod_emod]
    · intro k hk
      have hstepM : (m + 1) * (2 * len) = m * (2 * len) + 2 * len := Nat.succ_mul m (2 * len)
      rw [hinner.2.2 k.val (Or.inr (Or.inl (by omega)))]
      exact ih.2.2 k (by omega)

private theorem mldsa_inttLayer1_refines (f : Array Int32) (hf : f.size = 256)
    (B : Int) (hB : 8380416 ≤ B) (hBmax : 2 * B ≤ 2147483647)
    (hfBnd : ∀ k : Fin 256, -B ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ B) :
    let r := Spec.GoModel.Kernels.mldsaINTTLayer1 f
    r.size = 256 ∧
    ∀ k : Fin 256,
      -(2 * B) ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 2 * B ∧
      (getArr r (k.val : Int)).toInt % Spec.MLDSA.qInt =
        Spec.MLDSA.gsLayerFn 1 (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLDSA.qInt := by
  have hloop : ∀ (m : Nat), m ≤ 128 →
      let r := forRange (0 : Int) (m : Int) f (fun b a =>
        let z := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 (255 - b)) &&& (i64 255))))))
        let i0 := i64ToInt ((i64 (2 * b)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (2 * b + 1)) &&& (i64 255))
        let t := getArr a i0
        let a := setArr a i0 (t + (getArr a i1))
        setArr a i1 (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (t - (getArr a i1))))))
      r.size = 256 ∧
      (∀ b : Nat, b < m →
        -(2 * B) ≤ (getArr r ((2 * b : Nat) : Int)).toInt ∧ (getArr r ((2 * b : Nat) : Int)).toInt ≤ 2 * B ∧
        -(2 * B) ≤ (getArr r ((2 * b + 1 : Nat) : Int)).toInt ∧ (getArr r ((2 * b + 1 : Nat) : Int)).toInt ≤ 2 * B ∧
        (getArr r ((2 * b : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr f ((2 * b : Nat) : Int)).toInt + (getArr f ((2 * b + 1 : Nat) : Int)).toInt) % Spec.MLDSA.qInt ∧
        (getArr r ((2 * b + 1 : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          (((getArr f ((2 * b : Nat) : Int)).toInt - (getArr f ((2 * b + 1 : Nat) : Int)).toInt) *
            (-Spec.MLDSA.nttZeta (255 - b))) % Spec.MLDSA.qInt) ∧
      (∀ k : Nat, 2 * m ≤ k → k < 256 → getArr r (k : Int) = getArr f (k : Int)) := by
    intro m
    induction m with
    | zero =>
      intro _; dsimp only
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0, forRange_empty 0 0 f _ (by omega)]
      exact ⟨hf, fun _ hb => by omega, fun _ _ _ => rfl⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega); dsimp only at ih' ⊢
      have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
      rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
      let prev := forRange (0 : Int) (m : Int) f (fun b a =>
        let z := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 (255 - b)) &&& (i64 255))))))
        let i0 := i64ToInt ((i64 (2 * b)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (2 * b + 1)) &&& (i64 255))
        let t := getArr a i0
        let a := setArr a i0 (t + (getArr a i1))
        setArr a i1 (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (t - (getArr a i1))))))
      have hzM : i64ToInt ((i64 (255 - (m : Int))) &&& (i64 255)) = ((255 - m : Nat) : Int) := by
        have hc : (255 : Int) - (m : Int) = ((255 - m : Nat) : Int) := by omega
        rw [hc]; exact i64_mask255_eq (255 - m) (by omega)
      have hm0 : i64ToInt ((i64 (2 * (m : Int))) &&& (i64 255)) = ((2 * m : Nat) : Int) := by
        have hc : (2 : Int) * (m : Int) = ((2 * m : Nat) : Int) := by omega
        rw [hc]; exact i64_mask255_eq (2 * m) (by omega)
      have hm1 : i64ToInt ((i64 (2 * (m : Int) + 1)) &&& (i64 255)) = ((2 * m + 1 : Nat) : Int) := by
        have hc : (2 : Int) * (m : Int) + 1 = ((2 * m + 1 : Nat) : Int) := by omega
        rw [hc]; exact i64_mask255_eq (2 * m + 1) (by omega)
      rw [hzM, hm0, hm1]
      have hp0 := ih'.2.2 (2 * m) (by omega) (by omega)
      have hp1 := ih'.2.2 (2 * m + 1) (by omega) (by omega)
      have hb0 := hfBnd ⟨2 * m, by omega⟩
      have hb1 := hfBnd ⟨2 * m + 1, by omega⟩
      dsimp only at hb0 hb1
      refine ⟨by rw [size_setArr, size_setArr, ih'.1], ?_, ?_⟩
      · intro b hb
        by_cases hbm : b = m
        · subst hbm
          rw [getArr_setArr_ne _ (2 * b + 1) (2 * b) _ (by omega), getArr_setArr_same prev (2 * b) _ (by rw [ih'.1]; omega)]
          rw [getArr_setArr_same _ (2 * b + 1) _ (by rw [size_setArr, ih'.1]; omega)]
          rw [getArr_setArr_ne prev (2 * b) (2 * b + 1) _ (by omega)]
          rw [hp0, hp1]
          have hadd := int32_add_toInt (getArr f ((2 * b : Nat) : Int)) (getArr f ((2 * b + 1 : Nat) : Int)) (by omega) (by omega)
          have hsub := int32_sub_toInt (getArr f ((2 * b : Nat) : Int)) (getArr f ((2 * b + 1 : Nat) : Int)) (by omega) (by omega)
          have hmul := mldsa_mont_mul_zeta ⟨255 - b, by omega⟩ (by dsimp only; omega)
            (getArr f ((2 * b : Nat) : Int) - getArr f ((2 * b + 1 : Nat) : Int)) (by rw [hsub]; omega) (by rw [hsub]; omega)
          dsimp only at hmul
          refine ⟨by rw [hadd]; omega, by rw [hadd]; omega, by omega, by omega, by rw [hadd], ?_⟩
          rw [hmul.2.2.2.2.2, hsub]
        · rw [getArr_setArr_ne _ (2 * m + 1) (2 * b) _ (by omega), getArr_setArr_ne _ (2 * m) (2 * b) _ (by omega)]
          rw [getArr_setArr_ne _ (2 * m + 1) (2 * b + 1) _ (by omega), getArr_setArr_ne _ (2 * m) (2 * b + 1) _ (by omega)]
          exact ih'.2.1 b (by omega)
      · intro k hk1 hk2
        rw [getArr_setArr_ne _ (2 * m + 1) k _ (by omega), getArr_setArr_ne _ (2 * m) k _ (by omega)]
        exact ih'.2.2 k (by omega) hk2
  have hrEq : Spec.GoModel.Kernels.mldsaINTTLayer1 f =
      forRange (0 : Int) ((128 : Nat) : Int) f (fun b a =>
        let z := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas (i64ToInt ((i64 (255 - b)) &&& (i64 255))))))
        let i0 := i64ToInt ((i64 (2 * b)) &&& (i64 255))
        let i1 := i64ToInt ((i64 (2 * b + 1)) &&& (i64 255))
        let t := getArr a i0
        let a := setArr a i0 (t + (getArr a i1))
        setArr a i1 (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (t - (getArr a i1)))))) := rfl
  dsimp only
  rw [hrEq]
  have h128 := hloop 128 (Nat.le_refl 128)
  refine ⟨h128.1, ?_⟩
  intro k
  unfold Spec.MLDSA.gsLayerFn
  have hb := h128.2.1 (k.val / 2) (by omega)
  by_cases hev : k.val % 2 < 1
  · have hk0 : 2 * (k.val / 2) = k.val := by omega
    have hk1 : 2 * (k.val / 2) + 1 = (k.val + 1) % 256 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hk1, hk0] at hb
    refine ⟨hb.1, hb.2.1, ?_⟩
    rw [hb.2.2.2.2.1]
    simp only [hev, ↓reduceIte, Int.emod_emod]
  · have hk0 : 2 * (k.val / 2) = k.val - 1 := by omega
    have hk1 : 2 * (k.val / 2) + 1 = k.val := by omega
    rw [hk1, hk0] at hb
    refine ⟨hb.2.2.1, hb.2.2.2.1, ?_⟩
    rw [hb.2.2.2.2.2]
    simp only [hev, ↓reduceIte, Int.emod_emod]

private theorem mldsa_inttLayer128_refines (f : Array Int32) (hf : f.size = 256)
    (B : Int) (hB : 8380416 ≤ B) (hBmax : 2 * B ≤ 2147483647)
    (hfBnd : ∀ k : Fin 256, -B ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ B) :
    let r := Spec.GoModel.Kernels.mldsaINTTLayer128 f
    r.size = 256 ∧
    ∀ k : Fin 256,
      -(2 * B) ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 2 * B ∧
      (getArr r (k.val : Int)).toInt % Spec.MLDSA.qInt =
        Spec.MLDSA.gsLayerFn 128 (fun idx => (getArr f (idx.val : Int)).toInt) k % Spec.MLDSA.qInt := by
  have hloop : ∀ (m : Nat), m ≤ 128 →
      let z := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas 1)))
      let r := forRange (0 : Int) (m : Int) f (fun j a =>
        let t := getArr a j
        let a := setArr a j (t + (getArr a (j + 128)))
        setArr a (j + 128) (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (t - (getArr a (j + 128)))))))
      r.size = 256 ∧
      (∀ j : Nat, j < m →
        -(2 * B) ≤ (getArr r (j : Int)).toInt ∧ (getArr r (j : Int)).toInt ≤ 2 * B ∧
        -(2 * B) ≤ (getArr r ((j + 128 : Nat) : Int)).toInt ∧ (getArr r ((j + 128 : Nat) : Int)).toInt ≤ 2 * B ∧
        (getArr r (j : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr f (j : Int)).toInt + (getArr f ((j + 128 : Nat) : Int)).toInt) % Spec.MLDSA.qInt ∧
        (getArr r ((j + 128 : Nat) : Int)).toInt % Spec.MLDSA.qInt =
          (((getArr f (j : Int)).toInt - (getArr f ((j + 128 : Nat) : Int)).toInt) * (-Spec.MLDSA.nttZeta 1)) % Spec.MLDSA.qInt) ∧
      (∀ k : Nat, ((m ≤ k ∧ k < 128) ∨ (128 + m ≤ k ∧ k < 256)) → getArr r (k : Int) = getArr f (k : Int)) := by
    intro m
    induction m with
    | zero =>
      intro _; dsimp only
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0, forRange_empty 0 0 f _ (by omega)]
      exact ⟨hf, fun _ hj => by omega, fun _ _ => rfl⟩
    | succ m ih =>
      intro hm
      have ih' := ih (by omega); dsimp only at ih' ⊢
      have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
      rw [hsucc, forRange_succ 0 (m : Int) f _ (by omega)]
      let z := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas 1)))
      let prev := forRange (0 : Int) (m : Int) f (fun j a =>
        let t := getArr a j
        let a := setArr a j (t + (getArr a (j + 128)))
        setArr a (j + 128) (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (t - (getArr a (j + 128)))))))
      have hm128 : (m : Int) + 128 = ((m + 128 : Nat) : Int) := by omega
      rw [hm128]
      have hp0 := ih'.2.2 m (Or.inl ⟨by omega, by omega⟩)
      have hp1 := ih'.2.2 (m + 128) (Or.inr ⟨by omega, by omega⟩)
      have hb0 := hfBnd ⟨m, by omega⟩
      have hb1 := hfBnd ⟨m + 128, by omega⟩
      dsimp only at hb0 hb1
      refine ⟨by rw [size_setArr, size_setArr, ih'.1], ?_, ?_⟩
      · intro j hj
        by_cases hjm : j = m
        · subst hjm
          rw [getArr_setArr_ne _ (j + 128) j _ (by omega), getArr_setArr_same prev j _ (by rw [ih'.1]; omega)]
          rw [getArr_setArr_same _ (j + 128) _ (by rw [size_setArr, ih'.1]; omega)]
          rw [getArr_setArr_ne prev j (j + 128) _ (by omega)]
          rw [hp0, hp1]
          have hadd := int32_add_toInt (getArr f (j : Int)) (getArr f ((j + 128 : Nat) : Int)) (by omega) (by omega)
          have hsub := int32_sub_toInt (getArr f (j : Int)) (getArr f ((j + 128 : Nat) : Int)) (by omega) (by omega)
          have hmul := mldsa_mont_mul_zeta ⟨1, by decide⟩ (by decide)
            (getArr f (j : Int) - getArr f ((j + 128 : Nat) : Int)) (by rw [hsub]; omega) (by rw [hsub]; omega)
          dsimp only at hmul
          have h1eq : ((1 : Nat) : Int) = (1 : Int) := rfl
          rw [h1eq] at hmul
          refine ⟨by rw [hadd]; omega, by rw [hadd]; omega, by omega, by omega, by rw [hadd], ?_⟩
          rw [hmul.2.2.2.2.2, hsub]
        · rw [getArr_setArr_ne _ (m + 128) j _ (by omega), getArr_setArr_ne _ m j _ (by omega)]
          rw [getArr_setArr_ne _ (m + 128) (j + 128) _ (by omega), getArr_setArr_ne _ m (j + 128) _ (by omega)]
          exact ih'.2.1 j (by omega)
      · intro k hk
        rw [getArr_setArr_ne _ (m + 128) k _ (by omega), getArr_setArr_ne _ m k _ (by omega)]
        exact ih'.2.2 k (by omega)
  have hrEq : Spec.GoModel.Kernels.mldsaINTTLayer128 f =
      forRange (0 : Int) ((128 : Nat) : Int) f (fun j a =>
        let z := -(i64 (i32ToInt (getArr Spec.GoModel.Kernels.mldsaZetas 1)))
        let t := getArr a j
        let a := setArr a j (t + (getArr a (j + 128)))
        setArr a (j + 128) (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (z * i64 (i32ToInt (t - (getArr a (j + 128))))))) := rfl
  dsimp only
  rw [hrEq]
  have h128 := hloop 128 (Nat.le_refl 128)
  refine ⟨h128.1, ?_⟩
  intro k
  unfold Spec.MLDSA.gsLayerFn
  have hdiv : k.val / 256 = 0 := Nat.div_eq_of_lt k.isLt
  have hmod : k.val % 256 = k.val := Nat.mod_eq_of_lt k.isLt
  by_cases hlt : k.val < 128
  · have hh := h128.2.1 k.val hlt
    refine ⟨hh.1, hh.2.1, ?_⟩
    rw [hh.2.2.2.2.1]
    simp only [hdiv, hmod, hlt, ↓reduceIte, Int.emod_emod]
    have haddM : (k.val + 128) % 256 = k.val + 128 := Nat.mod_eq_of_lt (by omega)
    simp only [haddM]
  · have hh := h128.2.1 (k.val - 128) (by omega)
    have hk : k.val - 128 + 128 = k.val := by omega
    rw [hk] at hh
    refine ⟨hh.2.2.1, hh.2.2.2.1, ?_⟩
    rw [hh.2.2.2.2.2]
    simp only [hdiv, hmod, hlt, ↓reduceIte, Int.emod_emod]

private theorem mldsa_intt_scale_loop (f : Array Int32) (hf : f.size = 256)
    (hfBnd : ∀ k : Fin 256, -2145386496 ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ 2145386496) :
    ∀ (n : Nat), n ≤ 256 →
      let r := forRange (0 : Int) (n : Int) f (fun i a =>
        setArr a i (Spec.GoModel.Kernels.MLDSAMontgomeryReduce ((41978 : Int64) * i64 (i32ToInt (getArr a i)))))
      r.size = 256 ∧
      (∀ i : Nat, i < n →
        -8380416 ≤ (getArr r (i : Int)).toInt ∧ (getArr r (i : Int)).toInt ≤ 8380416 ∧
        (getArr r (i : Int)).toInt % Spec.MLDSA.qInt =
          (((getArr f (i : Int)).toInt * 8347681) * 4294967296) % Spec.MLDSA.qInt) ∧
      (∀ i : Nat, n ≤ i → getArr r (i : Int) = getArr f (i : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 f _ (by omega)]
    exact ⟨hf, fun _ hi => by omega, fun _ _ => rfl⟩
  | n + 1, hn => by
    have ih := mldsa_intt_scale_loop f hf hfBnd n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) f _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) f (fun i a =>
      setArr a i (Spec.GoModel.Kernels.MLDSAMontgomeryReduce ((41978 : Int64) * i64 (i32ToInt (getArr a i)))))
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [getArr_setArr_same prev i _ (by rw [ih.1]; omega), ih.2.2 i (Nat.le_refl i)]
        have hv := hfBnd ⟨i, by omega⟩
        dsimp only at hv
        have hvInt : (i64 (i32ToInt (getArr f (i : Int)))).toInt = (getArr f (i : Int)).toInt := i64_of_i32_toInt _
        have hc : (41978 : Int64).toInt = 41978 := by decide
        have hmul : ((41978 : Int64) * i64 (i32ToInt (getArr f (i : Int)))).toInt =
            41978 * (getArr f (i : Int)).toInt := by
          rw [int64_mul_toInt _ _ (by rw [hvInt, hc]; omega) (by rw [hvInt, hc]; omega), hvInt, hc]
        have halg := kernels_mldsa_montgomeryReduce_algebraic _ (by rw [hmul]; omega) (by rw [hmul]; omega)
        dsimp only at halg
        refine ⟨halg.1, halg.2.1, ?_⟩
        have hmod := halg.2.2; rw [hmul] at hmod
        have hcan := mldsa_mont_cancel _ _ hmod
        rw [hcan]
        have hf41978 : ((41978 : Int) * 8265825) % Spec.MLDSA.qInt = ((8347681 : Int) * 4294967296) % Spec.MLDSA.qInt := by decide
        calc ((41978 * (getArr f (i : Int)).toInt) * 8265825) % Spec.MLDSA.qInt
          _ = ((getArr f (i : Int)).toInt * (41978 * 8265825)) % Spec.MLDSA.qInt := by
              congr 1; rw [Int.mul_comm 41978, Int.mul_assoc]
          _ = ((getArr f (i : Int)).toInt * (8347681 * 4294967296)) % Spec.MLDSA.qInt := by
              rw [Int.mul_emod _ (41978 * 8265825), hf41978, ← Int.mul_emod]
          _ = (((getArr f (i : Int)).toInt * 8347681) * 4294967296) % Spec.MLDSA.qInt := by
              rw [Int.mul_assoc]
      · rw [getArr_setArr_ne prev n i _ (by omega)]
        exact ih.2.1 i (by omega)
    · intro i hi
      rw [getArr_setArr_ne prev n i _ (by omega)]
      exact ih.2.2 i (by omega)

theorem kernels_mldsa_intt_refines (f : Array Int32) (hf : f.size = 256)
    (hfBnd : ∀ k : Fin 256, -8380416 ≤ (getArr f (k.val : Int)).toInt ∧ (getArr f (k.val : Int)).toInt ≤ 8380416) :
    let r := Spec.GoModel.Kernels.MLDSAINTT f
    r.size = 256 ∧
    ∀ k : Fin 256,
      -8380416 ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 8380416 ∧
      (getArr r (k.val : Int)).toInt % Spec.MLDSA.qInt =
        (Spec.MLDSA.intt256Fn (fun j => (getArr f (j.val : Int)).toInt) k * 4294967296) % Spec.MLDSA.qInt := by
  unfold Spec.GoModel.Kernels.MLDSAINTT Spec.GoModel.Kernels.mldsaINTTArch Spec.GoModel.Kernels.mldsaINTTPureGo
  dsimp only
  let g1 := Spec.GoModel.Kernels.mldsaINTTLayer1 f
  let g2 := Spec.GoModel.Kernels.mldsaINTTLayer2 g1
  let g3 := Spec.GoModel.Kernels.mldsaINTTLayer4 g2
  let g4 := Spec.GoModel.Kernels.mldsaINTTLayer8 g3
  let g5 := Spec.GoModel.Kernels.mldsaINTTLayer16 g4
  let g6 := Spec.GoModel.Kernels.mldsaINTTLayer32 g5
  let g7 := Spec.GoModel.Kernels.mldsaINTTLayer64 g6
  let g8 := Spec.GoModel.Kernels.mldsaINTTLayer128 g7
  let fn0 : Fin 256 → Int := fun j => (getArr f (j.val : Int)).toInt
  have h1 := mldsa_inttLayer1_refines f hf 8380416 (by decide) (by decide) hfBnd
  have h2 := mldsa_gs_outer_loop 2 64 (by decide) (by decide) (by decide) (by decide) g1 h1.1 16760832 (by decide) (by decide)
    (fun k => ⟨(h1.2 k).1, (h1.2 k).2.1⟩) 64 (Nat.le_refl 64)
  have h3 := mldsa_gs_outer_loop 4 32 (by decide) (by decide) (by decide) (by decide) g2 h2.1 33521664 (by decide) (by decide)
    (fun k => ⟨(h2.2.1 k k.isLt).1, (h2.2.1 k k.isLt).2.1⟩) 32 (Nat.le_refl 32)
  have h4 := mldsa_gs_outer_loop 8 16 (by decide) (by decide) (by decide) (by decide) g3 h3.1 67043328 (by decide) (by decide)
    (fun k => ⟨(h3.2.1 k k.isLt).1, (h3.2.1 k k.isLt).2.1⟩) 16 (Nat.le_refl 16)
  have h5 := mldsa_gs_outer_loop 16 8 (by decide) (by decide) (by decide) (by decide) g4 h4.1 134086656 (by decide) (by decide)
    (fun k => ⟨(h4.2.1 k k.isLt).1, (h4.2.1 k k.isLt).2.1⟩) 8 (Nat.le_refl 8)
  have h6 := mldsa_gs_outer_loop 32 4 (by decide) (by decide) (by decide) (by decide) g5 h5.1 268173312 (by decide) (by decide)
    (fun k => ⟨(h5.2.1 k k.isLt).1, (h5.2.1 k k.isLt).2.1⟩) 4 (Nat.le_refl 4)
  have h7 := mldsa_gs_outer_loop 64 2 (by decide) (by decide) (by decide) (by decide) g6 h6.1 536346624 (by decide) (by decide)
    (fun k => ⟨(h6.2.1 k k.isLt).1, (h6.2.1 k k.isLt).2.1⟩) 2 (Nat.le_refl 2)
  have h8 := mldsa_inttLayer128_refines g7 h7.1 1072693248 (by decide) (by decide)
    (fun k => ⟨(h7.2.1 k k.isLt).1, (h7.2.1 k k.isLt).2.1⟩)
  have hm1 : ∀ k : Fin 256, (getArr g1 (k.val : Int)).toInt % Spec.MLDSA.qInt = Spec.MLDSA.gsLayerFn 1 fn0 k % Spec.MLDSA.qInt :=
    fun k => (h1.2 k).2.2
  have hm2 : ∀ k : Fin 256, (getArr g2 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.gsLayerFn 2 (Spec.MLDSA.gsLayerFn 1 fn0) k % Spec.MLDSA.qInt := fun k =>
    (h2.2.1 k k.isLt).2.2.trans (Spec.MLDSA.gsLayerFn_mod 2 _ _ hm1 k)
  have hm3 : ∀ k : Fin 256, (getArr g3 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.gsLayerFn 4 (Spec.MLDSA.gsLayerFn 2 (Spec.MLDSA.gsLayerFn 1 fn0)) k % Spec.MLDSA.qInt := fun k =>
    (h3.2.1 k k.isLt).2.2.trans (Spec.MLDSA.gsLayerFn_mod 4 _ _ hm2 k)
  have hm4 : ∀ k : Fin 256, (getArr g4 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.gsLayerFn 8 (Spec.MLDSA.gsLayerFn 4 (Spec.MLDSA.gsLayerFn 2 (Spec.MLDSA.gsLayerFn 1 fn0))) k % Spec.MLDSA.qInt := fun k =>
    (h4.2.1 k k.isLt).2.2.trans (Spec.MLDSA.gsLayerFn_mod 8 _ _ hm3 k)
  have hm5 : ∀ k : Fin 256, (getArr g5 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.gsLayerFn 16 (Spec.MLDSA.gsLayerFn 8 (Spec.MLDSA.gsLayerFn 4 (Spec.MLDSA.gsLayerFn 2 (Spec.MLDSA.gsLayerFn 1 fn0)))) k % Spec.MLDSA.qInt := fun k =>
    (h5.2.1 k k.isLt).2.2.trans (Spec.MLDSA.gsLayerFn_mod 16 _ _ hm4 k)
  have hm6 : ∀ k : Fin 256, (getArr g6 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.gsLayerFn 32 (Spec.MLDSA.gsLayerFn 16 (Spec.MLDSA.gsLayerFn 8 (Spec.MLDSA.gsLayerFn 4 (Spec.MLDSA.gsLayerFn 2 (Spec.MLDSA.gsLayerFn 1 fn0))))) k % Spec.MLDSA.qInt := fun k =>
    (h6.2.1 k k.isLt).2.2.trans (Spec.MLDSA.gsLayerFn_mod 32 _ _ hm5 k)
  have hm7 : ∀ k : Fin 256, (getArr g7 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.gsLayerFn 64 (Spec.MLDSA.gsLayerFn 32 (Spec.MLDSA.gsLayerFn 16 (Spec.MLDSA.gsLayerFn 8 (Spec.MLDSA.gsLayerFn 4 (Spec.MLDSA.gsLayerFn 2 (Spec.MLDSA.gsLayerFn 1 fn0)))))) k % Spec.MLDSA.qInt := fun k =>
    (h7.2.1 k k.isLt).2.2.trans (Spec.MLDSA.gsLayerFn_mod 64 _ _ hm6 k)
  have hm8 : ∀ k : Fin 256, (getArr g8 (k.val : Int)).toInt % Spec.MLDSA.qInt =
      Spec.MLDSA.gsLayerFn 128 (Spec.MLDSA.gsLayerFn 64 (Spec.MLDSA.gsLayerFn 32 (Spec.MLDSA.gsLayerFn 16 (Spec.MLDSA.gsLayerFn 8 (Spec.MLDSA.gsLayerFn 4 (Spec.MLDSA.gsLayerFn 2 (Spec.MLDSA.gsLayerFn 1 fn0))))))) k % Spec.MLDSA.qInt := fun k =>
    (h8.2 k).2.2.trans (Spec.MLDSA.gsLayerFn_mod 128 _ _ hm7 k)
  have hsc := mldsa_intt_scale_loop g8 h8.1 (fun k => ⟨(h8.2 k).1, (h8.2 k).2.1⟩) 256 (Nat.le_refl 256)
  refine ⟨hsc.1, ?_⟩
  intro k
  have hk := hsc.2.1 k.val k.isLt
  refine ⟨hk.1, hk.2.1, ?_⟩
  change (getArr (forRange (0 : Int) ((256 : Nat) : Int) g8 _) (k.val : Int)).toInt % Spec.MLDSA.qInt = _
  rw [hk.2.2]
  unfold Spec.MLDSA.intt256Fn
  let gs8 := Spec.MLDSA.gsLayerFn 128 (Spec.MLDSA.gsLayerFn 64 (Spec.MLDSA.gsLayerFn 32 (Spec.MLDSA.gsLayerFn 16 (Spec.MLDSA.gsLayerFn 8 (Spec.MLDSA.gsLayerFn 4 (Spec.MLDSA.gsLayerFn 2 (Spec.MLDSA.gsLayerFn 1 fn0))))))) k
  calc ((getArr g8 (k.val : Int)).toInt * 8347681 * 4294967296) % Spec.MLDSA.qInt
    _ = (((getArr g8 (k.val : Int)).toInt * 8347681) % Spec.MLDSA.qInt * (4294967296 % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by rw [Int.mul_emod]
    _ = (((getArr g8 (k.val : Int)).toInt % Spec.MLDSA.qInt * (8347681 % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt * (4294967296 % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by
        rw [Int.mul_emod (getArr g8 (k.val : Int)).toInt 8347681]
    _ = ((gs8 % Spec.MLDSA.qInt * (8347681 % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt * (4294967296 % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by rw [hm8 k]
    _ = ((gs8 * 8347681) % Spec.MLDSA.qInt * (4294967296 % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by rw [← Int.mul_emod gs8 8347681]
    _ = (((gs8 * 8347681) % Spec.MLDSA.qInt % Spec.MLDSA.qInt) * (4294967296 % Spec.MLDSA.qInt)) % Spec.MLDSA.qInt := by rw [Int.emod_emod]
    _ = ((gs8 * 8347681) % Spec.MLDSA.qInt * 4294967296) % Spec.MLDSA.qInt := by rw [← Int.mul_emod]

#print axioms kernels_mldsa_intt_refines

private theorem mldsa_pointwiseMontAccum_loop (dst a b : Array Int32) (hd : dst.size = 256)
    (hdB : ∀ k : Fin 256, -100000000 ≤ (getArr dst (k.val : Int)).toInt ∧ (getArr dst (k.val : Int)).toInt ≤ 100000000)
    (haB : ∀ k : Fin 256, -75423744 ≤ (getArr a (k.val : Int)).toInt ∧ (getArr a (k.val : Int)).toInt ≤ 75423744)
    (hbB : ∀ k : Fin 256, -75423744 ≤ (getArr b (k.val : Int)).toInt ∧ (getArr b (k.val : Int)).toInt ≤ 75423744) :
    ∀ (n : Nat), n ≤ 256 →
      let r := forRange (0 : Int) (n : Int) dst (fun i cur =>
        setArr cur i ((getArr cur i) + Spec.GoModel.Kernels.MLDSAMontgomeryReduce ((i64 (i32ToInt (getArr a i))) * (i64 (i32ToInt (getArr b i))))))
      r.size = 256 ∧
      (∀ i : Nat, i < n →
        -108380416 ≤ (getArr r (i : Int)).toInt ∧ (getArr r (i : Int)).toInt ≤ 108380416 ∧
        (getArr r (i : Int)).toInt % Spec.MLDSA.qInt =
          ((getArr dst (i : Int)).toInt +
            ((getArr a (i : Int)).toInt * (getArr b (i : Int)).toInt) * 8265825) % Spec.MLDSA.qInt) ∧
      (∀ i : Nat, n ≤ i → i < 256 → getArr r (i : Int) = getArr dst (i : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hi => by omega, fun _ _ _ => rfl⟩
  | n + 1, hn => by
    have ih := mldsa_pointwiseMontAccum_loop dst a b hd hdB haB hbB n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) dst (fun i cur =>
      setArr cur i ((getArr cur i) + Spec.GoModel.Kernels.MLDSAMontgomeryReduce ((i64 (i32ToInt (getArr a i))) * (i64 (i32ToInt (getArr b i))))))
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [getArr_setArr_same prev i _ (by rw [ih.1]; omega), ih.2.2 i (Nat.le_refl i) (by omega)]
        have ha := haB ⟨i, by omega⟩
        have hb := hbB ⟨i, by omega⟩
        have hdv := hdB ⟨i, by omega⟩
        dsimp only at ha hb hdv
        have ha64 := i64_of_i32_toInt (getArr a (i : Int))
        have hb64 := i64_of_i32_toInt (getArr b (i : Int))
        have hpb := int_mul_abs_bound (getArr a (i : Int)).toInt (getArr b (i : Int)).toInt 75423744 75423744 ha hb
        have hprod : (i64 (i32ToInt (getArr a (i : Int))) * i64 (i32ToInt (getArr b (i : Int)))).toInt =
            (getArr a (i : Int)).toInt * (getArr b (i : Int)).toInt := by
          rw [int64_mul_toInt _ _ (by rw [ha64, hb64]; omega) (by rw [ha64, hb64]; omega), ha64, hb64]
        have halg := kernels_mldsa_montgomeryReduce_algebraic _ (by rw [hprod]; omega) (by rw [hprod]; omega)
        dsimp only at halg
        have hadd := int32_add_toInt (getArr dst (i : Int))
          (Spec.GoModel.Kernels.MLDSAMontgomeryReduce (i64 (i32ToInt (getArr a (i : Int))) * i64 (i32ToInt (getArr b (i : Int)))))
          (by omega) (by omega)
        refine ⟨by rw [hadd]; omega, by rw [hadd]; omega, ?_⟩
        have hmod := halg.2.2; rw [hprod] at hmod
        have hcan := mldsa_mont_cancel _ _ hmod
        rw [hadd, Int.add_emod, hcan, ← Int.add_emod]
      · rw [getArr_setArr_ne prev n i _ (by omega)]
        exact ih.2.1 i (by omega)
    · intro i hi1 hi2
      rw [getArr_setArr_ne prev n i _ (by omega)]
      exact ih.2.2 i (by omega) hi2

theorem kernels_mldsa_pointwiseMontAccum_refines (dst a b : Array Int32) (hd : dst.size = 256)
    (hdB : ∀ k : Fin 256, -100000000 ≤ (getArr dst (k.val : Int)).toInt ∧ (getArr dst (k.val : Int)).toInt ≤ 100000000)
    (haB : ∀ k : Fin 256, -75423744 ≤ (getArr a (k.val : Int)).toInt ∧ (getArr a (k.val : Int)).toInt ≤ 75423744)
    (hbB : ∀ k : Fin 256, -75423744 ≤ (getArr b (k.val : Int)).toInt ∧ (getArr b (k.val : Int)).toInt ≤ 75423744) :
    let r := Spec.GoModel.Kernels.MLDSAPointwiseMontAccum dst a b
    let av : Vector Int 256 := Vector.ofFn fun i => (getArr a (i.val : Int)).toInt
    let bv : Vector Int 256 := Vector.ofFn fun i => (getArr b (i.val : Int)).toInt
    r.size = 256 ∧
    ∀ k : Fin 256,
      -108380416 ≤ (getArr r (k.val : Int)).toInt ∧ (getArr r (k.val : Int)).toInt ≤ 108380416 ∧
      (getArr r (k.val : Int)).toInt % Spec.MLDSA.qInt =
        ((getArr dst (k.val : Int)).toInt + ((Spec.MLDSA.pointwiseMul av bv).get k) * 8265825) % Spec.MLDSA.qInt := by
  unfold Spec.GoModel.Kernels.MLDSAPointwiseMontAccum Spec.GoModel.Kernels.mldsaPointwiseMontAccumArch
    Spec.GoModel.Kernels.mldsaPointwiseMontAccumPureGo
  dsimp only
  have h := mldsa_pointwiseMontAccum_loop dst a b hd hdB haB hbB 256 (Nat.le_refl 256)
  refine ⟨h.1, ?_⟩
  intro k
  have hk := h.2.1 k.val k.isLt
  refine ⟨hk.1, hk.2.1, ?_⟩
  change (getArr (forRange (0 : Int) ((256 : Nat) : Int) dst _) (k.val : Int)).toInt % Spec.MLDSA.qInt = _
  rw [hk.2.2]
  unfold Spec.MLDSA.pointwiseMul
  change _ = ((getArr dst (k.val : Int)).toInt +
    ((Vector.ofFn (fun idx => ((Vector.ofFn (fun i => (getArr a (i.val : Int)).toInt))[idx.val] *
      (Vector.ofFn (fun i => (getArr b (i.val : Int)).toInt))[idx.val]) % Spec.MLDSA.qInt))[k.val]) * 8265825) % Spec.MLDSA.qInt
  rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
  rw [Int.add_emod _ (_ % _ * 8265825), Int.mul_emod (_ % _) 8265825, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]

#print axioms kernels_mldsa_pointwiseMontAccum_refines

-- =============================================================================
-- 4. Spec.GoModel.MLKEM Refinement (vs Spec.Scalar and Spec.MLKEM)
-- =============================================================================

private theorem sLen_eq_coe {α : Type} (s : GoSlice α) : sLen s = (s.len : Int) := rfl
private theorem mkArr_size {α : Type} (n : Nat) (v : α) : (mkArr n v).size = n := Array.size_mkArray n v
private theorem uint8_toNat_eq_bv (x : UInt8) : x.toNat = x.toBitVec.toNat := rfl
private theorem u8_sub_toBitVec (a b : UInt8) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem u32_mul_toBitVec (a b : UInt32) : (a * b).toBitVec = a.toBitVec * b.toBitVec := rfl

private theorem getArr_setArr_same_int {α : Type} [Inhabited α] (a : Array α) (i : Int) (v : α)
    (h0 : 0 ≤ i) (hi : i.toNat < a.size) : getArr (setArr a i v) i = v := by
  have h : i = (i.toNat : Int) := by omega
  rw [h]; exact getArr_setArr_same a i.toNat v hi

private theorem getArr_setArr_ne_int {α : Type} [Inhabited α] (a : Array α) (i j : Int) (v : α)
    (h0i : 0 ≤ i) (h0j : 0 ≤ j) (hne : i ≠ j) : getArr (setArr a i v) j = getArr a j := by
  have hi : i = (i.toNat : Int) := by omega
  have hj : j = (j.toNat : Int) := by omega
  rw [hi, hj]; exact getArr_setArr_ne a i.toNat j.toNat v (by omega)

private theorem list_getD_eq_getElem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem beq_int_ofNat_eq (a b : Nat) : (((a : Int) == (b : Int)) = (a == b)) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne (by omega), beq_false_of_ne h]

private theorem decide_le_ofNat (a b : Nat) : decide ((a : Int) ≤ (b : Int)) = decide (a ≤ b) := by
  by_cases h : a ≤ b <;> simp [h]

private theorem remU16_256_toBitVec (x : UInt16) :
    (remU16 x 256).toBitVec = x.toBitVec &&& 255#16 := by
  unfold remU16
  rw [if_neg (by decide)]
  change x.toBitVec % 256#16 = x.toBitVec &&& 255#16
  bv_decide

private theorem divU16_256_toBitVec (x : UInt16) :
    (divU16 x 256).toBitVec = x.toBitVec >>> 8 := by
  unfold divU16
  rw [if_neg (by decide)]
  change x.toBitVec / 256#16 = x.toBitVec >>> 8
  bv_decide

private theorem remU32_65536_toBitVec (x : UInt32) :
    (remU32 x 65536).toBitVec = x.toBitVec &&& 65535#32 := by
  unfold remU32
  rw [if_neg (by decide)]
  change x.toBitVec % 65536#32 = x.toBitVec &&& 65535#32
  bv_decide

private theorem divU32_65536_toBitVec (x : UInt32) :
    (divU32 x 65536).toBitVec = x.toBitVec >>> 16 := by
  unfold divU32
  rw [if_neg (by decide)]
  change x.toBitVec / 65536#32 = x.toBitVec >>> 16
  bv_decide

private theorem sGet_subSlice {α : Type} [Inhabited α] (s : GoSlice α) (lo hi k : Int)
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ sLen s) (hk0 : 0 ≤ k) (hkl : k < hi - lo) :
    sGet (subSlice s lo hi) k = sGet s (lo + k) := by
  rw [sLen_eq_coe] at hhi
  unfold sGet subSlice
  have h1 : ¬ (k < 0) := by omega
  have h2 : ¬ (lo + k < 0) := by omega
  have h3 : k.toNat < hi.toNat - lo.toNat := by omega
  have h4 : (lo + k).toNat < s.len := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  congr 1; omega

private theorem mlkem_sliceRange_eq (b : GoSlice UInt8) (lo hi : Int)
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ sLen b) :
    Spec.GoModel.MLKEM.sliceRange b lo hi = subSlice b lo hi := by
  unfold Spec.GoModel.MLKEM.sliceRange
  have h1 : decide (lo < 0) = false := decide_eq_false (by omega)
  have h2 : decide (hi < lo) = false := decide_eq_false (by omega)
  have h3 : decide (sLen b < hi) = false := decide_eq_false (by omega)
  simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem forRange_copySlice (dst src : GoSlice UInt8) (base n : Nat)
    (hb : ((base + n : Nat) : Int) ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (m : Nat), m ≤ n →
      let r := forRange (0 : Int) (m : Int) dst (fun k s => sSet s ((base : Int) + k) (sGet src k))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      (∀ j : Nat, j < m → sGet r ((base + j : Nat) : Int) = sGet src (j : Int)) ∧
      (∀ j : Int, (j < (base : Int) ∨ ((base + m : Nat) : Int) ≤ j) → sGet r j = sGet dst j)
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hj => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := forRange_copySlice dst src base n hb hd m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) dst _ (by omega)]
    let prev := forRange (0 : Int) (m : Int) dst (fun k s => sSet s ((base : Int) + k) (sGet src k))
    have hsum : (base : Int) + (m : Int) = ((base + m : Nat) : Int) := by omega
    rw [hsum]
    rw [sLen_eq_coe] at hb
    refine ⟨by rw [sSet_len, ih.1], by rw [sSet_off, ih.2.1], by rw [sSet_data_size, ih.2.2.1], ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        exact sGet_sSet_same prev ((base + j : Nat) : Int) _ (by omega)
          (by rw [sLen_eq_coe, ih.1]; omega)
          (by rw [ih.2.1, ih.2.2.1]; omega)
      · rw [sGet_sSet_other prev ((base + m : Nat) : Int) ((base + j : Nat) : Int) _ (by omega)]
        exact ih.2.2.2.1 j (by omega)
    · intro j hj
      rw [sGet_sSet_other prev ((base + m : Nat) : Int) j _ (by omega)]
      exact ih.2.2.2.2 j (by omega)

private theorem arrCopy_size {α : Type} [Inhabited α] (dst src : Array α) (dstOff srcOff count : Nat) :
    (arrCopy dst src dstOff srcOff count).size = dst.size := by
  unfold arrCopy; dsimp only
  generalize min count (min (dst.size - dstOff) (src.size - srcOff)) = n
  generalize (0 : Nat) = k
  induction n generalizing dst k with
  | zero => rfl
  | succ m ih =>
    have hstep := ih (dst.setIfInBounds (dstOff + k) (src.getD (srcOff + k) default)) (k + 1)
    rw [Array.size_setIfInBounds] at hstep
    exact hstep

private theorem arrCopy_getD {α : Type} [Inhabited α] (dst src : Array α) (dstOff srcOff count : Nat)
    (hn : count ≤ dst.size - dstOff) (hs : count ≤ src.size - srcOff) (j : Nat) (hj : j < count) :
    (arrCopy dst src dstOff srcOff count).getD (dstOff + j) default = src.getD (srcOff + j) default := by
  suffices h : (arrCopy dst src dstOff srcOff count).getD (dstOff + j) default =
      if 0 ≤ j ∧ j < 0 + count then src.getD (srcOff + j) default else dst.getD (dstOff + j) default by
    rw [h, if_pos ⟨Nat.zero_le j, by omega⟩]
  unfold arrCopy; dsimp only
  have hmin : min count (min (dst.size - dstOff) (src.size - srcOff)) = count := by omega
  rw [hmin]
  have hbound : 0 + count ≤ dst.size - dstOff := by omega
  clear hmin hn hs hj
  generalize (0 : Nat) = k at hbound ⊢
  induction count generalizing dst k with
  | zero =>
    have hnot : ¬ (k ≤ j ∧ j < k + 0) := by omega
    rw [if_neg hnot]; rfl
  | succ m ih =>
    have hstep := ih (dst.setIfInBounds (dstOff + k) (src.getD (srcOff + k) default)) (k + 1)
      (by rw [Array.size_setIfInBounds]; omega)
    by_cases hjk : j = k
    · subst hjk
      have h1 : ¬ (j + 1 ≤ j ∧ j < j + 1 + m) := by omega
      have h2 : j ≤ j ∧ j < j + (m + 1) := by omega
      rw [if_neg h1, getD_setIfInBounds_self _ _ _ _ (by omega)] at hstep
      rw [if_pos h2]; exact hstep
    · by_cases hlt : k ≤ j ∧ j < k + (m + 1)
      · have h1 : k + 1 ≤ j ∧ j < k + 1 + m := by omega
        rw [if_pos h1] at hstep; rw [if_pos hlt]; exact hstep
      · have h1 : ¬ (k + 1 ≤ j ∧ j < k + 1 + m) := by omega
        rw [if_neg h1, getD_setIfInBounds_ne _ _ _ _ _ (by omega)] at hstep
        rw [if_neg hlt]; exact hstep

private theorem u8_not_toBitVec (x : UInt8) : (~~~x).toBitVec = ~~~x.toBitVec := rfl

private theorem extractBitU32_bv (b j : UInt8) (hj : BitVec.ult j.toBitVec 8#8 = true) :
    (Spec.GoModel.MLKEM.extractBitU32 b j).toBitVec = (b.toBitVec >>> j.toBitVec) &&& 1#8 := by
  unfold Spec.GoModel.MLKEM.extractBitU32 bitNotU8
  dsimp only
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, u8_sub_toBitVec, u8_not_toBitVec,
    shrU8_toBitVec _ 1 (by decide), shrU8_toBitVec _ 2 (by decide), shrU8_toBitVec _ 4 (by decide),
    show (0 : UInt8).toBitVec = 0#8 from rfl, show (1 : UInt8).toBitVec = 1#8 from rfl]
  bv_decide

theorem mlkem_constants_and_extractBit_refines (b : UInt8) (j : UInt64) :
    Spec.GoModel.MLKEM.maxK = 4 ∧
    (Spec.GoModel.MLKEM.extractBit b j).toBitVec = (b.toBitVec >>> (j.toNat % 8)) &&& 1#8 ∧
    (Spec.GoModel.MLKEM.extractBit b j).toNat < 2 ∧
    (Spec.GoModel.Kernels.Decompress1 (Spec.GoModel.MLKEM.extractBit b j)).toBitVec =
      Spec.decompress1Reference ((b.toBitVec >>> (j.toNat % 8)) &&& 1#8) := by
  have hmax : Spec.GoModel.MLKEM.maxK = 4 := by
    unfold Spec.GoModel.MLKEM.maxK; omega
  have hrem : (u64ToU8 (remU64 j 8)).toNat = j.toNat % 8 := by
    rw [uint8_toNat_eq_bv, u64ToU8_toBitVec]
    unfold remU64
    rw [if_neg (by decide)]
    change ((j.toBitVec % 8#64).truncate 8).toNat = j.toNat % 8
    rw [BitVec.toNat_setWidth, BitVec.toNat_umod]
    change (j.toNat % 8) % 256 = j.toNat % 8
    omega
  have hult : BitVec.ult (u64ToU8 (remU64 j 8)).toBitVec 8#8 = true := by
    rw [bv8_ult_iff, ← uint8_toNat_eq_bv, hrem]
    change j.toNat % 8 < 8
    omega
  have hex : (Spec.GoModel.MLKEM.extractBit b j).toBitVec = (b.toBitVec >>> (j.toNat % 8)) &&& 1#8 := by
    unfold Spec.GoModel.MLKEM.extractBit
    dsimp only
    rw [extractBitU32_bv b _ hult]
    change (b.toBitVec >>> (u64ToU8 (remU64 j 8)).toNat) &&& 1#8 = _
    rw [hrem]
  have hlt2 : (Spec.GoModel.MLKEM.extractBit b j).toNat < 2 := by
    have h2 : (2 : Nat) = (2#8).toNat := rfl
    rw [uint8_toNat_eq_bv, h2, ← bv8_ult_iff, hex]
    have h1 : ∀ x : BitVec 8, BitVec.ult (x &&& 1#8) 2#8 = true := by intro x; bv_decide
    exact h1 _
  have hdec := (kernels_mlkem_compress_decompress_1_refines 0 (Spec.GoModel.MLKEM.extractBit b j) (by decide) hlt2).2.2.2
  rw [hex] at hdec
  exact ⟨hmax, hex, hlt2, hdec⟩

#print axioms mlkem_constants_and_extractBit_refines

private theorem compress1_canon_decompress1_bv (bit : BitVec 8) (hb : BitVec.ult bit 2#8 = true) :
    Spec.compress1 (Spec.mlkemCanonicalize (Spec.decompress1 bit)) = bit := by
  unfold Spec.compress1 Spec.mlkemCanonicalize Spec.decompress1
  bv_decide

private theorem mlkem_decodeMsg_inner (dst : Array Int16) (hd : dst.size = 256) (i : Nat) (hi : i < 32) (b : UInt8) :
    ∀ (m : Nat), m ≤ 8 →
      let r := forRange (0 : Int) (m : Int) dst (fun j d =>
        setArr d (((8 : Int) * (i : Int)) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress1 (Spec.GoModel.MLKEM.extractBit b (u64 j)))))
      r.size = 256 ∧
      (∀ j : Nat, j < m →
        (getArr r ((8 * i + j : Nat) : Int)).toBitVec = Spec.decompress1Reference ((b.toBitVec >>> j) &&& 1#8)) ∧
      (∀ k : Nat, (k < 8 * i ∨ 8 * i + m ≤ k) → getArr r (k : Int) = getArr dst (k : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hj => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mlkem_decodeMsg_inner dst hd i hi b m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) dst _ (by omega)]
    let prev := forRange (0 : Int) (m : Int) dst (fun j d =>
      setArr d (((8 : Int) * (i : Int)) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress1 (Spec.GoModel.MLKEM.extractBit b (u64 j)))))
    have hidx : (8 : Int) * (i : Int) + (m : Int) = ((8 * i + m : Nat) : Int) := by omega
    rw [hidx]
    have hu64 : (u64 (m : Int)).toNat = m := by
      change (BitVec.ofInt 64 (m : Int)).toNat = m
      rw [BitVec.toNat_ofInt]
      change ((m : Int) % (2 ^ 64 : Nat)).toNat = m
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm
        rw [getArr_setArr_same prev (8 * i + j) _ (by rw [ih.1]; omega)]
        have hdec := (mlkem_constants_and_extractBit_refines b (u64 (j : Int))).2.2.2
        rw [hu64, Nat.mod_eq_of_lt (by omega)] at hdec
        exact hdec
      · rw [getArr_setArr_ne prev (8 * i + m) (8 * i + j) _ (by omega)]
        exact ih.2.1 j (by omega)
    · intro k hk
      rw [getArr_setArr_ne prev (8 * i + m) k _ (by omega)]
      exact ih.2.2 k (by omega)

private theorem mlkem_decodeMsg_outer (dst : Array Int16) (m : Array UInt8) (hd : dst.size = 256) :
    ∀ (n : Nat), n ≤ 32 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let b := getArr m i
        forRange (0 : Int) (8 : Int) d (fun j d =>
          setArr d (((8 : Int) * i) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress1 (Spec.GoModel.MLKEM.extractBit b (u64 j))))))
      r.size = 256 ∧
      (∀ i j : Nat, i < n → j < 8 →
        (getArr r ((8 * i + j : Nat) : Int)).toBitVec =
          Spec.decompress1Reference (((getArr m (i : Int)).toBitVec >>> j) &&& 1#8))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ _ hi _ => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_decodeMsg_outer dst m hd n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst (fun i d =>
      let b := getArr m i
      forRange (0 : Int) (8 : Int) d (fun j d =>
        setArr d (((8 : Int) * i) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress1 (Spec.GoModel.MLKEM.extractBit b (u64 j)))))) = prev at ih ⊢
    have hinner := mlkem_decodeMsg_inner prev ih.1 n (by omega) (getArr m (n : Int)) 8 (Nat.le_refl 8)
    dsimp only at hinner
    rw [show ((8 : Nat) : Int) = (8 : Int) from rfl] at hinner
    refine ⟨hinner.1, ?_⟩
    intro i j hi hj
    by_cases hin : i = n
    · subst hin; exact hinner.2.1 j hj
    · rw [hinner.2.2 (8 * i + j) (Or.inl (by omega))]
      exact ih.2 i j (by omega) hj

private theorem mlkem_encodeMsg_inner (p : Array Int16) (i : Nat) (hi : i < 32) :
    ∀ (m : Nat), m ≤ 8 →
      let b := forRange (0 : Int) (m : Int) (0 : UInt8) (fun j b =>
        let bit := Spec.GoModel.Kernels.Compress1 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))
        b ||| shlU8 bit (UInt64.toNat (u64 j)))
      ∀ k : Nat, k < 8 →
        b.toBitVec.getLsbD k =
          (decide (k < m) && (Spec.compress1Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + k : Nat) : Int)).toBitVec)).getLsbD 0)
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 (0 : UInt8) _ (by omega)]
    intro k _; simp
  | m + 1, hm => by
    have ih := mlkem_encodeMsg_inner p i hi m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) (0 : UInt8) _ (by omega)]
    have hidx : (8 : Int) * (i : Int) + (m : Int) = ((8 * i + m : Nat) : Int) := by omega
    have hu64 : UInt64.toNat (u64 (m : Int)) = m := by
      change (BitVec.ofInt 64 (m : Int)).toNat = m
      rw [BitVec.toNat_ofInt]
      change ((m : Int) % (2 ^ 64 : Nat)).toNat = m
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    rw [hidx, hu64]
    have hcan := kernels_mlkem_canonicalize_refines (getArr p ((8 * i + m : Nat) : Int))
    have hcmp := kernels_mlkem_compress_decompress_1_refines
      (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p ((8 * i + m : Nat) : Int))) 0 hcan.2.1 (by decide)
    have hbitEq : (Spec.GoModel.Kernels.Compress1 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p ((8 * i + m : Nat) : Int)))).toBitVec =
        Spec.compress1Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + m : Nat) : Int)).toBitVec) := by
      rw [hcmp.2.1, hcan.1]
    have hbitLt : BitVec.ult (Spec.compress1Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + m : Nat) : Int)).toBitVec)) 2#8 = true := by
      have hc := Spec.compress1_correct (Spec.mlkemCanonicalize (getArr p ((8 * i + m : Nat) : Int)).toBitVec)
        ((bv16_ult_iff _ _).mpr (by rw [← hcan.1]; exact hcan.2.1))
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [← hc.2]; exact hc.1
    intro k hk
    rw [UInt8.toBitVec_or, BitVec.getLsbD_or, shlU8_toBitVec _ m (by omega), hbitEq, ih k hk, BitVec.getLsbD_shiftLeft]
    by_cases hkm : k < m
    · have h1 : k < m + 1 := by omega
      rw [decide_eq_true hkm, decide_eq_true h1, decide_eq_true hk]
      simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    · by_cases hkeq : k = m
      · subst hkeq
        simp only [Nat.lt_irrefl, decide_false, Bool.false_and, decide_eq_true hk,
          Bool.not_false, Bool.true_and, Nat.sub_self, Bool.false_or, Nat.lt_succ_self, decide_true]
      · have hnot : ¬ (k < m + 1) := by omega
        have hgt : 1 ≤ k - m := by omega
        have hzero : (Spec.compress1Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + m : Nat) : Int)).toBitVec)).getLsbD (k - m) = false := by
          have hlt := (bv8_ult_iff _ _).mp hbitLt
          have h2 : (2#8).toNat = 2 := rfl
          rw [h2] at hlt
          have hpow : 2 ≤ 2 ^ (k - m) := by
            have h := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
            simpa using h
          rw [BitVec.getLsbD]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hpow)
        rw [decide_eq_false hkm, decide_eq_false hnot, decide_eq_true hk, hzero]
        rfl

private theorem mlkem_encodeMsg_outer (dst : Array UInt8) (p : Array Int16) (hd : dst.size = 32) :
    ∀ (n : Nat), n ≤ 32 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let b := forRange (0 : Int) (8 : Int) (0 : UInt8) (fun j b =>
          let bit := Spec.GoModel.Kernels.Compress1 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * i) + j)))
          b ||| shlU8 bit (UInt64.toNat (u64 j)))
        setArr d i b)
      r.size = 32 ∧
      (∀ i k : Nat, i < n → k < 8 →
        (getArr r (i : Int)).toBitVec.getLsbD k =
          (Spec.compress1Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + k : Nat) : Int)).toBitVec)).getLsbD 0)
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ _ hi _ => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_encodeMsg_outer dst p hd n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) dst (fun i d =>
      let b := forRange (0 : Int) (8 : Int) (0 : UInt8) (fun j b =>
        let bit := Spec.GoModel.Kernels.Compress1 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * i) + j)))
        b ||| shlU8 bit (UInt64.toNat (u64 j)))
      setArr d i b)
    refine ⟨by rw [size_setArr, ih.1], ?_⟩
    intro i k hi hk
    by_cases hin : i = n
    · subst hin
      rw [getArr_setArr_same prev i _ (by rw [ih.1]; omega)]
      have h8 : (8 : Int) = ((8 : Nat) : Int) := rfl
      rw [h8]
      have hbi := mlkem_encodeMsg_inner p i (by omega) 8 (Nat.le_refl 8) k hk
      simp only [hk, decide_true, Bool.true_and] at hbi
      exact hbi
    · rw [getArr_setArr_ne prev n i _ (by omega)]
      exact ih.2 i k (by omega) hk

theorem mlkem_decodeMsg_encodeMsg_refines (dstPoly : Array Int16) (dstMsg m : Array UInt8)
    (hp : dstPoly.size = 256) (hm : dstMsg.size = 32) :
    let dec := Spec.GoModel.MLKEM.decodeMsg dstPoly m
    let enc := Spec.GoModel.MLKEM.encodeMsg dstMsg dec
    dec.size = 256 ∧ enc.size = 32 ∧
    (∀ i : Fin 32, ∀ j : Fin 8,
      (getArr dec ((8 * i.val + j.val : Nat) : Int)).toBitVec =
        Spec.decompress1Reference (((getArr m (i.val : Int)).toBitVec >>> j.val) &&& 1#8)) ∧
    (∀ i : Fin 32, getArr enc (i.val : Int) = getArr m (i.val : Int)) := by
  unfold Spec.GoModel.MLKEM.decodeMsg Spec.GoModel.MLKEM.encodeMsg
  dsimp only
  have h32 : (32 : Int) = ((32 : Nat) : Int) := rfl
  rw [h32]
  have hdec := mlkem_decodeMsg_outer dstPoly m hp 32 (Nat.le_refl 32)
  dsimp only at hdec
  let dec := forRange (0 : Int) ((32 : Nat) : Int) dstPoly (fun i d =>
    let b := getArr m i
    forRange (0 : Int) (8 : Int) d (fun j d =>
      setArr d (((8 : Int) * i) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress1 (Spec.GoModel.MLKEM.extractBit b (u64 j))))))
  have henc := mlkem_encodeMsg_outer dstMsg dec hm 32 (Nat.le_refl 32)
  dsimp only at henc
  refine ⟨hdec.1, henc.1, fun i j => hdec.2 i.val j.val i.isLt j.isLt, ?_⟩
  intro i
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [henc.2 i.val k i.isLt hk, hdec.2 i.val k i.isLt hk]
  let bit : BitVec 8 := ((getArr m (i.val : Int)).toBitVec >>> k) &&& 1#8
  have hbitLt : BitVec.ult bit 2#8 = true := by
    dsimp only [bit]
    have h1 : ∀ x : BitVec 8, BitVec.ult (x &&& 1#8) 2#8 = true := by intro x; bv_decide
    exact h1 _
  have hd1 := Spec.decompress1_correct bit hbitLt
  simp only [Bool.and_eq_true, beq_iff_eq] at hd1
  rw [← hd1.2]
  have hcanLt : BitVec.ult (Spec.mlkemCanonicalize (Spec.decompress1 bit)) 3329#16 = true := by
    have hc := Spec.mlkemCanonicalize_correct (Spec.decompress1 bit)
    simp only [Bool.and_eq_true] at hc; exact hc.1
  have hc1 := Spec.compress1_correct (Spec.mlkemCanonicalize (Spec.decompress1 bit)) hcanLt
  simp only [Bool.and_eq_true, beq_iff_eq] at hc1
  rw [← hc1.2, compress1_canon_decompress1_bv bit hbitLt]
  dsimp only [bit]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  have h1 : (1#8).getLsbD 0 = true := rfl
  rw [h1, Bool.and_true, Nat.add_zero]

#print axioms mlkem_decodeMsg_encodeMsg_refines

-- ML-KEM d = 4 compression/decompression
private theorem unpack4Pair_bv (b : UInt8) :
    let (c0, c1) := Spec.GoModel.MLKEM.unpack4Pair b
    c0.toBitVec = b.toBitVec &&& 15#8 ∧ c1.toBitVec = b.toBitVec >>> 4 ∧
    c0.toNat < 16 ∧ c1.toNat < 16 := by
  unfold Spec.GoModel.MLKEM.unpack4Pair Spec.GoModel.MLKEM.unpack4PairPacked
  dsimp only
  have h0 : (u16ToU8 (remU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)).toBitVec =
      b.toBitVec &&& 15#8 := by
    rw [u16ToU8_toBitVec, remU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, UInt8.toBitVec_and, shrU8_toBitVec _ 4 (by decide),
      show (15 : UInt8).toBitVec = 15#8 from rfl]
    bv_decide
  have h1 : (u16ToU8 (divU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)).toBitVec =
      b.toBitVec >>> 4 := by
    rw [u16ToU8_toBitVec, divU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, UInt8.toBitVec_and, shrU8_toBitVec _ 4 (by decide),
      show (15 : UInt8).toBitVec = 15#8 from rfl]
    bv_decide
  have hlt0 : (u16ToU8 (remU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)).toNat < 16 := by
    have h16 : (16 : Nat) = (16#8).toNat := rfl
    rw [uint8_toNat_eq_bv, h16, ← bv8_ult_iff, h0]; bv_decide
  have hlt1 : (u16ToU8 (divU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)).toNat < 16 := by
    have h16 : (16 : Nat) = (16#8).toNat := rfl
    rw [uint8_toNat_eq_bv, h16, ← bv8_ult_iff, h1]; bv_decide
  exact ⟨h0, h1, hlt0, hlt1⟩

private theorem pack4_unpack4_bv (c0 c1 : BitVec 8)
    (h0 : BitVec.ult c0 16#8 = true) (h1 : BitVec.ult c1 16#8 = true) :
    ((c0 ||| (c1 <<< 4)) &&& 15#8 = c0) ∧ ((c0 ||| (c1 <<< 4)) >>> 4 = c1) := by
  constructor <;> bv_decide

private theorem mlkem_compressV4_loop (dst : GoSlice UInt8) (p : Array Int16)
    (hlen : 128 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 128 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let c0 := Spec.GoModel.Kernels.Compress4 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (2 * i)))
        let c1 := Spec.GoModel.Kernels.Compress4 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (2 * i + 1)))
        sSet d i (c0 ||| shlU8 c1 4))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        (sGet r (i : Int)).toBitVec =
          Spec.compress4Reference (Spec.mlkemCanonicalize (getArr p ((2 * i : Nat) : Int)).toBitVec) |||
          (Spec.compress4Reference (Spec.mlkemCanonicalize (getArr p ((2 * i + 1 : Nat) : Int)).toBitVec) <<< 4)
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_compressV4_loop dst p hlen hd n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) dst (fun i d =>
      let c0 := Spec.GoModel.Kernels.Compress4 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (2 * i)))
      let c1 := Spec.GoModel.Kernels.Compress4 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (2 * i + 1)))
      sSet d i (c0 ||| shlU8 c1 4))
    refine ⟨by rw [sSet_len, ih.1], by rw [sSet_off, ih.2.1], by rw [sSet_data_size, ih.2.2.1], ?_⟩
    intro i hi
    by_cases hin : i = n
    · subst hin
      rw [sGet_sSet_same prev (i : Int) _ (by omega)
        (by rw [sLen_eq_coe] at hlen ⊢; rw [ih.1]; omega)
        (by rw [sLen_eq_coe] at hlen; rw [ih.2.1, ih.2.2.1]; omega)]
      have hi0 : (2 : Int) * (i : Int) = ((2 * i : Nat) : Int) := by omega
      have hi1 : (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) := by omega
      rw [hi1, hi0, UInt8.toBitVec_or, shlU8_toBitVec _ 4 (by decide)]
      have hc0 := kernels_mlkem_canonicalize_refines (getArr p ((2 * i : Nat) : Int))
      have hc1 := kernels_mlkem_canonicalize_refines (getArr p ((2 * i + 1 : Nat) : Int))
      have hm0 := (kernels_mlkem_compress_decompress_4_refines _ 0 hc0.2.1 (by decide)).2.1
      have hm1 := (kernels_mlkem_compress_decompress_4_refines _ 0 hc1.2.1 (by decide)).2.1
      rw [hm0, hm1, hc0.1, hc1.1]
    · rw [sGet_sSet_other prev (n : Int) (i : Int) _ (by omega)]
      exact ih.2.2.2 i (by omega)

private theorem mlkem_decompressV4_loop (dst : Array Int16) (src : GoSlice UInt8) (hd : dst.size = 256) :
    ∀ (n : Nat), n ≤ 128 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let (c0, c1) := Spec.GoModel.MLKEM.unpack4Pair (sGet src i)
        let d := setArr d (2 * i) (u16ToI16 (Spec.GoModel.Kernels.Decompress4 c0))
        setArr d (2 * i + 1) (u16ToI16 (Spec.GoModel.Kernels.Decompress4 c1)))
      r.size = 256 ∧
      ∀ i : Nat, i < n →
        (getArr r ((2 * i : Nat) : Int)).toBitVec = Spec.decompress4Reference ((sGet src (i : Int)).toBitVec &&& 15#8) ∧
        (getArr r ((2 * i + 1 : Nat) : Int)).toBitVec = Spec.decompress4Reference ((sGet src (i : Int)).toBitVec >>> 4)
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_decompressV4_loop dst src hd n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) dst (fun i d =>
      let (c0, c1) := Spec.GoModel.MLKEM.unpack4Pair (sGet src i)
      let d := setArr d (2 * i) (u16ToI16 (Spec.GoModel.Kernels.Decompress4 c0))
      setArr d (2 * i + 1) (u16ToI16 (Spec.GoModel.Kernels.Decompress4 c1)))
    have hi0 : (2 : Int) * (n : Int) = ((2 * n : Nat) : Int) := by omega
    have hi1 : (2 : Int) * (n : Int) + 1 = ((2 * n + 1 : Nat) : Int) := by omega
    rw [hi1, hi0]
    refine ⟨by rw [size_setArr, size_setArr, ih.1], ?_⟩
    intro i hi
    by_cases hin : i = n
    · subst hin
      rw [getArr_setArr_ne _ (2 * i + 1) (2 * i) _ (by omega),
        getArr_setArr_same prev (2 * i) _ (by rw [ih.1]; omega)]
      rw [getArr_setArr_same _ (2 * i + 1) _ (by rw [size_setArr, ih.1]; omega)]
      have hu := unpack4Pair_bv (sGet src (i : Int))
      dsimp only at hu
      have hd0 := (kernels_mlkem_compress_decompress_4_refines 0 (Spec.GoModel.MLKEM.unpack4Pair (sGet src (i : Int))).1 (by decide) hu.2.2.1).2.2.2
      have hd1 := (kernels_mlkem_compress_decompress_4_refines 0 (Spec.GoModel.MLKEM.unpack4Pair (sGet src (i : Int))).2 (by decide) hu.2.2.2).2.2.2
      rw [hu.1] at hd0; rw [hu.2.1] at hd1
      exact ⟨hd0, hd1⟩
    · rw [getArr_setArr_ne _ (2 * n + 1) (2 * i) _ (by omega), getArr_setArr_ne _ (2 * n) (2 * i) _ (by omega)]
      rw [getArr_setArr_ne _ (2 * n + 1) (2 * i + 1) _ (by omega), getArr_setArr_ne _ (2 * n) (2 * i + 1) _ (by omega)]
      exact ih.2 i (by omega)

theorem mlkem_compress_decompress_v4_refines (dstBuf : GoSlice UInt8) (dstPoly p : Array Int16)
    (hlen : 128 ≤ sLen dstBuf) (hbuf : dstBuf.off + dstBuf.len ≤ dstBuf.data.size) (hd : dstPoly.size = 256) :
    let enc := Spec.GoModel.MLKEM.compressPolyV dstBuf p 4
    let dec := Spec.GoModel.MLKEM.decompressPolyV dstPoly enc 4
    enc.len = dstBuf.len ∧ dec.size = 256 ∧
    ∀ j : Fin 256,
      (getArr dec (j.val : Int)).toBitVec =
        Spec.decompress4Reference (Spec.compress4Reference (Spec.mlkemCanonicalize (getArr p (j.val : Int)).toBitVec)) := by
  unfold Spec.GoModel.MLKEM.compressPolyV Spec.GoModel.MLKEM.decompressPolyV
  have hne5 : ((4 : Int) == 5) = false := by decide
  have hnotLt : decide (sLen dstBuf < 128) = false := decide_eq_false (by omega)
  simp only [hne5, Bool.false_eq_true, ↓reduceIte, hnotLt]
  have henc := mlkem_compressV4_loop dstBuf p hlen hbuf 128 (Nat.le_refl 128)
  dsimp only at henc
  rw [show ((128 : Nat) : Int) = (128 : Int) from rfl] at henc
  generalize hencEq : forRange (0 : Int) (128 : Int) dstBuf (fun i d =>
    let c0 := Spec.GoModel.Kernels.Compress4 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (2 * i)))
    let c1 := Spec.GoModel.Kernels.Compress4 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (2 * i + 1)))
    sSet d i (c0 ||| shlU8 c1 4)) = enc at henc ⊢
  have hnotLtEnc : decide (sLen enc < 128) = false := by
    apply decide_eq_false; rw [sLen_eq_coe] at hlen ⊢; rw [henc.1]; omega
  rw [if_neg (by rw [hnotLtEnc]; decide)]
  have hdec := mlkem_decompressV4_loop dstPoly enc hd 128 (Nat.le_refl 128)
  dsimp only at hdec
  rw [show ((128 : Nat) : Int) = (128 : Int) from rfl] at hdec
  generalize hdecEq : forRange (0 : Int) (128 : Int) dstPoly (fun i d =>
    let p := Spec.GoModel.MLKEM.unpack4Pair (sGet enc i)
    let d := setArr d (2 * i) (u16ToI16 (Spec.GoModel.Kernels.Decompress4 p.1))
    setArr d (2 * i + 1) (u16ToI16 (Spec.GoModel.Kernels.Decompress4 p.2))) = dec at hdec ⊢
  refine ⟨henc.1, hdec.1, ?_⟩
  intro j
  have hi : j.val / 2 < 128 := by omega
  have he := henc.2.2.2 (j.val / 2) hi
  have hde := hdec.2 (j.val / 2) hi
  have hc0Lt : BitVec.ult (Spec.compress4Reference (Spec.mlkemCanonicalize (getArr p ((2 * (j.val / 2) : Nat) : Int)).toBitVec)) 16#8 = true := by
    have hcan := Spec.mlkemCanonicalize_correct (getArr p ((2 * (j.val / 2) : Nat) : Int)).toBitVec
    simp only [Bool.and_eq_true] at hcan
    have hc := Spec.compress4_correct _ hcan.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [← hc.2]; exact hc.1
  have hc1Lt : BitVec.ult (Spec.compress4Reference (Spec.mlkemCanonicalize (getArr p ((2 * (j.val / 2) + 1 : Nat) : Int)).toBitVec)) 16#8 = true := by
    have hcan := Spec.mlkemCanonicalize_correct (getArr p ((2 * (j.val / 2) + 1 : Nat) : Int)).toBitVec
    simp only [Bool.and_eq_true] at hcan
    have hc := Spec.compress4_correct _ hcan.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [← hc.2]; exact hc.1
  have hrt := pack4_unpack4_bv _ _ hc0Lt hc1Lt
  by_cases heven : j.val % 2 = 0
  · have hjeq : 2 * (j.val / 2) = j.val := by omega
    have h0 := hde.1; rw [he, hrt.1, hjeq] at h0; exact h0
  · have hjeq : 2 * (j.val / 2) + 1 = j.val := by omega
    have h1 := hde.2; rw [he, hrt.2, hjeq] at h1; exact h1

#print axioms mlkem_compress_decompress_v4_refines

-- ML-KEM d = 5 compression/decompression
private theorem pack5_unpack5_roundtrip_bv (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8)
    (h0 : BitVec.ult c0 32#8 = true) (h1 : BitVec.ult c1 32#8 = true)
    (h2 : BitVec.ult c2 32#8 = true) (h3 : BitVec.ult c3 32#8 = true)
    (h4 : BitVec.ult c4 32#8 = true) (h5 : BitVec.ult c5 32#8 = true)
    (h6 : BitVec.ult c6 32#8 = true) (h7 : BitVec.ult c7 32#8 = true) :
    let b0 := c0 ||| (c1 <<< 5)
    let b1 := (c1 >>> 3) ||| (c2 <<< 2) ||| (c3 <<< 7)
    let b2 := (c3 >>> 1) ||| (c4 <<< 4)
    let b3 := (c4 >>> 4) ||| (c5 <<< 1) ||| (c6 <<< 6)
    let b4 := (c6 >>> 2) ||| (c7 <<< 3)
    (b0 &&& 31#8 = c0) ∧
    ((((b0.zeroExtend 16 >>> 5) ||| (b1.zeroExtend 16 <<< 3)) &&& 31#16).truncate 8 = c1) ∧
    ((b1 >>> 2) &&& 31#8 = c2) ∧
    ((((b1.zeroExtend 16 >>> 7) ||| (b2.zeroExtend 16 <<< 1)) &&& 31#16).truncate 8 = c3) ∧
    ((((b2.zeroExtend 16 >>> 4) ||| (b3.zeroExtend 16 <<< 4)) &&& 31#16).truncate 8 = c4) ∧
    ((b3 >>> 1) &&& 31#8 = c5) ∧
    ((((b3.zeroExtend 16 >>> 6) ||| (b4.zeroExtend 16 <<< 2)) &&& 31#16).truncate 8 = c6) ∧
    (b4 >>> 3 = c7) := by
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

private theorem unpack5Block_lanes (c : Array UInt8) (b : GoSlice UInt8) (hc : c.size = 8) (hb : 5 ≤ sLen b) :
    let r := Spec.GoModel.MLKEM.unpack5Block c b
    let b0 := (sGet b 0).toBitVec; let b1 := (sGet b 1).toBitVec; let b2 := (sGet b 2).toBitVec
    let b3 := (sGet b 3).toBitVec; let b4 := (sGet b 4).toBitVec
    r.size = 8 ∧
    (getArr r ((0 : Nat) : Int)).toBitVec = (b0 &&& 31#8) ∧
    (getArr r ((1 : Nat) : Int)).toBitVec = (((b0.zeroExtend 16 >>> 5) ||| (b1.zeroExtend 16 <<< 3)) &&& 31#16).truncate 8 ∧
    (getArr r ((2 : Nat) : Int)).toBitVec = ((b1 >>> 2) &&& 31#8) ∧
    (getArr r ((3 : Nat) : Int)).toBitVec = (((b1.zeroExtend 16 >>> 7) ||| (b2.zeroExtend 16 <<< 1)) &&& 31#16).truncate 8 ∧
    (getArr r ((4 : Nat) : Int)).toBitVec = (((b2.zeroExtend 16 >>> 4) ||| (b3.zeroExtend 16 <<< 4)) &&& 31#16).truncate 8 ∧
    (getArr r ((5 : Nat) : Int)).toBitVec = ((b3 >>> 1) &&& 31#8) ∧
    (getArr r ((6 : Nat) : Int)).toBitVec = (((b3.zeroExtend 16 >>> 6) ||| (b4.zeroExtend 16 <<< 2)) &&& 31#16).truncate 8 ∧
    (getArr r ((7 : Nat) : Int)).toBitVec = (b4 >>> 3) := by
  unfold Spec.GoModel.MLKEM.unpack5Block Spec.GoModel.MLKEM.unpack5Pair0 Spec.GoModel.MLKEM.unpack5Pair1
    Spec.GoModel.MLKEM.unpack5Pair2 Spec.GoModel.MLKEM.unpack5Pair3
  have hnotLt : decide (sLen b < 5) = false := decide_eq_false (by omega)
  simp only [hnotLt, Bool.false_eq_true, ↓reduceIte]
  have hsz : ∀ (a : Array UInt8) (i : Int) (v : UInt8), (setArr a i v).size = a.size := size_setArr
  refine ⟨by simp only [hsz, hc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ((0 : Nat) : Int) = 0 from rfl, getArr_setArr_ne_int _ 7 0 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 0 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 0 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 4 0 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 3 0 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 2 0 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 1 0 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 0 _ (by omega) (by omega)]
    rw [u16ToU8_toBitVec, remU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      u8ToU16_toBitVec, UInt8.toBitVec_and, show (31 : UInt8).toBitVec = 31#8 from rfl]; bv_decide
  · rw [show ((1 : Nat) : Int) = 1 from rfl, getArr_setArr_ne_int _ 7 1 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 1 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 1 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 4 1 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 3 1 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 2 1 _ (by omega) (by omega) (by omega),
      getArr_setArr_same_int _ 1 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u16ToU8_toBitVec, divU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 5 (by decide), shlU16_toBitVec _ 3 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, u8ToU16_toBitVec, UInt8.toBitVec_and,
      show (31 : UInt8).toBitVec = 31#8 from rfl, show (31 : UInt16).toBitVec = 31#16 from rfl]; bv_decide
  · rw [show ((2 : Nat) : Int) = 2 from rfl, getArr_setArr_ne_int _ 7 2 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 2 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 2 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 4 2 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 3 2 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 2 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u16ToU8_toBitVec, remU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      u8ToU16_toBitVec, UInt8.toBitVec_and, shrU8_toBitVec _ 2 (by decide), show (31 : UInt8).toBitVec = 31#8 from rfl]; bv_decide
  · rw [show ((3 : Nat) : Int) = 3 from rfl, getArr_setArr_ne_int _ 7 3 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 3 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 3 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 4 3 _ (by omega) (by omega) (by omega),
      getArr_setArr_same_int _ 3 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u16ToU8_toBitVec, divU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 7 (by decide), shlU16_toBitVec _ 1 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, u8ToU16_toBitVec, UInt8.toBitVec_and, shrU8_toBitVec _ 2 (by decide),
      show (31 : UInt8).toBitVec = 31#8 from rfl, show (31 : UInt16).toBitVec = 31#16 from rfl]; bv_decide
  · rw [show ((4 : Nat) : Int) = 4 from rfl, getArr_setArr_ne_int _ 7 4 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 4 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 4 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 4 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u16ToU8_toBitVec, remU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 4 (by decide), shlU16_toBitVec _ 4 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, show (31 : UInt16).toBitVec = 31#16 from rfl]; bv_decide
  · rw [show ((5 : Nat) : Int) = 5 from rfl, getArr_setArr_ne_int _ 7 5 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 5 _ (by omega) (by omega) (by omega),
      getArr_setArr_same_int _ 5 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u16ToU8_toBitVec, divU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 4 (by decide), shlU16_toBitVec _ 4 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, u8ToU16_toBitVec, UInt8.toBitVec_and, shrU8_toBitVec _ 1 (by decide),
      show (31 : UInt8).toBitVec = 31#8 from rfl, show (31 : UInt16).toBitVec = 31#16 from rfl]; bv_decide
  · rw [show ((6 : Nat) : Int) = 6 from rfl, getArr_setArr_ne_int _ 7 6 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 6 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u16ToU8_toBitVec, remU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 6 (by decide), shlU16_toBitVec _ 2 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, show (31 : UInt16).toBitVec = 31#16 from rfl]; bv_decide
  · rw [show ((7 : Nat) : Int) = 7 from rfl, getArr_setArr_same_int _ 7 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u16ToU8_toBitVec, divU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 6 (by decide), shlU16_toBitVec _ 2 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, u8ToU16_toBitVec, shrU8_toBitVec _ 3 (by decide),
      show (31 : UInt16).toBitVec = 31#16 from rfl]; bv_decide

private theorem forRange_fill8 {α : Type} [Inhabited α] (init : Array α) (hi : init.size = 8) (f : Int → α) :
    ∀ (m : Nat), m ≤ 8 →
      let r := forRange (0 : Int) (m : Int) init (fun j a => setArr a j (f j))
      r.size = 8 ∧ ∀ j : Nat, j < m → getArr r (j : Int) = f (j : Int)
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 init _ (by omega)]
    exact ⟨hi, fun _ hj => by omega⟩
  | m + 1, hm => by
    have ih := forRange_fill8 init hi f m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) init _ (by omega)]
    refine ⟨by rw [size_setArr, ih.1], ?_⟩
    intro j hj
    by_cases hjm : j = m
    · subst hjm; exact getArr_setArr_same _ j _ (by rw [ih.1]; omega)
    · rw [getArr_setArr_ne _ m j _ (by omega)]; exact ih.2 j (by omega)

private theorem forRange_write8_poly (dst : Array Int16) (hd : dst.size = 256) (i : Nat) (hi : i < 32) (f : Int → Int16) :
    ∀ (m : Nat), m ≤ 8 →
      let r := forRange (0 : Int) (m : Int) dst (fun j d => setArr d (((8 : Int) * (i : Int)) + j) (f j))
      r.size = 256 ∧
      (∀ j : Nat, j < m → getArr r ((8 * i + j : Nat) : Int) = f (j : Int)) ∧
      (∀ k : Nat, (k < 8 * i ∨ 8 * i + m ≤ k) → getArr r (k : Int) = getArr dst (k : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hj => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := forRange_write8_poly dst hd i hi f m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) dst _ (by omega)]
    have hidx : (8 : Int) * (i : Int) + (m : Int) = ((8 * i + m : Nat) : Int) := by omega
    rw [hidx]
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm; exact getArr_setArr_same _ (8 * i + j) _ (by rw [ih.1]; omega)
      · rw [getArr_setArr_ne _ (8 * i + m) (8 * i + j) _ (by omega)]; exact ih.2.1 j (by omega)
    · intro k hk
      rw [getArr_setArr_ne _ (8 * i + m) k _ (by omega)]; exact ih.2.2 k (by omega)

private theorem mlkem_compressV5_loop (dst : GoSlice UInt8) (p : Array Int16)
    (hlen : 160 ≤ sLen dst) (hbuf : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 32 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let c := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * i) + j)))))
        let off := 5 * i
        let d := sSet d off ((getArr c 0) ||| shlU8 (getArr c 1) 5)
        let d := sSet d (off + 1) (((shrU8 (getArr c 1) 3) ||| shlU8 (getArr c 2) 2) ||| shlU8 (getArr c 3) 7)
        let d := sSet d (off + 2) ((shrU8 (getArr c 3) 1) ||| shlU8 (getArr c 4) 4)
        let d := sSet d (off + 3) (((shrU8 (getArr c 4) 4) ||| shlU8 (getArr c 5) 1) ||| shlU8 (getArr c 6) 6)
        sSet d (off + 4) ((shrU8 (getArr c 6) 2) ||| shlU8 (getArr c 7) 3))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        let cf := fun j : Nat => Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + j : Nat) : Int)).toBitVec)
        (sGet r ((5 * i : Nat) : Int)).toBitVec = (cf 0 ||| (cf 1 <<< 5)) ∧
        (sGet r ((5 * i + 1 : Nat) : Int)).toBitVec = ((cf 1 >>> 3) ||| (cf 2 <<< 2) ||| (cf 3 <<< 7)) ∧
        (sGet r ((5 * i + 2 : Nat) : Int)).toBitVec = ((cf 3 >>> 1) ||| (cf 4 <<< 4)) ∧
        (sGet r ((5 * i + 3 : Nat) : Int)).toBitVec = ((cf 4 >>> 4) ||| (cf 5 <<< 1) ||| (cf 6 <<< 6)) ∧
        (sGet r ((5 * i + 4 : Nat) : Int)).toBitVec = ((cf 6 >>> 2) ||| (cf 7 <<< 3))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_compressV5_loop dst p hlen hbuf n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst (fun i d =>
      let c := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
        setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * i) + j)))))
      let off := 5 * i
      let d := sSet d off ((getArr c 0) ||| shlU8 (getArr c 1) 5)
      let d := sSet d (off + 1) (((shrU8 (getArr c 1) 3) ||| shlU8 (getArr c 2) 2) ||| shlU8 (getArr c 3) 7)
      let d := sSet d (off + 2) ((shrU8 (getArr c 3) 1) ||| shlU8 (getArr c 4) 4)
      let d := sSet d (off + 3) (((shrU8 (getArr c 4) 4) ||| shlU8 (getArr c 5) 1) ||| shlU8 (getArr c 6) 6)
      sSet d (off + 4) ((shrU8 (getArr c 6) 2) ||| shlU8 (getArr c 7) 3)) = prev at ih ⊢
    have ho0 : (5 : Int) * (n : Int) = ((5 * n : Nat) : Int) := by omega
    have ho1 : (5 : Int) * (n : Int) + 1 = ((5 * n + 1 : Nat) : Int) := by omega
    have ho2 : (5 : Int) * (n : Int) + 2 = ((5 * n + 2 : Nat) : Int) := by omega
    have ho3 : (5 : Int) * (n : Int) + 3 = ((5 * n + 3 : Nat) : Int) := by omega
    have ho4 : (5 : Int) * (n : Int) + 4 = ((5 * n + 4 : Nat) : Int) := by omega
    rw [ho4, ho3, ho2, ho1, ho0]
    refine ⟨by simp only [sSet_len, ih.1], by simp only [sSet_off, ih.2.1], by simp only [sSet_data_size, ih.2.2.1], ?_⟩
    intro i hi
    by_cases hin : i = n
    · subst hin
      have hfill := forRange_fill8 (mkArr 8 (0 : UInt8)) (mkArr_size 8 0)
        (fun j => Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))) 8 (Nat.le_refl 8)
      dsimp only at hfill
      have hcf : ∀ j : Nat, j < 8 →
          (getArr (forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
            setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))))) (j : Int)).toBitVec =
          Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + j : Nat) : Int)).toBitVec) := by
        intro j hj
        change (getArr (forRange (0 : Int) ((8 : Nat) : Int) (mkArr 8 (0 : UInt8)) _) (j : Int)).toBitVec = _
        rw [hfill.2 j hj]
        have hidx : (8 : Int) * (i : Int) + (j : Int) = ((8 * i + j : Nat) : Int) := by omega
        rw [hidx]
        have hcan := kernels_mlkem_canonicalize_refines (getArr p ((8 * i + j : Nat) : Int))
        have hcm := (kernels_mlkem_compress_decompress_5_refines _ 0 hcan.2.1 (by decide)).2.1
        rw [hcm, hcan.1]
      have hlenP : 160 ≤ prev.len := by rw [sLen_eq_coe] at hlen; rw [ih.1]; omega
      have hbufP : prev.off + prev.len ≤ prev.data.size := by rw [ih.2.1, ih.1, ih.2.2.1]; exact hbuf
      have hs0 : (getArr (forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))))) (0 : Int)).toBitVec =
          Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + 0 : Nat) : Int)).toBitVec) := hcf 0 (by decide)
      have hs1 : (getArr (forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))))) (1 : Int)).toBitVec =
          Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + 1 : Nat) : Int)).toBitVec) := hcf 1 (by decide)
      have hs2 : (getArr (forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))))) (2 : Int)).toBitVec =
          Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + 2 : Nat) : Int)).toBitVec) := hcf 2 (by decide)
      have hs3 : (getArr (forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))))) (3 : Int)).toBitVec =
          Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + 3 : Nat) : Int)).toBitVec) := hcf 3 (by decide)
      have hs4 : (getArr (forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))))) (4 : Int)).toBitVec =
          Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + 4 : Nat) : Int)).toBitVec) := hcf 4 (by decide)
      have hs5 : (getArr (forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))))) (5 : Int)).toBitVec =
          Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + 5 : Nat) : Int)).toBitVec) := hcf 5 (by decide)
      have hs6 : (getArr (forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))))) (6 : Int)).toBitVec =
          Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + 6 : Nat) : Int)).toBitVec) := hcf 6 (by decide)
      have hs7 : (getArr (forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))))) (7 : Int)).toBitVec =
          Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + 7 : Nat) : Int)).toBitVec) := hcf 7 (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_same prev _ _ (by omega) (by rw [sLen_eq_coe]; omega) (by omega)]
        rw [UInt8.toBitVec_or, shlU8_toBitVec _ 5 (by decide), hs0, hs1]
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
            (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
        rw [UInt8.toBitVec_or, UInt8.toBitVec_or, shrU8_toBitVec _ 3 (by decide),
          shlU8_toBitVec _ 2 (by decide), shlU8_toBitVec _ 7 (by decide), hs1, hs2, hs3]
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
            (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
        rw [UInt8.toBitVec_or, shrU8_toBitVec _ 1 (by decide), shlU8_toBitVec _ 4 (by decide), hs3, hs4]
      · rw [sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
            (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
        rw [UInt8.toBitVec_or, UInt8.toBitVec_or, shrU8_toBitVec _ 4 (by decide),
          shlU8_toBitVec _ 1 (by decide), shlU8_toBitVec _ 6 (by decide), hs4, hs5, hs6]
      · rw [sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
          (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
        rw [UInt8.toBitVec_or, shrU8_toBitVec _ 2 (by decide), shlU8_toBitVec _ 3 (by decide), hs6, hs7]
    · have hih := ih.2.2.2 i (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.1
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.2.1
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.2.2.1
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.2.2.2.1
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.2.2.2.2

private theorem mlkem_decompressV5_loop (dst : Array Int16) (src : GoSlice UInt8)
    (hd : dst.size = 256) (hlen : 160 ≤ sLen src) :
    ∀ (n : Nat), n ≤ 32 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let c := Spec.GoModel.MLKEM.unpack5Block (mkArr 8 (0 : UInt8)) (Spec.GoModel.MLKEM.sliceRange src (5 * i) (5 * i + 5))
        forRange (0 : Int) (8 : Int) d (fun j d =>
          setArr d (((8 : Int) * i) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress5 (getArr c j)))))
      r.size = 256 ∧
      ∀ i j : Nat, i < n → j < 8 →
        let c := Spec.GoModel.MLKEM.unpack5Block (mkArr 8 (0 : UInt8)) (subSlice src ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int))
        (getArr r ((8 * i + j : Nat) : Int)).toBitVec = Spec.decompress5Reference (getArr c (j : Int)).toBitVec
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ _ hi _ => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_decompressV5_loop dst src hd hlen n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst (fun i d =>
      let c := Spec.GoModel.MLKEM.unpack5Block (mkArr 8 (0 : UInt8)) (Spec.GoModel.MLKEM.sliceRange src (5 * i) (5 * i + 5))
      forRange (0 : Int) (8 : Int) d (fun j d =>
        setArr d (((8 : Int) * i) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress5 (getArr c j))))) = prev at ih ⊢
    have ho0 : (5 : Int) * (n : Int) = ((5 * n : Nat) : Int) := by omega
    have ho5 : (5 : Int) * (n : Int) + 5 = ((5 * n + 5 : Nat) : Int) := by omega
    rw [ho5, ho0, mlkem_sliceRange_eq src _ _ (by omega) (by omega) (by omega)]
    let c := Spec.GoModel.MLKEM.unpack5Block (mkArr 8 (0 : UInt8)) (subSlice src ((5 * n : Nat) : Int) ((5 * n + 5 : Nat) : Int))
    have hwr := forRange_write8_poly prev ih.1 n (by omega)
      (fun j => u16ToI16 (Spec.GoModel.Kernels.Decompress5 (getArr c j))) 8 (Nat.le_refl 8)
    dsimp only at hwr
    rw [show ((8 : Nat) : Int) = (8 : Int) from rfl] at hwr
    refine ⟨hwr.1, ?_⟩
    intro i j hi hj
    by_cases hin : i = n
    · subst hin
      rw [hwr.2.1 j hj]
      have hl := unpack5Block_lanes (mkArr 8 (0 : UInt8)) (subSlice src ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int))
        (mkArr_size 8 0) (by rw [sLen_subSlice _ _ _ (by omega) (by omega)]; omega)
      dsimp only at hl
      have hlt32 : (getArr c (j : Int)).toNat < 32 := by
        have h32 : (32 : Nat) = (32#8).toNat := rfl
        rw [uint8_toNat_eq_bv, h32, ← bv8_ult_iff]
        dsimp only [c]
        match j, hj with
        | 0, _ => rw [hl.2.1]; bv_decide
        | 1, _ => rw [hl.2.2.1]; bv_decide
        | 2, _ => rw [hl.2.2.2.1]; bv_decide
        | 3, _ => rw [hl.2.2.2.2.1]; bv_decide
        | 4, _ => rw [hl.2.2.2.2.2.1]; bv_decide
        | 5, _ => rw [hl.2.2.2.2.2.2.1]; bv_decide
        | 6, _ => rw [hl.2.2.2.2.2.2.2.1]; bv_decide
        | 7, _ => rw [hl.2.2.2.2.2.2.2.2]; bv_decide
      exact (kernels_mlkem_compress_decompress_5_refines 0 (getArr c (j : Int)) (by decide) hlt32).2.2.2
    · rw [hwr.2.2 (8 * i + j) (Or.inl (by omega))]
      exact ih.2 i j (by omega) hj

theorem mlkem_compress_decompress_v5_refines (dstBuf : GoSlice UInt8) (dstPoly p : Array Int16)
    (hlen : 160 ≤ sLen dstBuf) (hbuf : dstBuf.off + dstBuf.len ≤ dstBuf.data.size) (hd : dstPoly.size = 256) :
    let enc := Spec.GoModel.MLKEM.compressPolyV dstBuf p 5
    let dec := Spec.GoModel.MLKEM.decompressPolyV dstPoly enc 5
    enc.len = dstBuf.len ∧ dec.size = 256 ∧
    ∀ j : Fin 256,
      (getArr dec (j.val : Int)).toBitVec =
        Spec.decompress5Reference (Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p (j.val : Int)).toBitVec)) := by
  unfold Spec.GoModel.MLKEM.compressPolyV Spec.GoModel.MLKEM.decompressPolyV
    Spec.GoModel.MLKEM.compressPolyV5 Spec.GoModel.MLKEM.decompressPolyV5
  have h5eq : ((5 : Int) == 5) = true := rfl
  have hnotLt : decide (sLen dstBuf < 160) = false := decide_eq_false (by omega)
  simp only [h5eq, ↓reduceIte, hnotLt, Bool.false_eq_true]
  have henc := mlkem_compressV5_loop dstBuf p hlen hbuf 32 (Nat.le_refl 32)
  dsimp only at henc
  rw [show ((32 : Nat) : Int) = (32 : Int) from rfl] at henc
  generalize hencEq : forRange (0 : Int) (32 : Int) dstBuf (fun i d =>
    let c := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j c =>
      setArr c j (Spec.GoModel.Kernels.Compress5 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * i) + j)))))
    let off := 5 * i
    let d := sSet d off ((getArr c 0) ||| shlU8 (getArr c 1) 5)
    let d := sSet d (off + 1) (((shrU8 (getArr c 1) 3) ||| shlU8 (getArr c 2) 2) ||| shlU8 (getArr c 3) 7)
    let d := sSet d (off + 2) ((shrU8 (getArr c 3) 1) ||| shlU8 (getArr c 4) 4)
    let d := sSet d (off + 3) (((shrU8 (getArr c 4) 4) ||| shlU8 (getArr c 5) 1) ||| shlU8 (getArr c 6) 6)
    sSet d (off + 4) ((shrU8 (getArr c 6) 2) ||| shlU8 (getArr c 7) 3)) = enc at henc ⊢
  have hlenEnc : 160 ≤ sLen enc := by rw [sLen_eq_coe] at hlen ⊢; rw [henc.1]; exact hlen
  rw [if_neg (by rw [decide_eq_false (by omega)]; decide)]
  have hdec := mlkem_decompressV5_loop dstPoly enc hd hlenEnc 32 (Nat.le_refl 32)
  dsimp only at hdec
  rw [show ((32 : Nat) : Int) = (32 : Int) from rfl] at hdec
  generalize hdecEq : forRange (0 : Int) (32 : Int) dstPoly (fun i d =>
    let c := Spec.GoModel.MLKEM.unpack5Block (mkArr 8 (0 : UInt8)) (Spec.GoModel.MLKEM.sliceRange enc (5 * i) (5 * i + 5))
    forRange (0 : Int) (8 : Int) d (fun j d =>
      setArr d (((8 : Int) * i) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress5 (getArr c j))))) = dec at hdec ⊢
  refine ⟨henc.1, hdec.1, ?_⟩
  intro j
  let i := j.val / 8
  let r := j.val % 8
  have hi : i < 32 := by omega
  have hr : r < 8 := by omega
  have hjeq : 8 * i + r = j.val := by omega
  have hde := hdec.2 i r hi hr
  rw [hjeq] at hde
  rw [hde]
  have he := henc.2.2.2 i hi
  have hl := unpack5Block_lanes (mkArr 8 (0 : UInt8)) (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int))
    (mkArr_size 8 0) (by rw [sLen_subSlice _ _ _ (by omega) (by omega)]; omega)
  dsimp only at hl
  have hsub : ∀ t : Nat, t < 5 → sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) (t : Int) =
      sGet enc ((5 * i + t : Nat) : Int) := fun t ht =>
    sGet_subSlice _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hb0 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 0 = sGet enc ((5 * i : Nat) : Int) := hsub 0 (by decide)
  have hb1 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 1 = sGet enc ((5 * i + 1 : Nat) : Int) := hsub 1 (by decide)
  have hb2 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 2 = sGet enc ((5 * i + 2 : Nat) : Int) := hsub 2 (by decide)
  have hb3 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 3 = sGet enc ((5 * i + 3 : Nat) : Int) := hsub 3 (by decide)
  have hb4 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 4 = sGet enc ((5 * i + 4 : Nat) : Int) := hsub 4 (by decide)
  have hlt : ∀ t : Nat, t < 8 →
      BitVec.ult (Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + t : Nat) : Int)).toBitVec)) 32#8 = true := by
    intro t _
    have hcan := Spec.mlkemCanonicalize_correct (getArr p ((8 * i + t : Nat) : Int)).toBitVec
    simp only [Bool.and_eq_true] at hcan
    have hc := Spec.compress5_correct _ hcan.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [← hc.2]; exact hc.1
  have hrt := pack5_unpack5_roundtrip_bv _ _ _ _ _ _ _ _
    (hlt 0 (by decide)) (hlt 1 (by decide)) (hlt 2 (by decide)) (hlt 3 (by decide))
    (hlt 4 (by decide)) (hlt 5 (by decide)) (hlt 6 (by decide)) (hlt 7 (by decide))
  dsimp only at hrt
  have hlane : (getArr (Spec.GoModel.MLKEM.unpack5Block (mkArr 8 (0 : UInt8))
      (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int))) (r : Int)).toBitVec =
      Spec.compress5Reference (Spec.mlkemCanonicalize (getArr p (j.val : Int)).toBitVec) := by
    match r, hr, hjeq with
    | 0, _, hjeq => rw [← hjeq, hl.2.1, hb0, he.1]; exact hrt.1
    | 1, _, hjeq => rw [← hjeq, hl.2.2.1, hb0, hb1, he.1, he.2.1]; exact hrt.2.1
    | 2, _, hjeq => rw [← hjeq, hl.2.2.2.1, hb1, he.2.1]; exact hrt.2.2.1
    | 3, _, hjeq => rw [← hjeq, hl.2.2.2.2.1, hb1, hb2, he.2.1, he.2.2.1]; exact hrt.2.2.2.1
    | 4, _, hjeq => rw [← hjeq, hl.2.2.2.2.2.1, hb2, hb3, he.2.2.1, he.2.2.2.1]; exact hrt.2.2.2.2.1
    | 5, _, hjeq => rw [← hjeq, hl.2.2.2.2.2.2.1, hb3, he.2.2.2.1]; exact hrt.2.2.2.2.2.1
    | 6, _, hjeq => rw [← hjeq, hl.2.2.2.2.2.2.2.1, hb3, hb4, he.2.2.2.1, he.2.2.2.2]; exact hrt.2.2.2.2.2.2.1
    | 7, _, hjeq => rw [← hjeq, hl.2.2.2.2.2.2.2.2, hb4, he.2.2.2.2]; exact hrt.2.2.2.2.2.2.2
  rw [hlane]

#print axioms mlkem_compress_decompress_v5_refines

-- ML-KEM d = 10 compression/decompression
private theorem pack10_unpack10_roundtrip_bv (c0 c1 c2 c3 : BitVec 16)
    (h0 : BitVec.ult c0 1024#16 = true) (h1 : BitVec.ult c1 1024#16 = true)
    (h2 : BitVec.ult c2 1024#16 = true) (h3 : BitVec.ult c3 1024#16 = true) :
    let b0 : BitVec 8 := (c0 &&& 255#16).truncate 8
    let b1 : BitVec 8 := (((c0 >>> 8) ||| (c1 <<< 2)) &&& 255#16).truncate 8
    let b2 : BitVec 8 := (((c1 >>> 6) ||| (c2 <<< 4)) &&& 255#16).truncate 8
    let b3 : BitVec 8 := (((c2 >>> 4) ||| (c3 <<< 6)) &&& 255#16).truncate 8
    let b4 : BitVec 8 := ((c3 >>> 2) &&& 255#16).truncate 8
    (((b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& 1023#32).truncate 16 = c0) ∧
    ((((b1.zeroExtend 32 >>> 2) ||| (b2.zeroExtend 32 <<< 6)) &&& 1023#32).truncate 16 = c1) ∧
    ((((b2.zeroExtend 32 >>> 4) ||| (b3.zeroExtend 32 <<< 4)) &&& 1023#32).truncate 16 = c2) ∧
    ((((b3.zeroExtend 32 >>> 6) ||| (b4.zeroExtend 32 <<< 2)) &&& 1023#32).truncate 16 = c3) := by
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

private theorem unpack10Quad_lanes (c : Array UInt16) (src : GoSlice UInt8) (hc : c.size = 4) (hs : 5 ≤ sLen src) :
    let r := Spec.GoModel.MLKEM.unpack10Quad c src
    let b0 := (sGet src 0).toBitVec; let b1 := (sGet src 1).toBitVec; let b2 := (sGet src 2).toBitVec
    let b3 := (sGet src 3).toBitVec; let b4 := (sGet src 4).toBitVec
    r.size = 4 ∧
    (getArr r ((0 : Nat) : Int)).toBitVec = ((b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& 1023#32).truncate 16 ∧
    (getArr r ((1 : Nat) : Int)).toBitVec = (((b1.zeroExtend 32 >>> 2) ||| (b2.zeroExtend 32 <<< 6)) &&& 1023#32).truncate 16 ∧
    (getArr r ((2 : Nat) : Int)).toBitVec = (((b2.zeroExtend 32 >>> 4) ||| (b3.zeroExtend 32 <<< 4)) &&& 1023#32).truncate 16 ∧
    (getArr r ((3 : Nat) : Int)).toBitVec = (((b3.zeroExtend 32 >>> 6) ||| (b4.zeroExtend 32 <<< 2)) &&& 1023#32).truncate 16 := by
  unfold Spec.GoModel.MLKEM.unpack10Quad Spec.GoModel.MLKEM.unpack10PairLo Spec.GoModel.MLKEM.unpack10PairHi
  have hnotLt : decide (sLen src < 5) = false := decide_eq_false (by omega)
  simp only [hnotLt, Bool.false_eq_true, ↓reduceIte]
  have hsz : ∀ (a : Array UInt16) (i : Int) (v : UInt16), (setArr a i v).size = a.size := size_setArr
  refine ⟨by simp only [hsz, hc], ?_, ?_, ?_, ?_⟩
  · rw [show ((0 : Nat) : Int) = 0 from rfl, getArr_setArr_ne_int _ 3 0 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 2 0 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 1 0 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 0 _ (by omega) (by omega)]
    rw [u32ToU16_toBitVec, remU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_or, shlU32_toBitVec _ 8 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, show (1023 : UInt32).toBitVec = 1023#32 from rfl]; bv_decide
  · rw [show ((1 : Nat) : Int) = 1 from rfl, getArr_setArr_ne_int _ 3 1 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 2 1 _ (by omega) (by omega) (by omega),
      getArr_setArr_same_int _ 1 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, divU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shlU32_toBitVec _ 8 (by decide), shrU32_toBitVec _ 2 (by decide), shlU32_toBitVec _ 6 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (1023 : UInt32).toBitVec = 1023#32 from rfl]; bv_decide
  · rw [show ((2 : Nat) : Int) = 2 from rfl, getArr_setArr_ne_int _ 3 2 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 2 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, remU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 4 (by decide), shlU32_toBitVec _ 4 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, show (1023 : UInt32).toBitVec = 1023#32 from rfl]; bv_decide
  · rw [show ((3 : Nat) : Int) = 3 from rfl, getArr_setArr_same_int _ 3 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, divU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shrU32_toBitVec _ 4 (by decide), shlU32_toBitVec _ 4 (by decide),
      shrU32_toBitVec _ 6 (by decide), shlU32_toBitVec _ 2 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (1023 : UInt32).toBitVec = 1023#32 from rfl]; bv_decide

private theorem mlkem_compressU10_loop (dst : GoSlice UInt8) (p : Array Int16)
    (hlen : 320 ≤ sLen dst) (hbuf : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 64 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let c0 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i)))
        let c1 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i + 1)))
        let c2 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i + 2)))
        let c3 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i + 3)))
        let off := 5 * i
        let d := sSet d off (u16ToU8 (c0 &&& 255))
        let d := sSet d (off + 1) (u16ToU8 (((shrU16 c0 8) ||| shlU16 c1 2) &&& 255))
        let d := sSet d (off + 2) (u16ToU8 (((shrU16 c1 6) ||| shlU16 c2 4) &&& 255))
        let d := sSet d (off + 3) (u16ToU8 (((shrU16 c2 4) ||| shlU16 c3 6) &&& 255))
        sSet d (off + 4) (u16ToU8 ((shrU16 c3 2) &&& 255)))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        let cf := fun t : Nat => Spec.compress10Reference (Spec.mlkemCanonicalize (getArr p ((4 * i + t : Nat) : Int)).toBitVec)
        (sGet r ((5 * i : Nat) : Int)).toBitVec = (cf 0 &&& 255#16).truncate 8 ∧
        (sGet r ((5 * i + 1 : Nat) : Int)).toBitVec = (((cf 0 >>> 8) ||| (cf 1 <<< 2)) &&& 255#16).truncate 8 ∧
        (sGet r ((5 * i + 2 : Nat) : Int)).toBitVec = (((cf 1 >>> 6) ||| (cf 2 <<< 4)) &&& 255#16).truncate 8 ∧
        (sGet r ((5 * i + 3 : Nat) : Int)).toBitVec = (((cf 2 >>> 4) ||| (cf 3 <<< 6)) &&& 255#16).truncate 8 ∧
        (sGet r ((5 * i + 4 : Nat) : Int)).toBitVec = ((cf 3 >>> 2) &&& 255#16).truncate 8
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_compressU10_loop dst p hlen hbuf n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst (fun i d =>
      let c0 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i)))
      let c1 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i + 1)))
      let c2 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i + 2)))
      let c3 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i + 3)))
      let off := 5 * i
      let d := sSet d off (u16ToU8 (c0 &&& 255))
      let d := sSet d (off + 1) (u16ToU8 (((shrU16 c0 8) ||| shlU16 c1 2) &&& 255))
      let d := sSet d (off + 2) (u16ToU8 (((shrU16 c1 6) ||| shlU16 c2 4) &&& 255))
      let d := sSet d (off + 3) (u16ToU8 (((shrU16 c2 4) ||| shlU16 c3 6) &&& 255))
      sSet d (off + 4) (u16ToU8 ((shrU16 c3 2) &&& 255))) = prev at ih ⊢
    have ho0 : (5 : Int) * (n : Int) = ((5 * n : Nat) : Int) := by omega
    have ho1 : (5 : Int) * (n : Int) + 1 = ((5 * n + 1 : Nat) : Int) := by omega
    have ho2 : (5 : Int) * (n : Int) + 2 = ((5 * n + 2 : Nat) : Int) := by omega
    have ho3 : (5 : Int) * (n : Int) + 3 = ((5 * n + 3 : Nat) : Int) := by omega
    have ho4 : (5 : Int) * (n : Int) + 4 = ((5 * n + 4 : Nat) : Int) := by omega
    rw [ho4, ho3, ho2, ho1, ho0]
    refine ⟨by simp only [sSet_len, ih.1], by simp only [sSet_off, ih.2.1], by simp only [sSet_data_size, ih.2.2.1], ?_⟩
    intro i hi
    by_cases hin : i = n
    · subst hin
      have hi0 : (4 : Int) * (i : Int) = ((4 * i : Nat) : Int) := by omega
      have hi1 : (4 : Int) * (i : Int) + 1 = ((4 * i + 1 : Nat) : Int) := by omega
      have hi2 : (4 : Int) * (i : Int) + 2 = ((4 * i + 2 : Nat) : Int) := by omega
      have hi3 : (4 : Int) * (i : Int) + 3 = ((4 * i + 3 : Nat) : Int) := by omega
      rw [hi3, hi2, hi1, hi0]
      have hlenP : 320 ≤ prev.len := by rw [sLen_eq_coe] at hlen; rw [ih.1]; omega
      have hbufP : prev.off + prev.len ≤ prev.data.size := by rw [ih.2.1, ih.1, ih.2.2.1]; exact hbuf
      have hcf : ∀ t : Nat,
          (Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p ((4 * i + t : Nat) : Int)))).toBitVec =
            Spec.compress10Reference (Spec.mlkemCanonicalize (getArr p ((4 * i + t : Nat) : Int)).toBitVec) := by
        intro t
        have hcan := kernels_mlkem_canonicalize_refines (getArr p ((4 * i + t : Nat) : Int))
        have hcm := (kernels_mlkem_compress_decompress_10_refines _ 0 hcan.2.1 (by decide)).2.1
        rw [hcm, hcan.1]
      have hs0 : (Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p ((4 * i : Nat) : Int)))).toBitVec =
          Spec.compress10Reference (Spec.mlkemCanonicalize (getArr p ((4 * i + 0 : Nat) : Int)).toBitVec) := hcf 0
      have hs1 := hcf 1; have hs2 := hcf 2; have hs3 := hcf 3
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_same prev _ _ (by omega) (by rw [sLen_eq_coe]; omega) (by omega)]
        rw [u16ToU8_toBitVec, UInt16.toBitVec_and, hs0]; rfl
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
            (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
        rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or,
          shrU16_toBitVec _ 8 (by decide), shlU16_toBitVec _ 2 (by decide), hs0, hs1]; rfl
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
            (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
        rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or,
          shrU16_toBitVec _ 6 (by decide), shlU16_toBitVec _ 4 (by decide), hs1, hs2]; rfl
      · rw [sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
            (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
        rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or,
          shrU16_toBitVec _ 4 (by decide), shlU16_toBitVec _ 6 (by decide), hs2, hs3]; rfl
      · rw [sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
          (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
        rw [u16ToU8_toBitVec, UInt16.toBitVec_and, shrU16_toBitVec _ 2 (by decide), hs3]; rfl
    · have hih := ih.2.2.2 i (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.1
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.2.1
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.2.2.1
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.2.2.2.1
      · rw [sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega), sGet_sSet_other _ _ _ _ (by omega),
          sGet_sSet_other _ _ _ _ (by omega)]; exact hih.2.2.2.2

private theorem mlkem_decompressU10_loop (dst : Array Int16) (src : GoSlice UInt8)
    (hd : dst.size = 256) (hlen : 320 ≤ sLen src) :
    ∀ (n : Nat), n ≤ 64 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let c := Spec.GoModel.MLKEM.unpack10Quad (mkArr 4 (0 : UInt16)) (Spec.GoModel.MLKEM.sliceRange src (5 * i) (5 * i + 5))
        let d := setArr d (4 * i) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 0)))
        let d := setArr d (4 * i + 1) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 1)))
        let d := setArr d (4 * i + 2) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 2)))
        setArr d (4 * i + 3) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 3))))
      r.size = 256 ∧
      ∀ i t : Nat, i < n → t < 4 →
        let c := Spec.GoModel.MLKEM.unpack10Quad (mkArr 4 (0 : UInt16)) (subSlice src ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int))
        (getArr r ((4 * i + t : Nat) : Int)).toBitVec = Spec.decompress10Reference (getArr c (t : Int)).toBitVec
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ _ hi _ => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_decompressU10_loop dst src hd hlen n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst (fun i d =>
      let c := Spec.GoModel.MLKEM.unpack10Quad (mkArr 4 (0 : UInt16)) (Spec.GoModel.MLKEM.sliceRange src (5 * i) (5 * i + 5))
      let d := setArr d (4 * i) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 0)))
      let d := setArr d (4 * i + 1) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 1)))
      let d := setArr d (4 * i + 2) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 2)))
      setArr d (4 * i + 3) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 3)))) = prev at ih ⊢
    have ho0 : (5 : Int) * (n : Int) = ((5 * n : Nat) : Int) := by omega
    have ho5 : (5 : Int) * (n : Int) + 5 = ((5 * n + 5 : Nat) : Int) := by omega
    have hi0 : (4 : Int) * (n : Int) = ((4 * n : Nat) : Int) := by omega
    have hi1 : (4 : Int) * (n : Int) + 1 = ((4 * n + 1 : Nat) : Int) := by omega
    have hi2 : (4 : Int) * (n : Int) + 2 = ((4 * n + 2 : Nat) : Int) := by omega
    have hi3 : (4 : Int) * (n : Int) + 3 = ((4 * n + 3 : Nat) : Int) := by omega
    rw [ho5, ho0, hi3, hi2, hi1, hi0, mlkem_sliceRange_eq src _ _ (by omega) (by omega) (by omega)]
    refine ⟨by simp only [size_setArr, ih.1], ?_⟩
    intro i t hi ht
    by_cases hin : i = n
    · subst hin
      have hl := unpack10Quad_lanes (mkArr 4 (0 : UInt16)) (subSlice src ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int))
        (mkArr_size 4 0) (by rw [sLen_subSlice _ _ _ (by omega) (by omega)]; omega)
      dsimp only at hl
      let c := Spec.GoModel.MLKEM.unpack10Quad (mkArr 4 (0 : UInt16)) (subSlice src ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int))
      have hlt : ∀ u : Nat, u < 4 → (getArr c (u : Int)).toNat < 1024 := by
        intro u hu
        have h1024 : (1024 : Nat) = (1024#16).toNat := rfl
        rw [uint16_toNat_eq_bv, h1024, ← bv16_ult_iff]
        dsimp only [c]
        match u, hu with
        | 0, _ => rw [hl.2.1]; bv_decide
        | 1, _ => rw [hl.2.2.1]; bv_decide
        | 2, _ => rw [hl.2.2.2.1]; bv_decide
        | 3, _ => rw [hl.2.2.2.2]; bv_decide
      match t, ht with
      | 0, _ =>
        have h0z : 4 * i + 0 = 4 * i := rfl
        rw [h0z, getArr_setArr_ne _ (4 * i + 3) (4 * i) _ (by omega), getArr_setArr_ne _ (4 * i + 2) (4 * i) _ (by omega),
          getArr_setArr_ne _ (4 * i + 1) (4 * i) _ (by omega), getArr_setArr_same prev (4 * i) _ (by rw [ih.1]; omega)]
        exact (kernels_mlkem_compress_decompress_10_refines 0 _ (by decide) (hlt 0 (by decide))).2.2.2
      | 1, _ =>
        rw [getArr_setArr_ne _ (4 * i + 3) (4 * i + 1) _ (by omega), getArr_setArr_ne _ (4 * i + 2) (4 * i + 1) _ (by omega),
          getArr_setArr_same _ (4 * i + 1) _ (by rw [size_setArr, ih.1]; omega)]
        exact (kernels_mlkem_compress_decompress_10_refines 0 _ (by decide) (hlt 1 (by decide))).2.2.2
      | 2, _ =>
        rw [getArr_setArr_ne _ (4 * i + 3) (4 * i + 2) _ (by omega),
          getArr_setArr_same _ (4 * i + 2) _ (by rw [size_setArr, size_setArr, ih.1]; omega)]
        exact (kernels_mlkem_compress_decompress_10_refines 0 _ (by decide) (hlt 2 (by decide))).2.2.2
      | 3, _ =>
        rw [getArr_setArr_same _ (4 * i + 3) _ (by rw [size_setArr, size_setArr, size_setArr, ih.1]; omega)]
        exact (kernels_mlkem_compress_decompress_10_refines 0 _ (by decide) (hlt 3 (by decide))).2.2.2
    · rw [getArr_setArr_ne _ (4 * n + 3) (4 * i + t) _ (by omega), getArr_setArr_ne _ (4 * n + 2) (4 * i + t) _ (by omega),
        getArr_setArr_ne _ (4 * n + 1) (4 * i + t) _ (by omega), getArr_setArr_ne _ (4 * n) (4 * i + t) _ (by omega)]
      exact ih.2 i t (by omega) ht

theorem mlkem_compress_decompress_u10_refines (dstBuf : GoSlice UInt8) (dstPoly p : Array Int16)
    (hlen : 320 ≤ sLen dstBuf) (hbuf : dstBuf.off + dstBuf.len ≤ dstBuf.data.size) (hd : dstPoly.size = 256) :
    let enc := Spec.GoModel.MLKEM.compressPolyU dstBuf p 10
    let dec := Spec.GoModel.MLKEM.decompressPolyU dstPoly enc 10
    enc.len = dstBuf.len ∧ dec.size = 256 ∧
    ∀ j : Fin 256,
      (getArr dec (j.val : Int)).toBitVec =
        Spec.decompress10Reference (Spec.compress10Reference (Spec.mlkemCanonicalize (getArr p (j.val : Int)).toBitVec)) := by
  unfold Spec.GoModel.MLKEM.compressPolyU Spec.GoModel.MLKEM.decompressPolyU
    Spec.GoModel.MLKEM.compressPolyU10 Spec.GoModel.MLKEM.decompressPolyU10
  have hne11 : ((10 : Int) == 11) = false := by decide
  have hnotLt : decide (sLen dstBuf < 320) = false := decide_eq_false (by omega)
  simp only [hne11, Bool.false_eq_true, ↓reduceIte, hnotLt]
  have henc := mlkem_compressU10_loop dstBuf p hlen hbuf 64 (Nat.le_refl 64)
  dsimp only at henc
  rw [show ((64 : Nat) : Int) = (64 : Int) from rfl] at henc
  generalize hencEq : forRange (0 : Int) (64 : Int) dstBuf (fun i d =>
    let c0 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i)))
    let c1 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i + 1)))
    let c2 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i + 2)))
    let c3 := Spec.GoModel.Kernels.Compress10 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (4 * i + 3)))
    let off := 5 * i
    let d := sSet d off (u16ToU8 (c0 &&& 255))
    let d := sSet d (off + 1) (u16ToU8 (((shrU16 c0 8) ||| shlU16 c1 2) &&& 255))
    let d := sSet d (off + 2) (u16ToU8 (((shrU16 c1 6) ||| shlU16 c2 4) &&& 255))
    let d := sSet d (off + 3) (u16ToU8 (((shrU16 c2 4) ||| shlU16 c3 6) &&& 255))
    sSet d (off + 4) (u16ToU8 ((shrU16 c3 2) &&& 255))) = enc at henc ⊢
  have hlenEnc : 320 ≤ sLen enc := by rw [sLen_eq_coe] at hlen ⊢; rw [henc.1]; exact hlen
  rw [if_neg (by rw [decide_eq_false (by omega)]; decide)]
  have hdec := mlkem_decompressU10_loop dstPoly enc hd hlenEnc 64 (Nat.le_refl 64)
  dsimp only at hdec
  rw [show ((64 : Nat) : Int) = (64 : Int) from rfl] at hdec
  generalize hdecEq : forRange (0 : Int) (64 : Int) dstPoly (fun i d =>
    let c := Spec.GoModel.MLKEM.unpack10Quad (mkArr 4 (0 : UInt16)) (Spec.GoModel.MLKEM.sliceRange enc (5 * i) (5 * i + 5))
    let d := setArr d (4 * i) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 0)))
    let d := setArr d (4 * i + 1) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 1)))
    let d := setArr d (4 * i + 2) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 2)))
    setArr d (4 * i + 3) (u16ToI16 (Spec.GoModel.Kernels.Decompress10 (getArr c 3)))) = dec at hdec ⊢
  refine ⟨henc.1, hdec.1, ?_⟩
  intro j
  let i := j.val / 4
  let r := j.val % 4
  have hi : i < 64 := by omega
  have hr : r < 4 := by omega
  have hjeq : 4 * i + r = j.val := by omega
  have hde := hdec.2 i r hi hr
  rw [hjeq] at hde; rw [hde]
  have he := henc.2.2.2 i hi
  have hl := unpack10Quad_lanes (mkArr 4 (0 : UInt16)) (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int))
    (mkArr_size 4 0) (by rw [sLen_subSlice _ _ _ (by omega) (by omega)]; omega)
  dsimp only at hl
  have hsub : ∀ t : Nat, t < 5 → sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) (t : Int) =
      sGet enc ((5 * i + t : Nat) : Int) := fun t ht =>
    sGet_subSlice _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hb0 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 0 = sGet enc ((5 * i : Nat) : Int) := hsub 0 (by decide)
  have hb1 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 1 = sGet enc ((5 * i + 1 : Nat) : Int) := hsub 1 (by decide)
  have hb2 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 2 = sGet enc ((5 * i + 2 : Nat) : Int) := hsub 2 (by decide)
  have hb3 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 3 = sGet enc ((5 * i + 3 : Nat) : Int) := hsub 3 (by decide)
  have hb4 : sGet (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int)) 4 = sGet enc ((5 * i + 4 : Nat) : Int) := hsub 4 (by decide)
  have hlt : ∀ t : Nat, t < 4 →
      BitVec.ult (Spec.compress10Reference (Spec.mlkemCanonicalize (getArr p ((4 * i + t : Nat) : Int)).toBitVec)) 1024#16 = true := by
    intro t _
    have hcan := Spec.mlkemCanonicalize_correct (getArr p ((4 * i + t : Nat) : Int)).toBitVec
    simp only [Bool.and_eq_true] at hcan
    have hc := Spec.compress10_correct _ hcan.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [← hc.2]; exact hc.1
  have hrt := pack10_unpack10_roundtrip_bv _ _ _ _ (hlt 0 (by decide)) (hlt 1 (by decide)) (hlt 2 (by decide)) (hlt 3 (by decide))
  dsimp only at hrt
  have hlane : (getArr (Spec.GoModel.MLKEM.unpack10Quad (mkArr 4 (0 : UInt16))
      (subSlice enc ((5 * i : Nat) : Int) ((5 * i + 5 : Nat) : Int))) (r : Int)).toBitVec =
      Spec.compress10Reference (Spec.mlkemCanonicalize (getArr p (j.val : Int)).toBitVec) := by
    match r, hr, hjeq with
    | 0, _, hjeq => rw [← hjeq, hl.2.1, hb0, hb1, he.1, he.2.1]; exact hrt.1
    | 1, _, hjeq => rw [← hjeq, hl.2.2.1, hb1, hb2, he.2.1, he.2.2.1]; exact hrt.2.1
    | 2, _, hjeq => rw [← hjeq, hl.2.2.2.1, hb2, hb3, he.2.2.1, he.2.2.2.1]; exact hrt.2.2.1
    | 3, _, hjeq => rw [← hjeq, hl.2.2.2.2, hb3, hb4, he.2.2.2.1, he.2.2.2.2]; exact hrt.2.2.2
  rw [hlane]

#print axioms mlkem_compress_decompress_u10_refines

-- ML-KEM d = 11 compression/decompression
private theorem pack11_unpack11_roundtrip_bv (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 16)
    (h0 : BitVec.ult c0 2048#16 = true) (h1 : BitVec.ult c1 2048#16 = true)
    (h2 : BitVec.ult c2 2048#16 = true) (h3 : BitVec.ult c3 2048#16 = true)
    (h4 : BitVec.ult c4 2048#16 = true) (h5 : BitVec.ult c5 2048#16 = true)
    (h6 : BitVec.ult c6 2048#16 = true) (h7 : BitVec.ult c7 2048#16 = true) :
    let b0 : BitVec 8 := (c0 &&& 255#16).truncate 8
    let b1 : BitVec 8 := (((c0 >>> 8) ||| (c1 <<< 3)) &&& 255#16).truncate 8
    let b2 : BitVec 8 := (((c1 >>> 5) ||| (c2 <<< 6)) &&& 255#16).truncate 8
    let b3 : BitVec 8 := ((c2 >>> 2) &&& 255#16).truncate 8
    let b4 : BitVec 8 := (((c2 >>> 10) ||| (c3 <<< 1)) &&& 255#16).truncate 8
    let b5 : BitVec 8 := (((c3 >>> 7) ||| (c4 <<< 4)) &&& 255#16).truncate 8
    let b6 : BitVec 8 := (((c4 >>> 4) ||| (c5 <<< 7)) &&& 255#16).truncate 8
    let b7 : BitVec 8 := ((c5 >>> 1) &&& 255#16).truncate 8
    let b8 : BitVec 8 := (((c5 >>> 9) ||| (c6 <<< 2)) &&& 255#16).truncate 8
    let b9 : BitVec 8 := (((c6 >>> 6) ||| (c7 <<< 5)) &&& 255#16).truncate 8
    let b10 : BitVec 8 := ((c7 >>> 3) &&& 255#16).truncate 8
    (((b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& 2047#32).truncate 16 = c0) ∧
    ((((b1.zeroExtend 32 >>> 3) ||| (b2.zeroExtend 32 <<< 5)) &&& 2047#32).truncate 16 = c1) ∧
    (((((b2.zeroExtend 32 >>> 6) ||| (b3.zeroExtend 32 <<< 2)) ||| (b4.zeroExtend 32 <<< 10)) &&& 2047#32).truncate 16 = c2) ∧
    ((((b4.zeroExtend 32 >>> 1) ||| (b5.zeroExtend 32 <<< 7)) &&& 2047#32).truncate 16 = c3) ∧
    ((((b5.zeroExtend 32 >>> 4) ||| (b6.zeroExtend 32 <<< 4)) &&& 2047#32).truncate 16 = c4) ∧
    (((((b6.zeroExtend 32 >>> 7) ||| (b7.zeroExtend 32 <<< 1)) ||| (b8.zeroExtend 32 <<< 9)) &&& 2047#32).truncate 16 = c5) ∧
    ((((b8.zeroExtend 32 >>> 2) ||| (b9.zeroExtend 32 <<< 6)) &&& 2047#32).truncate 16 = c6) ∧
    ((((b9.zeroExtend 32 >>> 5) ||| (b10.zeroExtend 32 <<< 3)) &&& 2047#32).truncate 16 = c7) := by
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

private theorem pack11Block_bytes (dst : GoSlice UInt8) (c : Array UInt16)
    (hlen : 11 ≤ sLen dst) (hbuf : dst.off + dst.len ≤ dst.data.size) :
    let r := Spec.GoModel.MLKEM.pack11Block dst c
    let v := fun k : Nat => (getArr c (k : Int)).toBitVec
    r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
    (sGet r ((0 : Nat) : Int)).toBitVec = (v 0 &&& 255#16).truncate 8 ∧
    (sGet r ((1 : Nat) : Int)).toBitVec = (((v 0 >>> 8) ||| (v 1 <<< 3)) &&& 255#16).truncate 8 ∧
    (sGet r ((2 : Nat) : Int)).toBitVec = (((v 1 >>> 5) ||| (v 2 <<< 6)) &&& 255#16).truncate 8 ∧
    (sGet r ((3 : Nat) : Int)).toBitVec = ((v 2 >>> 2) &&& 255#16).truncate 8 ∧
    (sGet r ((4 : Nat) : Int)).toBitVec = (((v 2 >>> 10) ||| (v 3 <<< 1)) &&& 255#16).truncate 8 ∧
    (sGet r ((5 : Nat) : Int)).toBitVec = (((v 3 >>> 7) ||| (v 4 <<< 4)) &&& 255#16).truncate 8 ∧
    (sGet r ((6 : Nat) : Int)).toBitVec = (((v 4 >>> 4) ||| (v 5 <<< 7)) &&& 255#16).truncate 8 ∧
    (sGet r ((7 : Nat) : Int)).toBitVec = ((v 5 >>> 1) &&& 255#16).truncate 8 ∧
    (sGet r ((8 : Nat) : Int)).toBitVec = (((v 5 >>> 9) ||| (v 6 <<< 2)) &&& 255#16).truncate 8 ∧
    (sGet r ((9 : Nat) : Int)).toBitVec = (((v 6 >>> 6) ||| (v 7 <<< 5)) &&& 255#16).truncate 8 ∧
    (sGet r ((10 : Nat) : Int)).toBitVec = ((v 7 >>> 3) &&& 255#16).truncate 8 := by
  unfold Spec.GoModel.MLKEM.pack11Block
  have hnotLt : decide (sLen dst < 11) = false := decide_eq_false (by omega)
  simp only [hnotLt, Bool.false_eq_true, ↓reduceIte]
  rw [sLen_eq_coe] at hlen
  refine ⟨by simp only [sSet_len], by simp only [sSet_off], by simp only [sSet_data_size],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ((0 : Nat) : Int) = 0 from rfl,
      sGet_sSet_other _ 10 0 _ (by omega), sGet_sSet_other _ 9 0 _ (by omega),
      sGet_sSet_other _ 8 0 _ (by omega), sGet_sSet_other _ 7 0 _ (by omega),
      sGet_sSet_other _ 6 0 _ (by omega), sGet_sSet_other _ 5 0 _ (by omega),
      sGet_sSet_other _ 4 0 _ (by omega), sGet_sSet_other _ 3 0 _ (by omega),
      sGet_sSet_other _ 2 0 _ (by omega), sGet_sSet_other _ 1 0 _ (by omega),
      sGet_sSet_same dst 0 _ (by omega) (by rw [sLen_eq_coe]; omega) (by omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and]; rfl
  · rw [show ((1 : Nat) : Int) = 1 from rfl,
      sGet_sSet_other _ 10 1 _ (by omega), sGet_sSet_other _ 9 1 _ (by omega),
      sGet_sSet_other _ 8 1 _ (by omega), sGet_sSet_other _ 7 1 _ (by omega),
      sGet_sSet_other _ 6 1 _ (by omega), sGet_sSet_other _ 5 1 _ (by omega),
      sGet_sSet_other _ 4 1 _ (by omega), sGet_sSet_other _ 3 1 _ (by omega),
      sGet_sSet_other _ 2 1 _ (by omega),
      sGet_sSet_same _ 1 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
        (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 8 (by decide), shlU16_toBitVec _ 3 (by decide)]; rfl
  · rw [show ((2 : Nat) : Int) = 2 from rfl,
      sGet_sSet_other _ 10 2 _ (by omega), sGet_sSet_other _ 9 2 _ (by omega),
      sGet_sSet_other _ 8 2 _ (by omega), sGet_sSet_other _ 7 2 _ (by omega),
      sGet_sSet_other _ 6 2 _ (by omega), sGet_sSet_other _ 5 2 _ (by omega),
      sGet_sSet_other _ 4 2 _ (by omega), sGet_sSet_other _ 3 2 _ (by omega),
      sGet_sSet_same _ 2 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
        (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 5 (by decide), shlU16_toBitVec _ 6 (by decide)]; rfl
  · rw [show ((3 : Nat) : Int) = 3 from rfl,
      sGet_sSet_other _ 10 3 _ (by omega), sGet_sSet_other _ 9 3 _ (by omega),
      sGet_sSet_other _ 8 3 _ (by omega), sGet_sSet_other _ 7 3 _ (by omega),
      sGet_sSet_other _ 6 3 _ (by omega), sGet_sSet_other _ 5 3 _ (by omega),
      sGet_sSet_other _ 4 3 _ (by omega),
      sGet_sSet_same _ 3 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
        (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, shrU16_toBitVec _ 2 (by decide)]; rfl
  · rw [show ((4 : Nat) : Int) = 4 from rfl,
      sGet_sSet_other _ 10 4 _ (by omega), sGet_sSet_other _ 9 4 _ (by omega),
      sGet_sSet_other _ 8 4 _ (by omega), sGet_sSet_other _ 7 4 _ (by omega),
      sGet_sSet_other _ 6 4 _ (by omega), sGet_sSet_other _ 5 4 _ (by omega),
      sGet_sSet_same _ 4 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
        (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 10 (by decide), shlU16_toBitVec _ 1 (by decide)]; rfl
  · rw [show ((5 : Nat) : Int) = 5 from rfl,
      sGet_sSet_other _ 10 5 _ (by omega), sGet_sSet_other _ 9 5 _ (by omega),
      sGet_sSet_other _ 8 5 _ (by omega), sGet_sSet_other _ 7 5 _ (by omega),
      sGet_sSet_other _ 6 5 _ (by omega),
      sGet_sSet_same _ 5 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
        (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 7 (by decide), shlU16_toBitVec _ 4 (by decide)]; rfl
  · rw [show ((6 : Nat) : Int) = 6 from rfl,
      sGet_sSet_other _ 10 6 _ (by omega), sGet_sSet_other _ 9 6 _ (by omega),
      sGet_sSet_other _ 8 6 _ (by omega), sGet_sSet_other _ 7 6 _ (by omega),
      sGet_sSet_same _ 6 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
        (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 4 (by decide), shlU16_toBitVec _ 7 (by decide)]; rfl
  · rw [show ((7 : Nat) : Int) = 7 from rfl,
      sGet_sSet_other _ 10 7 _ (by omega), sGet_sSet_other _ 9 7 _ (by omega),
      sGet_sSet_other _ 8 7 _ (by omega),
      sGet_sSet_same _ 7 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
        (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, shrU16_toBitVec _ 1 (by decide)]; rfl
  · rw [show ((8 : Nat) : Int) = 8 from rfl,
      sGet_sSet_other _ 10 8 _ (by omega), sGet_sSet_other _ 9 8 _ (by omega),
      sGet_sSet_same _ 8 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
        (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 9 (by decide), shlU16_toBitVec _ 2 (by decide)]; rfl
  · rw [show ((9 : Nat) : Int) = 9 from rfl,
      sGet_sSet_other _ 10 9 _ (by omega),
      sGet_sSet_same _ 9 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
        (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, UInt16.toBitVec_or, shrU16_toBitVec _ 6 (by decide), shlU16_toBitVec _ 5 (by decide)]; rfl
  · rw [show ((10 : Nat) : Int) = 10 from rfl,
      sGet_sSet_same _ 10 _ (by omega) (by rw [sLen_eq_coe]; simp only [sSet_len]; omega)
      (by simp only [sSet_off, sSet_len, sSet_data_size]; omega)]
    rw [u16ToU8_toBitVec, UInt16.toBitVec_and, shrU16_toBitVec _ 3 (by decide)]; rfl

private theorem unpack11Block_lanes (c : Array UInt16) (b : GoSlice UInt8) (hc : c.size = 8) (hb : 11 ≤ sLen b) :
    let r := Spec.GoModel.MLKEM.unpack11Block c b
    let b0 := (sGet b 0).toBitVec.zeroExtend 32; let b1 := (sGet b 1).toBitVec.zeroExtend 32
    let b2 := (sGet b 2).toBitVec.zeroExtend 32; let b3 := (sGet b 3).toBitVec.zeroExtend 32
    let b4 := (sGet b 4).toBitVec.zeroExtend 32; let b5 := (sGet b 5).toBitVec.zeroExtend 32
    let b6 := (sGet b 6).toBitVec.zeroExtend 32; let b7 := (sGet b 7).toBitVec.zeroExtend 32
    let b8 := (sGet b 8).toBitVec.zeroExtend 32; let b9 := (sGet b 9).toBitVec.zeroExtend 32
    let b10 := (sGet b 10).toBitVec.zeroExtend 32
    r.size = 8 ∧
    (getArr r ((0 : Nat) : Int)).toBitVec = ((b0 ||| (b1 <<< 8)) &&& 2047#32).truncate 16 ∧
    (getArr r ((1 : Nat) : Int)).toBitVec = (((b1 >>> 3) ||| (b2 <<< 5)) &&& 2047#32).truncate 16 ∧
    (getArr r ((2 : Nat) : Int)).toBitVec = ((((b2 >>> 6) ||| (b3 <<< 2)) ||| (b4 <<< 10)) &&& 2047#32).truncate 16 ∧
    (getArr r ((3 : Nat) : Int)).toBitVec = (((b4 >>> 1) ||| (b5 <<< 7)) &&& 2047#32).truncate 16 ∧
    (getArr r ((4 : Nat) : Int)).toBitVec = (((b5 >>> 4) ||| (b6 <<< 4)) &&& 2047#32).truncate 16 ∧
    (getArr r ((5 : Nat) : Int)).toBitVec = ((((b6 >>> 7) ||| (b7 <<< 1)) ||| (b8 <<< 9)) &&& 2047#32).truncate 16 ∧
    (getArr r ((6 : Nat) : Int)).toBitVec = (((b8 >>> 2) ||| (b9 <<< 6)) &&& 2047#32).truncate 16 ∧
    (getArr r ((7 : Nat) : Int)).toBitVec = (((b9 >>> 5) ||| (b10 <<< 3)) &&& 2047#32).truncate 16 := by
  unfold Spec.GoModel.MLKEM.unpack11Block Spec.GoModel.MLKEM.unpack11Pair0 Spec.GoModel.MLKEM.unpack11Pair1
    Spec.GoModel.MLKEM.unpack11Pair2 Spec.GoModel.MLKEM.unpack11Pair3
  have hnotLt : decide (sLen b < 11) = false := decide_eq_false (by omega)
  simp only [hnotLt, Bool.false_eq_true, ↓reduceIte]
  have hsz : ∀ (a : Array UInt16) (i : Int) (v : UInt16), (setArr a i v).size = a.size := size_setArr
  refine ⟨by simp only [hsz, hc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ((0 : Nat) : Int) = 0 from rfl, getArr_setArr_ne_int _ 7 0 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 0 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 0 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 4 0 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 3 0 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 2 0 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 1 0 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 0 _ (by omega) (by omega)]
    rw [u32ToU16_toBitVec, remU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shlU32_toBitVec _ 8 (by decide), shrU32_toBitVec _ 3 (by decide), shlU32_toBitVec _ 5 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (2047 : UInt32).toBitVec = 2047#32 from rfl]; bv_decide
  · rw [show ((1 : Nat) : Int) = 1 from rfl, getArr_setArr_ne_int _ 7 1 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 1 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 1 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 4 1 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 3 1 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 2 1 _ (by omega) (by omega) (by omega),
      getArr_setArr_same_int _ 1 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, divU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shlU32_toBitVec _ 8 (by decide), shrU32_toBitVec _ 3 (by decide), shlU32_toBitVec _ 5 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (2047 : UInt32).toBitVec = 2047#32 from rfl]; bv_decide
  · rw [show ((2 : Nat) : Int) = 2 from rfl, getArr_setArr_ne_int _ 7 2 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 2 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 2 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 4 2 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 3 2 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 2 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, remU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shrU32_toBitVec _ 6 (by decide), shlU32_toBitVec _ 2 (by decide), shlU32_toBitVec _ 10 (by decide),
      shrU32_toBitVec _ 1 (by decide), shlU32_toBitVec _ 7 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (2047 : UInt32).toBitVec = 2047#32 from rfl]; bv_decide
  · rw [show ((3 : Nat) : Int) = 3 from rfl, getArr_setArr_ne_int _ 7 3 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 3 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 3 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 4 3 _ (by omega) (by omega) (by omega),
      getArr_setArr_same_int _ 3 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, divU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shrU32_toBitVec _ 6 (by decide), shlU32_toBitVec _ 2 (by decide), shlU32_toBitVec _ 10 (by decide),
      shrU32_toBitVec _ 1 (by decide), shlU32_toBitVec _ 7 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (2047 : UInt32).toBitVec = 2047#32 from rfl]; bv_decide
  · rw [show ((4 : Nat) : Int) = 4 from rfl, getArr_setArr_ne_int _ 7 4 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 4 _ (by omega) (by omega) (by omega),
      getArr_setArr_ne_int _ 5 4 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 4 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, remU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shrU32_toBitVec _ 4 (by decide), shlU32_toBitVec _ 4 (by decide),
      shrU32_toBitVec _ 7 (by decide), shlU32_toBitVec _ 1 (by decide), shlU32_toBitVec _ 9 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (2047 : UInt32).toBitVec = 2047#32 from rfl]; bv_decide
  · rw [show ((5 : Nat) : Int) = 5 from rfl, getArr_setArr_ne_int _ 7 5 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 5 _ (by omega) (by omega) (by omega),
      getArr_setArr_same_int _ 5 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, divU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shrU32_toBitVec _ 4 (by decide), shlU32_toBitVec _ 4 (by decide),
      shrU32_toBitVec _ 7 (by decide), shlU32_toBitVec _ 1 (by decide), shlU32_toBitVec _ 9 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (2047 : UInt32).toBitVec = 2047#32 from rfl]; bv_decide
  · rw [show ((6 : Nat) : Int) = 6 from rfl, getArr_setArr_ne_int _ 7 6 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 6 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, remU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shrU32_toBitVec _ 2 (by decide), shlU32_toBitVec _ 6 (by decide),
      shrU32_toBitVec _ 5 (by decide), shlU32_toBitVec _ 3 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (2047 : UInt32).toBitVec = 2047#32 from rfl]; bv_decide
  · rw [show ((7 : Nat) : Int) = 7 from rfl, getArr_setArr_same_int _ 7 _ (by omega) (by simp only [hsz, hc]; omega)]
    rw [u32ToU16_toBitVec, divU32_65536_toBitVec, UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide),
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_or,
      shrU32_toBitVec _ 2 (by decide), shlU32_toBitVec _ 6 (by decide),
      shrU32_toBitVec _ 5 (by decide), shlU32_toBitVec _ 3 (by decide),
      u8ToU32_toBitVec, u8ToU32_toBitVec, u8ToU32_toBitVec, show (2047 : UInt32).toBitVec = 2047#32 from rfl]; bv_decide

private theorem mlkem_compressU11_loop (dst : GoSlice UInt8) (p : Array Int16)
    (hlen : 352 ≤ sLen dst) (hbuf : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 32 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let c := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt16)) (fun j c =>
          setArr c j (Spec.GoModel.Kernels.Compress11 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * i) + j)))))
        let blk := Spec.GoModel.MLKEM.pack11Block (Spec.GoModel.MLKEM.sliceRange d (11 * i) (11 * i + 11)) c
        forRange (0 : Int) (sLen blk) d (fun k s => sSet s ((11 * i) + k) (sGet blk k)))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        let cf := fun t : Nat => Spec.compress11Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + t : Nat) : Int)).toBitVec)
        (sGet r ((11 * i : Nat) : Int)).toBitVec = (cf 0 &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 1 : Nat) : Int)).toBitVec = (((cf 0 >>> 8) ||| (cf 1 <<< 3)) &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 2 : Nat) : Int)).toBitVec = (((cf 1 >>> 5) ||| (cf 2 <<< 6)) &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 3 : Nat) : Int)).toBitVec = ((cf 2 >>> 2) &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 4 : Nat) : Int)).toBitVec = (((cf 2 >>> 10) ||| (cf 3 <<< 1)) &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 5 : Nat) : Int)).toBitVec = (((cf 3 >>> 7) ||| (cf 4 <<< 4)) &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 6 : Nat) : Int)).toBitVec = (((cf 4 >>> 4) ||| (cf 5 <<< 7)) &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 7 : Nat) : Int)).toBitVec = ((cf 5 >>> 1) &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 8 : Nat) : Int)).toBitVec = (((cf 5 >>> 9) ||| (cf 6 <<< 2)) &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 9 : Nat) : Int)).toBitVec = (((cf 6 >>> 6) ||| (cf 7 <<< 5)) &&& 255#16).truncate 8 ∧
        (sGet r ((11 * i + 10 : Nat) : Int)).toBitVec = ((cf 7 >>> 3) &&& 255#16).truncate 8
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_compressU11_loop dst p hlen hbuf n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    let prev := forRange (0 : Int) (n : Int) dst (fun i d =>
      let c := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt16)) (fun j c =>
        setArr c j (Spec.GoModel.Kernels.Compress11 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * i) + j)))))
      let blk := Spec.GoModel.MLKEM.pack11Block (Spec.GoModel.MLKEM.sliceRange d (11 * i) (11 * i + 11)) c
      forRange (0 : Int) (sLen blk) d (fun k s => sSet s ((11 * i) + k) (sGet blk k)))
    have hlenP : 352 ≤ sLen prev := by rw [sLen_eq_coe] at hlen ⊢; rw [ih.1]; exact hlen
    have hbufP : prev.off + prev.len ≤ prev.data.size := by rw [ih.2.1, ih.1, ih.2.2.1]; exact hbuf
    have ho0 : (11 : Int) * (n : Int) = ((11 * n : Nat) : Int) := by omega
    have ho11 : (11 : Int) * (n : Int) + 11 = ((11 * n + 11 : Nat) : Int) := by omega
    rw [ho11, ho0, mlkem_sliceRange_eq prev _ _ (by omega) (by omega) (by omega)]
    let c := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt16)) (fun j c =>
      setArr c j (Spec.GoModel.Kernels.Compress11 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (n : Int)) + j)))))
    let sub := subSlice prev ((11 * n : Nat) : Int) ((11 * n + 11 : Nat) : Int)
    have hsubLen : sLen sub = 11 := by
      dsimp only [sub]; rw [sLen_subSlice _ _ _ (by omega) (by omega)]; omega
    have hsubBuf : sub.off + sub.len ≤ sub.data.size := by
      dsimp only [sub, subSlice]; rw [sLen_eq_coe] at hlenP; omega
    have hpk := pack11Block_bytes sub c (by rw [hsubLen]; omega) hsubBuf
    dsimp only at hpk
    let blk := Spec.GoModel.MLKEM.pack11Block sub c
    have hblkLen : sLen blk = ((11 : Nat) : Int) := by
      rw [sLen_eq_coe] at hsubLen ⊢; dsimp only [blk]; rw [hpk.1]; exact hsubLen
    rw [hblkLen]
    have hcp := forRange_copySlice prev blk (11 * n) 11 (by omega) hbufP 11 (Nat.le_refl 11)
    dsimp only at hcp
    refine ⟨by rw [hcp.1, ih.1], by rw [hcp.2.1, ih.2.1], by rw [hcp.2.2.1, ih.2.2.1], ?_⟩
    intro i hi
    by_cases hin : i = n
    · subst hin
      have hfill := forRange_fill8 (mkArr 8 (0 : UInt16)) (mkArr_size 8 0)
        (fun j => Spec.GoModel.Kernels.Compress11 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * (i : Int)) + j)))) 8 (Nat.le_refl 8)
      dsimp only at hfill
      have hcf : ∀ t : Nat, t < 8 →
          (getArr c (t : Int)).toBitVec =
            Spec.compress11Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + t : Nat) : Int)).toBitVec) := by
        intro t ht
        change (getArr (forRange (0 : Int) ((8 : Nat) : Int) (mkArr 8 (0 : UInt16)) _) (t : Int)).toBitVec = _
        rw [hfill.2 t ht]
        have hidx : (8 : Int) * (i : Int) + (t : Int) = ((8 * i + t : Nat) : Int) := by omega
        rw [hidx]
        have hcan := kernels_mlkem_canonicalize_refines (getArr p ((8 * i + t : Nat) : Int))
        have hcm := (kernels_mlkem_compress_decompress_11_refines _ 0 hcan.2.1 (by decide)).2.1
        rw [hcm, hcan.1]
      have h0 := hcf 0 (by decide); have h1 := hcf 1 (by decide); have h2 := hcf 2 (by decide); have h3 := hcf 3 (by decide)
      have h4 := hcf 4 (by decide); have h5 := hcf 5 (by decide); have h6 := hcf 6 (by decide); have h7 := hcf 7 (by decide)
      have hcp0 : sGet (forRange (0 : Int) ((11 : Nat) : Int) prev (fun k s => sSet s (((11 * i : Nat) : Int) + k) (sGet blk k))) ((11 * i : Nat) : Int) = sGet blk ((0 : Nat) : Int) := hcp.2.2.2.1 0 (by decide)
      refine ⟨by rw [hcp0, hpk.2.2.2.1, h0],
        by rw [hcp.2.2.2.1 1 (by decide), hpk.2.2.2.2.1, h0, h1],
        by rw [hcp.2.2.2.1 2 (by decide), hpk.2.2.2.2.2.1, h1, h2],
        by rw [hcp.2.2.2.1 3 (by decide), hpk.2.2.2.2.2.2.1, h2],
        by rw [hcp.2.2.2.1 4 (by decide), hpk.2.2.2.2.2.2.2.1, h2, h3],
        by rw [hcp.2.2.2.1 5 (by decide), hpk.2.2.2.2.2.2.2.2.1, h3, h4],
        by rw [hcp.2.2.2.1 6 (by decide), hpk.2.2.2.2.2.2.2.2.2.1, h4, h5],
        by rw [hcp.2.2.2.1 7 (by decide), hpk.2.2.2.2.2.2.2.2.2.2.1, h5],
        by rw [hcp.2.2.2.1 8 (by decide), hpk.2.2.2.2.2.2.2.2.2.2.2.1, h5, h6],
        by rw [hcp.2.2.2.1 9 (by decide), hpk.2.2.2.2.2.2.2.2.2.2.2.2.1, h6, h7],
        by rw [hcp.2.2.2.1 10 (by decide), hpk.2.2.2.2.2.2.2.2.2.2.2.2.2, h7]⟩
    · have hih := ih.2.2.2 i (by omega)
      refine ⟨by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.2.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.2.2.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (by omega))]; exact hih.2.2.2.2.2.2.2.2.2.2⟩

private theorem mlkem_decompressU11_loop (dst : Array Int16) (src : GoSlice UInt8)
    (hd : dst.size = 256) (hlen : 352 ≤ sLen src) :
    ∀ (n : Nat), n ≤ 32 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let c := Spec.GoModel.MLKEM.unpack11Block (mkArr 8 (0 : UInt16)) (Spec.GoModel.MLKEM.sliceRange src (11 * i) (11 * i + 11))
        forRange (0 : Int) (8 : Int) d (fun j d =>
          setArr d (((8 : Int) * i) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress11 (getArr c j)))))
      r.size = 256 ∧
      ∀ i j : Nat, i < n → j < 8 →
        let c := Spec.GoModel.MLKEM.unpack11Block (mkArr 8 (0 : UInt16)) (subSlice src ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int))
        (getArr r ((8 * i + j : Nat) : Int)).toBitVec = Spec.decompress11Reference (getArr c (j : Int)).toBitVec
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ _ hi _ => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_decompressU11_loop dst src hd hlen n (by omega)
    dsimp only at ih ⊢
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst (fun i d =>
      let c := Spec.GoModel.MLKEM.unpack11Block (mkArr 8 (0 : UInt16)) (Spec.GoModel.MLKEM.sliceRange src (11 * i) (11 * i + 11))
      forRange (0 : Int) (8 : Int) d (fun j d =>
        setArr d (((8 : Int) * i) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress11 (getArr c j))))) = prev at ih ⊢
    have ho0 : (11 : Int) * (n : Int) = ((11 * n : Nat) : Int) := by omega
    have ho11 : (11 : Int) * (n : Int) + 11 = ((11 * n + 11 : Nat) : Int) := by omega
    rw [ho11, ho0, mlkem_sliceRange_eq src _ _ (by omega) (by omega) (by omega)]
    let c := Spec.GoModel.MLKEM.unpack11Block (mkArr 8 (0 : UInt16)) (subSlice src ((11 * n : Nat) : Int) ((11 * n + 11 : Nat) : Int))
    have hwr := forRange_write8_poly prev ih.1 n (by omega)
      (fun j => u16ToI16 (Spec.GoModel.Kernels.Decompress11 (getArr c j))) 8 (Nat.le_refl 8)
    dsimp only at hwr
    rw [show ((8 : Nat) : Int) = (8 : Int) from rfl] at hwr
    refine ⟨hwr.1, ?_⟩
    intro i j hi hj
    by_cases hin : i = n
    · subst hin
      rw [hwr.2.1 j hj]
      have hl := unpack11Block_lanes (mkArr 8 (0 : UInt16)) (subSlice src ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int))
        (mkArr_size 8 0) (by rw [sLen_subSlice _ _ _ (by omega) (by omega)]; omega)
      dsimp only at hl
      have hlt : (getArr c (j : Int)).toNat < 2048 := by
        have h2048 : (2048 : Nat) = (2048#16).toNat := rfl
        rw [uint16_toNat_eq_bv, h2048, ← bv16_ult_iff]
        dsimp only [c]
        match j, hj with
        | 0, _ => rw [hl.2.1]; bv_decide
        | 1, _ => rw [hl.2.2.1]; bv_decide
        | 2, _ => rw [hl.2.2.2.1]; bv_decide
        | 3, _ => rw [hl.2.2.2.2.1]; bv_decide
        | 4, _ => rw [hl.2.2.2.2.2.1]; bv_decide
        | 5, _ => rw [hl.2.2.2.2.2.2.1]; bv_decide
        | 6, _ => rw [hl.2.2.2.2.2.2.2.1]; bv_decide
        | 7, _ => rw [hl.2.2.2.2.2.2.2.2]; bv_decide
      exact (kernels_mlkem_compress_decompress_11_refines 0 (getArr c (j : Int)) (by decide) hlt).2.2.2
    · rw [hwr.2.2 (8 * i + j) (Or.inl (by omega))]
      exact ih.2 i j (by omega) hj

theorem mlkem_compress_decompress_u11_refines (dstBuf : GoSlice UInt8) (dstPoly p : Array Int16)
    (hlen : 352 ≤ sLen dstBuf) (hbuf : dstBuf.off + dstBuf.len ≤ dstBuf.data.size) (hd : dstPoly.size = 256) :
    let enc := Spec.GoModel.MLKEM.compressPolyU dstBuf p 11
    let dec := Spec.GoModel.MLKEM.decompressPolyU dstPoly enc 11
    enc.len = dstBuf.len ∧ dec.size = 256 ∧
    ∀ j : Fin 256,
      (getArr dec (j.val : Int)).toBitVec =
        Spec.decompress11Reference (Spec.compress11Reference (Spec.mlkemCanonicalize (getArr p (j.val : Int)).toBitVec)) := by
  unfold Spec.GoModel.MLKEM.compressPolyU Spec.GoModel.MLKEM.decompressPolyU
    Spec.GoModel.MLKEM.compressPolyU11 Spec.GoModel.MLKEM.decompressPolyU11
  have h11eq : ((11 : Int) == 11) = true := rfl
  have hnotLt : decide (sLen dstBuf < 352) = false := decide_eq_false (by omega)
  simp only [h11eq, ↓reduceIte, hnotLt, Bool.false_eq_true]
  have henc := mlkem_compressU11_loop dstBuf p hlen hbuf 32 (Nat.le_refl 32)
  dsimp only at henc
  rw [show ((32 : Nat) : Int) = (32 : Int) from rfl] at henc
  generalize hencEq : forRange (0 : Int) (32 : Int) dstBuf (fun i d =>
    let c := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt16)) (fun j c =>
      setArr c j (Spec.GoModel.Kernels.Compress11 (Spec.GoModel.Kernels.MLKEMCanonicalize (getArr p (((8 : Int) * i) + j)))))
    let blk := Spec.GoModel.MLKEM.pack11Block (Spec.GoModel.MLKEM.sliceRange d (11 * i) (11 * i + 11)) c
    forRange (0 : Int) (sLen blk) d (fun k s => sSet s ((11 * i) + k) (sGet blk k))) = enc at henc ⊢
  have hlenEnc : 352 ≤ sLen enc := by rw [sLen_eq_coe] at hlen ⊢; rw [henc.1]; exact hlen
  rw [if_neg (by rw [decide_eq_false (by omega)]; decide)]
  have hdec := mlkem_decompressU11_loop dstPoly enc hd hlenEnc 32 (Nat.le_refl 32)
  dsimp only at hdec
  rw [show ((32 : Nat) : Int) = (32 : Int) from rfl] at hdec
  generalize hdecEq : forRange (0 : Int) (32 : Int) dstPoly (fun i d =>
    let c := Spec.GoModel.MLKEM.unpack11Block (mkArr 8 (0 : UInt16)) (Spec.GoModel.MLKEM.sliceRange enc (11 * i) (11 * i + 11))
    forRange (0 : Int) (8 : Int) d (fun j d =>
      setArr d (((8 : Int) * i) + j) (u16ToI16 (Spec.GoModel.Kernels.Decompress11 (getArr c j))))) = dec at hdec ⊢
  refine ⟨henc.1, hdec.1, ?_⟩
  intro j
  let i := j.val / 8
  let r := j.val % 8
  have hi : i < 32 := by omega
  have hr : r < 8 := by omega
  have hjeq : 8 * i + r = j.val := by omega
  have hde := hdec.2 i r hi hr
  rw [hjeq] at hde; rw [hde]
  have he := henc.2.2.2 i hi
  have hl := unpack11Block_lanes (mkArr 8 (0 : UInt16)) (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int))
    (mkArr_size 8 0) (by rw [sLen_subSlice _ _ _ (by omega) (by omega)]; omega)
  dsimp only at hl
  have hsub : ∀ t : Nat, t < 11 → sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) (t : Int) =
      sGet enc ((11 * i + t : Nat) : Int) := fun t ht =>
    sGet_subSlice _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hb0 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 0 = sGet enc ((11 * i : Nat) : Int) := hsub 0 (by decide)
  have hb1 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 1 = sGet enc ((11 * i + 1 : Nat) : Int) := hsub 1 (by decide)
  have hb2 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 2 = sGet enc ((11 * i + 2 : Nat) : Int) := hsub 2 (by decide)
  have hb3 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 3 = sGet enc ((11 * i + 3 : Nat) : Int) := hsub 3 (by decide)
  have hb4 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 4 = sGet enc ((11 * i + 4 : Nat) : Int) := hsub 4 (by decide)
  have hb5 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 5 = sGet enc ((11 * i + 5 : Nat) : Int) := hsub 5 (by decide)
  have hb6 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 6 = sGet enc ((11 * i + 6 : Nat) : Int) := hsub 6 (by decide)
  have hb7 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 7 = sGet enc ((11 * i + 7 : Nat) : Int) := hsub 7 (by decide)
  have hb8 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 8 = sGet enc ((11 * i + 8 : Nat) : Int) := hsub 8 (by decide)
  have hb9 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 9 = sGet enc ((11 * i + 9 : Nat) : Int) := hsub 9 (by decide)
  have hb10 : sGet (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int)) 10 = sGet enc ((11 * i + 10 : Nat) : Int) := hsub 10 (by decide)
  have hlt : ∀ t : Nat, t < 8 →
      BitVec.ult (Spec.compress11Reference (Spec.mlkemCanonicalize (getArr p ((8 * i + t : Nat) : Int)).toBitVec)) 2048#16 = true := by
    intro t _
    have hcan := Spec.mlkemCanonicalize_correct (getArr p ((8 * i + t : Nat) : Int)).toBitVec
    simp only [Bool.and_eq_true] at hcan
    have hc := Spec.compress11_correct _ hcan.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hc; rw [← hc.2]; exact hc.1
  have hrt := pack11_unpack11_roundtrip_bv _ _ _ _ _ _ _ _
    (hlt 0 (by decide)) (hlt 1 (by decide)) (hlt 2 (by decide)) (hlt 3 (by decide))
    (hlt 4 (by decide)) (hlt 5 (by decide)) (hlt 6 (by decide)) (hlt 7 (by decide))
  dsimp only at hrt
  have hlane : (getArr (Spec.GoModel.MLKEM.unpack11Block (mkArr 8 (0 : UInt16))
      (subSlice enc ((11 * i : Nat) : Int) ((11 * i + 11 : Nat) : Int))) (r : Int)).toBitVec =
      Spec.compress11Reference (Spec.mlkemCanonicalize (getArr p (j.val : Int)).toBitVec) := by
    match r, hr, hjeq with
    | 0, _, hjeq => rw [← hjeq, hl.2.1, hb0, hb1, he.1, he.2.1]; exact hrt.1
    | 1, _, hjeq => rw [← hjeq, hl.2.2.1, hb1, hb2, he.2.1, he.2.2.1]; exact hrt.2.1
    | 2, _, hjeq => rw [← hjeq, hl.2.2.2.1, hb2, hb3, hb4, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1]; exact hrt.2.2.1
    | 3, _, hjeq => rw [← hjeq, hl.2.2.2.2.1, hb4, hb5, he.2.2.2.2.1, he.2.2.2.2.2.1]; exact hrt.2.2.2.1
    | 4, _, hjeq => rw [← hjeq, hl.2.2.2.2.2.1, hb5, hb6, he.2.2.2.2.2.1, he.2.2.2.2.2.2.1]; exact hrt.2.2.2.2.1
    | 5, _, hjeq => rw [← hjeq, hl.2.2.2.2.2.2.1, hb6, hb7, hb8, he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.1]; exact hrt.2.2.2.2.2.1
    | 6, _, hjeq => rw [← hjeq, hl.2.2.2.2.2.2.2.1, hb8, hb9, he.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.1]; exact hrt.2.2.2.2.2.2.1
    | 7, _, hjeq => rw [← hjeq, hl.2.2.2.2.2.2.2.2, hb9, hb10, he.2.2.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2.2.2]; exact hrt.2.2.2.2.2.2.2
  rw [hlane]

#print axioms mlkem_compress_decompress_u11_refines

-- ML-KEM PolyVec 12-bit encode / decode
private theorem sGet_sliceOf {α : Type} [Inhabited α] (a : Array α) (j : Nat) (hj : j < a.size) :
    sGet (sliceOf a) (j : Int) = getArr a (j : Int) := by
  unfold sGet sliceOf getArr
  have h1 : ¬ ((j : Int) < 0) := by omega
  have h2 : (j : Int).toNat < a.size := by omega
  simp only [h1, h2, ↓reduceIte, Nat.zero_add]

private theorem mlkem_polyEncode12_size (encBuf : Array UInt8) (a : Array Int16) (he : encBuf.size = 384) :
    (Spec.GoModel.Kernels.MLKEMPolyEncode12 encBuf a).size = 384 := by
  unfold Spec.GoModel.Kernels.MLKEMPolyEncode12
  exact (mlkem_polyEncode12_loop encBuf a he 128 (Nat.le_refl 128)).1

private theorem mlkem_encodePolyVec12_loop (dst : GoSlice UInt8) (v : Array (Array Int16)) (k : Nat)
    (hlen : ((384 * k : Nat) : Int) ≤ sLen dst) (hbuf : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ k →
      let (blk, r) := forRange (0 : Int) (n : Int) (mkArr 384 (0 : UInt8), dst) (fun i (blk, d) =>
        let blk := Spec.GoModel.Kernels.MLKEMPolyEncode12 blk (getArr v i)
        let src := sliceOf blk
        let cnt := if decide (sLen (Spec.GoModel.MLKEM.sliceRange d (384 * i) (384 * i + 384)) < sLen src)
                   then sLen (Spec.GoModel.MLKEM.sliceRange d (384 * i) (384 * i + 384)) else sLen src
        let d := forRange (0 : Int) cnt d (fun j s => sSet s ((384 * i) + j) (sGet src j))
        (blk, d))
      blk.size = 384 ∧ r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i j : Nat, i < n → j < 384 →
        sGet r ((384 * i + j : Nat) : Int) =
          getArr (Spec.GoModel.Kernels.MLKEMPolyEncode12 (mkArr 384 (0 : UInt8)) (getArr v (i : Int))) (j : Int)
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 _ _ (by omega)]
    exact ⟨mkArr_size 384 0, rfl, rfl, rfl, fun _ _ hi _ => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_encodePolyVec12_loop dst v k hlen hbuf n (by omega)
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) _ _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) (mkArr 384 (0 : UInt8), dst) _ = st at ih ⊢
    rcases st with ⟨pblk, prev⟩
    dsimp only at ih ⊢
    have hlenP : ((384 * k : Nat) : Int) ≤ sLen prev := by rw [sLen_eq_coe] at hlen ⊢; rw [ih.2.1]; exact hlen
    have hbufP : prev.off + prev.len ≤ prev.data.size := by rw [ih.2.2.1, ih.2.1, ih.2.2.2.1]; exact hbuf
    have ho0 : (384 : Int) * (n : Int) = ((384 * n : Nat) : Int) := by omega
    have ho384 : (384 : Int) * (n : Int) + 384 = ((384 * n + 384 : Nat) : Int) := by omega
    have hszEnc : (Spec.GoModel.Kernels.MLKEMPolyEncode12 pblk (getArr v (n : Int))).size = 384 :=
      mlkem_polyEncode12_size pblk (getArr v (n : Int)) ih.1
    rw [ho384, ho0, mlkem_sliceRange_eq prev _ _ (by omega) (by omega) (by omega)]
    have hsubLen : sLen (subSlice prev ((384 * n : Nat) : Int) ((384 * n + 384 : Nat) : Int)) = 384 := by
      rw [sLen_subSlice _ _ _ (by omega) (by omega)]; omega
    have hsrcLen : sLen (sliceOf (Spec.GoModel.Kernels.MLKEMPolyEncode12 pblk (getArr v (n : Int)))) = 384 := by
      rw [sLen_eq_coe]; unfold sliceOf; rw [hszEnc]; rfl
    rw [hsubLen, hsrcLen]
    have hnotLt : decide ((384 : Int) < 384) = false := by decide
    rw [if_neg (by rw [hnotLt]; decide)]
    have h384 : (384 : Int) = ((384 : Nat) : Int) := rfl
    rw [h384]
    have hcp := forRange_copySlice prev (sliceOf (Spec.GoModel.Kernels.MLKEMPolyEncode12 pblk (getArr v (n : Int))))
      (384 * n) 384 (by omega) hbufP 384 (Nat.le_refl 384)
    dsimp only at hcp
    refine ⟨hszEnc, by rw [hcp.1, ih.2.1], by rw [hcp.2.1, ih.2.2.1], by rw [hcp.2.2.1, ih.2.2.2.1], ?_⟩
    intro i j hi hj
    by_cases hin : i = n
    · subst hin
      rw [hcp.2.2.2.1 j hj, sGet_sliceOf _ j (by rw [hszEnc]; omega)]
      have he1 := mlkem_polyEncode12_loop pblk (getArr v (i : Int)) ih.1 128 (Nat.le_refl 128)
      have he2 := mlkem_polyEncode12_loop (mkArr 384 (0 : UInt8)) (getArr v (i : Int)) (mkArr_size 384 0) 128 (Nat.le_refl 128)
      dsimp only at he1 he2
      have hq : j / 3 < 128 := by omega
      have h1 := he1.2 (j / 3) hq
      have h2 := he2.2 (j / 3) hq
      rw [show ((128 : Nat) : Int) = (128 : Int) from rfl] at h1 h2
      apply UInt8.toBitVec_inj.mp
      unfold Spec.GoModel.Kernels.MLKEMPolyEncode12
      by_cases hr0 : j % 3 = 0
      · have hjeq : 3 * (j / 3) = j := by omega
        rw [← hjeq, h1.1, h2.1]
      · by_cases hr1 : j % 3 = 1
        · have hjeq : 3 * (j / 3) + 1 = j := by omega
          rw [← hjeq, h1.2.1, h2.2.1]
        · have hjeq : 3 * (j / 3) + 2 = j := by omega
          rw [← hjeq, h1.2.2, h2.2.2]
    · rw [hcp.2.2.2.2 _ (Or.inl (by omega))]
      exact ih.2.2.2.2 i j (by omega) hj

private theorem mlkem_decodePolyVec12_loop (dst : Array (Array Int16)) (src : GoSlice UInt8) (k : Nat)
    (hdst : k ≤ dst.size) (hdPoly : ∀ i : Nat, i < k → (getArr dst (i : Int)).size = 256)
    (hlen : ((384 * k : Nat) : Int) ≤ sLen src) (hbuf : src.off + src.len ≤ src.data.size) :
    ∀ (n : Nat), n ≤ k →
      let (blk, r) := forRange (0 : Int) (n : Int) (mkArr 384 (0 : UInt8), dst) (fun i (blk, d) =>
        let s := Spec.GoModel.MLKEM.sliceRange src (384 * i) (384 * i + 384)
        let blk := arrCopy blk s.data 0 s.off (min blk.size s.len)
        let (p, _) := Spec.GoModel.Kernels.MLKEMPolyDecode12 (getArr d i) blk
        (blk, setArr d i p))
      blk.size = 384 ∧ r.size = dst.size ∧
      (∀ i : Nat, n ≤ i → i < k → getArr r (i : Int) = getArr dst (i : Int)) ∧
      (∀ i : Nat, i < n →
        ∃ (encBlk : Array UInt8), encBlk.size = 384 ∧
          (∀ j : Nat, j < 384 → getArr encBlk (j : Int) = sGet src ((384 * i + j : Nat) : Int)) ∧
          getArr r (i : Int) = (Spec.GoModel.Kernels.MLKEMPolyDecode12 (getArr dst (i : Int)) encBlk).1)
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 _ _ (by omega)]
    exact ⟨mkArr_size 384 0, rfl, fun _ _ _ => rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mlkem_decodePolyVec12_loop dst src k hdst hdPoly hlen hbuf n (by omega)
    have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.ofNat_succ n
    rw [hsucc, forRange_succ 0 (n : Int) _ _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) (mkArr 384 (0 : UInt8), dst) _ = st at ih ⊢
    rcases st with ⟨pblk, prev⟩
    dsimp only at ih ⊢
    have ho0 : (384 : Int) * (n : Int) = ((384 * n : Nat) : Int) := by omega
    have ho384 : (384 : Int) * (n : Int) + 384 = ((384 * n + 384 : Nat) : Int) := by omega
    rw [ho384, ho0, mlkem_sliceRange_eq src _ _ (by omega) (by omega) (by omega)]
    let s := subSlice src ((384 * n : Nat) : Int) ((384 * n + 384 : Nat) : Int)
    let blk' := arrCopy pblk s.data 0 s.off (min pblk.size s.len)
    have hsLen : s.len = 384 := by dsimp only [s, subSlice]; omega
    have hmin384 : min pblk.size s.len = 384 := by rw [ih.1, hsLen]; rfl
    have hblkSz : blk'.size = 384 := by dsimp only [blk']; rw [arrCopy_size, ih.1]
    refine ⟨hblkSz, by rw [size_setArr, ih.2.1], ?_, ?_⟩
    · intro i hi1 hi2
      rw [getArr_setArr_ne prev n i _ (by omega)]
      exact ih.2.2.1 i (by omega) hi2
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [getArr_setArr_same prev i _ (by rw [ih.2.1]; omega), ih.2.2.1 i (Nat.le_refl i) (by omega)]
        refine ⟨blk', hblkSz, ?_, rfl⟩
        intro j hj
        dsimp only [blk']
        rw [hmin384, getArr_ofNat]
        rw [sLen_eq_coe] at hlen
        have hget := arrCopy_getD pblk s.data 0 s.off 384 (by rw [ih.1]; omega)
          (by dsimp only [s, subSlice]; omega) j hj
        rw [Nat.zero_add] at hget
        rw [hget]
        unfold sGet
        have h1 : ¬ (((384 * i + j : Nat) : Int) < 0) := by omega
        have h2 : ((384 * i + j : Nat) : Int).toNat < src.len := by omega
        simp only [h1, ↓reduceIte, h2]
        dsimp only [s, subSlice]
        congr 1; omega
      · rw [getArr_setArr_ne prev n i _ (by omega)]
        exact ih.2.2.2 i (by omega)

theorem mlkem_encodePolyVec12_decodePolyVec12_refines
    (buf : GoSlice UInt8) (v dst : Array (Array Int16)) (k : Nat)
    (hk : 2 ≤ k ∧ k ≤ 4) (hdst : k ≤ dst.size)
    (hdPoly : ∀ i : Nat, i < k → (getArr dst (i : Int)).size = 256)
    (hlen : ((384 * k : Nat) : Int) ≤ sLen buf) (hbuf : buf.off + buf.len ≤ buf.data.size) :
    let enc := Spec.GoModel.MLKEM.encodePolyVec12 buf v (k : Int)
    let dec := Spec.GoModel.MLKEM.decodePolyVec12 dst enc (k : Int)
    enc.len = buf.len ∧ dec.size = dst.size ∧
    ∀ i : Nat, i < k → ∀ j : Fin 256,
      (getArr (getArr dec (i : Int)) (j.val : Int)).toBitVec =
        Spec.mlkemCanonicalize (getArr (getArr v (i : Int)) (j.val : Int)).toBitVec ∧
      (getArr (getArr dec (i : Int)) (j.val : Int)).toInt % Spec.MLKEM.qInt =
        (getArr (getArr v (i : Int)) (j.val : Int)).toInt % Spec.MLKEM.qInt := by
  unfold Spec.GoModel.MLKEM.encodePolyVec12 Spec.GoModel.MLKEM.decodePolyVec12
  have hguard : (decide ((k : Int) < 2) || decide ((4 : Int) < (k : Int))) = false := by
    have h1 : decide ((k : Int) < 2) = false := decide_eq_false (by omega)
    have h2 : decide ((4 : Int) < (k : Int)) = false := decide_eq_false (by omega)
    rw [h1, h2]; rfl
  simp only [hguard, Bool.false_eq_true, ↓reduceIte]
  have henc := mlkem_encodePolyVec12_loop buf v k hlen hbuf k (Nat.le_refl k)
  generalize hencEq : forRange (0 : Int) (k : Int) (mkArr 384 (0 : UInt8), buf) (fun i (blk, d) =>
    let blk := Spec.GoModel.Kernels.MLKEMPolyEncode12 blk (getArr v i)
    let src := sliceOf blk
    let cnt := if decide (sLen (Spec.GoModel.MLKEM.sliceRange d (384 * i) (384 * i + 384)) < sLen src)
               then sLen (Spec.GoModel.MLKEM.sliceRange d (384 * i) (384 * i + 384)) else sLen src
    let d := forRange (0 : Int) cnt d (fun j s => sSet s ((384 * i) + j) (sGet src j))
    (blk, d)) = stEnc at henc ⊢
  rcases stEnc with ⟨eblk, enc⟩
  dsimp only at henc ⊢
  have hlenEnc : ((384 * k : Nat) : Int) ≤ sLen enc := by rw [sLen_eq_coe] at hlen ⊢; rw [henc.2.1]; exact hlen
  have hbufEnc : enc.off + enc.len ≤ enc.data.size := by rw [henc.2.2.1, henc.2.1, henc.2.2.2.1]; exact hbuf
  have hdec := mlkem_decodePolyVec12_loop dst enc k hdst hdPoly hlenEnc hbufEnc k (Nat.le_refl k)
  generalize hdecEq : forRange (0 : Int) (k : Int) (mkArr 384 (0 : UInt8), dst) (fun i (blk, d) =>
    let s := Spec.GoModel.MLKEM.sliceRange enc (384 * i) (384 * i + 384)
    let blk := arrCopy blk s.data 0 s.off (min blk.size s.len)
    let (p, _) := Spec.GoModel.Kernels.MLKEMPolyDecode12 (getArr d i) blk
    (blk, setArr d i p)) = stDec at hdec ⊢
  rcases stDec with ⟨dblk, dec⟩
  dsimp only at hdec ⊢
  refine ⟨henc.2.1, hdec.2.1, ?_⟩
  intro i hi j
  rcases hdec.2.2.2 i hi with ⟨encBlk, hszBlk, hbytesBlk, hdecEqI⟩
  have hblkEq : encBlk = Spec.GoModel.Kernels.MLKEMPolyEncode12 (mkArr 384 (0 : UInt8)) (getArr v (i : Int)) := by
    have hszRef : (Spec.GoModel.Kernels.MLKEMPolyEncode12 (mkArr 384 (0 : UInt8)) (getArr v (i : Int))).size = 384 :=
      mlkem_polyEncode12_size (mkArr 384 (0 : UInt8)) (getArr v (i : Int)) (mkArr_size 384 0)
    have hgi := henc.2.2.2.2 i
    generalize href : Spec.GoModel.Kernels.MLKEMPolyEncode12 (mkArr 384 (0 : UInt8)) (getArr v (i : Int)) = refBlk at hszRef hgi ⊢
    apply Array.ext
    · rw [hszBlk, hszRef]
    · intro idx h1 h2
      have hidx : idx < 384 := by omega
      have hg := hbytesBlk idx hidx
      rw [hgi idx hi hidx, getArr_ofNat, getArr_ofNat,
        array_getD_eq encBlk idx default h1, array_getD_eq refBlk idx default h2] at hg
      exact hg
  rw [hdecEqI, hblkEq]
  have hproj : ∀ (p : Array Int16 × UInt8),
      (let (dec, ok) := p
       (Spec.GoModel.Kernels.MLKEMPolyEncode12 (mkArr 384 (0 : UInt8)) (getArr v (i : Int))).size = 384 ∧
       dec.size = 256 ∧ ok = 1 ∧
       ∀ t : Fin 256,
         (getArr dec (t.val : Int)).toBitVec = Spec.mlkemCanonicalize (getArr (getArr v (i : Int)) (t.val : Int)).toBitVec ∧
         (getArr dec (t.val : Int)).toInt % Spec.MLKEM.qInt =
           (getArr (getArr v (i : Int)) (t.val : Int)).toInt % Spec.MLKEM.qInt) →
      (getArr p.1 (j.val : Int)).toBitVec = Spec.mlkemCanonicalize (getArr (getArr v (i : Int)) (j.val : Int)).toBitVec ∧
      (getArr p.1 (j.val : Int)).toInt % Spec.MLKEM.qInt =
        (getArr (getArr v (i : Int)) (j.val : Int)).toInt % Spec.MLKEM.qInt := by
    intro ⟨decP, okP⟩ h
    exact h.2.2.2 j
  exact hproj _ (kernels_mlkem_polyEncode12_decode12_refines (mkArr 384 (0 : UInt8)) (getArr dst (i : Int)) (getArr v (i : Int))
    (mkArr_size 384 0) (hdPoly i hi))

#print axioms mlkem_encodePolyVec12_decodePolyVec12_refines

-- =============================================================================
-- 5. Spec.GoModel.SLHDSA Refinement (vs Spec.SLHDSA)
-- =============================================================================

private def adrsToVec (a : Array UInt8) : Vector UInt8 32 :=
  Vector.ofFn fun i => getArr a (i.val : Int)

private def adrsCompToVec (c : Array UInt8) : Vector UInt8 22 :=
  Vector.ofFn fun i => getArr c (i.val : Int)

private def toGoSLHParams (p : Spec.SLHDSA.Params) : Spec.GoModel.SLHDSA.paramSpec :=
  { name := p.name
    isSHAKE := p.isSHAKE
    n := (p.n : Int)
    h := (p.h : Int)
    d := (p.d : Int)
    hp := (p.hp : Int)
    a := (p.a : Int)
    k := (p.k : Int)
    m := (p.m : Int)
    sigSize := (p.sigSize : Int) }

private theorem u32_beByte_eq (v : UInt32) (n : Nat) (hn : n < 32) :
    u32ToU8 ((shrU32 v n) &&& 255) = (v >>> UInt32.ofNat n).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ n hn]
  have h1 : (v >>> UInt32.ofNat n).toUInt8.toBitVec = (v.toBitVec >>> n).truncate 8 := by
    change ((v >>> UInt32.ofNat n).toBitVec).truncate 8 = _
    rw [UInt32.toBitVec_shiftRight]
    have hm : ((UInt32.ofNat n).toBitVec % 32).toNat = n := by
      rw [BitVec.toNat_umod]; change (n % 4294967296) % 32 = n; omega
    change (v.toBitVec >>> ((UInt32.ofNat n).toBitVec % 32).toNat).truncate 8 = _
    rw [hm]
  rw [h1]
  have hmask : ∀ x : BitVec 32, (x &&& 255#32).truncate 8 = x.truncate 8 := by intro x; bv_decide
  exact hmask _

private theorem u64_beByte_eq (v : UInt64) (n : Nat) (hn : n < 64) :
    u64ToU8 ((shrU64 v n) &&& 255) = (v >>> UInt64.ofNat n).toUInt8 := by
  apply UInt8.toBitVec_inj.mp
  rw [u64ToU8_toBitVec, UInt64.toBitVec_and, shrU64_toBitVec _ n hn]
  have h1 : (v >>> UInt64.ofNat n).toUInt8.toBitVec = (v.toBitVec >>> n).truncate 8 := by
    change ((v >>> UInt64.ofNat n).toBitVec).truncate 8 = _
    rw [UInt64.toBitVec_shiftRight]
    have hm : ((UInt64.ofNat n).toBitVec % 64).toNat = n := by
      rw [BitVec.toNat_umod]; change (n % 18446744073709551616) % 64 = n; omega
    change (v.toBitVec >>> ((UInt64.ofNat n).toBitVec % 64).toNat).truncate 8 = _
    rw [hm]
  rw [h1]
  have hmask : ∀ x : BitVec 64, (x &&& 255#64).truncate 8 = x.truncate 8 := by intro x; bv_decide
  exact hmask _

theorem slhdsa_constants_refines :
    Spec.GoModel.SLHDSA.adrsSize = (Spec.SLHDSA.adrsBytes : Int) ∧
    Spec.GoModel.SLHDSA.adrsCompressedSize = (Spec.SLHDSA.adrsCompressedBytes : Int) ∧
    Spec.GoModel.SLHDSA.adrsWOTSHash = Spec.SLHDSA.adrsTypeWOTSHash ∧
    Spec.GoModel.SLHDSA.adrsWOTSPK = Spec.SLHDSA.adrsTypeWOTSPK ∧
    Spec.GoModel.SLHDSA.adrsTree = Spec.SLHDSA.adrsTypeTree ∧
    Spec.GoModel.SLHDSA.adrsFORSTree = Spec.SLHDSA.adrsTypeFORSTree ∧
    Spec.GoModel.SLHDSA.adrsFORSRoots = Spec.SLHDSA.adrsTypeFORSRoots ∧
    Spec.GoModel.SLHDSA.adrsWOTSPRF = Spec.SLHDSA.adrsTypeWOTSPRF ∧
    Spec.GoModel.SLHDSA.adrsFORSPRF = Spec.SLHDSA.adrsTypeFORSPRF ∧
    Spec.GoModel.SLHDSA.maxN = (Spec.SLHDSA.maxHashN : Int) ∧
    Spec.GoModel.SLHDSA.maxWotsLen = (Spec.SLHDSA.maxWotsLen : Int) ∧
    Spec.GoModel.SLHDSA.maxPKSize = 2 * (Spec.SLHDSA.maxHashN : Int) ∧
    Spec.GoModel.SLHDSA.maxSKSize = 4 * (Spec.SLHDSA.maxHashN : Int) := by
  unfold Spec.GoModel.SLHDSA.adrsSize Spec.GoModel.SLHDSA.adrsCompressedSize
    Spec.GoModel.SLHDSA.adrsWOTSHash Spec.GoModel.SLHDSA.adrsWOTSPK Spec.GoModel.SLHDSA.adrsTree
    Spec.GoModel.SLHDSA.adrsFORSTree Spec.GoModel.SLHDSA.adrsFORSRoots
    Spec.GoModel.SLHDSA.adrsWOTSPRF Spec.GoModel.SLHDSA.adrsFORSPRF
    Spec.GoModel.SLHDSA.maxN Spec.GoModel.SLHDSA.maxWotsLen
    Spec.GoModel.SLHDSA.maxPKSize Spec.GoModel.SLHDSA.maxSKSize
    Spec.SLHDSA.adrsBytes Spec.SLHDSA.adrsCompressedBytes
    Spec.SLHDSA.adrsTypeWOTSHash Spec.SLHDSA.adrsTypeWOTSPK Spec.SLHDSA.adrsTypeTree
    Spec.SLHDSA.adrsTypeFORSTree Spec.SLHDSA.adrsTypeFORSRoots
    Spec.SLHDSA.adrsTypeWOTSPRF Spec.SLHDSA.adrsTypeFORSPRF
    Spec.SLHDSA.maxHashN Spec.SLHDSA.maxWotsLen
  decide

#print axioms slhdsa_constants_refines

private theorem slhdsa_zero_tail_loop (a : Array UInt8) (ha : a.size = 32) :
    ∀ (m : Nat), m ≤ 12 →
      let r := forRange (20 : Int) ((20 + m : Nat) : Int) a (fun i arr => setArr arr i 0)
      r.size = 32 ∧
      (∀ i : Nat, 20 ≤ i → i < 20 + m → getArr r (i : Int) = 0) ∧
      (∀ i : Nat, i < 20 → getArr r (i : Int) = getArr a (i : Int))
  | 0, _ => by
    dsimp only
    rw [forRange_empty 20 ((20 + 0 : Nat) : Int) a _ (by omega)]
    exact ⟨ha, fun _ _ _ => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := slhdsa_zero_tail_loop a ha m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((20 + (m + 1) : Nat) : Int) = ((20 + m : Nat) : Int) + 1 := by omega
    rw [hsucc, forRange_succ 20 ((20 + m : Nat) : Int) a _ (by omega)]
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro i hi1 hi2
      by_cases him : i = 20 + m
      · subst him; exact getArr_setArr_same _ (20 + m) 0 (by rw [ih.1]; omega)
      · rw [getArr_setArr_ne _ (20 + m) i 0 (by omega)]; exact ih.2.1 i hi1 (by omega)
    · intro i hi
      rw [getArr_setArr_ne _ (20 + m) i 0 (by omega)]; exact ih.2.2 i hi

theorem slhdsa_adrs_setters_and_getters_refines (a : Array UInt8) (ha : a.size = 32)
    (layer typ kp val : UInt32) (tree : UInt64) :
    adrsToVec (Spec.GoModel.SLHDSA.adrsSetLayerBytes a layer) = Spec.SLHDSA.adrsSetLayer (adrsToVec a) layer ∧
    adrsToVec (Spec.GoModel.SLHDSA.adrsSetTreeBytes a tree) = Spec.SLHDSA.adrsSetTree (adrsToVec a) tree ∧
    adrsToVec (Spec.GoModel.SLHDSA.adrsSetTypeAndClearBytes a typ) = Spec.SLHDSA.adrsSetTypeAndClear (adrsToVec a) typ ∧
    adrsToVec (Spec.GoModel.SLHDSA.adrsSetKeyPairBytes a kp) = Spec.SLHDSA.adrsSetKeyPair (adrsToVec a) kp ∧
    Spec.GoModel.SLHDSA.adrsGetKeyPairBytes a = Spec.SLHDSA.adrsGetKeyPair (adrsToVec a) ∧
    Spec.GoModel.SLHDSA.adrsGetKeyPairBytes (Spec.GoModel.SLHDSA.adrsSetKeyPairBytes a kp) = kp ∧
    adrsToVec (Spec.GoModel.SLHDSA.adrsSetChainOrHeightBytes a val) = Spec.SLHDSA.adrsSetChainOrHeight (adrsToVec a) val ∧
    adrsToVec (Spec.GoModel.SLHDSA.adrsSetHashOrIndexBytes a val) = Spec.SLHDSA.adrsSetHashOrIndex (adrsToVec a) val := by
  have hbe32_0 : ∀ x : UInt32, u32ToU8 ((shrU32 x 24) &&& 255) = Spec.SLHDSA.be32Byte x 0 := fun x => u32_beByte_eq x 24 (by decide)
  have hbe32_1 : ∀ x : UInt32, u32ToU8 ((shrU32 x 16) &&& 255) = Spec.SLHDSA.be32Byte x 1 := fun x => u32_beByte_eq x 16 (by decide)
  have hbe32_2 : ∀ x : UInt32, u32ToU8 ((shrU32 x 8) &&& 255) = Spec.SLHDSA.be32Byte x 2 := fun x => u32_beByte_eq x 8 (by decide)
  have hbe32_3 : ∀ x : UInt32, u32ToU8 (x &&& 255) = Spec.SLHDSA.be32Byte x 3 := by
    intro x; apply UInt8.toBitVec_inj.mp; rw [u32ToU8_toBitVec, UInt32.toBitVec_and]
    change (x.toBitVec &&& 255#32).truncate 8 = x.toBitVec.truncate 8; bv_decide
  have hgetKP : ∀ b : Array UInt8, Spec.GoModel.SLHDSA.adrsGetKeyPairBytes b = Spec.SLHDSA.adrsGetKeyPair (adrsToVec b) := by
    intro b
    unfold Spec.GoModel.SLHDSA.adrsGetKeyPairBytes Spec.SLHDSA.adrsGetKeyPair Spec.SLHDSA.fromBE32Bytes adrsToVec
    rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
    apply UInt32.toBitVec_inj.mp
    simp only [u32_add_toBitVec, u32_mul_toBitVec, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
      u8ToU32_toBitVec, show (16777216 : UInt32).toBitVec = 16777216#32 from rfl,
      show (65536 : UInt32).toBitVec = 65536#32 from rfl, show (256 : UInt32).toBitVec = 256#32 from rfl,
      show (24 : UInt32).toBitVec = 24#32 from rfl, show (16 : UInt32).toBitVec = 16#32 from rfl,
      show (8 : UInt32).toBitVec = 8#32 from rfl]
    have hshift : ∀ (b0 b1 b2 b3 : BitVec 8),
        (((b0.zeroExtend 32 * 16777216#32) + (b1.zeroExtend 32 * 65536#32)) + (b2.zeroExtend 32 * 256#32)) + b3.zeroExtend 32 =
        (b0.zeroExtend 32 <<< (24#32 % 32)) ||| (b1.zeroExtend 32 <<< (16#32 % 32)) ||| (b2.zeroExtend 32 <<< (8#32 % 32)) ||| b3.zeroExtend 32 := by
      intro b0 b1 b2 b3; bv_decide
    exact hshift _ _ _ _
  have hset4 : ∀ (arr : Array UInt8) (base : Nat) (x : UInt32), arr.size = 32 → base + 4 ≤ 32 →
      let r := setArr (setArr (setArr (setArr arr (base : Int) (u32ToU8 ((shrU32 x 24) &&& 255)))
        ((base + 1 : Nat) : Int) (u32ToU8 ((shrU32 x 16) &&& 255)))
        ((base + 2 : Nat) : Int) (u32ToU8 ((shrU32 x 8) &&& 255)))
        ((base + 3 : Nat) : Int) (u32ToU8 (x &&& 255))
      ∀ i : Nat, i < 32 →
        getArr r (i : Int) = if base ≤ i ∧ i < base + 4 then Spec.SLHDSA.be32Byte x (i - base) else getArr arr (i : Int) := by
    intro arr base x harr hbase
    dsimp only
    intro i hi
    by_cases h0 : i = base
    · subst i
      rw [getArr_setArr_ne _ (base + 3) base _ (by omega), getArr_setArr_ne _ (base + 2) base _ (by omega),
        getArr_setArr_ne _ (base + 1) base _ (by omega), getArr_setArr_same _ base _ (by omega)]
      simp [hbe32_0]
    · by_cases h1 : i = base + 1
      · subst h1
        rw [getArr_setArr_ne _ (base + 3) (base + 1) _ (by omega), getArr_setArr_ne _ (base + 2) (base + 1) _ (by omega),
          getArr_setArr_same _ (base + 1) _ (by rw [size_setArr, harr]; omega)]
        have hs : base + 1 - base = 1 := by omega
        simp [hs, hbe32_1]
      · by_cases h2 : i = base + 2
        · subst h2
          rw [getArr_setArr_ne _ (base + 3) (base + 2) _ (by omega),
            getArr_setArr_same _ (base + 2) _ (by rw [size_setArr, size_setArr, harr]; omega)]
          have hs : base + 2 - base = 2 := by omega
          simp [hs, hbe32_2]
        · by_cases h3 : i = base + 3
          · subst h3
            rw [getArr_setArr_same _ (base + 3) _ (by rw [size_setArr, size_setArr, size_setArr, harr]; omega)]
            have hs : base + 3 - base = 3 := by omega
            simp [hs, hbe32_3]
          · rw [getArr_setArr_ne _ (base + 3) i _ (by omega), getArr_setArr_ne _ (base + 2) i _ (by omega),
              getArr_setArr_ne _ (base + 1) i _ (by omega), getArr_setArr_ne _ base i _ (by omega)]
            have hn : ¬ (base ≤ i ∧ i < base + 4) := by omega
            simp [hn]
  have hsetKP : adrsToVec (Spec.GoModel.SLHDSA.adrsSetKeyPairBytes a kp) = Spec.SLHDSA.adrsSetKeyPair (adrsToVec a) kp := by
    apply vec_ext; intro i hi
    unfold adrsToVec Spec.SLHDSA.adrsSetKeyPair Spec.GoModel.SLHDSA.adrsSetKeyPairBytes
    rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
    exact hset4 a 20 kp ha (by decide) i hi
  refine ⟨?_, ?_, ?_, hsetKP, hgetKP a, ?_, ?_, ?_⟩
  · apply vec_ext; intro i hi
    unfold adrsToVec Spec.SLHDSA.adrsSetLayer Spec.GoModel.SLHDSA.adrsSetLayerBytes
    rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
    have h := hset4 a 0 layer ha (by decide) i hi
    simp only [Nat.zero_le, true_and, Nat.sub_zero] at h
    exact h
  · apply vec_ext; intro i hi
    unfold adrsToVec Spec.SLHDSA.adrsSetTree Spec.GoModel.SLHDSA.adrsSetTreeBytes
    rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
    have hsz : ∀ (arr : Array UInt8) (idx : Int) (v : UInt8), (setArr arr idx v).size = arr.size := size_setArr
    have hb64_7 : u64ToU8 (tree &&& 255) = Spec.SLHDSA.be64Byte tree 7 := by
      apply UInt8.toBitVec_inj.mp; rw [u64ToU8_toBitVec, UInt64.toBitVec_and]
      change (tree.toBitVec &&& 255#64).truncate 8 = tree.toBitVec.truncate 8; bv_decide
    by_cases h4 : i = 4
    · subst h4
      rw [show ((4 : Nat) : Int) = 4 from rfl,
        getArr_setArr_ne_int _ 15 4 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 13 4 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 12 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 11 4 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 10 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 9 4 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 8 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 7 4 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 5 4 _ (by omega) (by omega) (by omega), getArr_setArr_same_int _ 4 _ (by omega) (by omega)]; rfl
    · by_cases h5 : i = 5
      · subst h5
        rw [show ((5 : Nat) : Int) = 5 from rfl,
          getArr_setArr_ne_int _ 15 5 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 5 _ (by omega) (by omega) (by omega),
          getArr_setArr_ne_int _ 13 5 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 12 5 _ (by omega) (by omega) (by omega),
          getArr_setArr_ne_int _ 11 5 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 10 5 _ (by omega) (by omega) (by omega),
          getArr_setArr_ne_int _ 9 5 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 8 5 _ (by omega) (by omega) (by omega),
          getArr_setArr_ne_int _ 7 5 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 6 5 _ (by omega) (by omega) (by omega),
          getArr_setArr_same_int _ 5 _ (by omega) (by simp only [hsz, ha]; omega)]; rfl
      · by_cases h6 : i = 6
        · subst h6
          rw [show ((6 : Nat) : Int) = 6 from rfl,
            getArr_setArr_ne_int _ 15 6 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 6 _ (by omega) (by omega) (by omega),
            getArr_setArr_ne_int _ 13 6 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 12 6 _ (by omega) (by omega) (by omega),
            getArr_setArr_ne_int _ 11 6 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 10 6 _ (by omega) (by omega) (by omega),
            getArr_setArr_ne_int _ 9 6 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 8 6 _ (by omega) (by omega) (by omega),
            getArr_setArr_ne_int _ 7 6 _ (by omega) (by omega) (by omega),
            getArr_setArr_same_int _ 6 _ (by omega) (by simp only [hsz, ha]; omega)]; rfl
        · by_cases h7 : i = 7
          · subst h7
            rw [show ((7 : Nat) : Int) = 7 from rfl,
              getArr_setArr_ne_int _ 15 7 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 7 _ (by omega) (by omega) (by omega),
              getArr_setArr_ne_int _ 13 7 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 12 7 _ (by omega) (by omega) (by omega),
              getArr_setArr_ne_int _ 11 7 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 10 7 _ (by omega) (by omega) (by omega),
              getArr_setArr_ne_int _ 9 7 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 8 7 _ (by omega) (by omega) (by omega),
              getArr_setArr_same_int _ 7 _ (by omega) (by simp only [hsz, ha]; omega)]; rfl
          · by_cases h8 : i = 8
            · subst h8
              rw [show ((8 : Nat) : Int) = 8 from rfl,
                getArr_setArr_ne_int _ 15 8 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 8 _ (by omega) (by omega) (by omega),
                getArr_setArr_ne_int _ 13 8 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 12 8 _ (by omega) (by omega) (by omega),
                getArr_setArr_ne_int _ 11 8 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 10 8 _ (by omega) (by omega) (by omega),
                getArr_setArr_ne_int _ 9 8 _ (by omega) (by omega) (by omega),
                getArr_setArr_same_int _ 8 _ (by omega) (by simp only [hsz, ha]; omega)]; exact u64_beByte_eq tree 56 (by decide)
            · by_cases h9 : i = 9
              · subst h9
                rw [show ((9 : Nat) : Int) = 9 from rfl,
                  getArr_setArr_ne_int _ 15 9 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 9 _ (by omega) (by omega) (by omega),
                  getArr_setArr_ne_int _ 13 9 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 12 9 _ (by omega) (by omega) (by omega),
                  getArr_setArr_ne_int _ 11 9 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 10 9 _ (by omega) (by omega) (by omega),
                  getArr_setArr_same_int _ 9 _ (by omega) (by simp only [hsz, ha]; omega)]; exact u64_beByte_eq tree 48 (by decide)
              · by_cases h10 : i = 10
                · subst h10
                  rw [show ((10 : Nat) : Int) = 10 from rfl,
                    getArr_setArr_ne_int _ 15 10 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 10 _ (by omega) (by omega) (by omega),
                    getArr_setArr_ne_int _ 13 10 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 12 10 _ (by omega) (by omega) (by omega),
                    getArr_setArr_ne_int _ 11 10 _ (by omega) (by omega) (by omega),
                    getArr_setArr_same_int _ 10 _ (by omega) (by simp only [hsz, ha]; omega)]; exact u64_beByte_eq tree 40 (by decide)
                · by_cases h11 : i = 11
                  · subst h11
                    rw [show ((11 : Nat) : Int) = 11 from rfl,
                      getArr_setArr_ne_int _ 15 11 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 11 _ (by omega) (by omega) (by omega),
                      getArr_setArr_ne_int _ 13 11 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 12 11 _ (by omega) (by omega) (by omega),
                      getArr_setArr_same_int _ 11 _ (by omega) (by simp only [hsz, ha]; omega)]; exact u64_beByte_eq tree 32 (by decide)
                  · by_cases h12 : i = 12
                    · subst h12
                      rw [show ((12 : Nat) : Int) = 12 from rfl,
                        getArr_setArr_ne_int _ 15 12 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 12 _ (by omega) (by omega) (by omega),
                        getArr_setArr_ne_int _ 13 12 _ (by omega) (by omega) (by omega),
                        getArr_setArr_same_int _ 12 _ (by omega) (by simp only [hsz, ha]; omega)]; exact u64_beByte_eq tree 24 (by decide)
                    · by_cases h13 : i = 13
                      · subst h13
                        rw [show ((13 : Nat) : Int) = 13 from rfl,
                          getArr_setArr_ne_int _ 15 13 _ (by omega) (by omega) (by omega), getArr_setArr_ne_int _ 14 13 _ (by omega) (by omega) (by omega),
                          getArr_setArr_same_int _ 13 _ (by omega) (by simp only [hsz, ha]; omega)]; exact u64_beByte_eq tree 16 (by decide)
                      · by_cases h14 : i = 14
                        · subst h14
                          rw [show ((14 : Nat) : Int) = 14 from rfl,
                            getArr_setArr_ne_int _ 15 14 _ (by omega) (by omega) (by omega),
                            getArr_setArr_same_int _ 14 _ (by omega) (by simp only [hsz, ha]; omega)]; exact u64_beByte_eq tree 8 (by decide)
                        · by_cases h15 : i = 15
                          · subst h15; rw [show ((15 : Nat) : Int) = 15 from rfl, getArr_setArr_same_int _ 15 _ (by omega) (by simp only [hsz, ha]; omega)]; exact hb64_7
                          · rw [getArr_setArr_ne_int _ 15 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 14 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 13 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 12 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 11 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 10 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 9 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 8 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 7 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 6 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 5 (i : Int) _ (by omega) (by omega) (by omega),
                              getArr_setArr_ne_int _ 4 (i : Int) _ (by omega) (by omega) (by omega)]
                            have hn1 : ¬ (4 ≤ i ∧ i < 8) := by omega
                            have hn2 : ¬ (8 ≤ i ∧ i < 16) := by omega
                            simp [hn1, hn2]
  · apply vec_ext; intro i hi
    unfold adrsToVec Spec.SLHDSA.adrsSetTypeAndClear Spec.GoModel.SLHDSA.adrsSetTypeAndClearBytes
    rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
    have h32 : (32 : Int) = ((20 + 12 : Nat) : Int) := rfl
    rw [h32]
    let a' := setArr (setArr (setArr (setArr a 16 (u32ToU8 ((shrU32 typ 24) &&& 255)))
      17 (u32ToU8 ((shrU32 typ 16) &&& 255))) 18 (u32ToU8 ((shrU32 typ 8) &&& 255))) 19 (u32ToU8 (typ &&& 255))
    have ha' : a'.size = 32 := by dsimp only [a']; simp [size_setArr, ha]
    have htail := slhdsa_zero_tail_loop a' ha' 12 (Nat.le_refl 12)
    dsimp only at htail
    change getArr (forRange 20 ((20 + 12 : Nat) : Int) a' (fun i a => setArr a i 0)) (i : Int) = _
    by_cases hge20 : 20 ≤ i
    · rw [htail.2.1 i hge20 (by omega)]
      have h1 : ¬ (16 ≤ i ∧ i < 20) := by omega
      simp [h1, hge20]
    · rw [htail.2.2 i (by omega)]
      have h : getArr a' (i : Int) =
          if 16 ≤ i ∧ i < 16 + 4 then Spec.SLHDSA.be32Byte typ (i - 16) else getArr a (i : Int) :=
        hset4 a 16 typ ha (by decide) i hi
      rw [h]
      simp [hge20]
  · rw [hgetKP, hsetKP, Spec.SLHDSA.adrsGetKeyPair_setKeyPair]
  · apply vec_ext; intro i hi
    unfold adrsToVec Spec.SLHDSA.adrsSetChainOrHeight Spec.GoModel.SLHDSA.adrsSetChainOrHeightBytes
    rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
    exact hset4 a 24 val ha (by decide) i hi
  · apply vec_ext; intro i hi
    unfold adrsToVec Spec.SLHDSA.adrsSetHashOrIndex Spec.GoModel.SLHDSA.adrsSetHashOrIndexBytes
    rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
    exact hset4 a 28 val ha (by decide) i hi

#print axioms slhdsa_adrs_setters_and_getters_refines

private theorem slhdsa_copy_loop (dst src : Array UInt8) (hd : dst.size = 22) (dOff sOff : Int) (n : Nat)
    (hd0 : 0 ≤ dOff) (hs0 : 0 ≤ sOff) (hb : dOff.toNat + n ≤ 22) :
    ∀ (m : Nat), m ≤ n →
      let r := forRange (0 : Int) (m : Int) dst (fun i c => setArr c (dOff + i) (getArr src (sOff + i)))
      r.size = 22 ∧
      (∀ i : Nat, i < m → getArr r ((dOff.toNat + i : Nat) : Int) = getArr src ((sOff.toNat + i : Nat) : Int)) ∧
      (∀ k : Nat, (k < dOff.toNat ∨ dOff.toNat + m ≤ k) → getArr r (k : Int) = getArr dst (k : Int))
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hi => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := slhdsa_copy_loop dst src hd dOff sOff n hd0 hs0 hb m (by omega)
    dsimp only at ih ⊢
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) dst _ (by omega)]
    have hdi : dOff + (m : Int) = ((dOff.toNat + m : Nat) : Int) := by omega
    have hsi : sOff + (m : Int) = ((sOff.toNat + m : Nat) : Int) := by omega
    rw [hdi, hsi]
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro i hi
      by_cases him : i = m
      · subst him; exact getArr_setArr_same _ (dOff.toNat + i) _ (by rw [ih.1]; omega)
      · rw [getArr_setArr_ne _ (dOff.toNat + m) (dOff.toNat + i) _ (by omega)]; exact ih.2.1 i (by omega)
    · intro k hk
      rw [getArr_setArr_ne _ (dOff.toNat + m) k _ (by omega)]; exact ih.2.2 k (by omega)

theorem slhdsa_adrsCompressBytes_refines (a b : Array UInt8) :
    (Spec.GoModel.SLHDSA.adrsCompressBytes a).size = Spec.SLHDSA.adrsCompressedBytes ∧
    adrsCompToVec (Spec.GoModel.SLHDSA.adrsCompressBytes a) = Spec.SLHDSA.adrsCompress (adrsToVec a) ∧
    (Spec.SLHDSA.isCanonicalADRS (adrsToVec a) → Spec.SLHDSA.isCanonicalADRS (adrsToVec b) →
      Spec.GoModel.SLHDSA.adrsCompressBytes a = Spec.GoModel.SLHDSA.adrsCompressBytes b →
      adrsToVec a = adrsToVec b) := by
  have hcore : ∀ x : Array UInt8,
      (Spec.GoModel.SLHDSA.adrsCompressBytes x).size = 22 ∧
      adrsCompToVec (Spec.GoModel.SLHDSA.adrsCompressBytes x) = Spec.SLHDSA.adrsCompress (adrsToVec x) := by
    intro x
    unfold Spec.GoModel.SLHDSA.adrsCompressBytes
    let c0 := setArr (mkArr 22 (0 : UInt8)) 0 (getArr x 3)
    have hc0 : c0.size = 22 := by dsimp only [c0]; rw [size_setArr, mkArr_size]
    have hloop1 := slhdsa_copy_loop c0 x hc0 1 8 8 (by decide) (by decide) (by decide) 8 (Nat.le_refl 8)
    let c1 := forRange (0 : Int) ((8 : Nat) : Int) c0 (fun i c => setArr c ((1 : Int) + i) (getArr x ((8 : Int) + i)))
    let c2 := setArr c1 9 (getArr x 19)
    have hc2 : c2.size = 22 := by dsimp only [c2, c1]; rw [size_setArr, hloop1.1]
    have hloop2 := slhdsa_copy_loop c2 x hc2 10 20 12 (by decide) (by decide) (by decide) 12 (Nat.le_refl 12)
    refine ⟨hloop2.1, ?_⟩
    apply vec_ext; intro i hi
    unfold adrsCompToVec Spec.SLHDSA.adrsCompress adrsToVec Spec.SLHDSA.adrsCompressIndex
    rw [vec_getElem_ofFn, vec_getElem_ofFn, vec_getElem_ofFn]
    dsimp only at hloop1 hloop2 ⊢
    change getArr (forRange 0 ((12 : Nat) : Int) c2 (fun j c => setArr c ((10 : Int) + j) (getArr x ((20 : Int) + j)))) (i : Int) = _
    by_cases h0 : i = 0
    · subst h0
      rw [hloop2.2.2 0 (Or.inl (by decide))]
      dsimp only [c2]; change getArr (setArr c1 9 (getArr x 19)) 0 = _
      rw [getArr_setArr_ne_int _ 9 0 _ (by omega) (by omega) (by omega)]
      dsimp only [c1]; change getArr (forRange 0 ((8 : Nat) : Int) c0 _) ((0 : Nat) : Int) = _
      rw [hloop1.2.2 0 (Or.inl (by decide))]
      dsimp only [c0]; change getArr (setArr (mkArr 22 0) 0 (getArr x 3)) 0 = _
      rw [getArr_setArr_same_int _ 0 _ (by omega) (by rw [mkArr_size]; omega)]; rfl
    · by_cases hlt9 : i < 9
      · rw [hloop2.2.2 i (Or.inl (by omega))]
        dsimp only [c2]; rw [getArr_setArr_ne_int _ 9 (i : Int) _ (by omega) (by omega) (by omega)]
        have hiEq : (1 : Int).toNat + (i - 1) = i := by omega
        have hsEq : (8 : Int).toNat + (i - 1) = i + 7 := by omega
        have hl := hloop1.2.1 (i - 1) (by omega)
        rw [hiEq, hsEq] at hl
        dsimp only [c1]; simp only [h0, hlt9, ↓reduceIte]; exact hl
      · by_cases h9 : i = 9
        · subst h9
          rw [hloop2.2.2 9 (Or.inl (by decide))]
          dsimp only [c2]; change getArr (setArr c1 9 (getArr x 19)) 9 = _
          rw [getArr_setArr_same_int _ 9 _ (by omega) (by dsimp only [c1]; rw [hloop1.1]; decide)]; rfl
        · have hiEq : (10 : Int).toNat + (i - 10) = i := by omega
          have hsEq : (20 : Int).toNat + (i - 10) = i + 10 := by omega
          have hl := hloop2.2.1 (i - 10) (by omega)
          rw [hiEq, hsEq] at hl
          simp only [h0, hlt9, h9, ↓reduceIte]; exact hl
  refine ⟨(hcore a).1, (hcore a).2, ?_⟩
  intro ha hb heq
  apply Spec.SLHDSA.adrsCompress_injective_on_canonical (adrsToVec a) (adrsToVec b) ha hb
  rw [← (hcore a).2, ← (hcore b).2, heq]

#print axioms slhdsa_adrsCompressBytes_refines

theorem slhdsa_params_and_validation_refines (p : Spec.SLHDSA.Params) :
    Spec.GoModel.SLHDSA.validSLHHashN (p.n : Int) = Spec.SLHDSA.validHashN p.n ∧
    Spec.GoModel.SLHDSA.wotsLenForN (p.n : Int) = (Spec.SLHDSA.wotsLen p.n : Int) ∧
    Spec.GoModel.SLHDSA.validSLHDims (toGoSLHParams p) = Spec.SLHDSA.validDims p ∧
    (p.hp ≤ p.h → Spec.GoModel.SLHDSA.validSLHFORS (toGoSLHParams p) = Spec.SLHDSA.validFORS p) ∧
    Spec.GoModel.SLHDSA.validSLHParamSpec (toGoSLHParams p) = Spec.SLHDSA.validParams p ∧
    Spec.SLHDSA.allFIPS205Params.all (fun q => Spec.GoModel.SLHDSA.validSLHParamSpec (toGoSLHParams q)) = true := by
  have hN : Spec.GoModel.SLHDSA.validSLHHashN (p.n : Int) = Spec.SLHDSA.validHashN p.n := by
    unfold Spec.GoModel.SLHDSA.validSLHHashN Spec.SLHDSA.validHashN
    have h16 : ((p.n : Int) == 16) = (p.n == 16) := beq_int_ofNat_eq p.n 16
    have h24 : ((p.n : Int) == 24) = (p.n == 24) := beq_int_ofNat_eq p.n 24
    have h32 : ((p.n : Int) == 32) = (p.n == 32) := beq_int_ofNat_eq p.n 32
    rw [h16, h24, h32]
  have hW : Spec.GoModel.SLHDSA.wotsLenForN (p.n : Int) = (Spec.SLHDSA.wotsLen p.n : Int) := by
    unfold Spec.GoModel.SLHDSA.wotsLenForN Spec.SLHDSA.wotsLen Spec.SLHDSA.wotsLen1 Spec.SLHDSA.wotsLen2
    omega
  have hD : Spec.GoModel.SLHDSA.validSLHDims (toGoSLHParams p) = Spec.SLHDSA.validDims p := by
    unfold Spec.GoModel.SLHDSA.validSLHDims Spec.SLHDSA.validDims toGoSLHParams
    dsimp only
    rw [hN]
    have hm : (((p.d : Int) * (p.hp : Int) == (p.h : Int)) = decide (p.d * p.hp = p.h)) := by
      rw [← Int.ofNat_mul, beq_int_ofNat_eq]
      by_cases h : p.d * p.hp = p.h
      · rw [h]; simp
      · rw [beq_false_of_ne h, decide_eq_false h]
    rw [hm]
    have h63 : decide ((63 : Int) ≤ (p.h : Int)) = decide (63 ≤ p.h) := decide_le_ofNat 63 p.h
    have h68 : decide ((p.h : Int) ≤ (68 : Int)) = decide (p.h ≤ 68) := decide_le_ofNat p.h 68
    have h7 : decide ((7 : Int) ≤ (p.d : Int)) = decide (7 ≤ p.d) := decide_le_ofNat 7 p.d
    have h22 : decide ((p.d : Int) ≤ (22 : Int)) = decide (p.d ≤ 22) := decide_le_ofNat p.d 22
    have h3 : decide ((3 : Int) ≤ (p.hp : Int)) = decide (3 ≤ p.hp) := decide_le_ofNat 3 p.hp
    have h9 : decide ((p.hp : Int) ≤ (9 : Int)) = decide (p.hp ≤ 9) := decide_le_ofNat p.hp 9
    rw [h63, h68, h7, h22, h3, h9]
  have hF : p.hp ≤ p.h → Spec.GoModel.SLHDSA.validSLHFORS (toGoSLHParams p) = Spec.SLHDSA.validFORS p := by
    intro hle
    unfold Spec.GoModel.SLHDSA.validSLHFORS Spec.SLHDSA.validFORS Spec.SLHDSA.ceilDiv8 toGoSLHParams
    dsimp only
    have hc1 : (p.k : Int) * (p.a : Int) + 7 = ((p.k * p.a + 7 : Nat) : Int) := by rw [← Int.ofNat_mul]; omega
    have hc2 : (p.h : Int) - (p.hp : Int) + 7 = ((p.h - p.hp + 7 : Nat) : Int) := by omega
    have hc3 : (p.hp : Int) + 7 = ((p.hp + 7 : Nat) : Int) := by omega
    have h8 : (8 : Int) = ((8 : Nat) : Int) := rfl
    rw [hc1, hc2, hc3, h8, divInt_ofNat _ 8 (by decide), divInt_ofNat _ 8 (by decide), divInt_ofNat _ 8 (by decide)]
    have hsum : ((((p.k * p.a + 7) / 8 : Nat) : Int) + (((p.h - p.hp + 7) / 8 : Nat) : Int) + (((p.hp + 7) / 8 : Nat) : Int) == (p.m : Int)) =
        decide ((p.k * p.a + 7) / 8 + (p.h - p.hp + 7) / 8 + (p.hp + 7) / 8 = p.m) := by
      have ha : (((p.k * p.a + 7) / 8 : Nat) : Int) + (((p.h - p.hp + 7) / 8 : Nat) : Int) + (((p.hp + 7) / 8 : Nat) : Int) =
          (((p.k * p.a + 7) / 8 + (p.h - p.hp + 7) / 8 + (p.hp + 7) / 8 : Nat) : Int) := by omega
      rw [ha, beq_int_ofNat_eq]
      by_cases h : (p.k * p.a + 7) / 8 + (p.h - p.hp + 7) / 8 + (p.hp + 7) / 8 = p.m
      · rw [h]; simp
      · rw [beq_false_of_ne h, decide_eq_false h]
    rw [hsum]
    have h6 : decide ((6 : Int) ≤ (p.a : Int)) = decide (6 ≤ p.a) := decide_le_ofNat 6 p.a
    have h14a : decide ((p.a : Int) ≤ (14 : Int)) = decide (p.a ≤ 14) := decide_le_ofNat p.a 14
    have h14k : decide ((14 : Int) ≤ (p.k : Int)) = decide (14 ≤ p.k) := decide_le_ofNat 14 p.k
    have h35 : decide ((p.k : Int) ≤ (35 : Int)) = decide (p.k ≤ 35) := decide_le_ofNat p.k 35
    have h30 : decide ((30 : Int) ≤ (p.m : Int)) = decide (30 ≤ p.m) := decide_le_ofNat 30 p.m
    have h49 : decide ((p.m : Int) ≤ (49 : Int)) = decide (p.m ≤ 49) := decide_le_ofNat p.m 49
    rw [h6, h14a, h14k, h35, h30, h49]
  have hP : Spec.GoModel.SLHDSA.validSLHParamSpec (toGoSLHParams p) = Spec.SLHDSA.validParams p := by
    unfold Spec.GoModel.SLHDSA.validSLHParamSpec Spec.SLHDSA.validParams
    rw [hD]
    cases hd : Spec.SLHDSA.validDims p
    · simp only [Bool.false_and]
    · simp only [Bool.true_and]
      have hle : p.hp ≤ p.h := by
        unfold Spec.SLHDSA.validDims at hd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        omega
      rw [hF hle]
      dsimp only [toGoSLHParams]
      rw [hW]
      have hh : decide ((p.h : Int) - (p.hp : Int) ≤ 64) = decide (p.h - p.hp ≤ 64) := by
        have hsub : (p.h : Int) - (p.hp : Int) = ((p.h - p.hp : Nat) : Int) := by omega
        rw [hsub]; exact decide_le_ofNat (p.h - p.hp) 64
      have hw : decide ((Spec.SLHDSA.wotsLen p.n : Int) ≤ 67) = decide (Spec.SLHDSA.wotsLen p.n ≤ Spec.SLHDSA.maxWotsLen) :=
        decide_le_ofNat (Spec.SLHDSA.wotsLen p.n) 67
      have hs : ((p.sigSize : Int) == ((p.n : Int) + (p.k : Int) * (1 + (p.a : Int)) * (p.n : Int)) +
            (p.d : Int) * ((Spec.SLHDSA.wotsLen p.n : Int) + (p.hp : Int)) * (p.n : Int)) =
          decide (p.sigSize = Spec.SLHDSA.expectedSigSize p) := by
        unfold Spec.SLHDSA.expectedSigSize
        have hrhs : ((p.n : Int) + (p.k : Int) * (1 + (p.a : Int)) * (p.n : Int)) +
            (p.d : Int) * ((Spec.SLHDSA.wotsLen p.n : Int) + (p.hp : Int)) * (p.n : Int) =
            ((p.n + p.k * (1 + p.a) * p.n + p.d * (Spec.SLHDSA.wotsLen p.n + p.hp) * p.n : Nat) : Int) := by
          simp only [Int.ofNat_add, Int.ofNat_mul]; rfl
        rw [hrhs, beq_int_ofNat_eq]
        by_cases h : p.sigSize = p.n + p.k * (1 + p.a) * p.n + p.d * (Spec.SLHDSA.wotsLen p.n + p.hp) * p.n
        · rw [h]; simp
        · rw [beq_false_of_ne h, decide_eq_false h]
      rw [hh, hw, hs]
  refine ⟨hN, hW, hD, hF, hP, ?_⟩
  decide

#print axioms slhdsa_params_and_validation_refines

private theorem i32_ofNat_toInt (n : Nat) (hn : n < 2147483648) :
    (i32 (n : Int)).toInt = (n : Int) := by
  rw [int32_toInt_eq_bv]
  change (BitVec.ofInt 32 (n : Int)).toInt = (n : Int)
  rw [BitVec.toInt_ofInt]
  exact int_bmod_eq_self (n : Int) (2 ^ 32) (by decide) (by omega) (by omega)

theorem slhdsa_digest_and_sig_layout_refines (p : Spec.SLHDSA.Params) (hp : Spec.SLHDSA.validParams p = true) :
    let (dLay, dOk) := Spec.GoModel.SLHDSA.computeSLHDigestLayout (toGoSLHParams p)
    let (sLay, sOk) := Spec.GoModel.SLHDSA.computeSLHSigLayout (toGoSLHParams p)
    let sd := Spec.SLHDSA.computeDigestLayout p
    let ss := Spec.SLHDSA.computeSigLayout p
    dOk = true ∧ sOk = true ∧
    dLay.kaBytes.toInt = (sd.kaBytes : Int) ∧
    dLay.treeBits.toInt = (sd.treeBits : Int) ∧
    dLay.treeBytes.toInt = (sd.treeBytes : Int) ∧
    dLay.leafBits.toInt = (sd.leafBits : Int) ∧
    dLay.leafBytes.toInt = (sd.leafBytes : Int) ∧
    dLay.kaBytes.toInt + dLay.treeBytes.toInt + dLay.leafBytes.toInt = (p.m : Int) ∧
    sLay.rOff.toInt = (ss.rOff : Int) ∧
    sLay.forsOff.toInt = (ss.forsOff : Int) ∧
    sLay.forsSize.toInt = (ss.forsSize : Int) ∧
    sLay.htOff.toInt = (ss.htOff : Int) ∧
    sLay.htSize.toInt = (ss.htSize : Int) ∧
    sLay.layerSize.toInt = (ss.layerSize : Int) ∧
    sLay.wotsLen.toInt = (ss.wotsLenVal : Int) ∧
    sLay.treeStride.toInt = (ss.treeStride : Int) ∧
    sLay.htOff.toInt + sLay.htSize.toInt = (p.sigSize : Int) := by
  have hval := (slhdsa_params_and_validation_refines p).2.2.2.2.1
  have hgo : Spec.GoModel.SLHDSA.validSLHParamSpec (toGoSLHParams p) = true := hval.trans hp
  have hdigSum := Spec.SLHDSA.digestLayout_exact_sum p hp
  have hsigPart := Spec.SLHDSA.sigLayout_exact_partition p hp
  have hpBnd : p.n ≤ 32 ∧ p.h ≤ 68 ∧ p.d ≤ 22 ∧ p.hp ≤ 9 ∧ p.hp ≤ p.h ∧ p.a ≤ 14 ∧ p.k ≤ 35 ∧ p.m ≤ 49 ∧ Spec.SLHDSA.wotsLen p.n ≤ 67 := by
    unfold Spec.SLHDSA.validParams Spec.SLHDSA.validDims Spec.SLHDSA.validFORS Spec.SLHDSA.validHashN Spec.SLHDSA.maxWotsLen at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    omega
  unfold Spec.GoModel.SLHDSA.computeSLHDigestLayout Spec.GoModel.SLHDSA.computeSLHSigLayout
  rw [hgo]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [toGoSLHParams, Spec.SLHDSA.computeDigestLayout, Spec.SLHDSA.computeSigLayout, Spec.SLHDSA.ceilDiv8]
  have hc1 : (p.k : Int) * (p.a : Int) + 7 = ((p.k * p.a + 7 : Nat) : Int) := by rw [← Int.ofNat_mul]; omega
  have hc2 : (p.h : Int) - (p.hp : Int) = ((p.h - p.hp : Nat) : Int) := by omega
  have hc2b : ((p.h - p.hp : Nat) : Int) + 7 = ((p.h - p.hp + 7 : Nat) : Int) := by omega
  have hc3 : (p.hp : Int) + 7 = ((p.hp + 7 : Nat) : Int) := by omega
  have h8 : (8 : Int) = ((8 : Nat) : Int) := rfl
  rw [hc1, hc2, hc2b, hc3, h8, divInt_ofNat _ 8 (by decide), divInt_ofNat _ 8 (by decide), divInt_ofNat _ 8 (by decide)]
  rw [(slhdsa_params_and_validation_refines p).2.1]
  have hts : (1 + (p.a : Int)) * (p.n : Int) = (((1 + p.a) * p.n : Nat) : Int) := by simp only [Int.ofNat_add, Int.ofNat_mul]; rfl
  have hfs : (p.k : Int) * (((1 + p.a) * p.n : Nat) : Int) = ((p.k * ((1 + p.a) * p.n) : Nat) : Int) := (Int.ofNat_mul _ _).symm
  have hls : ((Spec.SLHDSA.wotsLen p.n : Int) + (p.hp : Int)) * (p.n : Int) = (((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n : Nat) : Int) := by
    simp only [Int.ofNat_add, Int.ofNat_mul]
  have hhs : (p.d : Int) * (((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n : Nat) : Int) = ((p.d * ((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n) : Nat) : Int) :=
    (Int.ofNat_mul _ _).symm
  have hho : (p.n : Int) + ((p.k * ((1 + p.a) * p.n) : Nat) : Int) = ((p.n + p.k * ((1 + p.a) * p.n) : Nat) : Int) := by omega
  rw [hts, hfs, hls, hhs, hho]
  have hkaLt : (p.k * p.a + 7) / 8 < 2147483648 := by
    have : p.k * p.a ≤ 35 * 14 := Nat.mul_le_mul hpBnd.2.2.2.2.2.2.1 hpBnd.2.2.2.2.2.1; omega
  have htrLt : (1 + p.a) * p.n < 2147483648 := by
    have : (1 + p.a) * p.n ≤ 15 * 32 := Nat.mul_le_mul (by omega) hpBnd.1; omega
  have hfsLe : p.k * ((1 + p.a) * p.n) ≤ 35 * 480 := by
    have h1 : (1 + p.a) * p.n ≤ 480 := by have := Nat.mul_le_mul (by omega : 1 + p.a ≤ 15) hpBnd.1; omega
    exact Nat.mul_le_mul hpBnd.2.2.2.2.2.2.1 h1
  have hfsLt : p.k * ((1 + p.a) * p.n) < 2147483648 := by omega
  have hlsLt : (Spec.SLHDSA.wotsLen p.n + p.hp) * p.n < 2147483648 := by
    have := Nat.mul_le_mul (by omega : Spec.SLHDSA.wotsLen p.n + p.hp ≤ 76) hpBnd.1; omega
  have hhsLt : p.d * ((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n) < 2147483648 := by
    have h1 : (Spec.SLHDSA.wotsLen p.n + p.hp) * p.n ≤ 76 * 32 := Nat.mul_le_mul (by omega) hpBnd.1
    have h2 : p.d * ((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n) ≤ 22 * (76 * 32) := Nat.mul_le_mul hpBnd.2.2.1 h1; omega
  have hhoLt : p.n + p.k * ((1 + p.a) * p.n) < 2147483648 := by omega
  rw [i32_ofNat_toInt _ hkaLt, i32_ofNat_toInt _ (by omega), i32_ofNat_toInt _ (by omega),
    i32_ofNat_toInt _ (by omega), i32_ofNat_toInt _ (by omega),
    i32_ofNat_toInt _ (by omega), i32_ofNat_toInt _ hfsLt, i32_ofNat_toInt _ hhoLt,
    i32_ofNat_toInt _ hhsLt, i32_ofNat_toInt _ hlsLt, i32_ofNat_toInt _ (by omega), i32_ofNat_toInt _ htrLt]
  refine ⟨trivial, trivial, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · have hd := hdigSum.1; unfold Spec.SLHDSA.computeDigestLayout Spec.SLHDSA.ceilDiv8 at hd; dsimp only at hd; omega
  · have hs := hsigPart.2.2.2; unfold Spec.SLHDSA.computeSigLayout at hs; dsimp only at hs; omega

#print axioms slhdsa_digest_and_sig_layout_refines

theorem slhdsa_fors_ht_xmss_bounds_refines (p : Spec.SLHDSA.Params) (hp : Spec.SLHDSA.validParams p = true)
    (treeIdx treeBase fHeight layer xHeight : Nat)
    (ht : treeIdx < p.k) (hf : fHeight < p.a) (hl : layer < p.d) (hx : xHeight < p.hp) :
    let (ftLo, ftHi, ftOk) := Spec.GoModel.SLHDSA.forsTreeSliceBounds (toGoSLHParams p) (treeIdx : Int)
    let (faLo, faHi, faOk) := Spec.GoModel.SLHDSA.forsAuthPathBounds (toGoSLHParams p) (treeBase : Int) (fHeight : Int)
    let (htLo, htHi, htOk) := Spec.GoModel.SLHDSA.htLayerSliceBounds (toGoSLHParams p) (layer : Int)
    let (xmLo, xmHi, xmOk) := Spec.GoModel.SLHDSA.xmssAuthSliceBounds (toGoSLHParams p) (xHeight : Int)
    ftOk = true ∧ ftLo = ((Spec.SLHDSA.forsTreeBounds p treeIdx).1 : Int) ∧ ftHi = ((Spec.SLHDSA.forsTreeBounds p treeIdx).2 : Int) ∧
    faOk = true ∧ faLo = ((Spec.SLHDSA.forsAuthBounds p treeBase fHeight).1 : Int) ∧ faHi = ((Spec.SLHDSA.forsAuthBounds p treeBase fHeight).2 : Int) ∧
    htOk = true ∧ htLo = ((Spec.SLHDSA.htLayerBounds p layer).1 : Int) ∧ htHi = ((Spec.SLHDSA.htLayerBounds p layer).2 : Int) ∧
    xmOk = true ∧ xmLo = ((Spec.SLHDSA.xmssAuthBounds p xHeight).1 : Int) ∧ xmHi = ((Spec.SLHDSA.xmssAuthBounds p xHeight).2 : Int) := by
  have hgo : Spec.GoModel.SLHDSA.validSLHParamSpec (toGoSLHParams p) = true :=
    ((slhdsa_params_and_validation_refines p).2.2.2.2.1).trans hp
  have hW := (slhdsa_params_and_validation_refines p).2.1
  have hft : Spec.GoModel.SLHDSA.forsTreeSliceBounds (toGoSLHParams p) (treeIdx : Int) =
      (((Spec.SLHDSA.forsTreeBounds p treeIdx).1 : Int), ((Spec.SLHDSA.forsTreeBounds p treeIdx).2 : Int), true) := by
    unfold Spec.GoModel.SLHDSA.forsTreeSliceBounds Spec.SLHDSA.forsTreeBounds
    rw [hgo]; dsimp only [toGoSLHParams]
    have hg1 : decide ((treeIdx : Int) < 0) = false := decide_eq_false (by omega)
    have hg2 : decide ((p.k : Int) ≤ (treeIdx : Int)) = false := decide_eq_false (by omega)
    rw [hg1, hg2]; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hmul : (1 + (p.a : Int)) * (p.n : Int) = (((1 + p.a) * p.n : Nat) : Int) := by simp only [Int.ofNat_add, Int.ofNat_mul]; rfl
    have hftIn : treeIdx * ((1 + p.a) * p.n) + (1 + p.a) * p.n ≤ p.k * ((1 + p.a) * p.n) := by
      have h1 : treeIdx * ((1 + p.a) * p.n) + (1 + p.a) * p.n = (treeIdx + 1) * ((1 + p.a) * p.n) := (Nat.succ_mul _ _).symm
      rw [h1]; exact Nat.mul_le_mul_right _ (by omega)
    rw [hmul, ← Int.ofNat_mul, ← Int.ofNat_mul, decide_eq_false (by omega), decide_eq_false (by omega)]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Int.ofNat_add]
  have hfa : Spec.GoModel.SLHDSA.forsAuthPathBounds (toGoSLHParams p) (treeBase : Int) (fHeight : Int) =
      (((Spec.SLHDSA.forsAuthBounds p treeBase fHeight).1 : Int), ((Spec.SLHDSA.forsAuthBounds p treeBase fHeight).2 : Int), true) := by
    unfold Spec.GoModel.SLHDSA.forsAuthPathBounds Spec.SLHDSA.forsAuthBounds
    rw [hgo]; dsimp only [toGoSLHParams]
    have hg1 : decide ((treeBase : Int) < 0) = false := decide_eq_false (by omega)
    have hg2 : decide ((fHeight : Int) < 0) = false := decide_eq_false (by omega)
    have hg3 : decide ((p.a : Int) ≤ (fHeight : Int)) = false := decide_eq_false (by omega)
    rw [hg1, hg2, hg3]; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hfaIn := (Spec.SLHDSA.forsAuthBounds_in_tree p treeBase fHeight hf).2
    unfold Spec.SLHDSA.forsAuthBounds Spec.SLHDSA.computeSigLayout at hfaIn; dsimp only at hfaIn
    have h1 : (1 + (p.a : Int)) * (p.n : Int) = (((1 + p.a) * p.n : Nat) : Int) := by simp only [Int.ofNat_add, Int.ofNat_mul]; rfl
    have h2 : (1 + (fHeight : Int)) * (p.n : Int) = (((1 + fHeight) * p.n : Nat) : Int) := by simp only [Int.ofNat_add, Int.ofNat_mul]; rfl
    rw [h1, h2, decide_eq_false (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_add]
  have hht : Spec.GoModel.SLHDSA.htLayerSliceBounds (toGoSLHParams p) (layer : Int) =
      (((Spec.SLHDSA.htLayerBounds p layer).1 : Int), ((Spec.SLHDSA.htLayerBounds p layer).2 : Int), true) := by
    unfold Spec.GoModel.SLHDSA.htLayerSliceBounds Spec.SLHDSA.htLayerBounds
    rw [hgo]; dsimp only [toGoSLHParams]; rw [hW]
    have hg1 : decide ((layer : Int) < 0) = false := decide_eq_false (by omega)
    have hg2 : decide ((p.d : Int) ≤ (layer : Int)) = false := decide_eq_false (by omega)
    rw [hg1, hg2]; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hmul : ((Spec.SLHDSA.wotsLen p.n : Int) + (p.hp : Int)) * (p.n : Int) =
        (((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n : Nat) : Int) := by simp only [Int.ofNat_add, Int.ofNat_mul]
    have hhtIn : layer * ((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n) + (Spec.SLHDSA.wotsLen p.n + p.hp) * p.n ≤
        p.d * ((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n) := by
      have h1 : layer * ((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n) + (Spec.SLHDSA.wotsLen p.n + p.hp) * p.n =
          (layer + 1) * ((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n) := (Nat.succ_mul _ _).symm
      rw [h1]; exact Nat.mul_le_mul_right _ (by omega)
    rw [hmul, ← Int.ofNat_mul, ← Int.ofNat_mul, decide_eq_false (by omega), decide_eq_false (by omega)]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Int.ofNat_add]
  have hxm : Spec.GoModel.SLHDSA.xmssAuthSliceBounds (toGoSLHParams p) (xHeight : Int) =
      (((Spec.SLHDSA.xmssAuthBounds p xHeight).1 : Int), ((Spec.SLHDSA.xmssAuthBounds p xHeight).2 : Int), true) := by
    unfold Spec.GoModel.SLHDSA.xmssAuthSliceBounds Spec.SLHDSA.xmssAuthBounds
    rw [hgo]; dsimp only [toGoSLHParams]; rw [hW]
    have hg1 : decide ((xHeight : Int) < 0) = false := decide_eq_false (by omega)
    have hg2 : decide ((p.hp : Int) ≤ (xHeight : Int)) = false := decide_eq_false (by omega)
    rw [hg1, hg2]; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hxmIn := (Spec.SLHDSA.xmssAuthBounds_in_layer p xHeight hx).2
    unfold Spec.SLHDSA.xmssAuthBounds Spec.SLHDSA.computeSigLayout at hxmIn; dsimp only at hxmIn
    have h1 : ((Spec.SLHDSA.wotsLen p.n : Int) + (p.hp : Int)) * (p.n : Int) =
        (((Spec.SLHDSA.wotsLen p.n + p.hp) * p.n : Nat) : Int) := by simp only [Int.ofNat_add, Int.ofNat_mul]
    rw [h1, ← Int.ofNat_mul, ← Int.ofNat_mul, decide_eq_false (by omega), decide_eq_false (by omega)]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Int.ofNat_add]
  rw [hft, hfa, hht, hxm]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms slhdsa_fors_ht_xmss_bounds_refines

private def slicePrefixList (s : GoSlice UInt8) : Nat → List UInt8
  | 0 => []
  | n + 1 => slicePrefixList s n ++ [sGet s (n : Int)]

private theorem slicePrefixList_length (s : GoSlice UInt8) :
    ∀ n : Nat, (slicePrefixList s n).length = n
  | 0 => rfl
  | n + 1 => by simp [slicePrefixList, slicePrefixList_length s n]

private theorem wotsBase16MsgDigits_append (l1 l2 : List UInt8) :
    Spec.SLHDSA.wotsBase16MsgDigits (l1 ++ l2) =
      Spec.SLHDSA.wotsBase16MsgDigits l1 ++ Spec.SLHDSA.wotsBase16MsgDigits l2 := by
  induction l1 with
  | nil => rfl
  | cons b rest ih => simp [Spec.SLHDSA.wotsBase16MsgDigits, ih]

private theorem wotsChecksum_append (l1 l2 : List Nat) :
    Spec.SLHDSA.wotsChecksum (l1 ++ l2) = Spec.SLHDSA.wotsChecksum l1 + Spec.SLHDSA.wotsChecksum l2 := by
  induction l1 with
  | nil => simp [Spec.SLHDSA.wotsChecksum]
  | cons d rest ih => simp [Spec.SLHDSA.wotsChecksum, ih]; omega

private theorem u32_ofNat_toNat_small (n : Nat) (hn : n < 256) :
    (u32 (n : Int)).toNat = n := by
  change (BitVec.ofInt 32 (n : Int)).toNat = n
  rw [BitVec.toNat_ofInt]
  change ((n : Int) % (2 ^ 32 : Nat)).toNat = n
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem slhdsa_wotsDigits_loop (out : Array UInt32) (msg : GoSlice UInt8) (n : Nat)
    (hout : 2 * n + 3 ≤ out.size) :
    ∀ (m : Nat), m ≤ n →
      let (csum, r) := forRange (0 : Int) (m : Int) ((0 : Int), out) (fun i (csum, o) =>
        let v := u8ToInt (sGet msg i)
        let hi := divInt v 16
        let lo := remInt v 16
        let o := setArr o (2 * i) (u32 hi)
        let o := setArr o (2 * i + 1) (u32 lo)
        (csum + ((15 - hi) + (15 - lo)), o))
      r.size = out.size ∧
      csum = (Spec.SLHDSA.wotsChecksum (Spec.SLHDSA.wotsBase16MsgDigits (slicePrefixList msg m)) : Int) ∧
      ∀ k : Nat, k < 2 * m →
        (getArr r (k : Int)).toNat = (Spec.SLHDSA.wotsBase16MsgDigits (slicePrefixList msg m)).getD k 0
  | 0, _ => by
    dsimp only
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 _ _ (by omega)]
    exact ⟨rfl, rfl, fun _ hk => by omega⟩
  | m + 1, hm => by
    have ih := slhdsa_wotsDigits_loop out msg n hout m (by omega)
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_succ m
    rw [hsucc, forRange_succ 0 (m : Int) _ _ (by omega)]
    generalize hprev : forRange (0 : Int) (m : Int) ((0 : Int), out) _ = st at ih ⊢
    rcases st with ⟨pcs, prev⟩
    dsimp only at ih ⊢
    have hi0 : (2 : Int) * (m : Int) = ((2 * m : Nat) : Int) := by omega
    have hi1 : (2 : Int) * (m : Int) + 1 = ((2 * m + 1 : Nat) : Int) := by omega
    rw [hi1, hi0]
    have hvEq : u8ToInt (sGet msg (m : Int)) = ((sGet msg (m : Int)).toNat : Int) := rfl
    have hdiv : divInt (u8ToInt (sGet msg (m : Int))) 16 = (((sGet msg (m : Int)).toNat / 16 : Nat) : Int) := by
      rw [hvEq]; exact divInt_ofNat _ 16 (by decide)
    have hrem : remInt (u8ToInt (sGet msg (m : Int))) 16 = (((sGet msg (m : Int)).toNat % 16 : Nat) : Int) := by
      rw [hvEq]; exact remInt_ofNat _ 16 (by decide)
    rw [hdiv, hrem]
    have hbyte : (sGet msg (m : Int)).toNat < 256 := (sGet msg (m : Int)).toBitVec.isLt
    have hpref : Spec.SLHDSA.wotsBase16MsgDigits (slicePrefixList msg (m + 1)) =
        Spec.SLHDSA.wotsBase16MsgDigits (slicePrefixList msg m) ++
          [(sGet msg (m : Int)).toNat / 16, (sGet msg (m : Int)).toNat % 16] := by
      simp only [slicePrefixList, wotsBase16MsgDigits_append, Spec.SLHDSA.wotsBase16MsgDigits]
    have hlenPref : (Spec.SLHDSA.wotsBase16MsgDigits (slicePrefixList msg m)).length = 2 * m := by
      rw [Spec.SLHDSA.wotsBase16MsgDigits_length, slicePrefixList_length]; rfl
    refine ⟨by rw [size_setArr, size_setArr, ih.1], ?_, ?_⟩
    · rw [hpref, wotsChecksum_append, ih.2.1]
      simp only [Spec.SLHDSA.wotsChecksum]
      omega
    · intro k hk
      rw [hpref]
      by_cases hk0 : k = 2 * m
      · subst hk0
        rw [getArr_setArr_ne _ (2 * m + 1) (2 * m) _ (by omega),
          getArr_setArr_same prev (2 * m) _ (by rw [ih.1]; omega),
          u32_ofNat_toNat_small _ (by omega)]
        rw [list_getD_eq_getElem _ _ _ (by rw [List.length_append, hlenPref]; simp),
          List.getElem_append_right (by rw [hlenPref]; omega)]
        simp [hlenPref]
      · by_cases hk1 : k = 2 * m + 1
        · subst hk1
          rw [getArr_setArr_same _ (2 * m + 1) _ (by rw [size_setArr, ih.1]; omega),
            u32_ofNat_toNat_small _ (by omega)]
          rw [list_getD_eq_getElem _ _ _ (by rw [List.length_append, hlenPref]; simp),
            List.getElem_append_right (by rw [hlenPref]; omega)]
          have hsub : 2 * m + 1 - 2 * m = 1 := by omega
          simp [hlenPref, hsub]
        · rw [getArr_setArr_ne _ (2 * m + 1) k _ (by omega), getArr_setArr_ne prev (2 * m) k _ (by omega),
            ih.2.2 k (by omega)]
          have hlt : k < (Spec.SLHDSA.wotsBase16MsgDigits (slicePrefixList msg m)).length := by rw [hlenPref]; omega
          rw [list_getD_eq_getElem _ _ _ hlt,
            list_getD_eq_getElem _ _ _ (by rw [List.length_append]; omega),
            List.getElem_append_left hlt]

theorem slhdsa_wots_chain_and_digits_refines (start steps digit : Nat) (out : Array UInt32)
    (msg : GoSlice UInt8) (n : Nat) (hn : n = 16 ∨ n = 24 ∨ n = 32)
    (hmsg : (n : Int) ≤ sLen msg) (hout : Spec.SLHDSA.wotsLen n ≤ out.size) :
    (Spec.GoModel.SLHDSA.wotsChainSpanValid (start : Int) (steps : Int) = true ↔ Spec.SLHDSA.wotsChainSpanValid start steps) ∧
    (digit ≤ Spec.SLHDSA.wotsMaxDigit →
      let (st, sp, ok) := Spec.GoModel.SLHDSA.wotsVerifyChainSpan (digit : Int)
      ok = true ∧ Spec.SLHDSA.wotsVerifySpan digit = some (st.toNat, sp.toNat) ∧
      st.toNat + sp.toNat = Spec.SLHDSA.wotsMaxDigit) ∧
    let (res, ok) := Spec.GoModel.SLHDSA.wotsMsgDigitsVerified out msg (n : Int)
    let specDigits := Spec.SLHDSA.wotsAllDigits (slicePrefixList msg n)
    ok = true ∧ res.size = out.size ∧ specDigits.length = Spec.SLHDSA.wotsLen n ∧
    ∀ k : Nat, k < Spec.SLHDSA.wotsLen n →
      (getArr res (k : Int)).toNat = specDigits.getD k 0 ∧ (getArr res (k : Int)).toNat < 16 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Spec.GoModel.SLHDSA.wotsChainSpanValid Spec.SLHDSA.wotsChainSpanValid Spec.SLHDSA.wotsMaxDigit
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · intro hdig
    unfold Spec.GoModel.SLHDSA.wotsVerifyChainSpan
    unfold Spec.SLHDSA.wotsMaxDigit at hdig ⊢
    have hguard : (decide ((digit : Int) < 0) || decide ((15 : Int) < (digit : Int))) = false := by
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    rw [if_neg (by rw [hguard]; decide)]
    have hs1 : (u32 (digit : Int)).toNat = digit := u32_ofNat_toNat_small digit (by omega)
    have hsub : (15 : Int) - (digit : Int) = ((15 - digit : Nat) : Int) := by omega
    have hs2 : (u32 ((15 : Int) - (digit : Int))).toNat = 15 - digit := by
      rw [hsub]; exact u32_ofNat_toNat_small (15 - digit) (by omega)
    refine ⟨rfl, ?_, by rw [hs1, hs2]; omega⟩
    rw [hs1, hs2]
    unfold Spec.SLHDSA.wotsVerifySpan Spec.SLHDSA.wotsMaxDigit
    simp [hdig]
  · unfold Spec.GoModel.SLHDSA.wotsMsgDigitsVerified
    have hguard : ((((decide ((n : Int) < 16) || decide ((32 : Int) < (n : Int))) ||
        ((((n : Int) != 16) && ((n : Int) != 24)) && ((n : Int) != 32))) || decide (sLen msg < (n : Int))) = false) := by
      rcases hn with rfl | rfl | rfl <;>
        (rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; decide)
    rw [if_neg (by rw [hguard]; decide)]
    dsimp only
    have hlenOut : 2 * n + 3 ≤ out.size := by
      unfold Spec.SLHDSA.wotsLen Spec.SLHDSA.wotsLen1 Spec.SLHDSA.wotsLen2 at hout; exact hout
    have hloop := slhdsa_wotsDigits_loop out msg n hlenOut n (Nat.le_refl n)
    generalize hst : forRange (0 : Int) (n : Int) ((0 : Int), out) (fun i (csum, o) =>
      let v := u8ToInt (sGet msg i)
      let hi := divInt v 16
      let lo := remInt v 16
      let o := setArr o (2 * i) (u32 hi)
      let o := setArr o (2 * i + 1) (u32 lo)
      (csum + ((15 - hi) + (15 - lo)), o)) = st at hloop ⊢
    rcases st with ⟨csum, o⟩
    dsimp only at hloop ⊢
    have hcsNat := hloop.2.1
    let cN := Spec.SLHDSA.wotsChecksum (Spec.SLHDSA.wotsBase16MsgDigits (slicePrefixList msg n))
    have hcLt : cN < 4096 := Spec.SLHDSA.wotsChecksum_fits_three_nibbles (slicePrefixList msg n)
      (by rw [slicePrefixList_length]; unfold Spec.SLHDSA.maxHashN; rcases hn with rfl | rfl | rfl <;> omega)
    have h256 : (256 : Int) = ((256 : Nat) : Int) := rfl
    have h16 : (16 : Int) = ((16 : Nat) : Int) := rfl
    rw [hcsNat, h256, h16, divInt_ofNat cN 256 (by decide), divInt_ofNat cN 16 (by decide),
      remInt_ofNat (cN / 16) 16 (by decide), remInt_ofNat cN 16 (by decide)]
    have ho0 : (2 : Int) * (n : Int) = ((2 * n : Nat) : Int) := by omega
    have ho1 : (2 : Int) * (n : Int) + 1 = ((2 * n + 1 : Nat) : Int) := by omega
    have ho2 : (2 : Int) * (n : Int) + 2 = ((2 * n + 2 : Nat) : Int) := by omega
    rw [ho2, ho1, ho0]
    have hlenAll : (Spec.SLHDSA.wotsAllDigits (slicePrefixList msg n)).length = Spec.SLHDSA.wotsLen n := by
      rw [Spec.SLHDSA.wotsAllDigits_length, slicePrefixList_length]
    refine ⟨rfl, by simp only [size_setArr, hloop.1], hlenAll, ?_⟩
    intro k hk
    have hlenMsg : (Spec.SLHDSA.wotsBase16MsgDigits (slicePrefixList msg n)).length = 2 * n := by
      rw [Spec.SLHDSA.wotsBase16MsgDigits_length, slicePrefixList_length]; rfl
    have heq : (getArr (setArr (setArr (setArr o ((2 * n : Nat) : Int) (u32 ((cN / 256 : Nat) : Int)))
          ((2 * n + 1 : Nat) : Int) (u32 (((cN / 16 % 16) : Nat) : Int)))
          ((2 * n + 2 : Nat) : Int) (u32 ((cN % 16 : Nat) : Int))) (k : Int)).toNat =
        (Spec.SLHDSA.wotsAllDigits (slicePrefixList msg n)).getD k 0 := by
      unfold Spec.SLHDSA.wotsAllDigits Spec.SLHDSA.wotsChecksumDigits
      have hkAll : k < (Spec.SLHDSA.wotsBase16MsgDigits (slicePrefixList msg n) ++ [cN / 256, cN / 16 % 16, cN % 16]).length := by
        rw [List.length_append, hlenMsg]; unfold Spec.SLHDSA.wotsLen Spec.SLHDSA.wotsLen1 Spec.SLHDSA.wotsLen2 at hk; simp; omega
      rw [list_getD_eq_getElem _ _ _ hkAll]
      by_cases hlt : k < 2 * n
      · rw [getArr_setArr_ne _ (2 * n + 2) k _ (by omega), getArr_setArr_ne _ (2 * n + 1) k _ (by omega),
          getArr_setArr_ne _ (2 * n) k _ (by omega), hloop.2.2 k hlt,
          list_getD_eq_getElem _ _ _ (by rw [hlenMsg]; exact hlt),
          List.getElem_append_left (by rw [hlenMsg]; exact hlt)]
      · by_cases hk0 : k = 2 * n
        · subst hk0
          rw [getArr_setArr_ne _ (2 * n + 2) (2 * n) _ (by omega),
            getArr_setArr_ne _ (2 * n + 1) (2 * n) _ (by omega),
            getArr_setArr_same _ (2 * n) _ (by rw [hloop.1]; omega),
            u32_ofNat_toNat_small _ (by omega),
            List.getElem_append_right (by rw [hlenMsg]; omega)]
          simp [hlenMsg]
        · by_cases hk1 : k = 2 * n + 1
          · subst hk1
            rw [getArr_setArr_ne _ (2 * n + 2) (2 * n + 1) _ (by omega),
              getArr_setArr_same _ (2 * n + 1) _ (by rw [size_setArr, hloop.1]; omega),
              u32_ofNat_toNat_small _ (by omega),
              List.getElem_append_right (by rw [hlenMsg]; omega)]
            have hsub : 2 * n + 1 - 2 * n = 1 := by omega
            simp [hlenMsg, hsub]
          · have hk2 : k = 2 * n + 2 := by
              unfold Spec.SLHDSA.wotsLen Spec.SLHDSA.wotsLen1 Spec.SLHDSA.wotsLen2 at hk; omega
            subst hk2
            rw [getArr_setArr_same _ (2 * n + 2) _ (by rw [size_setArr, size_setArr, hloop.1]; omega),
              u32_ofNat_toNat_small _ (by omega),
              List.getElem_append_right (by rw [hlenMsg]; omega)]
            have hsub : 2 * n + 2 - 2 * n = 2 := by omega
            simp [hlenMsg, hsub]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hkAll : k < (Spec.SLHDSA.wotsAllDigits (slicePrefixList msg n)).length := by rw [hlenAll]; exact hk
    rw [list_getD_eq_getElem _ _ _ hkAll]
    exact Spec.SLHDSA.wotsAllDigits_lt_16 (slicePrefixList msg n)
      (by rw [slicePrefixList_length]; unfold Spec.SLHDSA.maxHashN; rcases hn with rfl | rfl | rfl <;> omega)
      _ (List.getElem_mem hkAll)

#print axioms slhdsa_wots_chain_and_digits_refines


-- =============================================================================
-- 6. Spec.GoModel.MLDSA Packing, Hints, and ProbabilisticCT Refinement
--    (vs Spec.MLDSA, Spec.Scalar, Spec.SubtleExt, and Spec.ProbabilisticCT)
-- =============================================================================

private theorem bv64_ult_iff (a b : BitVec 64) :
    BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

private theorem mldsa6_sSet3_get {α : Type} [Inhabited α] (s : GoSlice α) (off : Int)
    (h0 : 0 ≤ off) (hlen : off + 3 ≤ sLen s) (hd : s.off + s.len ≤ s.data.size) (v0 v1 v2 : α) :
    let r := sSet (sSet (sSet s off v0) (off + 1) v1) (off + 2) v2
    r.len = s.len ∧ r.off = s.off ∧ r.data.size = s.data.size ∧
    sGet r off = v0 ∧ sGet r (off + 1) = v1 ∧ sGet r (off + 2) = v2 ∧
    (∀ j : Int, (j < off ∨ off + 3 ≤ j) → sGet r j = sGet s j) := by
  dsimp only; rw [sLen_eq_coe] at hlen
  generalize h1 : sSet s off v0 = s1
  generalize h2 : sSet s1 (off + 1) v1 = s2
  generalize h3 : sSet s2 (off + 2) v2 = s3
  have l1 : s1.len = s.len := by rw [← h1, sSet_len]
  have o1 : s1.off = s.off := by rw [← h1, sSet_off]
  have d1 : s1.data.size = s.data.size := by rw [← h1, sSet_data_size]
  have l2 : s2.len = s.len := by rw [← h2, sSet_len, l1]
  have o2 : s2.off = s.off := by rw [← h2, sSet_off, o1]
  have d2 : s2.data.size = s.data.size := by rw [← h2, sSet_data_size, d1]
  have l3 : s3.len = s.len := by rw [← h3, sSet_len, l2]
  have o3 : s3.off = s.off := by rw [← h3, sSet_off, o2]
  have d3 : s3.data.size = s.data.size := by rw [← h3, sSet_data_size, d2]
  refine ⟨l3, o3, d3, ?_, ?_, ?_, ?_⟩
  · rw [← h3, sGet_sSet_other _ _ _ _ (by omega), ← h2, sGet_sSet_other _ _ _ _ (by omega), ← h1]
    exact sGet_sSet_same s off v0 h0 (by rw [sLen_eq_coe]; omega) (by omega)
  · rw [← h3, sGet_sSet_other _ _ _ _ (by omega), ← h2]
    exact sGet_sSet_same s1 (off + 1) v1 (by omega) (by rw [sLen_eq_coe, l1]; omega) (by rw [o1, d1]; omega)
  · rw [← h3]
    exact sGet_sSet_same s2 (off + 2) v2 (by omega) (by rw [sLen_eq_coe, l2]; omega) (by rw [o2, d2]; omega)
  · intro j hj
    rw [← h3, sGet_sSet_other _ _ _ _ (by omega), ← h2, sGet_sSet_other _ _ _ _ (by omega),
      ← h1, sGet_sSet_other _ _ _ _ (by omega)]

private theorem mldsa6_sSet4_get {α : Type} [Inhabited α] (s : GoSlice α) (off : Int)
    (h0 : 0 ≤ off) (hlen : off + 4 ≤ sLen s) (hd : s.off + s.len ≤ s.data.size) (v0 v1 v2 v3 : α) :
    let r := sSet (sSet (sSet (sSet s off v0) (off + 1) v1) (off + 2) v2) (off + 3) v3
    r.len = s.len ∧ r.off = s.off ∧ r.data.size = s.data.size ∧
    sGet r off = v0 ∧ sGet r (off + 1) = v1 ∧ sGet r (off + 2) = v2 ∧ sGet r (off + 3) = v3 ∧
    (∀ j : Int, (j < off ∨ off + 4 ≤ j) → sGet r j = sGet s j) := by
  dsimp only
  have ha := mldsa6_sSet3_get s off h0 (by omega) hd v0 v1 v2
  dsimp only at ha
  generalize h1 : sSet (sSet (sSet s off v0) (off + 1) v1) (off + 2) v2 = s1 at ha ⊢
  rcases ha with ⟨l1, o1, d1, g0, g1, g2, go⟩
  rw [sLen_eq_coe] at hlen
  refine ⟨by rw [sSet_len, l1], by rw [sSet_off, o1], by rw [sSet_data_size, d1],
    by rw [sGet_sSet_other _ _ _ _ (by omega), g0],
    by rw [sGet_sSet_other _ _ _ _ (by omega), g1],
    by rw [sGet_sSet_other _ _ _ _ (by omega), g2],
    sGet_sSet_same s1 (off + 3) v3 (by omega) (by rw [sLen_eq_coe, l1]; omega) (by rw [o1, d1]; omega),
    fun j hj => by rw [sGet_sSet_other _ _ _ _ (by omega), go j (by omega)]⟩

private theorem mldsa6_sSet5_get {α : Type} [Inhabited α] (s : GoSlice α) (off : Int)
    (h0 : 0 ≤ off) (hlen : off + 5 ≤ sLen s) (hd : s.off + s.len ≤ s.data.size) (v0 v1 v2 v3 v4 : α) :
    let r := sSet (sSet (sSet (sSet (sSet s off v0) (off + 1) v1) (off + 2) v2) (off + 3) v3) (off + 4) v4
    r.len = s.len ∧ r.off = s.off ∧ r.data.size = s.data.size ∧
    sGet r off = v0 ∧ sGet r (off + 1) = v1 ∧ sGet r (off + 2) = v2 ∧ sGet r (off + 3) = v3 ∧ sGet r (off + 4) = v4 ∧
    (∀ j : Int, (j < off ∨ off + 5 ≤ j) → sGet r j = sGet s j) := by
  dsimp only
  have ha := mldsa6_sSet4_get s off h0 (by omega) hd v0 v1 v2 v3
  dsimp only at ha
  generalize h1 : sSet (sSet (sSet (sSet s off v0) (off + 1) v1) (off + 2) v2) (off + 3) v3 = s1 at ha ⊢
  rcases ha with ⟨l1, o1, d1, g0, g1, g2, g3, go⟩
  rw [sLen_eq_coe] at hlen
  refine ⟨by rw [sSet_len, l1], by rw [sSet_off, o1], by rw [sSet_data_size, d1],
    by rw [sGet_sSet_other _ _ _ _ (by omega), g0],
    by rw [sGet_sSet_other _ _ _ _ (by omega), g1],
    by rw [sGet_sSet_other _ _ _ _ (by omega), g2],
    by rw [sGet_sSet_other _ _ _ _ (by omega), g3],
    sGet_sSet_same s1 (off + 4) v4 (by omega) (by rw [sLen_eq_coe, l1]; omega) (by rw [o1, d1]; omega),
    fun j hj => by rw [sGet_sSet_other _ _ _ _ (by omega), go j (by omega)]⟩

private theorem mldsa6_sSet9_get {α : Type} [Inhabited α] (s : GoSlice α) (off : Int)
    (h0 : 0 ≤ off) (hlen : off + 9 ≤ sLen s) (hd : s.off + s.len ≤ s.data.size)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 : α) :
    let r := sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet s off v0)
      (off + 1) v1) (off + 2) v2) (off + 3) v3) (off + 4) v4) (off + 5) v5) (off + 6) v6) (off + 7) v7) (off + 8) v8
    r.len = s.len ∧ r.off = s.off ∧ r.data.size = s.data.size ∧
    sGet r off = v0 ∧ sGet r (off + 1) = v1 ∧ sGet r (off + 2) = v2 ∧ sGet r (off + 3) = v3 ∧
    sGet r (off + 4) = v4 ∧ sGet r (off + 5) = v5 ∧ sGet r (off + 6) = v6 ∧ sGet r (off + 7) = v7 ∧
    sGet r (off + 8) = v8 ∧
    (∀ j : Int, (j < off ∨ off + 9 ≤ j) → sGet r j = sGet s j) := by
  dsimp only
  have ha := mldsa6_sSet5_get s off h0 (by omega) hd v0 v1 v2 v3 v4
  dsimp only at ha
  generalize h1 : sSet (sSet (sSet (sSet (sSet s off v0) (off + 1) v1) (off + 2) v2) (off + 3) v3) (off + 4) v4 = s1 at ha ⊢
  rcases ha with ⟨l1, o1, d1, g0, g1, g2, g3, g4, go1⟩
  have hb := mldsa6_sSet4_get s1 (off + 5) (by omega) (by rw [sLen_eq_coe, l1]; rw [sLen_eq_coe] at hlen; omega)
    (by rw [o1, l1, d1]; exact hd) v5 v6 v7 v8
  dsimp only at hb
  rw [show off + 5 + 1 = off + 6 by omega, show off + 5 + 2 = off + 7 by omega,
    show off + 5 + 3 = off + 8 by omega] at hb
  rcases hb with ⟨l2, o2, d2, g5, g6, g7, g8, go2⟩
  refine ⟨by rw [l2, l1], by rw [o2, o1], by rw [d2, d1],
    by rw [go2 off (by omega), g0], by rw [go2 (off + 1) (by omega), g1],
    by rw [go2 (off + 2) (by omega), g2], by rw [go2 (off + 3) (by omega), g3],
    by rw [go2 (off + 4) (by omega), g4], g5, g6, g7, g8,
    fun j hj => by rw [go2 j (by omega), go1 j (by omega)]⟩

private theorem mldsa6_sSet13_get {α : Type} [Inhabited α] (s : GoSlice α)
    (hlen : 13 ≤ sLen s) (hd : s.off + s.len ≤ s.data.size)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : α) :
    let r := sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet s 0 v0)
      1 v1) 2 v2) 3 v3) 4 v4) 5 v5) 6 v6) 7 v7) 8 v8) 9 v9) 10 v10) 11 v11) 12 v12
    r.len = s.len ∧ r.off = s.off ∧ r.data.size = s.data.size ∧
    sGet r 0 = v0 ∧ sGet r 1 = v1 ∧ sGet r 2 = v2 ∧ sGet r 3 = v3 ∧
    sGet r 4 = v4 ∧ sGet r 5 = v5 ∧ sGet r 6 = v6 ∧ sGet r 7 = v7 ∧
    sGet r 8 = v8 ∧ sGet r 9 = v9 ∧ sGet r 10 = v10 ∧ sGet r 11 = v11 ∧ sGet r 12 = v12 := by
  dsimp only
  have ha := mldsa6_sSet9_get s 0 (by decide) (by omega) hd v0 v1 v2 v3 v4 v5 v6 v7 v8
  dsimp only at ha
  rw [show (0 : Int) + 1 = 1 from rfl, show (0 : Int) + 2 = 2 from rfl, show (0 : Int) + 3 = 3 from rfl,
    show (0 : Int) + 4 = 4 from rfl, show (0 : Int) + 5 = 5 from rfl, show (0 : Int) + 6 = 6 from rfl,
    show (0 : Int) + 7 = 7 from rfl, show (0 : Int) + 8 = 8 from rfl] at ha
  generalize sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet s 0 v0) 1 v1) 2 v2) 3 v3) 4 v4) 5 v5) 6 v6) 7 v7) 8 v8 = s1 at ha ⊢
  rcases ha with ⟨l1, o1, d1, g0, g1, g2, g3, g4, g5, g6, g7, g8, _⟩
  have hb := mldsa6_sSet4_get s1 9 (by decide) (by rw [sLen_eq_coe, l1]; rw [sLen_eq_coe] at hlen; omega)
    (by rw [o1, l1, d1]; exact hd) v9 v10 v11 v12
  dsimp only at hb
  rw [show (9 : Int) + 1 = 10 from rfl, show (9 : Int) + 2 = 11 from rfl, show (9 : Int) + 3 = 12 from rfl] at hb
  rcases hb with ⟨l2, o2, d2, g9, g10, g11, g12, go2⟩
  exact ⟨by rw [l2, l1], by rw [o2, o1], by rw [d2, d1],
    by rw [go2 0 (by omega), g0], by rw [go2 1 (by omega), g1], by rw [go2 2 (by omega), g2],
    by rw [go2 3 (by omega), g3], by rw [go2 4 (by omega), g4], by rw [go2 5 (by omega), g5],
    by rw [go2 6 (by omega), g6], by rw [go2 7 (by omega), g7], by rw [go2 8 (by omega), g8],
    g9, g10, g11, g12⟩

private theorem mldsa6_getArr_setArr_same_int {α : Type} [Inhabited α] (a : Array α) (i : Int) (v : α)
    (h0 : 0 ≤ i) (hi : i < (a.size : Int)) : getArr (setArr a i v) i = v := by
  have h : i = (i.toNat : Int) := by omega
  rw [h]; exact getArr_setArr_same a i.toNat v (by omega)

private theorem mldsa6_getArr_setArr_ne_int {α : Type} [Inhabited α] (a : Array α) (i j : Int) (v : α)
    (h0 : 0 ≤ i) (hj0 : 0 ≤ j) (hne : i ≠ j) : getArr (setArr a i v) j = getArr a j := by
  have hi : i = (i.toNat : Int) := by omega
  have hj : j = (j.toNat : Int) := by omega
  rw [hi, hj]; exact getArr_setArr_ne a i.toNat j.toNat v (by omega)

private theorem mldsa6_setArr8_get {α : Type} [Inhabited α] (t : Array α) (ht : t.size = 8)
    (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    let r := setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr t 0 v0) 1 v1) 2 v2) 3 v3) 4 v4) 5 v5) 6 v6) 7 v7
    r.size = 8 ∧
    getArr r 0 = v0 ∧ getArr r 1 = v1 ∧ getArr r 2 = v2 ∧ getArr r 3 = v3 ∧
    getArr r 4 = v4 ∧ getArr r 5 = v5 ∧ getArr r 6 = v6 ∧ getArr r 7 = v7 := by
  dsimp only
  generalize h0 : setArr t 0 v0 = a0
  generalize h1 : setArr a0 1 v1 = a1
  generalize h2 : setArr a1 2 v2 = a2
  generalize h3 : setArr a2 3 v3 = a3
  generalize h4 : setArr a3 4 v4 = a4
  generalize h5 : setArr a4 5 v5 = a5
  generalize h6 : setArr a5 6 v6 = a6
  generalize h7 : setArr a6 7 v7 = a7
  have s0 : a0.size = 8 := by rw [← h0, size_setArr, ht]
  have s1 : a1.size = 8 := by rw [← h1, size_setArr, s0]
  have s2 : a2.size = 8 := by rw [← h2, size_setArr, s1]
  have s3 : a3.size = 8 := by rw [← h3, size_setArr, s2]
  have s4 : a4.size = 8 := by rw [← h4, size_setArr, s3]
  have s5 : a5.size = 8 := by rw [← h5, size_setArr, s4]
  have s6 : a6.size = 8 := by rw [← h6, size_setArr, s5]
  have s7 : a7.size = 8 := by rw [← h7, size_setArr, s6]
  refine ⟨s7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h7, mldsa6_getArr_setArr_ne_int _ 7 0 _ (by omega) (by omega) (by omega),
      ← h6, mldsa6_getArr_setArr_ne_int _ 6 0 _ (by omega) (by omega) (by omega),
      ← h5, mldsa6_getArr_setArr_ne_int _ 5 0 _ (by omega) (by omega) (by omega),
      ← h4, mldsa6_getArr_setArr_ne_int _ 4 0 _ (by omega) (by omega) (by omega),
      ← h3, mldsa6_getArr_setArr_ne_int _ 3 0 _ (by omega) (by omega) (by omega),
      ← h2, mldsa6_getArr_setArr_ne_int _ 2 0 _ (by omega) (by omega) (by omega),
      ← h1, mldsa6_getArr_setArr_ne_int _ 1 0 _ (by omega) (by omega) (by omega),
      ← h0, mldsa6_getArr_setArr_same_int t 0 v0 (by omega) (by omega)]
  · rw [← h7, mldsa6_getArr_setArr_ne_int _ 7 1 _ (by omega) (by omega) (by omega),
      ← h6, mldsa6_getArr_setArr_ne_int _ 6 1 _ (by omega) (by omega) (by omega),
      ← h5, mldsa6_getArr_setArr_ne_int _ 5 1 _ (by omega) (by omega) (by omega),
      ← h4, mldsa6_getArr_setArr_ne_int _ 4 1 _ (by omega) (by omega) (by omega),
      ← h3, mldsa6_getArr_setArr_ne_int _ 3 1 _ (by omega) (by omega) (by omega),
      ← h2, mldsa6_getArr_setArr_ne_int _ 2 1 _ (by omega) (by omega) (by omega),
      ← h1, mldsa6_getArr_setArr_same_int a0 1 v1 (by omega) (by omega)]
  · rw [← h7, mldsa6_getArr_setArr_ne_int _ 7 2 _ (by omega) (by omega) (by omega),
      ← h6, mldsa6_getArr_setArr_ne_int _ 6 2 _ (by omega) (by omega) (by omega),
      ← h5, mldsa6_getArr_setArr_ne_int _ 5 2 _ (by omega) (by omega) (by omega),
      ← h4, mldsa6_getArr_setArr_ne_int _ 4 2 _ (by omega) (by omega) (by omega),
      ← h3, mldsa6_getArr_setArr_ne_int _ 3 2 _ (by omega) (by omega) (by omega),
      ← h2, mldsa6_getArr_setArr_same_int a1 2 v2 (by omega) (by omega)]
  · rw [← h7, mldsa6_getArr_setArr_ne_int _ 7 3 _ (by omega) (by omega) (by omega),
      ← h6, mldsa6_getArr_setArr_ne_int _ 6 3 _ (by omega) (by omega) (by omega),
      ← h5, mldsa6_getArr_setArr_ne_int _ 5 3 _ (by omega) (by omega) (by omega),
      ← h4, mldsa6_getArr_setArr_ne_int _ 4 3 _ (by omega) (by omega) (by omega),
      ← h3, mldsa6_getArr_setArr_same_int a2 3 v3 (by omega) (by omega)]
  · rw [← h7, mldsa6_getArr_setArr_ne_int _ 7 4 _ (by omega) (by omega) (by omega),
      ← h6, mldsa6_getArr_setArr_ne_int _ 6 4 _ (by omega) (by omega) (by omega),
      ← h5, mldsa6_getArr_setArr_ne_int _ 5 4 _ (by omega) (by omega) (by omega),
      ← h4, mldsa6_getArr_setArr_same_int a3 4 v4 (by omega) (by omega)]
  · rw [← h7, mldsa6_getArr_setArr_ne_int _ 7 5 _ (by omega) (by omega) (by omega),
      ← h6, mldsa6_getArr_setArr_ne_int _ 6 5 _ (by omega) (by omega) (by omega),
      ← h5, mldsa6_getArr_setArr_same_int a4 5 v5 (by omega) (by omega)]
  · rw [← h7, mldsa6_getArr_setArr_ne_int _ 7 6 _ (by omega) (by omega) (by omega),
      ← h6, mldsa6_getArr_setArr_same_int a5 6 v6 (by omega) (by omega)]
  · rw [← h7, mldsa6_getArr_setArr_same_int a6 7 v7 (by omega) (by omega)]

private theorem mldsa6_forRangeCtl_empty {σ ρ : Type} (start stop : Int) (st : σ)
    (body : Int → σ → LoopCtl σ ρ) (h : stop ≤ start) :
    forRangeCtl start stop st body = .cont st := by
  unfold forRangeCtl
  rw [if_neg (by omega)]

private theorem mldsa6_forRangeCtl_step {σ ρ : Type} (start stop : Int) (st : σ)
    (body : Int → σ → LoopCtl σ ρ) (h : start < stop) :
    forRangeCtl start stop st body =
      match body start st with
      | .cont next => forRangeCtl (start + 1) stop next body
      | .brk next => .brk next
      | .ret r => .ret r := by
  unfold forRangeCtl
  rw [if_pos h]
  have hdiff : (stop - start).toNat = (stop - (start + 1)).toNat + 1 := by omega
  rw [hdiff]
  by_cases h2 : start + 1 < stop
  · cases hstep : body start st with
    | cont next =>
      dsimp only; rw [if_pos h2]
      change (match body start st with | LoopCtl.cont next => _ | LoopCtl.brk next => LoopCtl.brk next | LoopCtl.ret r => LoopCtl.ret r) = _
      rw [hstep]
    | brk next =>
      dsimp only
      change (match body start st with | LoopCtl.cont next => _ | LoopCtl.brk next => LoopCtl.brk next | LoopCtl.ret r => LoopCtl.ret r) = _
      rw [hstep]
    | ret r =>
      dsimp only
      change (match body start st with | LoopCtl.cont next => _ | LoopCtl.brk next => LoopCtl.brk next | LoopCtl.ret r => LoopCtl.ret r) = _
      rw [hstep]
  · have h0 : (stop - (start + 1)).toNat = 0 := by omega
    rw [h0]
    cases hstep : body start st with
    | cont next =>
      dsimp only; rw [if_neg h2]
      change (match body start st with | LoopCtl.cont next => LoopCtl.cont next | LoopCtl.brk next => LoopCtl.brk next | LoopCtl.ret r => LoopCtl.ret r) = _
      rw [hstep]
    | brk next =>
      dsimp only
      change (match body start st with | LoopCtl.cont next => LoopCtl.cont next | LoopCtl.brk next => LoopCtl.brk next | LoopCtl.ret r => LoopCtl.ret r) = _
      rw [hstep]
    | ret r =>
      dsimp only
      change (match body start st with | LoopCtl.cont next => LoopCtl.cont next | LoopCtl.brk next => LoopCtl.brk next | LoopCtl.ret r => LoopCtl.ret r) = _
      rw [hstep]

private theorem mldsa6_sliceRange_eq (b : GoSlice UInt8) (lo hi : Int)
    (hlo : 0 ≤ lo) (hle : lo ≤ hi) (hhi : hi ≤ sLen b) :
    Spec.GoModel.MLDSA.sliceRange b lo hi = subSlice b lo hi := by
  unfold Spec.GoModel.MLDSA.sliceRange
  have h1 : decide (lo < 0) = false := decide_eq_false (by omega)
  have h2 : decide (hi < lo) = false := decide_eq_false (by omega)
  have h3 : decide (sLen b < hi) = false := decide_eq_false (by omega)
  simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem mldsa6_allZeroBytes_loop (b : GoSlice UInt8) :
    ∀ (n : Nat) (lo : Int),
      (match forRangeCtl lo (lo + (n : Int)) () (fun (i : Int) () =>
        if ((sGet b i) != (0 : UInt8)) then LoopCtl.ret false else LoopCtl.cont ()) with
       | LoopCtl.ret r => r
       | LoopCtl.brk () | LoopCtl.cont () => true) = true ↔
      ∀ k : Nat, k < n → sGet b (lo + (k : Int)) = 0
  | 0, lo => by
    have h0 : lo + ((0 : Nat) : Int) = lo := by omega
    rw [h0, mldsa6_forRangeCtl_empty lo lo () _ (by omega)]
    exact ⟨fun _ _ hk => by omega, fun _ => rfl⟩
  | n + 1, lo => by
    rw [mldsa6_forRangeCtl_step lo (lo + ((n + 1 : Nat) : Int)) () _ (by omega)]
    have hsum : lo + ((n + 1 : Nat) : Int) = (lo + 1) + (n : Int) := by omega
    rw [hsum]
    by_cases hz : sGet b lo = 0
    · have hne : ((sGet b lo) != (0 : UInt8)) = false := by rw [hz]; decide
      rw [hne, if_neg Bool.false_ne_true]
      dsimp only
      rw [mldsa6_allZeroBytes_loop b n (lo + 1)]
      constructor
      · intro hall k hk
        cases k with
        | zero => simpa using hz
        | succ m =>
          have h1 : lo + ((m + 1 : Nat) : Int) = (lo + 1) + (m : Int) := by omega
          rw [h1]; exact hall m (by omega)
      · intro hall k hk
        have h1 : (lo + 1) + (k : Int) = lo + ((k + 1 : Nat) : Int) := by omega
        rw [h1]; exact hall (k + 1) (by omega)
    · have hne : ((sGet b lo) != (0 : UInt8)) = true := by
        simp only [bne_iff_ne, ne_eq]; exact hz
      rw [hne, if_pos rfl]
      dsimp only
      constructor
      · intro hf; cases hf
      · intro hall
        exfalso
        have h0 := hall 0 (by omega)
        simp at h0
        exact hz h0

private theorem mldsa6_unpackNibbles_bv (b : UInt8) :
    (Spec.GoModel.MLDSA.unpackNibbles b).1.toBitVec = b.toBitVec &&& 15#8 ∧
    (Spec.GoModel.MLDSA.unpackNibbles b).2.toBitVec = b.toBitVec >>> 4 ∧
    (Spec.GoModel.MLDSA.unpackNibbles b).1.toNat < 16 ∧
    (Spec.GoModel.MLDSA.unpackNibbles b).2.toNat < 16 ∧
    ((Spec.GoModel.MLDSA.unpackNibbles b).1 ||| shlU8 (Spec.GoModel.MLDSA.unpackNibbles b).2 4) = b := by
  unfold Spec.GoModel.MLDSA.unpackNibbles Spec.GoModel.MLDSA.unpackNibblesPacked
  dsimp only
  have hlo : (u16ToU8 (remU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)).toBitVec =
      b.toBitVec &&& 15#8 := by
    rw [u16ToU8_toBitVec, remU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, UInt8.toBitVec_and, shrU8_toBitVec _ 4 (by decide),
      show (15 : UInt8).toBitVec = 15#8 from rfl]
    bv_decide
  have hhi : (u16ToU8 (divU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)).toBitVec =
      b.toBitVec >>> 4 := by
    rw [u16ToU8_toBitVec, divU16_256_toBitVec, UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide),
      u8ToU16_toBitVec, u8ToU16_toBitVec, UInt8.toBitVec_and, shrU8_toBitVec _ 4 (by decide),
      show (15 : UInt8).toBitVec = 15#8 from rfl]
    bv_decide
  have hloLt : (u16ToU8 (remU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)).toNat < 16 := by
    have h16 : (16 : Nat) = (16#8).toNat := rfl
    rw [uint8_toNat_eq_bv, h16, ← bv8_ult_iff, hlo]; bv_decide
  have hhiLt : (u16ToU8 (divU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)).toNat < 16 := by
    have h16 : (16 : Nat) = (16#8).toNat := rfl
    rw [uint8_toNat_eq_bv, h16, ← bv8_ult_iff, hhi]; bv_decide
  have hrec : ((u16ToU8 (remU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)) |||
      shlU8 (u16ToU8 (divU16 (u8ToU16 (b &&& 15) ||| shlU16 (u8ToU16 (shrU8 b 4)) 8) 256)) 4) = b := by
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_or, shlU8_toBitVec _ 4 (by decide), hlo, hhi]
    bv_decide
  exact ⟨hlo, hhi, hloLt, hhiLt, hrec⟩

theorem mldsa_constants_and_allZeroBytes_refines (b : GoSlice UInt8) (x : UInt64) (byte : UInt8) :
    Spec.GoModel.MLDSA.maxK = 8 ∧
    Spec.GoModel.MLDSA.packT0Half.toInt = (Spec.ProbabilisticCT.mldsaHalfPowD : Int) ∧
    Spec.GoModel.MLDSA.packZ18Gamma1.toInt = (Spec.ProbabilisticCT.mldsa44Gamma1 : Int) ∧
    Spec.GoModel.MLDSA.packZ20Gamma1.toInt = (Spec.ProbabilisticCT.mldsa65Gamma1 : Int) ∧
    Spec.GoModel.MLDSA.packZ20Gamma1.toInt = (Spec.ProbabilisticCT.mldsa87Gamma1 : Int) ∧
    Spec.GoModel.MLDSA.polyT0Bytes = (256 * Spec.ProbabilisticCT.mldsaD / 8 : Nat) ∧
    Spec.GoModel.MLDSA.polyT1Bytes = (256 * (23 - Spec.ProbabilisticCT.mldsaD) / 8 : Nat) ∧
    (Spec.GoModel.MLDSA.lowBitU64 x).toNat = x.toNat % 2 ∧
    (Spec.GoModel.MLDSA.allZeroBytes b = true ↔
      Spec.SubtleExt.isZeroized (0 : UInt8) b.len (fun i => sGet b (i : Int))) ∧
    ((Spec.GoModel.MLDSA.unpackNibbles byte).1.toNat < 16 ∧
     (Spec.GoModel.MLDSA.unpackNibbles byte).2.toNat < 16 ∧
     ((Spec.GoModel.MLDSA.unpackNibbles byte).1 ||| shlU8 (Spec.GoModel.MLDSA.unpackNibbles byte).2 4) = byte) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.MLDSA.lowBitU64
    change (x.toBitVec &&& 1#64).toNat = x.toBitVec.toNat % 2
    rw [BitVec.toNat_and]
    change x.toBitVec.toNat &&& 1 = x.toBitVec.toNat % 2
    exact Nat.and_one_is_mod x.toBitVec.toNat
  · unfold Spec.GoModel.MLDSA.allZeroBytes Spec.SubtleExt.isZeroized
    dsimp only
    rw [sLen_eq_coe, show (b.len : Int) = (0 : Int) + (b.len : Int) by omega]
    exact (mldsa6_allZeroBytes_loop b b.len 0).trans (by
      constructor <;> (intro h i hi; simpa [Int.zero_add] using h i hi))
  · have h := mldsa6_unpackNibbles_bv byte
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

#print axioms Spec.Refinement.RootKEMSign.mldsa_constants_and_allZeroBytes_refines

-- -----------------------------------------------------------------------------
-- 6.1 packT1 / unpackT1 Refinement (10-bit packing + FIPS 204 Power2Round)
-- -----------------------------------------------------------------------------

private theorem mldsa6_t1_block_roundtrip_bv (c0 c1 c2 c3 : BitVec 32)
    (h0 : BitVec.ult c0 1024#32 = true) (h1 : BitVec.ult c1 1024#32 = true)
    (h2 : BitVec.ult c2 1024#32 = true) (h3 : BitVec.ult c3 1024#32 = true) :
    let b0 := (c0 &&& 255#32).truncate 8
    let b1 := (((c0 >>> 8) ||| (c1 <<< 2)) &&& 255#32).truncate 8
    let b2 := (((c1 >>> 6) ||| (c2 <<< 4)) &&& 255#32).truncate 8
    let b3 := (((c2 >>> 4) ||| (c3 <<< 6)) &&& 255#32).truncate 8
    let b4 := ((c3 >>> 2) &&& 255#32).truncate 8
    let u0 := (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& 1023#32
    let u1 := ((b1.zeroExtend 32 >>> 2) ||| (b2.zeroExtend 32 <<< 6)) &&& 1023#32
    let u2 := ((b2.zeroExtend 32 >>> 4) ||| (b3.zeroExtend 32 <<< 4)) &&& 1023#32
    let u3 := ((b3.zeroExtend 32 >>> 6) ||| (b4.zeroExtend 32 <<< 2)) &&& 1023#32
    let lo := u0 ||| (u1 <<< 16)
    let hi := u2 ||| (u3 <<< 16)
    (lo &&& 65535#32) = c0 ∧ (lo >>> 16) = c1 ∧
    (hi &&& 65535#32) = c2 ∧ (hi >>> 16) = c3 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem mldsa6_unpackT1_pair_bounds_bv (b0 b1 b2 : BitVec 8) :
    let u0 := (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& 1023#32
    let u1 := ((b1.zeroExtend 32 >>> 2) ||| (b2.zeroExtend 32 <<< 6)) &&& 1023#32
    let lo := u0 ||| (u1 <<< 16)
    let v0 := ((b0.zeroExtend 32 >>> 4) ||| (b1.zeroExtend 32 <<< 4)) &&& 1023#32
    let v1 := ((b1.zeroExtend 32 >>> 6) ||| (b2.zeroExtend 32 <<< 2)) &&& 1023#32
    let hi := v0 ||| (v1 <<< 16)
    BitVec.ult (lo &&& 65535#32) 1024#32 = true ∧
    BitVec.ult (lo >>> 16) 1024#32 = true ∧
    BitVec.ult (hi &&& 65535#32) 1024#32 = true ∧
    BitVec.ult (hi >>> 16) 1024#32 = true := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem mldsa6_i32_nonneg_lt_1024 (x : Int32) :
    (0 ≤ x.toInt ∧ x.toInt < 1024) ↔ BitVec.ult x.toBitVec 1024#32 = true := by
  rw [int32_toInt_eq_bv, bv32_ult_iff, BitVec.toInt_eq_toNat_cond]
  have hx := x.toBitVec.isLt
  change _ ↔ x.toBitVec.toNat < 1024
  split <;> omega

private theorem mldsa6_packT1_loop (dst : GoSlice UInt8) (a : Spec.GoModel.MLDSA.poly)
    (hlen : 320 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 64 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let c0 : UInt32 := i32ToU32 (getArr a (4 * i))
        let c1 : UInt32 := i32ToU32 (getArr a (4 * i + 1))
        let c2 : UInt32 := i32ToU32 (getArr a (4 * i + 2))
        let c3 : UInt32 := i32ToU32 (getArr a (4 * i + 3))
        let off : Int := 5 * i
        let d := sSet d off (u32ToU8 (c0 &&& 255))
        let d := sSet d (off + 1) (u32ToU8 ((shrU32 c0 8 ||| shlU32 c1 2) &&& 255))
        let d := sSet d (off + 2) (u32ToU8 ((shrU32 c1 6 ||| shlU32 c2 4) &&& 255))
        let d := sSet d (off + 3) (u32ToU8 ((shrU32 c2 4 ||| shlU32 c3 6) &&& 255))
        sSet d (off + 4) (u32ToU8 (shrU32 c3 2 &&& 255)))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        let c0 := (getArr a ((4 * i : Nat) : Int)).toBitVec
        let c1 := (getArr a ((4 * i + 1 : Nat) : Int)).toBitVec
        let c2 := (getArr a ((4 * i + 2 : Nat) : Int)).toBitVec
        let c3 := (getArr a ((4 * i + 3 : Nat) : Int)).toBitVec
        (sGet r ((5 * i : Nat) : Int)).toBitVec = (c0 &&& 255#32).truncate 8 ∧
        (sGet r ((5 * i + 1 : Nat) : Int)).toBitVec = (((c0 >>> 8) ||| (c1 <<< 2)) &&& 255#32).truncate 8 ∧
        (sGet r ((5 * i + 2 : Nat) : Int)).toBitVec = (((c1 >>> 6) ||| (c2 <<< 4)) &&& 255#32).truncate 8 ∧
        (sGet r ((5 * i + 3 : Nat) : Int)).toBitVec = (((c2 >>> 4) ||| (c3 <<< 6)) &&& 255#32).truncate 8 ∧
        (sGet r ((5 * i + 4 : Nat) : Int)).toBitVec = ((c3 >>> 2) &&& 255#32).truncate 8
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_packT1_loop dst a hlen hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    rw [sLen_eq_coe] at hlen
    have hs := mldsa6_sSet5_get prev (5 * (n : Int)) (by omega)
      (by rw [sLen_eq_coe, ih.1]; omega) (by rw [ih.1, ih.2.1, ih.2.2.1]; exact hd)
      (u32ToU8 (i32ToU32 (getArr a (4 * (n : Int))) &&& 255))
      (u32ToU8 ((shrU32 (i32ToU32 (getArr a (4 * (n : Int)))) 8 ||| shlU32 (i32ToU32 (getArr a (4 * (n : Int) + 1))) 2) &&& 255))
      (u32ToU8 ((shrU32 (i32ToU32 (getArr a (4 * (n : Int) + 1))) 6 ||| shlU32 (i32ToU32 (getArr a (4 * (n : Int) + 2))) 4) &&& 255))
      (u32ToU8 ((shrU32 (i32ToU32 (getArr a (4 * (n : Int) + 2))) 4 ||| shlU32 (i32ToU32 (getArr a (4 * (n : Int) + 3))) 6) &&& 255))
      (u32ToU8 (shrU32 (i32ToU32 (getArr a (4 * (n : Int) + 3))) 2 &&& 255))
    dsimp only at hs
    rcases hs with ⟨sl, so, sd, g0, g1, g2, g3, g4, go⟩
    refine ⟨by rw [sl, ih.1], by rw [so, ih.2.1], by rw [sd, ih.2.2.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      have hi0 : (4 : Int) * (i : Int) = ((4 * i : Nat) : Int) := by omega
      have hi1 : (4 : Int) * (i : Int) + 1 = ((4 * i + 1 : Nat) : Int) := by omega
      have hi2 : (4 : Int) * (i : Int) + 2 = ((4 * i + 2 : Nat) : Int) := by omega
      have hi3 : (4 : Int) * (i : Int) + 3 = ((4 * i + 3 : Nat) : Int) := by omega
      rw [show ((5 * i : Nat) : Int) = 5 * (i : Int) by omega,
        show ((5 * i + 1 : Nat) : Int) = 5 * (i : Int) + 1 by omega,
        show ((5 * i + 2 : Nat) : Int) = 5 * (i : Int) + 2 by omega,
        show ((5 * i + 3 : Nat) : Int) = 5 * (i : Int) + 3 by omega,
        show ((5 * i + 4 : Nat) : Int) = 5 * (i : Int) + 4 by omega,
        g0, g1, g2, g3, g4, hi3, hi2, hi1, hi0]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 8 (by decide), shlU32_toBitVec _ 2 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 6 (by decide), shlU32_toBitVec _ 4 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 4 (by decide), shlU32_toBitVec _ 6 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 2 (by decide)]; rfl
    · rw [go ((5 * i : Nat) : Int) (Or.inl (by omega)), go ((5 * i + 1 : Nat) : Int) (Or.inl (by omega)),
        go ((5 * i + 2 : Nat) : Int) (Or.inl (by omega)), go ((5 * i + 3 : Nat) : Int) (Or.inl (by omega)),
        go ((5 * i + 4 : Nat) : Int) (Or.inl (by omega))]
      exact ih.2.2.2 i (by omega)

private theorem mldsa6_unpackT1_loop (dst : Spec.GoModel.MLDSA.poly) (src : GoSlice UInt8)
    (hd : dst.size = 256) :
    ∀ (n : Nat), n ≤ 64 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let off : Int := 5 * i
        let lo : UInt32 := Spec.GoModel.MLDSA.unpackT1PairLo (sGet src off) (sGet src (off + 1)) (sGet src (off + 2))
        let hi : UInt32 := Spec.GoModel.MLDSA.unpackT1PairHi (sGet src (off + 2)) (sGet src (off + 3)) (sGet src (off + 4))
        let d := setArr d (4 * i) (u32ToI32 (remU32 lo 65536))
        let d := setArr d (4 * i + 1) (u32ToI32 (divU32 lo 65536))
        let d := setArr d (4 * i + 2) (u32ToI32 (remU32 hi 65536))
        setArr d (4 * i + 3) (u32ToI32 (divU32 hi 65536)))
      r.size = 256 ∧
      ∀ i : Nat, i < n →
        let b0 := (sGet src ((5 * i : Nat) : Int)).toBitVec
        let b1 := (sGet src ((5 * i + 1 : Nat) : Int)).toBitVec
        let b2 := (sGet src ((5 * i + 2 : Nat) : Int)).toBitVec
        let b3 := (sGet src ((5 * i + 3 : Nat) : Int)).toBitVec
        let b4 := (sGet src ((5 * i + 4 : Nat) : Int)).toBitVec
        let lo := ((b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& 1023#32) |||
                  ((((b1.zeroExtend 32 >>> 2) ||| (b2.zeroExtend 32 <<< 6)) &&& 1023#32) <<< 16)
        let hi := (((b2.zeroExtend 32 >>> 4) ||| (b3.zeroExtend 32 <<< 4)) &&& 1023#32) |||
                  ((((b3.zeroExtend 32 >>> 6) ||| (b4.zeroExtend 32 <<< 2)) &&& 1023#32) <<< 16)
        (getArr r ((4 * i : Nat) : Int)).toBitVec = lo &&& 65535#32 ∧
        (getArr r ((4 * i + 1 : Nat) : Int)).toBitVec = lo >>> 16 ∧
        (getArr r ((4 * i + 2 : Nat) : Int)).toBitVec = hi &&& 65535#32 ∧
        (getArr r ((4 * i + 3 : Nat) : Int)).toBitVec = hi >>> 16
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_unpackT1_loop dst src hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    have hidx0 : (4 : Int) * (n : Int) = ((4 * n : Nat) : Int) := by omega
    have hidx1 : (4 : Int) * (n : Int) + 1 = ((4 * n + 1 : Nat) : Int) := by omega
    have hidx2 : (4 : Int) * (n : Int) + 2 = ((4 * n + 2 : Nat) : Int) := by omega
    have hidx3 : (4 : Int) * (n : Int) + 3 = ((4 * n + 3 : Nat) : Int) := by omega
    have ho0 : (5 : Int) * (n : Int) = ((5 * n : Nat) : Int) := by omega
    have ho1 : (5 : Int) * (n : Int) + 1 = ((5 * n + 1 : Nat) : Int) := by omega
    have ho2 : (5 : Int) * (n : Int) + 2 = ((5 * n + 2 : Nat) : Int) := by omega
    have ho3 : (5 : Int) * (n : Int) + 3 = ((5 * n + 3 : Nat) : Int) := by omega
    have ho4 : (5 : Int) * (n : Int) + 4 = ((5 * n + 4 : Nat) : Int) := by omega
    rw [hidx3, hidx2, hidx1, hidx0, ho4, ho3, ho2, ho1, ho0]
    refine ⟨by simp only [size_setArr, ih.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      have hlo : (Spec.GoModel.MLDSA.unpackT1PairLo (sGet src ((5 * i : Nat) : Int))
            (sGet src ((5 * i + 1 : Nat) : Int)) (sGet src ((5 * i + 2 : Nat) : Int))).toBitVec =
          (((sGet src ((5 * i : Nat) : Int)).toBitVec.zeroExtend 32 ||| ((sGet src ((5 * i + 1 : Nat) : Int)).toBitVec.zeroExtend 32 <<< 8)) &&& 1023#32) |||
          (((((sGet src ((5 * i + 1 : Nat) : Int)).toBitVec.zeroExtend 32 >>> 2) ||| ((sGet src ((5 * i + 2 : Nat) : Int)).toBitVec.zeroExtend 32 <<< 6)) &&& 1023#32) <<< 16) := by
        unfold Spec.GoModel.MLDSA.unpackT1PairLo; dsimp only
        simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, shlU32_toBitVec _ 8 (by decide),
          shrU32_toBitVec _ 2 (by decide), shlU32_toBitVec _ 6 (by decide), shlU32_toBitVec _ 16 (by decide),
          u8ToU32_toBitVec]; rfl
      have hhi : (Spec.GoModel.MLDSA.unpackT1PairHi (sGet src ((5 * i + 2 : Nat) : Int))
            (sGet src ((5 * i + 3 : Nat) : Int)) (sGet src ((5 * i + 4 : Nat) : Int))).toBitVec =
          ((((sGet src ((5 * i + 2 : Nat) : Int)).toBitVec.zeroExtend 32 >>> 4) ||| ((sGet src ((5 * i + 3 : Nat) : Int)).toBitVec.zeroExtend 32 <<< 4)) &&& 1023#32) |||
          (((((sGet src ((5 * i + 3 : Nat) : Int)).toBitVec.zeroExtend 32 >>> 6) ||| ((sGet src ((5 * i + 4 : Nat) : Int)).toBitVec.zeroExtend 32 <<< 2)) &&& 1023#32) <<< 16) := by
        unfold Spec.GoModel.MLDSA.unpackT1PairHi; dsimp only
        simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, shrU32_toBitVec _ 4 (by decide),
          shlU32_toBitVec _ 4 (by decide), shrU32_toBitVec _ 6 (by decide), shlU32_toBitVec _ 2 (by decide),
          shlU32_toBitVec _ 16 (by decide), u8ToU32_toBitVec]; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_same prev _ _ (by rw [ih.1]; omega)]
        change (remU32 _ 65536).toBitVec = _; rw [remU32_65536_toBitVec, hlo]
      · rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_same _ _ _ (by rw [size_setArr, ih.1]; omega)]
        change (divU32 _ 65536).toBitVec = _; rw [divU32_65536_toBitVec, hlo]
      · rw [getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_same _ _ _ (by rw [size_setArr, size_setArr, ih.1]; omega)]
        change (remU32 _ 65536).toBitVec = _; rw [remU32_65536_toBitVec, hhi]
      · rw [getArr_setArr_same _ _ _ (by rw [size_setArr, size_setArr, size_setArr, ih.1]; omega)]
        change (divU32 _ 65536).toBitVec = _; rw [divU32_65536_toBitVec, hhi]
    · have hp := ih.2 i (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.1
      · rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.2.1
      · rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.2.2.1
      · rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.2.2.2

theorem mldsa_packT1_unpackT1_refines (dstBuf srcBuf : GoSlice UInt8)
    (dstPoly a : Spec.GoModel.MLDSA.poly) (r : Fin 256 → UInt32)
    (hlen : 320 ≤ sLen dstBuf) (hbuf : dstBuf.off + dstBuf.len ≤ dstBuf.data.size)
    (hsrc : 320 ≤ sLen srcBuf) (hd : dstPoly.size = 256)
    (ha : ∀ j : Nat, j < 256 → 0 ≤ (getArr a (j : Int)).toInt ∧ (getArr a (j : Int)).toInt < 1024)
    (hr : ∀ j : Fin 256, (r j).toNat < Spec.MLDSA.qNat) :
    let packed := Spec.GoModel.MLDSA.packT1 dstBuf a
    let unpacked := Spec.GoModel.MLDSA.unpackT1 dstPoly packed
    let fromSrc := Spec.GoModel.MLDSA.unpackT1 dstPoly srcBuf
    let p2rT1 : Spec.GoModel.MLDSA.poly := Array.ofFn fun j : Fin 256 =>
      u32ToI32 (UInt32.mk (Spec.MLDSA.power2RoundSpec (r j).toBitVec).1)
    let p2rRt := Spec.GoModel.MLDSA.unpackT1 dstPoly (Spec.GoModel.MLDSA.packT1 dstBuf p2rT1)
    packed.len = dstBuf.len ∧ unpacked.size = 256 ∧ fromSrc.size = 256 ∧
    (∀ j : Fin 256, getArr unpacked (j.val : Int) = getArr a (j.val : Int)) ∧
    (∀ j : Fin 256, 0 ≤ (getArr fromSrc (j.val : Int)).toInt ∧ (getArr fromSrc (j.val : Int)).toInt < 1024) ∧
    (∀ j : Fin 256, (getArr p2rRt (j.val : Int)).toBitVec = (Spec.MLDSA.power2RoundSpec (r j).toBitVec).1) := by
  have hroundtrip : ∀ (p : Spec.GoModel.MLDSA.poly),
      (∀ j : Nat, j < 256 → 0 ≤ (getArr p (j : Int)).toInt ∧ (getArr p (j : Int)).toInt < 1024) →
      (Spec.GoModel.MLDSA.packT1 dstBuf p).len = dstBuf.len ∧
      (Spec.GoModel.MLDSA.unpackT1 dstPoly (Spec.GoModel.MLDSA.packT1 dstBuf p)).size = 256 ∧
      ∀ j : Fin 256, getArr (Spec.GoModel.MLDSA.unpackT1 dstPoly (Spec.GoModel.MLDSA.packT1 dstBuf p)) (j.val : Int) =
        getArr p (j.val : Int) := by
    intro p hp
    unfold Spec.GoModel.MLDSA.packT1 Spec.GoModel.MLDSA.unpackT1
    rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have hpLoop := mldsa6_packT1_loop dstBuf p hlen hbuf 64 (Nat.le_refl 64)
    dsimp only at hpLoop
    have h64 : (64 : Int) = ((64 : Nat) : Int) := rfl
    rw [h64]
    generalize hpDef : forRange (0 : Int) ((64 : Nat) : Int) dstBuf _ = pk at hpLoop ⊢
    dsimp only
    have hlenP : 320 ≤ sLen pk := by rw [sLen_eq_coe] at hlen ⊢; rw [hpLoop.1]; exact hlen
    rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have huLoop := mldsa6_unpackT1_loop dstPoly pk hd 64 (Nat.le_refl 64)
    dsimp only at huLoop
    refine ⟨hpLoop.1, huLoop.1, fun j => ?_⟩
    let q := j.val / 4
    have hq : q < 64 := by omega
    have hpq := hpLoop.2.2.2 q hq
    have huq := huLoop.2 q hq
    have hc0 := (mldsa6_i32_nonneg_lt_1024 _).mp (hp (4 * q) (by omega))
    have hc1 := (mldsa6_i32_nonneg_lt_1024 _).mp (hp (4 * q + 1) (by omega))
    have hc2 := (mldsa6_i32_nonneg_lt_1024 _).mp (hp (4 * q + 2) (by omega))
    have hc3 := (mldsa6_i32_nonneg_lt_1024 _).mp (hp (4 * q + 3) (by omega))
    have hbv := mldsa6_t1_block_roundtrip_bv _ _ _ _ hc0 hc1 hc2 hc3
    dsimp only at hpq huq hbv
    rw [hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2.1, hpq.2.2.2.2] at huq
    apply int32_toBitVec_inj
    by_cases hr0 : j.val % 4 = 0
    · rw [show j.val = 4 * q by omega, huq.1, hbv.1]
    · by_cases hr1 : j.val % 4 = 1
      · rw [show j.val = 4 * q + 1 by omega, huq.2.1, hbv.2.1]
      · by_cases hr2 : j.val % 4 = 2
        · rw [show j.val = 4 * q + 2 by omega, huq.2.2.1, hbv.2.2.1]
        · rw [show j.val = 4 * q + 3 by omega, huq.2.2.2, hbv.2.2.2]
  have hrtA := hroundtrip a ha
  have hfromSrc : (Spec.GoModel.MLDSA.unpackT1 dstPoly srcBuf).size = 256 ∧
      ∀ j : Fin 256, 0 ≤ (getArr (Spec.GoModel.MLDSA.unpackT1 dstPoly srcBuf) (j.val : Int)).toInt ∧
        (getArr (Spec.GoModel.MLDSA.unpackT1 dstPoly srcBuf) (j.val : Int)).toInt < 1024 := by
    unfold Spec.GoModel.MLDSA.unpackT1
    rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have h64 : (64 : Int) = ((64 : Nat) : Int) := rfl
    rw [h64]
    have huLoop := mldsa6_unpackT1_loop dstPoly srcBuf hd 64 (Nat.le_refl 64)
    dsimp only at huLoop
    refine ⟨huLoop.1, fun j => ?_⟩
    let q := j.val / 4
    have huq := huLoop.2 q (by omega)
    have hbLo := mldsa6_unpackT1_pair_bounds_bv (sGet srcBuf ((5 * q : Nat) : Int)).toBitVec
      (sGet srcBuf ((5 * q + 1 : Nat) : Int)).toBitVec (sGet srcBuf ((5 * q + 2 : Nat) : Int)).toBitVec
    have hbHi := mldsa6_unpackT1_pair_bounds_bv (sGet srcBuf ((5 * q + 2 : Nat) : Int)).toBitVec
      (sGet srcBuf ((5 * q + 3 : Nat) : Int)).toBitVec (sGet srcBuf ((5 * q + 4 : Nat) : Int)).toBitVec
    dsimp only at huq hbLo hbHi
    rw [mldsa6_i32_nonneg_lt_1024]
    by_cases hr0 : j.val % 4 = 0
    · rw [show j.val = 4 * q by omega, huq.1]; exact hbLo.1
    · by_cases hr1 : j.val % 4 = 1
      · rw [show j.val = 4 * q + 1 by omega, huq.2.1]; exact hbLo.2.1
      · by_cases hr2 : j.val % 4 = 2
        · rw [show j.val = 4 * q + 2 by omega, huq.2.2.1]; exact hbHi.2.2.1
        · rw [show j.val = 4 * q + 3 by omega, huq.2.2.2]; exact hbHi.2.2.2
  let p2rT1 : Spec.GoModel.MLDSA.poly := Array.ofFn fun j : Fin 256 =>
    u32ToI32 (UInt32.mk (Spec.MLDSA.power2RoundSpec (r j).toBitVec).1)
  have hp2rGet : ∀ j : Nat, (hj : j < 256) →
      getArr p2rT1 (j : Int) = u32ToI32 (UInt32.mk (Spec.MLDSA.power2RoundSpec (r ⟨j, hj⟩).toBitVec).1) := by
    intro j hj; rw [getArr_ofNat]; unfold Array.getD
    have hs : j < p2rT1.size := by simp [p2rT1, Array.size_ofFn, hj]
    rw [dif_pos hs]; exact Array.getElem_ofFn _ j hs
  have hp2rB : ∀ j : Nat, j < 256 → 0 ≤ (getArr p2rT1 (j : Int)).toInt ∧ (getArr p2rT1 (j : Int)).toInt < 1024 := by
    intro j hj
    rw [hp2rGet j hj, mldsa6_i32_nonneg_lt_1024]
    have hk := kernels_mldsa_power2Round_refines (r ⟨j, hj⟩) (hr ⟨j, hj⟩)
    dsimp only at hk
    have hlt : (Spec.MLDSA.power2RoundSpec (r ⟨j, hj⟩).toBitVec).1.toNat < 1024 := by
      rw [← hk.2.1]; exact hk.2.2.2.1
    exact (bv32_ult_iff _ _).mpr hlt
  have hrtP2r := hroundtrip p2rT1 hp2rB
  refine ⟨hrtA.1, hrtA.2.1, hfromSrc.1, hrtA.2.2, hfromSrc.2, ?_⟩
  intro j; rw [hrtP2r.2.2 j, hp2rGet j.val j.isLt]; rfl

#print axioms Spec.Refinement.RootKEMSign.mldsa_packT1_unpackT1_refines

-- -----------------------------------------------------------------------------
-- 6.2 packT0 / unpackT0 Refinement (13-bit packing + full Power2Round roundtrip)
-- -----------------------------------------------------------------------------

private theorem mldsa6_pack13_pair0_bv (t0 t1 t2 : BitVec 32)
    (h0 : BitVec.ult t0 8192#32 = true) (h1 : BitVec.ult t1 8192#32 = true) (h2 : BitVec.ult t2 8192#32 = true) :
    let b0 := (t0 &&& 255#32).truncate 8
    let b1 := (((t0 >>> 8) ||| (t1 <<< 5)) &&& 255#32).truncate 8
    let b2 := ((t1 >>> 3) &&& 255#32).truncate 8
    let b3 := (((t1 >>> 11) ||| (t2 <<< 2)) &&& 255#32).truncate 8
    let u0 := (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& 8191#32
    let u1 := ((b1.zeroExtend 32 >>> 5) ||| (b2.zeroExtend 32 <<< 3) ||| (b3.zeroExtend 32 <<< 11)) &&& 8191#32
    let p0 := u0 ||| (u1 <<< 16)
    (p0 &&& 65535#32) = t0 ∧ (p0 >>> 16) = t1 := by
  dsimp only; constructor <;> bv_decide

private theorem mldsa6_pack13_pair1_bv (t1 t2 t3 t4 : BitVec 32)
    (h1 : BitVec.ult t1 8192#32 = true) (h2 : BitVec.ult t2 8192#32 = true)
    (h3 : BitVec.ult t3 8192#32 = true) (h4 : BitVec.ult t4 8192#32 = true) :
    let b3 := (((t1 >>> 11) ||| (t2 <<< 2)) &&& 255#32).truncate 8
    let b4 := (((t2 >>> 6) ||| (t3 <<< 7)) &&& 255#32).truncate 8
    let b5 := ((t3 >>> 1) &&& 255#32).truncate 8
    let b6 := (((t3 >>> 9) ||| (t4 <<< 4)) &&& 255#32).truncate 8
    let u2 := ((b3.zeroExtend 32 >>> 2) ||| (b4.zeroExtend 32 <<< 6)) &&& 8191#32
    let u3 := ((b4.zeroExtend 32 >>> 7) ||| (b5.zeroExtend 32 <<< 1) ||| (b6.zeroExtend 32 <<< 9)) &&& 8191#32
    let p1 := u2 ||| (u3 <<< 16)
    (p1 &&& 65535#32) = t2 ∧ (p1 >>> 16) = t3 := by
  dsimp only; constructor <;> bv_decide

private theorem mldsa6_pack13_pair2_bv (t3 t4 t5 t6 : BitVec 32)
    (h3 : BitVec.ult t3 8192#32 = true) (h4 : BitVec.ult t4 8192#32 = true)
    (h5 : BitVec.ult t5 8192#32 = true) (h6 : BitVec.ult t6 8192#32 = true) :
    let b6 := (((t3 >>> 9) ||| (t4 <<< 4)) &&& 255#32).truncate 8
    let b7 := ((t4 >>> 4) &&& 255#32).truncate 8
    let b8 := (((t4 >>> 12) ||| (t5 <<< 1)) &&& 255#32).truncate 8
    let b9 := (((t5 >>> 7) ||| (t6 <<< 6)) &&& 255#32).truncate 8
    let u4 := ((b6.zeroExtend 32 >>> 4) ||| (b7.zeroExtend 32 <<< 4) ||| (b8.zeroExtend 32 <<< 12)) &&& 8191#32
    let u5 := ((b8.zeroExtend 32 >>> 1) ||| (b9.zeroExtend 32 <<< 7)) &&& 8191#32
    let p2 := u4 ||| (u5 <<< 16)
    (p2 &&& 65535#32) = t4 ∧ (p2 >>> 16) = t5 := by
  dsimp only; constructor <;> bv_decide

private theorem mldsa6_pack13_pair3_bv (t5 t6 t7 : BitVec 32)
    (h5 : BitVec.ult t5 8192#32 = true) (h6 : BitVec.ult t6 8192#32 = true) (h7 : BitVec.ult t7 8192#32 = true) :
    let b9 := (((t5 >>> 7) ||| (t6 <<< 6)) &&& 255#32).truncate 8
    let b10 := ((t6 >>> 2) &&& 255#32).truncate 8
    let b11 := (((t6 >>> 10) ||| (t7 <<< 3)) &&& 255#32).truncate 8
    let b12 := ((t7 >>> 5) &&& 255#32).truncate 8
    let u6 := ((b9.zeroExtend 32 >>> 6) ||| (b10.zeroExtend 32 <<< 2) ||| (b11.zeroExtend 32 <<< 10)) &&& 8191#32
    let u7 := ((b11.zeroExtend 32 >>> 3) ||| (b12.zeroExtend 32 <<< 5)) &&& 8191#32
    let p3 := u6 ||| (u7 <<< 16)
    (p3 &&& 65535#32) = t6 ∧ (p3 >>> 16) = t7 := by
  dsimp only; constructor <;> bv_decide

private theorem mldsa6_unpack13_pair_bounds_bv (u0 u1 : BitVec 32) :
    let p := (u0 &&& 8191#32) ||| ((u1 &&& 8191#32) <<< 16)
    BitVec.ult (p &&& 65535#32) 8192#32 = true ∧
    BitVec.ult (p >>> 16) 8192#32 = true := by
  dsimp only; constructor <;> bv_decide

private theorem mldsa6_t0_sub_roundtrip (x : Int32)
    (hlo : -4095 ≤ x.toInt) (hhi : x.toInt ≤ 4096) :
    BitVec.ult (i32ToU32 ((4096 : Int32) - x)).toBitVec 8192#32 = true ∧
    (4096 : Int32) - u32ToI32 (i32ToU32 ((4096 : Int32) - x)) = x := by
  have h1 : BitVec.sle (BitVec.ofInt 32 (-4095)) x.toBitVec = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hlo)
  have h2 : BitVec.sle x.toBitVec 4096#32 = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hhi)
  refine ⟨by change BitVec.ult (4096#32 - x.toBitVec) 8192#32 = true; bv_decide,
    int32_toBitVec_inj (by change 4096#32 - (4096#32 - x.toBitVec) = x.toBitVec; bv_decide)⟩

private theorem mldsa6_t0_unpacked_range (u : UInt32) (hu : BitVec.ult u.toBitVec 8192#32 = true) :
    -4095 ≤ ((4096 : Int32) - u32ToI32 u).toInt ∧ ((4096 : Int32) - u32ToI32 u).toInt ≤ 4096 := by
  have hlo : BitVec.sle (BitVec.ofInt 32 (-4095)) (4096#32 - u.toBitVec) = true := by bv_decide
  have hhi : BitVec.sle (4096#32 - u.toBitVec) 4096#32 = true := by bv_decide
  have h1 := (bv32_sle_iff _ _).mp hlo; have h2 := (bv32_sle_iff _ _).mp hhi
  have hc1 : (BitVec.ofInt 32 (-4095)).toInt = -4095 := by decide
  have hc2 : (4096#32).toInt = 4096 := by decide
  rw [hc1] at h1; rw [hc2] at h2; exact ⟨h1, h2⟩

private theorem mldsa6_pack13Block_bytes (dst : GoSlice UInt8) (t : Array UInt32)
    (hlen : 13 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    let r := Spec.GoModel.MLDSA.pack13Block dst t
    r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
    (sGet r 0).toBitVec = ((getArr t 0).toBitVec &&& 255#32).truncate 8 ∧
    (sGet r 1).toBitVec = ((((getArr t 0).toBitVec >>> 8) ||| ((getArr t 1).toBitVec <<< 5)) &&& 255#32).truncate 8 ∧
    (sGet r 2).toBitVec = (((getArr t 1).toBitVec >>> 3) &&& 255#32).truncate 8 ∧
    (sGet r 3).toBitVec = ((((getArr t 1).toBitVec >>> 11) ||| ((getArr t 2).toBitVec <<< 2)) &&& 255#32).truncate 8 ∧
    (sGet r 4).toBitVec = ((((getArr t 2).toBitVec >>> 6) ||| ((getArr t 3).toBitVec <<< 7)) &&& 255#32).truncate 8 ∧
    (sGet r 5).toBitVec = (((getArr t 3).toBitVec >>> 1) &&& 255#32).truncate 8 ∧
    (sGet r 6).toBitVec = ((((getArr t 3).toBitVec >>> 9) ||| ((getArr t 4).toBitVec <<< 4)) &&& 255#32).truncate 8 ∧
    (sGet r 7).toBitVec = (((getArr t 4).toBitVec >>> 4) &&& 255#32).truncate 8 ∧
    (sGet r 8).toBitVec = ((((getArr t 4).toBitVec >>> 12) ||| ((getArr t 5).toBitVec <<< 1)) &&& 255#32).truncate 8 ∧
    (sGet r 9).toBitVec = ((((getArr t 5).toBitVec >>> 7) ||| ((getArr t 6).toBitVec <<< 6)) &&& 255#32).truncate 8 ∧
    (sGet r 10).toBitVec = (((getArr t 6).toBitVec >>> 2) &&& 255#32).truncate 8 ∧
    (sGet r 11).toBitVec = ((((getArr t 6).toBitVec >>> 10) ||| ((getArr t 7).toBitVec <<< 3)) &&& 255#32).truncate 8 ∧
    (sGet r 12).toBitVec = (((getArr t 7).toBitVec >>> 5) &&& 255#32).truncate 8 := by
  unfold Spec.GoModel.MLDSA.pack13Block
  rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
  dsimp only
  have hs := mldsa6_sSet13_get dst hlen hd
    (u32ToU8 (getArr t 0 &&& 255))
    (u32ToU8 ((shrU32 (getArr t 0) 8 ||| shlU32 (getArr t 1) 5) &&& 255))
    (u32ToU8 (shrU32 (getArr t 1) 3 &&& 255))
    (u32ToU8 ((shrU32 (getArr t 1) 11 ||| shlU32 (getArr t 2) 2) &&& 255))
    (u32ToU8 ((shrU32 (getArr t 2) 6 ||| shlU32 (getArr t 3) 7) &&& 255))
    (u32ToU8 (shrU32 (getArr t 3) 1 &&& 255))
    (u32ToU8 ((shrU32 (getArr t 3) 9 ||| shlU32 (getArr t 4) 4) &&& 255))
    (u32ToU8 (shrU32 (getArr t 4) 4 &&& 255))
    (u32ToU8 ((shrU32 (getArr t 4) 12 ||| shlU32 (getArr t 5) 1) &&& 255))
    (u32ToU8 ((shrU32 (getArr t 5) 7 ||| shlU32 (getArr t 6) 6) &&& 255))
    (u32ToU8 (shrU32 (getArr t 6) 2 &&& 255))
    (u32ToU8 ((shrU32 (getArr t 6) 10 ||| shlU32 (getArr t 7) 3) &&& 255))
    (u32ToU8 (shrU32 (getArr t 7) 5 &&& 255))
  dsimp only at hs
  rcases hs with ⟨sl, so, sd, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
  refine ⟨sl, so, sd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g0, u32ToU8_toBitVec, UInt32.toBitVec_and]; rfl
  · rw [g1, u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 8 (by decide), shlU32_toBitVec _ 5 (by decide)]; rfl
  · rw [g2, u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 3 (by decide)]; rfl
  · rw [g3, u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 11 (by decide), shlU32_toBitVec _ 2 (by decide)]; rfl
  · rw [g4, u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 6 (by decide), shlU32_toBitVec _ 7 (by decide)]; rfl
  · rw [g5, u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 1 (by decide)]; rfl
  · rw [g6, u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 9 (by decide), shlU32_toBitVec _ 4 (by decide)]; rfl
  · rw [g7, u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 4 (by decide)]; rfl
  · rw [g8, u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 12 (by decide), shlU32_toBitVec _ 1 (by decide)]; rfl
  · rw [g9, u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 7 (by decide), shlU32_toBitVec _ 6 (by decide)]; rfl
  · rw [g10, u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 2 (by decide)]; rfl
  · rw [g11, u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 10 (by decide), shlU32_toBitVec _ 3 (by decide)]; rfl
  · rw [g12, u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 5 (by decide)]; rfl

private theorem mldsa6_unpack13Block_spec (t : Array UInt32) (b : GoSlice UInt8)
    (ht : t.size = 8) (hb : 13 ≤ sLen b) :
    let r := Spec.GoModel.MLDSA.unpack13Block t b
    r.size = 8 ∧
    (∀ j : Nat, j < 8 → BitVec.ult (getArr r (j : Int)).toBitVec 8192#32 = true) ∧
    let b0 := (sGet b 0).toBitVec; let b1 := (sGet b 1).toBitVec; let b2 := (sGet b 2).toBitVec
    let b3 := (sGet b 3).toBitVec; let b4 := (sGet b 4).toBitVec; let b5 := (sGet b 5).toBitVec
    let b6 := (sGet b 6).toBitVec; let b7 := (sGet b 7).toBitVec; let b8 := (sGet b 8).toBitVec
    let b9 := (sGet b 9).toBitVec; let b10 := (sGet b 10).toBitVec; let b11 := (sGet b 11).toBitVec
    let b12 := (sGet b 12).toBitVec
    let p0 := ((b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8)) &&& 8191#32) |||
              ((((b1.zeroExtend 32 >>> 5) ||| (b2.zeroExtend 32 <<< 3) ||| (b3.zeroExtend 32 <<< 11)) &&& 8191#32) <<< 16)
    let p1 := (((b3.zeroExtend 32 >>> 2) ||| (b4.zeroExtend 32 <<< 6)) &&& 8191#32) |||
              ((((b4.zeroExtend 32 >>> 7) ||| (b5.zeroExtend 32 <<< 1) ||| (b6.zeroExtend 32 <<< 9)) &&& 8191#32) <<< 16)
    let p2 := (((b6.zeroExtend 32 >>> 4) ||| (b7.zeroExtend 32 <<< 4) ||| (b8.zeroExtend 32 <<< 12)) &&& 8191#32) |||
              ((((b8.zeroExtend 32 >>> 1) ||| (b9.zeroExtend 32 <<< 7)) &&& 8191#32) <<< 16)
    let p3 := (((b9.zeroExtend 32 >>> 6) ||| (b10.zeroExtend 32 <<< 2) ||| (b11.zeroExtend 32 <<< 10)) &&& 8191#32) |||
              ((((b11.zeroExtend 32 >>> 3) ||| (b12.zeroExtend 32 <<< 5)) &&& 8191#32) <<< 16)
    (getArr r 0).toBitVec = p0 &&& 65535#32 ∧ (getArr r 1).toBitVec = p0 >>> 16 ∧
    (getArr r 2).toBitVec = p1 &&& 65535#32 ∧ (getArr r 3).toBitVec = p1 >>> 16 ∧
    (getArr r 4).toBitVec = p2 &&& 65535#32 ∧ (getArr r 5).toBitVec = p2 >>> 16 ∧
    (getArr r 6).toBitVec = p3 &&& 65535#32 ∧ (getArr r 7).toBitVec = p3 >>> 16 := by
  unfold Spec.GoModel.MLDSA.unpack13Block
  rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
  dsimp only
  have hp0 : (Spec.GoModel.MLDSA.unpack13Pair0 (sGet b 0) (sGet b 1) (sGet b 2) (sGet b 3)).toBitVec =
      (((sGet b 0).toBitVec.zeroExtend 32 ||| ((sGet b 1).toBitVec.zeroExtend 32 <<< 8)) &&& 8191#32) |||
      (((((sGet b 1).toBitVec.zeroExtend 32 >>> 5) ||| ((sGet b 2).toBitVec.zeroExtend 32 <<< 3) |||
        ((sGet b 3).toBitVec.zeroExtend 32 <<< 11)) &&& 8191#32) <<< 16) := by
    unfold Spec.GoModel.MLDSA.unpack13Pair0; dsimp only
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, shlU32_toBitVec _ 8 (by decide),
      shrU32_toBitVec _ 5 (by decide), shlU32_toBitVec _ 3 (by decide), shlU32_toBitVec _ 11 (by decide),
      shlU32_toBitVec _ 16 (by decide), u8ToU32_toBitVec]; rfl
  have hp1 : (Spec.GoModel.MLDSA.unpack13Pair1 (sGet b 3) (sGet b 4) (sGet b 5) (sGet b 6)).toBitVec =
      ((((sGet b 3).toBitVec.zeroExtend 32 >>> 2) ||| ((sGet b 4).toBitVec.zeroExtend 32 <<< 6)) &&& 8191#32) |||
      (((((sGet b 4).toBitVec.zeroExtend 32 >>> 7) ||| ((sGet b 5).toBitVec.zeroExtend 32 <<< 1) |||
        ((sGet b 6).toBitVec.zeroExtend 32 <<< 9)) &&& 8191#32) <<< 16) := by
    unfold Spec.GoModel.MLDSA.unpack13Pair1; dsimp only
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, shrU32_toBitVec _ 2 (by decide),
      shlU32_toBitVec _ 6 (by decide), shrU32_toBitVec _ 7 (by decide), shlU32_toBitVec _ 1 (by decide),
      shlU32_toBitVec _ 9 (by decide), shlU32_toBitVec _ 16 (by decide), u8ToU32_toBitVec]; rfl
  have hp2 : (Spec.GoModel.MLDSA.unpack13Pair2 (sGet b 6) (sGet b 7) (sGet b 8) (sGet b 9)).toBitVec =
      ((((sGet b 6).toBitVec.zeroExtend 32 >>> 4) ||| ((sGet b 7).toBitVec.zeroExtend 32 <<< 4) |||
        ((sGet b 8).toBitVec.zeroExtend 32 <<< 12)) &&& 8191#32) |||
      (((((sGet b 8).toBitVec.zeroExtend 32 >>> 1) ||| ((sGet b 9).toBitVec.zeroExtend 32 <<< 7)) &&& 8191#32) <<< 16) := by
    unfold Spec.GoModel.MLDSA.unpack13Pair2; dsimp only
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, shrU32_toBitVec _ 4 (by decide),
      shlU32_toBitVec _ 4 (by decide), shlU32_toBitVec _ 12 (by decide), shrU32_toBitVec _ 1 (by decide),
      shlU32_toBitVec _ 7 (by decide), shlU32_toBitVec _ 16 (by decide), u8ToU32_toBitVec]; rfl
  have hp3 : (Spec.GoModel.MLDSA.unpack13Pair3 (sGet b 9) (sGet b 10) (sGet b 11) (sGet b 12)).toBitVec =
      ((((sGet b 9).toBitVec.zeroExtend 32 >>> 6) ||| ((sGet b 10).toBitVec.zeroExtend 32 <<< 2) |||
        ((sGet b 11).toBitVec.zeroExtend 32 <<< 10)) &&& 8191#32) |||
      (((((sGet b 11).toBitVec.zeroExtend 32 >>> 3) ||| ((sGet b 12).toBitVec.zeroExtend 32 <<< 5)) &&& 8191#32) <<< 16) := by
    unfold Spec.GoModel.MLDSA.unpack13Pair3; dsimp only
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, shrU32_toBitVec _ 6 (by decide),
      shlU32_toBitVec _ 2 (by decide), shlU32_toBitVec _ 10 (by decide), shrU32_toBitVec _ 3 (by decide),
      shlU32_toBitVec _ 5 (by decide), shlU32_toBitVec _ 16 (by decide), u8ToU32_toBitVec]; rfl
  have hs := mldsa6_setArr8_get t ht
    (remU32 (Spec.GoModel.MLDSA.unpack13Pair0 (sGet b 0) (sGet b 1) (sGet b 2) (sGet b 3)) 65536)
    (divU32 (Spec.GoModel.MLDSA.unpack13Pair0 (sGet b 0) (sGet b 1) (sGet b 2) (sGet b 3)) 65536)
    (remU32 (Spec.GoModel.MLDSA.unpack13Pair1 (sGet b 3) (sGet b 4) (sGet b 5) (sGet b 6)) 65536)
    (divU32 (Spec.GoModel.MLDSA.unpack13Pair1 (sGet b 3) (sGet b 4) (sGet b 5) (sGet b 6)) 65536)
    (remU32 (Spec.GoModel.MLDSA.unpack13Pair2 (sGet b 6) (sGet b 7) (sGet b 8) (sGet b 9)) 65536)
    (divU32 (Spec.GoModel.MLDSA.unpack13Pair2 (sGet b 6) (sGet b 7) (sGet b 8) (sGet b 9)) 65536)
    (remU32 (Spec.GoModel.MLDSA.unpack13Pair3 (sGet b 9) (sGet b 10) (sGet b 11) (sGet b 12)) 65536)
    (divU32 (Spec.GoModel.MLDSA.unpack13Pair3 (sGet b 9) (sGet b 10) (sGet b 11) (sGet b 12)) 65536)
  dsimp only at hs
  generalize hrDef : setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr t 0
    (remU32 (Spec.GoModel.MLDSA.unpack13Pair0 (sGet b 0) (sGet b 1) (sGet b 2) (sGet b 3)) 65536))
    1 (divU32 (Spec.GoModel.MLDSA.unpack13Pair0 (sGet b 0) (sGet b 1) (sGet b 2) (sGet b 3)) 65536))
    2 (remU32 (Spec.GoModel.MLDSA.unpack13Pair1 (sGet b 3) (sGet b 4) (sGet b 5) (sGet b 6)) 65536))
    3 (divU32 (Spec.GoModel.MLDSA.unpack13Pair1 (sGet b 3) (sGet b 4) (sGet b 5) (sGet b 6)) 65536))
    4 (remU32 (Spec.GoModel.MLDSA.unpack13Pair2 (sGet b 6) (sGet b 7) (sGet b 8) (sGet b 9)) 65536))
    5 (divU32 (Spec.GoModel.MLDSA.unpack13Pair2 (sGet b 6) (sGet b 7) (sGet b 8) (sGet b 9)) 65536))
    6 (remU32 (Spec.GoModel.MLDSA.unpack13Pair3 (sGet b 9) (sGet b 10) (sGet b 11) (sGet b 12)) 65536))
    7 (divU32 (Spec.GoModel.MLDSA.unpack13Pair3 (sGet b 9) (sGet b 10) (sGet b 11) (sGet b 12)) 65536) = r at hs ⊢
  rcases hs with ⟨hsz, g0, g1, g2, g3, g4, g5, g6, g7⟩
  have hg0 := (congrArg UInt32.toBitVec g0).trans ((remU32_65536_toBitVec _).trans (congrArg (fun v : BitVec 32 => v &&& 65535#32) hp0))
  have hg1 := (congrArg UInt32.toBitVec g1).trans ((divU32_65536_toBitVec _).trans (congrArg (fun v : BitVec 32 => v >>> 16) hp0))
  have hg2 := (congrArg UInt32.toBitVec g2).trans ((remU32_65536_toBitVec _).trans (congrArg (fun v : BitVec 32 => v &&& 65535#32) hp1))
  have hg3 := (congrArg UInt32.toBitVec g3).trans ((divU32_65536_toBitVec _).trans (congrArg (fun v : BitVec 32 => v >>> 16) hp1))
  have hg4 := (congrArg UInt32.toBitVec g4).trans ((remU32_65536_toBitVec _).trans (congrArg (fun v : BitVec 32 => v &&& 65535#32) hp2))
  have hg5 := (congrArg UInt32.toBitVec g5).trans ((divU32_65536_toBitVec _).trans (congrArg (fun v : BitVec 32 => v >>> 16) hp2))
  have hg6 := (congrArg UInt32.toBitVec g6).trans ((remU32_65536_toBitVec _).trans (congrArg (fun v : BitVec 32 => v &&& 65535#32) hp3))
  have hg7 := (congrArg UInt32.toBitVec g7).trans ((divU32_65536_toBitVec _).trans (congrArg (fun v : BitVec 32 => v >>> 16) hp3))
  dsimp only at hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7
  refine ⟨hsz, ?_, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩
  intro j hj
  match j with
  | 0 => change (getArr r 0).toBitVec.ult 8192#32 = true; rw [hg0]; exact (mldsa6_unpack13_pair_bounds_bv _ _).1
  | 1 => change (getArr r 1).toBitVec.ult 8192#32 = true; rw [hg1]; exact (mldsa6_unpack13_pair_bounds_bv _ _).2
  | 2 => change (getArr r 2).toBitVec.ult 8192#32 = true; rw [hg2]; exact (mldsa6_unpack13_pair_bounds_bv _ _).1
  | 3 => change (getArr r 3).toBitVec.ult 8192#32 = true; rw [hg3]; exact (mldsa6_unpack13_pair_bounds_bv _ _).2
  | 4 => change (getArr r 4).toBitVec.ult 8192#32 = true; rw [hg4]; exact (mldsa6_unpack13_pair_bounds_bv _ _).1
  | 5 => change (getArr r 5).toBitVec.ult 8192#32 = true; rw [hg5]; exact (mldsa6_unpack13_pair_bounds_bv _ _).2
  | 6 => change (getArr r 6).toBitVec.ult 8192#32 = true; rw [hg6]; exact (mldsa6_unpack13_pair_bounds_bv _ _).1
  | 7 => change (getArr r 7).toBitVec.ult 8192#32 = true; rw [hg7]; exact (mldsa6_unpack13_pair_bounds_bv _ _).2
  | _ + 8 => omega

private theorem mldsa6_forRange_write8_i32 (dst : Spec.GoModel.MLDSA.poly) (hd : dst.size = 256)
    (i : Nat) (hi : i < 32) (f : Int → Int32) :
    ∀ (m : Nat), m ≤ 8 →
      let r := forRange (0 : Int) (m : Int) dst (fun j d => setArr d (((8 : Int) * (i : Int)) + j) (f j))
      r.size = 256 ∧
      (∀ j : Nat, j < m → getArr r ((8 * i + j : Nat) : Int) = f (j : Int)) ∧
      (∀ k : Nat, (k < 8 * i ∨ 8 * i + m ≤ k) → getArr r (k : Int) = getArr dst (k : Int))
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hj => by omega, fun _ _ => rfl⟩
  | m + 1, hm => by
    have ih := mldsa6_forRange_write8_i32 dst hd i hi f m (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ m, forRange_succ 0 (m : Int) dst _ (by omega)]
    have hidx : (8 : Int) * (i : Int) + (m : Int) = ((8 * i + m : Nat) : Int) := by omega
    rw [hidx]
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro j hj
      by_cases hjm : j = m
      · subst hjm; exact getArr_setArr_same _ (8 * i + j) _ (by rw [ih.1]; omega)
      · rw [getArr_setArr_ne _ (8 * i + m) (8 * i + j) _ (by omega)]; exact ih.2.1 j (by omega)
    · intro k hk
      rw [getArr_setArr_ne _ (8 * i + m) k _ (by omega)]; exact ih.2.2 k (by omega)

private theorem mldsa6_packT0_loop (dst : GoSlice UInt8) (a : Spec.GoModel.MLDSA.poly)
    (hlen : 416 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 32 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let t := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt32)) (fun j t =>
          setArr t j (i32ToU32 ((4096 : Int32) - getArr a (8 * i + j))))
        let m3 := Spec.GoModel.MLDSA.pack13Block (Spec.GoModel.MLDSA.sliceRange d (13 * i) (13 * i + 13)) t
        forRange (0 : Int) (sLen m3) d (fun k s => sSet s (13 * i + k) (sGet m3 k)))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        let t0 := (i32ToU32 ((4096 : Int32) - getArr a ((8 * i : Nat) : Int))).toBitVec
        let t1 := (i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 1 : Nat) : Int))).toBitVec
        let t2 := (i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 2 : Nat) : Int))).toBitVec
        let t3 := (i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 3 : Nat) : Int))).toBitVec
        let t4 := (i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 4 : Nat) : Int))).toBitVec
        let t5 := (i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 5 : Nat) : Int))).toBitVec
        let t6 := (i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 6 : Nat) : Int))).toBitVec
        let t7 := (i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 7 : Nat) : Int))).toBitVec
        (sGet r ((13 * i : Nat) : Int)).toBitVec = (t0 &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 1 : Nat) : Int)).toBitVec = (((t0 >>> 8) ||| (t1 <<< 5)) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 2 : Nat) : Int)).toBitVec = ((t1 >>> 3) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 3 : Nat) : Int)).toBitVec = (((t1 >>> 11) ||| (t2 <<< 2)) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 4 : Nat) : Int)).toBitVec = (((t2 >>> 6) ||| (t3 <<< 7)) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 5 : Nat) : Int)).toBitVec = ((t3 >>> 1) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 6 : Nat) : Int)).toBitVec = (((t3 >>> 9) ||| (t4 <<< 4)) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 7 : Nat) : Int)).toBitVec = ((t4 >>> 4) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 8 : Nat) : Int)).toBitVec = (((t4 >>> 12) ||| (t5 <<< 1)) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 9 : Nat) : Int)).toBitVec = (((t5 >>> 7) ||| (t6 <<< 6)) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 10 : Nat) : Int)).toBitVec = ((t6 >>> 2) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 11 : Nat) : Int)).toBitVec = (((t6 >>> 10) ||| (t7 <<< 3)) &&& 255#32).truncate 8 ∧
        (sGet r ((13 * i + 12 : Nat) : Int)).toBitVec = ((t7 >>> 5) &&& 255#32).truncate 8
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_packT0_loop dst a hlen hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    have hfill := forRange_fill8 (mkArr 8 (0 : UInt32)) (mkArr_size 8 _)
      (fun j => i32ToU32 ((4096 : Int32) - getArr a (8 * (n : Int) + j))) 8 (Nat.le_refl 8)
    dsimp only at hfill
    rw [show ((8 : Nat) : Int) = 8 from rfl] at hfill
    generalize htDef : forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt32))
      (fun j t => setArr t j (i32ToU32 ((4096 : Int32) - getArr a (8 * (n : Int) + j)))) = tArr at hfill ⊢
    rw [sLen_eq_coe] at hlen
    have hprevLen : sLen prev = (dst.len : Int) := by rw [sLen_eq_coe, ih.1]
    have h13n : (13 : Int) * (n : Int) = ((13 * n : Nat) : Int) := by omega
    have h13n13 : ((13 * n : Nat) : Int) + 13 = ((13 * n + 13 : Nat) : Int) := by omega
    rw [h13n]
    have hsr : Spec.GoModel.MLDSA.sliceRange prev ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13) =
        subSlice prev ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13) :=
      mldsa6_sliceRange_eq prev _ _ (by omega) (by omega) (by rw [hprevLen]; omega)
    rw [hsr]
    have hsubLen : sLen (subSlice prev ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13)) = 13 := by
      rw [sLen_subSlice prev _ _ (by omega) (by omega)]; omega
    have hsubBound : (subSlice prev ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13)).off +
        (subSlice prev ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13)).len ≤
        (subSlice prev ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13)).data.size := by
      unfold subSlice; dsimp only; rw [h13n13, ih.2.1, ih.2.2.1]; simp only [Int.toNat_ofNat]; omega
    have hblk := mldsa6_pack13Block_bytes (subSlice prev ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13))
      tArr (by rw [hsubLen]; omega) hsubBound
    dsimp only at hblk
    have hm3Len : sLen (Spec.GoModel.MLDSA.pack13Block (subSlice prev ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13)) tArr) = ((13 : Nat) : Int) := by
      rw [sLen_eq_coe, hblk.1]; rw [sLen_eq_coe] at hsubLen; omega
    rw [hm3Len]
    have hcp := forRange_copySlice prev
      (Spec.GoModel.MLDSA.pack13Block (subSlice prev ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13)) tArr)
      (13 * n) 13 (by rw [hprevLen]; omega) (by rw [ih.1, ih.2.1, ih.2.2.1]; exact hd) 13 (Nat.le_refl 13)
    dsimp only at hcp
    refine ⟨by rw [hcp.1, ih.1], by rw [hcp.2.1, ih.2.1], by rw [hcp.2.2.1, ih.2.2.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      have hgt : ∀ j : Nat, j < 8 → getArr tArr (j : Int) =
          i32ToU32 ((4096 : Int32) - getArr a ((8 * i + j : Nat) : Int)) := fun j hj => hfill.2 j hj
      have hgt0 : getArr tArr 0 = i32ToU32 ((4096 : Int32) - getArr a ((8 * i : Nat) : Int)) := hgt 0 (by decide)
      have hgt1 : getArr tArr 1 = i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 1 : Nat) : Int)) := hgt 1 (by decide)
      have hgt2 : getArr tArr 2 = i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 2 : Nat) : Int)) := hgt 2 (by decide)
      have hgt3 : getArr tArr 3 = i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 3 : Nat) : Int)) := hgt 3 (by decide)
      have hgt4 : getArr tArr 4 = i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 4 : Nat) : Int)) := hgt 4 (by decide)
      have hgt5 : getArr tArr 5 = i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 5 : Nat) : Int)) := hgt 5 (by decide)
      have hgt6 : getArr tArr 6 = i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 6 : Nat) : Int)) := hgt 6 (by decide)
      have hgt7 : getArr tArr 7 = i32ToU32 ((4096 : Int32) - getArr a ((8 * i + 7 : Nat) : Int)) := hgt 7 (by decide)
      have hb0 := hblk.2.2.2.1; have hb1 := hblk.2.2.2.2.1; have hb2 := hblk.2.2.2.2.2.1
      have hb3 := hblk.2.2.2.2.2.2.1; have hb4 := hblk.2.2.2.2.2.2.2.1
      have hb5 := hblk.2.2.2.2.2.2.2.2.1; have hb6 := hblk.2.2.2.2.2.2.2.2.2.1
      have hb7 := hblk.2.2.2.2.2.2.2.2.2.2.1; have hb8 := hblk.2.2.2.2.2.2.2.2.2.2.2.1
      have hb9 := hblk.2.2.2.2.2.2.2.2.2.2.2.2.1; have hb10 := hblk.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hb11 := hblk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hb12 := hblk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      simp only [hgt0, hgt1, hgt2, hgt3, hgt4, hgt5, hgt6, hgt7]
        at hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12
      have hc0 : sGet (forRange (0 : Int) ((13 : Nat) : Int) prev
          (fun k s => sSet s (((13 * i : Nat) : Int) + k)
            (sGet (Spec.GoModel.MLDSA.pack13Block (subSlice prev ((13 * i : Nat) : Int) (((13 * i : Nat) : Int) + 13)) tArr) k)))
          ((13 * i : Nat) : Int) =
          sGet (Spec.GoModel.MLDSA.pack13Block (subSlice prev ((13 * i : Nat) : Int) (((13 * i : Nat) : Int) + 13)) tArr) 0 :=
        hcp.2.2.2.1 0 (by decide)
      exact ⟨by rw [hc0]; exact hb0,
        by rw [hcp.2.2.2.1 1 (by decide)]; exact hb1, by rw [hcp.2.2.2.1 2 (by decide)]; exact hb2,
        by rw [hcp.2.2.2.1 3 (by decide)]; exact hb3, by rw [hcp.2.2.2.1 4 (by decide)]; exact hb4,
        by rw [hcp.2.2.2.1 5 (by decide)]; exact hb5, by rw [hcp.2.2.2.1 6 (by decide)]; exact hb6,
        by rw [hcp.2.2.2.1 7 (by decide)]; exact hb7, by rw [hcp.2.2.2.1 8 (by decide)]; exact hb8,
        by rw [hcp.2.2.2.1 9 (by decide)]; exact hb9, by rw [hcp.2.2.2.1 10 (by decide)]; exact hb10,
        by rw [hcp.2.2.2.1 11 (by decide)]; exact hb11, by rw [hcp.2.2.2.1 12 (by decide)]; exact hb12⟩
    · have hlt : ∀ d : Nat, d < 13 → ((13 * i + d : Nat) : Int) < ((13 * n : Nat) : Int) := fun d _ => by omega
      have hp := ih.2.2.2 i (by omega)
      exact ⟨by rw [hcp.2.2.2.2 ((13 * i : Nat) : Int) (Or.inl (by omega))]; exact hp.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 1 (by decide)))]; exact hp.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 2 (by decide)))]; exact hp.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 3 (by decide)))]; exact hp.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 4 (by decide)))]; exact hp.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 5 (by decide)))]; exact hp.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 6 (by decide)))]; exact hp.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 7 (by decide)))]; exact hp.2.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 8 (by decide)))]; exact hp.2.2.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 9 (by decide)))]; exact hp.2.2.2.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 10 (by decide)))]; exact hp.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 11 (by decide)))]; exact hp.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hcp.2.2.2.2 _ (Or.inl (hlt 12 (by decide)))]; exact hp.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem mldsa6_unpackT0_loop (dst : Spec.GoModel.MLDSA.poly) (src : GoSlice UInt8)
    (hd : dst.size = 256) (hsrc : 416 ≤ sLen src) :
    ∀ (n : Nat), n ≤ 32 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let t := Spec.GoModel.MLDSA.unpack13Block (mkArr 8 (0 : UInt32))
          (Spec.GoModel.MLDSA.sliceRange src (13 * i) (13 * i + 13))
        forRange (0 : Int) (8 : Int) d (fun j d =>
          setArr d (8 * i + j) ((4096 : Int32) - u32ToI32 (getArr t j))))
      r.size = 256 ∧
      ∀ i : Nat, i < n → ∀ j : Nat, j < 8 →
        getArr r ((8 * i + j : Nat) : Int) =
          (4096 : Int32) - u32ToI32 (getArr (Spec.GoModel.MLDSA.unpack13Block (mkArr 8 (0 : UInt32))
            (subSlice src ((13 * i : Nat) : Int) (((13 * i : Nat) : Int) + 13))) (j : Int))
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_unpackT0_loop dst src hd hsrc n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    have hsr : Spec.GoModel.MLDSA.sliceRange src (13 * (n : Int)) (13 * (n : Int) + 13) =
        subSlice src ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13) := by
      have h13n : (13 : Int) * (n : Int) = ((13 * n : Nat) : Int) := by omega
      rw [h13n]; exact mldsa6_sliceRange_eq src _ _ (by omega) (by omega) (by omega)
    rw [hsr]
    have hw := mldsa6_forRange_write8_i32 prev ih.1 n (by omega)
      (fun j => (4096 : Int32) - u32ToI32 (getArr (Spec.GoModel.MLDSA.unpack13Block (mkArr 8 (0 : UInt32))
        (subSlice src ((13 * n : Nat) : Int) (((13 * n : Nat) : Int) + 13))) j)) 8 (Nat.le_refl 8)
    dsimp only at hw
    rw [show ((8 : Nat) : Int) = 8 from rfl] at hw
    refine ⟨hw.1, fun i hi j hj => ?_⟩
    by_cases hin : i = n
    · subst hin; exact hw.2.1 j hj
    · rw [hw.2.2 (8 * i + j) (Or.inl (by omega))]; exact ih.2 i (by omega) j hj

private theorem mldsa6_packT0_roundtrip (dstBufT0 : GoSlice UInt8)
    (dstPoly p : Spec.GoModel.MLDSA.poly)
    (hlen0 : 416 ≤ sLen dstBufT0) (hbuf0 : dstBufT0.off + dstBufT0.len ≤ dstBufT0.data.size)
    (hd : dstPoly.size = 256)
    (hp : ∀ j : Nat, j < 256 → -4095 ≤ (getArr p (j : Int)).toInt ∧ (getArr p (j : Int)).toInt ≤ 4096) :
    (Spec.GoModel.MLDSA.packT0 dstBufT0 p).len = dstBufT0.len ∧
    (Spec.GoModel.MLDSA.unpackT0 dstPoly (Spec.GoModel.MLDSA.packT0 dstBufT0 p)).size = 256 ∧
    ∀ j : Fin 256, getArr (Spec.GoModel.MLDSA.unpackT0 dstPoly (Spec.GoModel.MLDSA.packT0 dstBufT0 p)) (j.val : Int) =
      getArr p (j.val : Int) := by
  have hpLoop := mldsa6_packT0_loop dstBufT0 p hlen0 hbuf0 32 (Nat.le_refl 32)
  dsimp only at hpLoop
  have hpkEq : Spec.GoModel.MLDSA.packT0 dstBufT0 p =
      forRange (0 : Int) ((32 : Nat) : Int) dstBufT0 (fun i d =>
        let t := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt32)) (fun j t =>
          setArr t j (i32ToU32 ((4096 : Int32) - getArr p (8 * i + j))))
        let m3 := Spec.GoModel.MLDSA.pack13Block (Spec.GoModel.MLDSA.sliceRange d (13 * i) (13 * i + 13)) t
        forRange (0 : Int) (sLen m3) d (fun k s => sSet s (13 * i + k) (sGet m3 k))) := by
    unfold Spec.GoModel.MLDSA.packT0
    rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    dsimp only
    rfl
  rw [hpkEq]
  generalize hpDef : forRange (0 : Int) ((32 : Nat) : Int) dstBufT0 _ = pk at hpLoop ⊢
  have hlenP : 416 ≤ sLen pk := by rw [sLen_eq_coe] at hlen0 ⊢; rw [hpLoop.1]; exact hlen0
  have huLoop := mldsa6_unpackT0_loop dstPoly pk hd hlenP 32 (Nat.le_refl 32)
  dsimp only at huLoop
  have hukEq : Spec.GoModel.MLDSA.unpackT0 dstPoly pk =
      forRange (0 : Int) ((32 : Nat) : Int) dstPoly (fun i d =>
        let t := Spec.GoModel.MLDSA.unpack13Block (mkArr 8 (0 : UInt32))
          (Spec.GoModel.MLDSA.sliceRange pk (13 * i) (13 * i + 13))
        forRange (0 : Int) (8 : Int) d (fun j d =>
          setArr d (8 * i + j) ((4096 : Int32) - u32ToI32 (getArr t j)))) := by
    unfold Spec.GoModel.MLDSA.unpackT0
    rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    dsimp only
    rfl
  rw [hukEq]
  generalize huDef : forRange (0 : Int) ((32 : Nat) : Int) dstPoly _ = uk at huLoop ⊢
  refine ⟨hpLoop.1, huLoop.1, fun j => ?_⟩
  let q := j.val / 8; let rem := j.val % 8
  have hq : q < 32 := by omega
  have hrem : rem < 8 := by omega
  rw [show j.val = 8 * q + rem by omega, huLoop.2 q hq rem hrem]
  have hsubLen : 13 ≤ sLen (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) := by
    rw [sLen_subSlice pk _ _ (by omega) (by omega)]; omega
  have hblk := mldsa6_unpack13Block_spec (mkArr 8 (0 : UInt32))
    (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) (mkArr_size 8 _) hsubLen
  dsimp only at hblk
  have hsg : ∀ k : Nat, k < 13 →
      sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) (k : Int) =
      sGet pk ((13 * q + k : Nat) : Int) := by
    intro k hk
    rw [sGet_subSlice pk _ _ (k : Int) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rfl
  have hsg0 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 0 = sGet pk ((13 * q : Nat) : Int) := hsg 0 (by decide)
  have hsg1 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 1 = sGet pk ((13 * q + 1 : Nat) : Int) := hsg 1 (by decide)
  have hsg2 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 2 = sGet pk ((13 * q + 2 : Nat) : Int) := hsg 2 (by decide)
  have hsg3 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 3 = sGet pk ((13 * q + 3 : Nat) : Int) := hsg 3 (by decide)
  have hsg4 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 4 = sGet pk ((13 * q + 4 : Nat) : Int) := hsg 4 (by decide)
  have hsg5 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 5 = sGet pk ((13 * q + 5 : Nat) : Int) := hsg 5 (by decide)
  have hsg6 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 6 = sGet pk ((13 * q + 6 : Nat) : Int) := hsg 6 (by decide)
  have hsg7 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 7 = sGet pk ((13 * q + 7 : Nat) : Int) := hsg 7 (by decide)
  have hsg8 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 8 = sGet pk ((13 * q + 8 : Nat) : Int) := hsg 8 (by decide)
  have hsg9 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 9 = sGet pk ((13 * q + 9 : Nat) : Int) := hsg 9 (by decide)
  have hsg10 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 10 = sGet pk ((13 * q + 10 : Nat) : Int) := hsg 10 (by decide)
  have hsg11 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 11 = sGet pk ((13 * q + 11 : Nat) : Int) := hsg 11 (by decide)
  have hsg12 : sGet (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) 12 = sGet pk ((13 * q + 12 : Nat) : Int) := hsg 12 (by decide)
  have hpq := hpLoop.2.2.2 q hq
  have htB : ∀ d : Nat, d < 8 →
      BitVec.ult (i32ToU32 ((4096 : Int32) - getArr p ((8 * q + d : Nat) : Int))).toBitVec 8192#32 = true := fun d hd =>
    (mldsa6_t0_sub_roundtrip _ (hp (8 * q + d) (by omega)).1 (hp (8 * q + d) (by omega)).2).1
  have htR : ∀ d : Nat, d < 8 →
      (4096 : Int32) - u32ToI32 (i32ToU32 ((4096 : Int32) - getArr p ((8 * q + d : Nat) : Int))) =
        getArr p ((8 * q + d : Nat) : Int) := fun d hd =>
    (mldsa6_t0_sub_roundtrip _ (hp (8 * q + d) (by omega)).1 (hp (8 * q + d) (by omega)).2).2
  have hEqU : getArr (Spec.GoModel.MLDSA.unpack13Block (mkArr 8 (0 : UInt32))
      (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13))) (rem : Int) =
      i32ToU32 ((4096 : Int32) - getArr p ((8 * q + rem : Nat) : Int)) := by
    generalize huArr : Spec.GoModel.MLDSA.unpack13Block (mkArr 8 (0 : UInt32))
      (subSlice pk ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) = uArr at hblk ⊢
    apply UInt32.toBitVec_inj.mp
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 ∨ rem = 4 ∨ rem = 5 ∨ rem = 6 ∨ rem = 7 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · rw [h0]; have h := hblk.2.2.1
      rw [hsg0, hsg1, hsg2, hsg3, hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2.1] at h
      change (getArr uArr 0).toBitVec = _; rw [h]; exact (mldsa6_pack13_pair0_bv _ _ _ (htB 0 (by decide)) (htB 1 (by decide)) (htB 2 (by decide))).1
    · rw [h1]; have h := hblk.2.2.2.1
      rw [hsg0, hsg1, hsg2, hsg3, hpq.1, hpq.2.1, hpq.2.2.1, hpq.2.2.2.1] at h
      change (getArr uArr 1).toBitVec = _; rw [h]; exact (mldsa6_pack13_pair0_bv _ _ _ (htB 0 (by decide)) (htB 1 (by decide)) (htB 2 (by decide))).2
    · rw [h2]; have h := hblk.2.2.2.2.1
      rw [hsg3, hsg4, hsg5, hsg6, hpq.2.2.2.1, hpq.2.2.2.2.1, hpq.2.2.2.2.2.1, hpq.2.2.2.2.2.2.1] at h
      change (getArr uArr 2).toBitVec = _; rw [h]; exact (mldsa6_pack13_pair1_bv _ _ _ _ (htB 1 (by decide)) (htB 2 (by decide)) (htB 3 (by decide)) (htB 4 (by decide))).1
    · rw [h3]; have h := hblk.2.2.2.2.2.1
      rw [hsg3, hsg4, hsg5, hsg6, hpq.2.2.2.1, hpq.2.2.2.2.1, hpq.2.2.2.2.2.1, hpq.2.2.2.2.2.2.1] at h
      change (getArr uArr 3).toBitVec = _; rw [h]; exact (mldsa6_pack13_pair1_bv _ _ _ _ (htB 1 (by decide)) (htB 2 (by decide)) (htB 3 (by decide)) (htB 4 (by decide))).2
    · rw [h4]; have h := hblk.2.2.2.2.2.2.1
      rw [hsg6, hsg7, hsg8, hsg9, hpq.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.1] at h
      change (getArr uArr 4).toBitVec = _; rw [h]; exact (mldsa6_pack13_pair2_bv _ _ _ _ (htB 3 (by decide)) (htB 4 (by decide)) (htB 5 (by decide)) (htB 6 (by decide))).1
    · rw [h5]; have h := hblk.2.2.2.2.2.2.2.1
      rw [hsg6, hsg7, hsg8, hsg9, hpq.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.1] at h
      change (getArr uArr 5).toBitVec = _; rw [h]; exact (mldsa6_pack13_pair2_bv _ _ _ _ (htB 3 (by decide)) (htB 4 (by decide)) (htB 5 (by decide)) (htB 6 (by decide))).2
    · rw [h6]; have h := hblk.2.2.2.2.2.2.2.2.1
      rw [hsg9, hsg10, hsg11, hsg12, hpq.2.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.2.2.2] at h
      change (getArr uArr 6).toBitVec = _; rw [h]; exact (mldsa6_pack13_pair3_bv _ _ _ (htB 5 (by decide)) (htB 6 (by decide)) (htB 7 (by decide))).1
    · rw [h7]; have h := hblk.2.2.2.2.2.2.2.2.2
      rw [hsg9, hsg10, hsg11, hsg12, hpq.2.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2.2.2.2.2] at h
      change (getArr uArr 7).toBitVec = _; rw [h]; exact (mldsa6_pack13_pair3_bv _ _ _ (htB 5 (by decide)) (htB 6 (by decide)) (htB 7 (by decide))).2
  rw [hEqU]; exact htR rem hrem

theorem mldsa_packT0_unpackT0_refines (dstBufT0 dstBufT1 srcBuf : GoSlice UInt8)
    (dstPoly a : Spec.GoModel.MLDSA.poly) (r : Fin 256 → UInt32)
    (hlen0 : 416 ≤ sLen dstBufT0) (hbuf0 : dstBufT0.off + dstBufT0.len ≤ dstBufT0.data.size)
    (hlen1 : 320 ≤ sLen dstBufT1) (hbuf1 : dstBufT1.off + dstBufT1.len ≤ dstBufT1.data.size)
    (hsrc : 416 ≤ sLen srcBuf) (hd : dstPoly.size = 256)
    (ha : ∀ j : Nat, j < 256 →
      -(Spec.ProbabilisticCT.mldsaHalfPowD : Int) < (getArr a (j : Int)).toInt ∧
      (getArr a (j : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsaHalfPowD : Int))
    (hr : ∀ j : Fin 256, (r j).toNat < Spec.MLDSA.qNat) :
    let packed := Spec.GoModel.MLDSA.packT0 dstBufT0 a
    let unpacked := Spec.GoModel.MLDSA.unpackT0 dstPoly packed
    let fromSrc := Spec.GoModel.MLDSA.unpackT0 dstPoly srcBuf
    let p2rT1 : Spec.GoModel.MLDSA.poly := Array.ofFn fun j : Fin 256 =>
      u32ToI32 (UInt32.mk (Spec.MLDSA.power2RoundSpec (r j).toBitVec).1)
    let p2rT0 : Spec.GoModel.MLDSA.poly := Array.ofFn fun j : Fin 256 =>
      u32ToI32 (UInt32.mk (Spec.MLDSA.power2RoundSpec (r j).toBitVec).2)
    let rtT1 := Spec.GoModel.MLDSA.unpackT1 dstPoly (Spec.GoModel.MLDSA.packT1 dstBufT1 p2rT1)
    let rtT0 := Spec.GoModel.MLDSA.unpackT0 dstPoly (Spec.GoModel.MLDSA.packT0 dstBufT0 p2rT0)
    packed.len = dstBufT0.len ∧ unpacked.size = 256 ∧ fromSrc.size = 256 ∧
    (∀ j : Fin 256, getArr unpacked (j.val : Int) = getArr a (j.val : Int)) ∧
    (∀ j : Fin 256,
      -(Spec.ProbabilisticCT.mldsaHalfPowD : Int) < (getArr fromSrc (j.val : Int)).toInt ∧
      (getArr fromSrc (j.val : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsaHalfPowD : Int)) ∧
    (∀ j : Fin 256,
      (getArr rtT0 (j.val : Int)).toBitVec = (Spec.MLDSA.power2RoundSpec (r j).toBitVec).2 ∧
      (getArr rtT1 (j.val : Int)).toInt * 8192 + (getArr rtT0 (j.val : Int)).toInt = ((r j).toNat : Int)) := by
  intro packed unpacked fromSrc p2rT1 p2rT0 rtT1 rtT0
  have ha' : ∀ j : Nat, j < 256 → -4095 ≤ (getArr a (j : Int)).toInt ∧ (getArr a (j : Int)).toInt ≤ 4096 := by
    intro j hj; have h := ha j hj; unfold Spec.ProbabilisticCT.mldsaHalfPowD at h; omega
  have hrtA := mldsa6_packT0_roundtrip dstBufT0 dstPoly a hlen0 hbuf0 hd ha'
  have hfromSrc : (Spec.GoModel.MLDSA.unpackT0 dstPoly srcBuf).size = 256 ∧
      ∀ j : Fin 256, -(Spec.ProbabilisticCT.mldsaHalfPowD : Int) < (getArr (Spec.GoModel.MLDSA.unpackT0 dstPoly srcBuf) (j.val : Int)).toInt ∧
        (getArr (Spec.GoModel.MLDSA.unpackT0 dstPoly srcBuf) (j.val : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsaHalfPowD : Int) := by
    unfold Spec.GoModel.MLDSA.unpackT0
    rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have h32 : (32 : Int) = ((32 : Nat) : Int) := rfl
    rw [h32]
    have huLoop := mldsa6_unpackT0_loop dstPoly srcBuf hd hsrc 32 (Nat.le_refl 32)
    dsimp only at huLoop
    refine ⟨huLoop.1, fun j => ?_⟩
    let q := j.val / 8; let rem := j.val % 8
    rw [show j.val = 8 * q + rem by omega, huLoop.2 q (by omega) rem (by omega)]
    have hsubLen : 13 ≤ sLen (subSlice srcBuf ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) := by
      rw [sLen_subSlice _ _ _ (by omega) (by omega)]; omega
    have hblk := mldsa6_unpack13Block_spec (mkArr 8 (0 : UInt32))
      (subSlice srcBuf ((13 * q : Nat) : Int) (((13 * q : Nat) : Int) + 13)) (mkArr_size 8 _) hsubLen
    have hrng := mldsa6_t0_unpacked_range _ (hblk.2.1 rem (by omega))
    unfold Spec.ProbabilisticCT.mldsaHalfPowD; omega
  have hp2r0Get : ∀ j : Nat, (hj : j < 256) →
      getArr p2rT0 (j : Int) = u32ToI32 (UInt32.mk (Spec.MLDSA.power2RoundSpec (r ⟨j, hj⟩).toBitVec).2) := by
    intro j hj; rw [getArr_ofNat]; unfold Array.getD
    have hs : j < p2rT0.size := by simp [p2rT0, Array.size_ofFn, hj]
    rw [dif_pos hs]; exact Array.getElem_ofFn _ j hs
  have hp2r0B : ∀ j : Nat, j < 256 → -4095 ≤ (getArr p2rT0 (j : Int)).toInt ∧ (getArr p2rT0 (j : Int)).toInt ≤ 4096 := by
    intro j hj; rw [hp2r0Get j hj]
    have hk := kernels_mldsa_power2Round_refines (r ⟨j, hj⟩) (hr ⟨j, hj⟩); dsimp only at hk
    have hEq : (u32ToI32 (UInt32.mk (Spec.MLDSA.power2RoundSpec (r ⟨j, hj⟩).toBitVec).2)) =
        (Spec.GoModel.Kernels.MLDSAPower2Round (r ⟨j, hj⟩)).2 := int32_toBitVec_inj hk.2.2.1.symm
    rw [hEq]; exact ⟨hk.2.2.2.2.1, hk.2.2.2.2.2.1⟩
  have hrt0 := mldsa6_packT0_roundtrip dstBufT0 dstPoly p2rT0 hlen0 hbuf0 hd hp2r0B
  have hzeroOk : ∀ j : Nat, j < 256 → 0 ≤ (getArr (mkArr 256 (0 : Int32)) (j : Int)).toInt ∧
      (getArr (mkArr 256 (0 : Int32)) (j : Int)).toInt < 1024 := by
    intro j hj
    have hget : getArr (mkArr 256 (0 : Int32)) (j : Int) = 0 := by
      rw [getArr_ofNat]; unfold mkArr Array.getD; simp [hj]
    rw [hget]; decide
  have hrt1 := (mldsa_packT1_unpackT1_refines dstBufT1 dstBufT1 dstPoly (mkArr 256 0) r
    hlen1 hbuf1 hlen1 hd hzeroOk hr).2.2.2.2.2
  refine ⟨hrtA.1, hrtA.2.1, hfromSrc.1, hrtA.2.2, hfromSrc.2, fun j => ?_⟩
  have ht0Eq : getArr rtT0 (j.val : Int) =
      u32ToI32 (UInt32.mk (Spec.MLDSA.power2RoundSpec (r j).toBitVec).2) := by
    change getArr (Spec.GoModel.MLDSA.unpackT0 dstPoly (Spec.GoModel.MLDSA.packT0 dstBufT0 p2rT0)) (j.val : Int) = _
    rw [hrt0.2.2 j, hp2r0Get j.val j.isLt]
  have hk := kernels_mldsa_power2Round_refines (r j) (hr j); dsimp only at hk
  refine ⟨by rw [ht0Eq]; rfl, ?_⟩
  have h1Bv : (getArr rtT1 (j.val : Int)).toBitVec =
      (Spec.GoModel.Kernels.MLDSAPower2Round (r j)).1.toBitVec := (hrt1 j).trans hk.2.1.symm
  have h1Int : (getArr rtT1 (j.val : Int)).toInt =
      ((Spec.GoModel.Kernels.MLDSAPower2Round (r j)).1.toNat : Int) := by
    rw [int32_toInt_eq_bv, h1Bv, BitVec.toInt_eq_toNat_cond]
    have hlt := hk.2.2.2.1; rw [uint32_toNat_eq_bv] at hlt; rw [if_pos (by omega)]; rfl
  have h0Int : (getArr rtT0 (j.val : Int)).toInt =
      (Spec.GoModel.Kernels.MLDSAPower2Round (r j)).2.toInt := by
    rw [int32_toInt_eq_bv, int32_toInt_eq_bv, ht0Eq]; exact congrArg BitVec.toInt hk.2.2.1.symm
  rw [h1Int, h0Int]; exact hk.2.2.2.2.2.2

#print axioms Spec.Refinement.RootKEMSign.mldsa_packT0_unpackT0_refines

-- -----------------------------------------------------------------------------
-- 6.3 packEta / unpackEta Refinement + negacyclicDot Shift Bound (ProbabilisticCT)
-- -----------------------------------------------------------------------------

private theorem mldsa6_negacyclicDot_bound (c t : Nat → Int) (B : Int) (hB : 0 ≤ B) :
    ∀ (n : Nat),
      (∀ j : Nat, j < n → (c j = -1 ∨ c j = 0 ∨ c j = 1) ∧ -B ≤ t j ∧ t j ≤ B) →
      -((Spec.ProbabilisticCT.weightCount n c : Int) * B) ≤ Spec.ProbabilisticCT.negacyclicDot n c t ∧
      Spec.ProbabilisticCT.negacyclicDot n c t ≤ (Spec.ProbabilisticCT.weightCount n c : Int) * B
  | 0, _ => by
    simp only [Spec.ProbabilisticCT.weightCount, Spec.ProbabilisticCT.negacyclicDot]
    rw [show ((0 : Nat) : Int) * B = 0 from Int.zero_mul B]; exact ⟨by omega, by omega⟩
  | n + 1, h => by
    have ih := mldsa6_negacyclicDot_bound c t B hB n (fun j hj => h j (by omega))
    have hn := h n (by omega)
    simp only [Spec.ProbabilisticCT.negacyclicDot, Spec.ProbabilisticCT.weightCount]
    rcases hn.1 with hneg | hzero | hone
    · rw [hneg, if_neg (by omega), Int.ofNat_add, Int.add_mul,
        show ((1 : Nat) : Int) * B = B from Int.one_mul B, show (-1 : Int) * t n = -t n by omega]
      exact ⟨by omega, by omega⟩
    · rw [hzero, if_pos rfl, Nat.add_zero, Int.zero_mul]; exact ⟨by omega, by omega⟩
    · rw [hone, if_neg (by omega), Int.ofNat_add, Int.add_mul,
        show ((1 : Nat) : Int) * B = B from Int.one_mul B, Int.one_mul]
      exact ⟨by omega, by omega⟩

private theorem mldsa6_eta2_pairs_roundtrip_bv (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 8)
    (h0 : BitVec.ult t0 8#8 = true) (h1 : BitVec.ult t1 8#8 = true)
    (h2 : BitVec.ult t2 8#8 = true) (h3 : BitVec.ult t3 8#8 = true)
    (h4 : BitVec.ult t4 8#8 = true) (h5 : BitVec.ult t5 8#8 = true)
    (h6 : BitVec.ult t6 8#8 = true) (h7 : BitVec.ult t7 8#8 = true) :
    let b0 := (t0 ||| (t1 <<< 3)) ||| (t2 <<< 6)
    let b1 := (((t2 >>> 2) ||| (t3 <<< 1)) ||| (t4 <<< 4)) ||| (t5 <<< 7)
    let b2 := ((t5 >>> 1) ||| (t6 <<< 2)) ||| (t7 <<< 5)
    let p0 := (b0 &&& 7#8).zeroExtend 16 ||| (((b0 >>> 3) &&& 7#8).zeroExtend 16 <<< 8)
    let p1 := (((b0.zeroExtend 16 >>> 6) ||| (b1.zeroExtend 16 <<< 2)) &&& 7#16) |||
              (((b1 >>> 1) &&& 7#8).zeroExtend 16 <<< 8)
    let p2 := ((b1 >>> 4) &&& 7#8).zeroExtend 16 |||
              ((((b1.zeroExtend 16 >>> 7) ||| (b2.zeroExtend 16 <<< 1)) &&& 7#16) <<< 8)
    let p3 := ((b2 >>> 2) &&& 7#8).zeroExtend 16 ||| (((b2 >>> 5) &&& 7#8).zeroExtend 16 <<< 8)
    (p0 &&& 255#16) = t0.zeroExtend 16 ∧ (p0 >>> 8) = t1.zeroExtend 16 ∧
    (p1 &&& 255#16) = t2.zeroExtend 16 ∧ (p1 >>> 8) = t3.zeroExtend 16 ∧
    (p2 &&& 255#16) = t4.zeroExtend 16 ∧ (p2 >>> 8) = t5.zeroExtend 16 ∧
    (p3 &&& 255#16) = t6.zeroExtend 16 ∧ (p3 >>> 8) = t7.zeroExtend 16 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem mldsa6_u8_of_i32_small (x : Int32) (hlo : 0 ≤ x.toInt) (hhi : x.toInt < 16) :
    (u8 (i32ToInt x)).toNat = x.toInt.toNat ∧
    BitVec.ult (u8 (i32ToInt x)).toBitVec 16#8 = true ∧
    i32 (u8ToInt (u8 (i32ToInt x))) = x := by
  have h1 : (u8 (i32ToInt x)).toNat = x.toInt.toNat := by
    unfold u8 i32ToInt; change (BitVec.ofInt 8 x.toInt).toNat = x.toInt.toNat
    rw [BitVec.toNat_ofInt]; omega
  have h2 : BitVec.ult (u8 (i32ToInt x)).toBitVec 16#8 = true := by
    rw [bv8_ult_iff, ← uint8_toNat_eq_bv, h1]; change x.toInt.toNat < 16; omega
  have h3 : i32 (u8ToInt (u8 (i32ToInt x))) = x := by
    apply int32_toBitVec_inj; apply BitVec.eq_of_toInt_eq; unfold i32 u8ToInt; rw [h1]
    change (BitVec.ofInt 32 (x.toInt.toNat : Int)).toInt = x.toInt
    rw [BitVec.toInt_ofInt, show (x.toInt.toNat : Int) = x.toInt by omega]
    unfold Int.bmod; rw [Int.emod_eq_of_lt hlo (by omega)]; dsimp only; split <;> omega
  exact ⟨h1, h2, h3⟩

private theorem mldsa6_eta4_sub_props (x : Int32) (hlo : -4 ≤ x.toInt) (hhi : x.toInt ≤ 4) :
    0 ≤ ((4 : Int32) - x).toInt ∧ ((4 : Int32) - x).toInt ≤ 8 ∧ (4 : Int32) - ((4 : Int32) - x) = x := by
  have hs1 : BitVec.sle (BitVec.ofInt 32 (-4)) x.toBitVec = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hlo)
  have hs2 : BitVec.sle x.toBitVec 4#32 = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hhi)
  have h0 : BitVec.sle 0#32 (4#32 - x.toBitVec) = true := by bv_decide
  have h8 : BitVec.sle (4#32 - x.toBitVec) 8#32 = true := by bv_decide
  exact ⟨(bv32_sle_iff _ _).mp h0, (bv32_sle_iff _ _).mp h8,
    int32_toBitVec_inj (by change 4#32 - (4#32 - x.toBitVec) = x.toBitVec; bv_decide)⟩

private theorem mldsa6_eta2_sub_props (x : Int32) (hlo : -2 ≤ x.toInt) (hhi : x.toInt ≤ 2) :
    0 ≤ ((2 : Int32) - x).toInt ∧ ((2 : Int32) - x).toInt ≤ 4 ∧ (2 : Int32) - ((2 : Int32) - x) = x := by
  have hs1 : BitVec.sle (BitVec.ofInt 32 (-2)) x.toBitVec = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hlo)
  have hs2 : BitVec.sle x.toBitVec 2#32 = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hhi)
  have h0 : BitVec.sle 0#32 (2#32 - x.toBitVec) = true := by bv_decide
  have h4 : BitVec.sle (2#32 - x.toBitVec) 4#32 = true := by bv_decide
  exact ⟨(bv32_sle_iff _ _).mp h0, (bv32_sle_iff _ _).mp h4,
    int32_toBitVec_inj (by change 2#32 - (2#32 - x.toBitVec) = x.toBitVec; bv_decide)⟩

private theorem mldsa6_i32_of_u8_toInt (b : UInt8) :
    (i32 (u8ToInt b)).toInt = (b.toNat : Int) := by
  unfold i32 u8ToInt
  change (BitVec.ofInt 32 (b.toNat : Int)).toInt = (b.toNat : Int)
  rw [BitVec.toInt_ofInt]; unfold Int.bmod
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hm : (b.toNat : Int) % (2 ^ 32 : Nat) = (b.toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hm]; dsimp only; split <;> omega

private theorem mldsa6_i32_of_u16_toInt (w : UInt16) :
    (i32 (u16ToInt w)).toInt = (w.toNat : Int) := by
  unfold i32 u16ToInt
  change (BitVec.ofInt 32 (w.toNat : Int)).toInt = (w.toNat : Int)
  rw [BitVec.toInt_ofInt]; unfold Int.bmod
  have hw : w.toNat < 65536 := w.toBitVec.isLt
  have hm : (w.toNat : Int) % (2 ^ 32 : Nat) = (w.toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hm]; dsimp only; split <;> omega

private theorem mldsa6_i32_lt_iff (a b : Int32) : (a < b) ↔ a.toInt < b.toInt := by
  simp [LT.lt, Int32.lt, BitVec.slt]; rfl

private theorem mldsa6_eta4_out_range (t : Int32) (h0 : 0 ≤ t.toInt) (h8 : t.toInt ≤ 8) :
    -4 ≤ ((4 : Int32) - t).toInt ∧ ((4 : Int32) - t).toInt ≤ 4 := by
  have hs1 : BitVec.sle 0#32 t.toBitVec = true := (bv32_sle_iff _ _).mpr h0
  have hs2 : BitVec.sle t.toBitVec 8#32 = true := (bv32_sle_iff _ _).mpr h8
  have hlo : BitVec.sle (BitVec.ofInt 32 (-4)) (4#32 - t.toBitVec) = true := by bv_decide
  have hhi : BitVec.sle (4#32 - t.toBitVec) 4#32 = true := by bv_decide
  have h1 := (bv32_sle_iff _ _).mp hlo; have h2 := (bv32_sle_iff _ _).mp hhi
  have hc1 : (BitVec.ofInt 32 (-4)).toInt = -4 := by decide
  rw [hc1] at h1; exact ⟨h1, h2⟩

private theorem mldsa6_eta2_out_range (t : Int32) (h0 : 0 ≤ t.toInt) (h4 : t.toInt ≤ 4) :
    -2 ≤ ((2 : Int32) - t).toInt ∧ ((2 : Int32) - t).toInt ≤ 2 := by
  have hs1 : BitVec.sle 0#32 t.toBitVec = true := (bv32_sle_iff _ _).mpr h0
  have hs2 : BitVec.sle t.toBitVec 4#32 = true := (bv32_sle_iff _ _).mpr h4
  have hlo : BitVec.sle (BitVec.ofInt 32 (-2)) (2#32 - t.toBitVec) = true := by bv_decide
  have hhi : BitVec.sle (2#32 - t.toBitVec) 2#32 = true := by bv_decide
  have h1 := (bv32_sle_iff _ _).mp hlo; have h2 := (bv32_sle_iff _ _).mp hhi
  have hc1 : (BitVec.ofInt 32 (-2)).toInt = -2 := by decide
  rw [hc1] at h1; exact ⟨h1, h2⟩

private theorem mldsa6_packEta4_loop (dst : GoSlice UInt8) (a : Spec.GoModel.MLDSA.poly)
    (hlen : 128 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 128 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let t0 := u8 (i32ToInt ((4 : Int32) - getArr a (2 * i)))
        let t1 := u8 (i32ToInt ((4 : Int32) - getArr a (2 * i + 1)))
        sSet d i (t0 ||| shlU8 t1 4))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        sGet r (i : Int) =
          (u8 (i32ToInt ((4 : Int32) - getArr a ((2 * i : Nat) : Int))) |||
           shlU8 (u8 (i32ToInt ((4 : Int32) - getArr a ((2 * i + 1 : Nat) : Int)))) 4)
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_packEta4_loop dst a hlen hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    rw [sLen_eq_coe] at hlen
    refine ⟨by rw [sSet_len, ih.1], by rw [sSet_off, ih.2.1], by rw [sSet_data_size, ih.2.2.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      rw [sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe, ih.1]; omega) (by rw [ih.2.1, ih.2.2.1]; omega)]
      have h0 : (2 : Int) * (i : Int) = ((2 * i : Nat) : Int) := by omega
      have h1 : (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) := by omega
      rw [h1, h0]
    · rw [sGet_sSet_other _ _ _ _ (by omega)]; exact ih.2.2.2 i (by omega)

private theorem mldsa6_unpackEta4_loop_ok (src : GoSlice UInt8) :
    ∀ (n : Nat) (lo : Nat) (dst : Spec.GoModel.MLDSA.poly),
      lo + n ≤ 128 → dst.size = 256 →
      (∀ i : Nat, lo ≤ i → i < lo + n →
        (Spec.GoModel.MLDSA.unpackNibbles (sGet src (i : Int))).1.toNat ≤ 8 ∧
        (Spec.GoModel.MLDSA.unpackNibbles (sGet src (i : Int))).2.toNat ≤ 8) →
      ∃ res : Spec.GoModel.MLDSA.poly,
        forRangeCtl (lo : Int) ((lo + n : Nat) : Int) dst (fun i d =>
          let (loN, hiN) := Spec.GoModel.MLDSA.unpackNibbles (sGet src i)
          let t0 : Int32 := i32 (u8ToInt loN)
          let t1 : Int32 := i32 (u8ToInt hiN)
          if (decide ((8 : Int32) < t0) || decide ((8 : Int32) < t1)) then LoopCtl.ret (d, false)
          else
            let d := setArr d (2 * i) ((4 : Int32) - t0)
            let d := setArr d (2 * i + 1) ((4 : Int32) - t1)
            LoopCtl.cont d) = LoopCtl.cont res ∧
        res.size = 256 ∧
        (∀ i : Nat, lo ≤ i → i < lo + n →
          getArr res ((2 * i : Nat) : Int) = (4 : Int32) - i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (i : Int))).1) ∧
          getArr res ((2 * i + 1 : Nat) : Int) = (4 : Int32) - i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (i : Int))).2)) ∧
        (∀ k : Nat, k < 2 * lo → getArr res (k : Int) = getArr dst (k : Int))
  | 0, lo, dst, _, hd, _ => by
    rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)]
    exact ⟨dst, rfl, hd, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | n + 1, lo, dst, hbound, hd, hvalid => by
    rw [mldsa6_forRangeCtl_step (lo : Int) ((lo + (n + 1) : Nat) : Int) dst _ (by omega)]
    dsimp only
    have hv0 := hvalid lo (Nat.le_refl lo) (by omega)
    have ht0 : ¬ ((8 : Int32) < i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (lo : Int))).1)) := by
      rw [mldsa6_i32_lt_iff, mldsa6_i32_of_u8_toInt]; change ¬ ((8 : Int) < _); omega
    have ht1 : ¬ ((8 : Int32) < i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (lo : Int))).2)) := by
      rw [mldsa6_i32_lt_iff, mldsa6_i32_of_u8_toInt]; change ¬ ((8 : Int) < _); omega
    rw [decide_eq_false ht0, decide_eq_false ht1, show (false || false) = false from rfl, if_neg Bool.false_ne_true]
    dsimp only
    let d1 := setArr (setArr dst (2 * (lo : Int)) ((4 : Int32) - i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (lo : Int))).1)))
      (2 * (lo : Int) + 1) ((4 : Int32) - i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (lo : Int))).2))
    have hd1 : d1.size = 256 := by simp only [d1, size_setArr, hd]
    rw [show (lo : Int) + 1 = ((lo + 1 : Nat) : Int) by omega,
      show ((lo + (n + 1) : Nat) : Int) = (((lo + 1) + n : Nat) : Int) by omega]
    rcases mldsa6_unpackEta4_loop_ok src n (lo + 1) d1 (by omega) hd1 (fun i h1 h2 => hvalid i (by omega) (by omega))
      with ⟨res, hres, hsz, hget, hpres⟩
    refine ⟨res, hres, hsz, fun i h1 h2 => ?_, fun k hk => ?_⟩
    · by_cases hilo : i = lo
      · subst hilo
        have h0 : (2 : Int) * (i : Int) = ((2 * i : Nat) : Int) := by omega
        have h1' : (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) := by omega
        rw [hpres (2 * i) (by omega), hpres (2 * i + 1) (by omega)]
        dsimp only [d1]; rw [h1', h0]
        exact ⟨by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_same dst _ _ (by omega)],
               getArr_setArr_same _ _ _ (by rw [size_setArr, hd]; omega)⟩
      · exact hget i (by omega) (by omega)
    · rw [hpres k (by omega)]; dsimp only [d1]
      have h0 : (2 : Int) * (lo : Int) = ((2 * lo : Nat) : Int) := by omega
      have h1' : (2 : Int) * (lo : Int) + 1 = ((2 * lo + 1 : Nat) : Int) := by omega
      rw [h1', h0, getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]

private theorem mldsa6_unpackEta4_loop_sound (src : GoSlice UInt8) :
    ∀ (n : Nat) (lo : Nat) (dst res : Spec.GoModel.MLDSA.poly),
      lo + n ≤ 128 → dst.size = 256 →
      (match forRangeCtl (lo : Int) ((lo + n : Nat) : Int) dst (fun i d =>
          let (loN, hiN) := Spec.GoModel.MLDSA.unpackNibbles (sGet src i)
          let t0 : Int32 := i32 (u8ToInt loN)
          let t1 : Int32 := i32 (u8ToInt hiN)
          if (decide ((8 : Int32) < t0) || decide ((8 : Int32) < t1)) then LoopCtl.ret (d, false)
          else
            let d := setArr d (2 * i) ((4 : Int32) - t0)
            let d := setArr d (2 * i + 1) ((4 : Int32) - t1)
            LoopCtl.cont d) with
       | LoopCtl.ret r => r
       | LoopCtl.brk d | LoopCtl.cont d => (d, true)) = (res, true) →
      res.size = 256 ∧
      (∀ k : Nat, k < 2 * lo → getArr res (k : Int) = getArr dst (k : Int)) ∧
      (∀ i : Nat, lo ≤ i → i < lo + n →
        -4 ≤ (getArr res ((2 * i : Nat) : Int)).toInt ∧ (getArr res ((2 * i : Nat) : Int)).toInt ≤ 4 ∧
        -4 ≤ (getArr res ((2 * i + 1 : Nat) : Int)).toInt ∧ (getArr res ((2 * i + 1 : Nat) : Int)).toInt ≤ 4)
  | 0, lo, dst, res, _, hd, h => by
    rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)] at h
    dsimp only at h; have hEq : dst = res := congrArg Prod.fst h; subst hEq
    exact ⟨hd, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | n + 1, lo, dst, res, hbound, hd, h => by
    rw [mldsa6_forRangeCtl_step (lo : Int) ((lo + (n + 1) : Nat) : Int) dst _ (by omega)] at h
    dsimp only at h
    by_cases hbad : (decide ((8 : Int32) < i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (lo : Int))).1)) ||
        decide ((8 : Int32) < i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (lo : Int))).2))) = true
    · rw [hbad, if_pos rfl] at h; dsimp only at h
      have hf : false = true := congrArg Prod.snd h; cases hf
    · rw [if_neg hbad] at h; dsimp only at h
      rw [show (lo : Int) + 1 = ((lo + 1 : Nat) : Int) by omega,
        show ((lo + (n + 1) : Nat) : Int) = (((lo + 1) + n : Nat) : Int) by omega] at h
      let d1 := setArr (setArr dst (2 * (lo : Int)) ((4 : Int32) - i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (lo : Int))).1)))
        (2 * (lo : Int) + 1) ((4 : Int32) - i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (lo : Int))).2))
      have hd1 : d1.size = 256 := by simp only [d1, size_setArr, hd]
      have ih := mldsa6_unpackEta4_loop_sound src n (lo + 1) d1 res (by omega) hd1 h
      have h0 : (2 : Int) * (lo : Int) = ((2 * lo : Nat) : Int) := by omega
      have h1' : (2 : Int) * (lo : Int) + 1 = ((2 * lo + 1 : Nat) : Int) := by omega
      refine ⟨ih.1, fun k hk => ?_, fun i h1 h2 => ?_⟩
      · rw [ih.2.1 k (by omega)]; dsimp only [d1]; rw [h1', h0, getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]
      · by_cases hilo : i = lo
        · subst hilo
          have hnot : ¬ ((8 : Int32) < i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (i : Int))).1)) ∧
              ¬ ((8 : Int32) < i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (i : Int))).2)) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; exact hbad
          have hr0 := mldsa6_eta4_out_range (i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (i : Int))).1))
            (by rw [mldsa6_i32_of_u8_toInt]; omega)
            (by have := hnot.1; rw [mldsa6_i32_lt_iff, mldsa6_i32_of_u8_toInt] at this; rw [mldsa6_i32_of_u8_toInt]; change ¬ ((8 : Int) < _) at this; omega)
          have hr1 := mldsa6_eta4_out_range (i32 (u8ToInt (Spec.GoModel.MLDSA.unpackNibbles (sGet src (i : Int))).2))
            (by rw [mldsa6_i32_of_u8_toInt]; omega)
            (by have := hnot.2; rw [mldsa6_i32_lt_iff, mldsa6_i32_of_u8_toInt] at this; rw [mldsa6_i32_of_u8_toInt]; change ¬ ((8 : Int) < _) at this; omega)
          rw [ih.2.1 (2 * i) (by omega), ih.2.1 (2 * i + 1) (by omega)]
          dsimp only [d1]; rw [h1', h0, getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_same dst _ _ (by omega),
            getArr_setArr_same _ _ _ (by rw [size_setArr, hd]; omega)]
          exact ⟨hr0.1, hr0.2, hr1.1, hr1.2⟩
        · exact ih.2.2 i (by omega) (by omega)

private theorem mldsa6_packEta2_loop (dst : GoSlice UInt8) (a : Spec.GoModel.MLDSA.poly)
    (hlen : 96 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 32 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let t := forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8)) (fun j t =>
          setArr t j (u8 (i32ToInt ((2 : Int32) - getArr a (8 * i + j)))))
        let off : Int := 3 * i
        let d := sSet d off ((getArr t 0 ||| shlU8 (getArr t 1) 3) ||| shlU8 (getArr t 2) 6)
        let d := sSet d (off + 1) (((shrU8 (getArr t 2) 2 ||| shlU8 (getArr t 3) 1) ||| shlU8 (getArr t 4) 4) ||| shlU8 (getArr t 5) 7)
        sSet d (off + 2) ((shrU8 (getArr t 5) 1 ||| shlU8 (getArr t 6) 2) ||| shlU8 (getArr t 7) 5))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        let t0 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i : Nat) : Int)))).toBitVec
        let t1 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 1 : Nat) : Int)))).toBitVec
        let t2 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 2 : Nat) : Int)))).toBitVec
        let t3 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 3 : Nat) : Int)))).toBitVec
        let t4 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 4 : Nat) : Int)))).toBitVec
        let t5 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 5 : Nat) : Int)))).toBitVec
        let t6 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 6 : Nat) : Int)))).toBitVec
        let t7 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 7 : Nat) : Int)))).toBitVec
        (sGet r ((3 * i : Nat) : Int)).toBitVec = (t0 ||| (t1 <<< 3)) ||| (t2 <<< 6) ∧
        (sGet r ((3 * i + 1 : Nat) : Int)).toBitVec = (((t2 >>> 2) ||| (t3 <<< 1)) ||| (t4 <<< 4)) ||| (t5 <<< 7) ∧
        (sGet r ((3 * i + 2 : Nat) : Int)).toBitVec = ((t5 >>> 1) ||| (t6 <<< 2)) ||| (t7 <<< 5)
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_packEta2_loop dst a hlen hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    have hfill := forRange_fill8 (mkArr 8 (0 : UInt8)) (mkArr_size 8 _)
      (fun j => u8 (i32ToInt ((2 : Int32) - getArr a (8 * (n : Int) + j)))) 8 (Nat.le_refl 8)
    dsimp only at hfill
    generalize htDef : forRange (0 : Int) (8 : Int) (mkArr 8 (0 : UInt8))
      (fun j t => setArr t j (u8 (i32ToInt ((2 : Int32) - getArr a (8 * (n : Int) + j))))) = tArr at hfill ⊢
    rw [sLen_eq_coe] at hlen
    have hs := mldsa6_sSet3_get prev (3 * (n : Int)) (by omega)
      (by rw [sLen_eq_coe, ih.1]; omega) (by rw [ih.1, ih.2.1, ih.2.2.1]; exact hd)
      ((getArr tArr 0 ||| shlU8 (getArr tArr 1) 3) ||| shlU8 (getArr tArr 2) 6)
      (((shrU8 (getArr tArr 2) 2 ||| shlU8 (getArr tArr 3) 1) ||| shlU8 (getArr tArr 4) 4) ||| shlU8 (getArr tArr 5) 7)
      ((shrU8 (getArr tArr 5) 1 ||| shlU8 (getArr tArr 6) 2) ||| shlU8 (getArr tArr 7) 5)
    dsimp only at hs
    rcases hs with ⟨sl, so, sd, g0, g1, g2, go⟩
    refine ⟨by rw [sl, ih.1], by rw [so, ih.2.1], by rw [sd, ih.2.2.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      have hgt : ∀ j : Nat, j < 8 → getArr tArr (j : Int) = u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + j : Nat) : Int))) :=
        fun j hj => hfill.2 j hj
      have hgt0 : getArr tArr 0 = u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i : Nat) : Int))) := hgt 0 (by decide)
      have hgt1 : getArr tArr 1 = u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 1 : Nat) : Int))) := hgt 1 (by decide)
      have hgt2 : getArr tArr 2 = u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 2 : Nat) : Int))) := hgt 2 (by decide)
      have hgt3 : getArr tArr 3 = u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 3 : Nat) : Int))) := hgt 3 (by decide)
      have hgt4 : getArr tArr 4 = u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 4 : Nat) : Int))) := hgt 4 (by decide)
      have hgt5 : getArr tArr 5 = u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 5 : Nat) : Int))) := hgt 5 (by decide)
      have hgt6 : getArr tArr 6 = u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 6 : Nat) : Int))) := hgt 6 (by decide)
      have hgt7 : getArr tArr 7 = u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 7 : Nat) : Int))) := hgt 7 (by decide)
      rw [show ((3 * i : Nat) : Int) = 3 * (i : Int) by omega,
        show ((3 * i + 1 : Nat) : Int) = 3 * (i : Int) + 1 by omega,
        show ((3 * i + 2 : Nat) : Int) = 3 * (i : Int) + 2 by omega, g0, g1, g2]
      refine ⟨?_, ?_, ?_⟩
      · rw [UInt8.toBitVec_or, UInt8.toBitVec_or, shlU8_toBitVec _ 3 (by decide), shlU8_toBitVec _ 6 (by decide),
          hgt0, hgt1, hgt2]
      · rw [UInt8.toBitVec_or, UInt8.toBitVec_or, UInt8.toBitVec_or,
          shrU8_toBitVec _ 2 (by decide), shlU8_toBitVec _ 1 (by decide), shlU8_toBitVec _ 4 (by decide), shlU8_toBitVec _ 7 (by decide),
          hgt2, hgt3, hgt4, hgt5]
      · rw [UInt8.toBitVec_or, UInt8.toBitVec_or,
          shrU8_toBitVec _ 1 (by decide), shlU8_toBitVec _ 2 (by decide), shlU8_toBitVec _ 5 (by decide),
          hgt5, hgt6, hgt7]
    · rw [go ((3 * i : Nat) : Int) (Or.inl (by omega)), go ((3 * i + 1 : Nat) : Int) (Or.inl (by omega)),
        go ((3 * i + 2 : Nat) : Int) (Or.inl (by omega))]
      exact ih.2.2.2 i (by omega)

private theorem mldsa6_unpackEta2_inner_ok (i : Nat) (hi : i < 32) (t : Array Int32) :
    ∀ (m lo : Nat) (dst : Spec.GoModel.MLDSA.poly),
      lo + m ≤ 8 → dst.size = 256 →
      (∀ j : Nat, lo ≤ j → j < lo + m → (getArr t (j : Int)).toInt ≤ 4) →
      ∃ res : Spec.GoModel.MLDSA.poly,
        forRangeCtl (lo : Int) ((lo + m : Nat) : Int) dst (fun j d =>
          if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
          else LoopCtl.cont (setArr d (8 * (i : Int) + j) ((2 : Int32) - getArr t j))) = LoopCtl.cont res ∧
        res.size = 256 ∧
        (∀ j : Nat, lo ≤ j → j < lo + m → getArr res ((8 * i + j : Nat) : Int) = (2 : Int32) - getArr t (j : Int)) ∧
        (∀ k : Nat, (k < 8 * i + lo ∨ 8 * i + lo + m ≤ k) → getArr res (k : Int) = getArr dst (k : Int))
  | 0, lo, dst, _, hd, _ => by
    rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)]
    exact ⟨dst, rfl, hd, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | m + 1, lo, dst, hm, hd, hv => by
    rw [mldsa6_forRangeCtl_step (lo : Int) ((lo + (m + 1) : Nat) : Int) dst _ (by omega)]
    have hle := hv lo (Nat.le_refl lo) (by omega)
    have hnot : ¬ ((4 : Int32) < getArr t (lo : Int)) := by
      rw [mldsa6_i32_lt_iff]; change ¬ ((4 : Int) < _); omega
    rw [decide_eq_false hnot, if_neg Bool.false_ne_true]
    dsimp only
    rw [show (lo : Int) + 1 = ((lo + 1 : Nat) : Int) by omega,
      show ((lo + (m + 1) : Nat) : Int) = (((lo + 1) + m : Nat) : Int) by omega,
      show (8 : Int) * (i : Int) + (lo : Int) = ((8 * i + lo : Nat) : Int) by omega]
    let d1 := setArr dst ((8 * i + lo : Nat) : Int) ((2 : Int32) - getArr t (lo : Int))
    rcases mldsa6_unpackEta2_inner_ok i hi t m (lo + 1) d1 (by omega) (by rw [size_setArr, hd])
        (fun j h1 h2 => hv j (by omega) (by omega)) with ⟨res, hres, hsz, hget, hpres⟩
    refine ⟨res, hres, hsz, fun j h1 h2 => ?_, fun k hk => ?_⟩
    · by_cases hjlo : j = lo
      · subst hjlo; rw [hpres (8 * i + j) (by omega)]; exact getArr_setArr_same dst (8 * i + j) _ (by omega)
      · exact hget j (by omega) (by omega)
    · rw [hpres k (by omega)]; exact getArr_setArr_ne dst (8 * i + lo) k _ (by omega)

private theorem mldsa6_unpackEta2_inner_sound (i : Nat) (hi : i < 32) (t : Array Int32)
    (ht0 : ∀ j : Nat, j < 8 → 0 ≤ (getArr t (j : Int)).toInt) :
    ∀ (m lo : Nat) (dst res : Spec.GoModel.MLDSA.poly),
      lo + m ≤ 8 → dst.size = 256 →
      forRangeCtl (lo : Int) ((lo + m : Nat) : Int) dst (fun j d =>
          if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
          else LoopCtl.cont (setArr d (8 * (i : Int) + j) ((2 : Int32) - getArr t j))) = LoopCtl.cont res →
      res.size = 256 ∧
      (∀ j : Nat, lo ≤ j → j < lo + m →
        -2 ≤ (getArr res ((8 * i + j : Nat) : Int)).toInt ∧ (getArr res ((8 * i + j : Nat) : Int)).toInt ≤ 2) ∧
      (∀ k : Nat, (k < 8 * i + lo ∨ 8 * i + lo + m ≤ k) → getArr res (k : Int) = getArr dst (k : Int))
  | 0, lo, dst, res, _, hd, h => by
    rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)] at h
    cases h; exact ⟨hd, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | m + 1, lo, dst, res, hm, hd, h => by
    rw [mldsa6_forRangeCtl_step (lo : Int) ((lo + (m + 1) : Nat) : Int) dst _ (by omega)] at h
    by_cases hgt : (4 : Int32) < getArr t (lo : Int)
    · rw [decide_eq_true hgt, if_pos rfl] at h; cases h
    · rw [decide_eq_false hgt, if_neg Bool.false_ne_true] at h; dsimp only at h
      rw [show (lo : Int) + 1 = ((lo + 1 : Nat) : Int) by omega,
        show ((lo + (m + 1) : Nat) : Int) = (((lo + 1) + m : Nat) : Int) by omega,
        show (8 : Int) * (i : Int) + (lo : Int) = ((8 * i + lo : Nat) : Int) by omega] at h
      let d1 := setArr dst ((8 * i + lo : Nat) : Int) ((2 : Int32) - getArr t (lo : Int))
      have ih := mldsa6_unpackEta2_inner_sound i hi t ht0 m (lo + 1) d1 res (by omega) (by rw [size_setArr, hd]) h
      refine ⟨ih.1, fun j h1 h2 => ?_, fun k hk => ?_⟩
      · by_cases hjlo : j = lo
        · subst hjlo
          rw [ih.2.2 (8 * i + j) (by omega), getArr_setArr_same dst (8 * i + j) _ (by omega)]
          rw [mldsa6_i32_lt_iff] at hgt
          exact mldsa6_eta2_out_range _ (ht0 j (by omega)) (by change _ ≤ 4; change ¬ ((4 : Int) < _) at hgt; omega)
        · exact ih.2.1 j (by omega) (by omega)
      · rw [ih.2.2 k (by omega), getArr_setArr_ne dst (8 * i + lo) k _ (by omega)]

private theorem mldsa6_unpackEta2_outer_sound (src : GoSlice UInt8) :
    ∀ (n lo : Nat) (dst res : Spec.GoModel.MLDSA.poly),
      lo + n ≤ 32 → dst.size = 256 →
      (match forRangeCtl (lo : Int) ((lo + n : Nat) : Int) dst (fun i d =>
          let off : Int := 3 * i
          let b0 := sGet src off; let b1 := sGet src (off + 1); let b2 := sGet src (off + 2)
          let p0 := Spec.GoModel.MLDSA.unpackEta2Pair0 b0
          let p1 := Spec.GoModel.MLDSA.unpackEta2Pair1 b0 b1
          let p2 := Spec.GoModel.MLDSA.unpackEta2Pair2 b1 b2
          let p3 := Spec.GoModel.MLDSA.unpackEta2Pair3 b2
          let t : Array Int32 := #[i32 (u16ToInt (remU16 p0 256)), i32 (u16ToInt (divU16 p0 256)),
            i32 (u16ToInt (remU16 p1 256)), i32 (u16ToInt (divU16 p1 256)),
            i32 (u16ToInt (remU16 p2 256)), i32 (u16ToInt (divU16 p2 256)),
            i32 (u16ToInt (remU16 p3 256)), i32 (u16ToInt (divU16 p3 256))]
          match forRangeCtl (0 : Int) (8 : Int) d (fun j d =>
            if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
            else LoopCtl.cont (setArr d (8 * i + j) ((2 : Int32) - getArr t j))) with
          | LoopCtl.ret r => LoopCtl.ret r
          | LoopCtl.brk d | LoopCtl.cont d => LoopCtl.cont d) with
       | LoopCtl.ret r => r
       | LoopCtl.brk d | LoopCtl.cont d => (d, true)) = (res, true) →
      res.size = 256 ∧
      (∀ k : Nat, k < 8 * lo → getArr res (k : Int) = getArr dst (k : Int)) ∧
      (∀ i : Nat, lo ≤ i → i < lo + n → ∀ j : Nat, j < 8 →
        -2 ≤ (getArr res ((8 * i + j : Nat) : Int)).toInt ∧ (getArr res ((8 * i + j : Nat) : Int)).toInt ≤ 2)
  | 0, lo, dst, res, _, hd, h => by
    rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)] at h
    dsimp only at h; have hEq : dst = res := congrArg Prod.fst h; subst hEq
    exact ⟨hd, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | n + 1, lo, dst, res, hbound, hd, h => by
    rw [mldsa6_forRangeCtl_step (lo : Int) ((lo + (n + 1) : Nat) : Int) dst _ (by omega)] at h
    dsimp only at h
    generalize htDef : (#[i32 (u16ToInt (remU16 (Spec.GoModel.MLDSA.unpackEta2Pair0 (sGet src (3 * (lo : Int)))) 256)),
      i32 (u16ToInt (divU16 (Spec.GoModel.MLDSA.unpackEta2Pair0 (sGet src (3 * (lo : Int)))) 256)),
      i32 (u16ToInt (remU16 (Spec.GoModel.MLDSA.unpackEta2Pair1 (sGet src (3 * (lo : Int))) (sGet src (3 * (lo : Int) + 1))) 256)),
      i32 (u16ToInt (divU16 (Spec.GoModel.MLDSA.unpackEta2Pair1 (sGet src (3 * (lo : Int))) (sGet src (3 * (lo : Int) + 1))) 256)),
      i32 (u16ToInt (remU16 (Spec.GoModel.MLDSA.unpackEta2Pair2 (sGet src (3 * (lo : Int) + 1)) (sGet src (3 * (lo : Int) + 2))) 256)),
      i32 (u16ToInt (divU16 (Spec.GoModel.MLDSA.unpackEta2Pair2 (sGet src (3 * (lo : Int) + 1)) (sGet src (3 * (lo : Int) + 2))) 256)),
      i32 (u16ToInt (remU16 (Spec.GoModel.MLDSA.unpackEta2Pair3 (sGet src (3 * (lo : Int) + 2))) 256)),
      i32 (u16ToInt (divU16 (Spec.GoModel.MLDSA.unpackEta2Pair3 (sGet src (3 * (lo : Int) + 2))) 256))] : Array Int32) = t at h
    have ht0 : ∀ j : Nat, j < 8 → 0 ≤ (getArr t (j : Int)).toInt := by
      intro j hj; rw [← htDef]; match j with
      | 0 => change 0 ≤ (i32 (u16ToInt _)).toInt; rw [mldsa6_i32_of_u16_toInt]; omega
      | 1 => change 0 ≤ (i32 (u16ToInt _)).toInt; rw [mldsa6_i32_of_u16_toInt]; omega
      | 2 => change 0 ≤ (i32 (u16ToInt _)).toInt; rw [mldsa6_i32_of_u16_toInt]; omega
      | 3 => change 0 ≤ (i32 (u16ToInt _)).toInt; rw [mldsa6_i32_of_u16_toInt]; omega
      | 4 => change 0 ≤ (i32 (u16ToInt _)).toInt; rw [mldsa6_i32_of_u16_toInt]; omega
      | 5 => change 0 ≤ (i32 (u16ToInt _)).toInt; rw [mldsa6_i32_of_u16_toInt]; omega
      | 6 => change 0 ≤ (i32 (u16ToInt _)).toInt; rw [mldsa6_i32_of_u16_toInt]; omega
      | 7 => change 0 ≤ (i32 (u16ToInt _)).toInt; rw [mldsa6_i32_of_u16_toInt]; omega
      | _ + 8 => omega
    cases hinner : forRangeCtl (0 : Int) (8 : Int) dst (fun j d =>
        if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
        else LoopCtl.cont (setArr d (8 * (lo : Int) + j) ((2 : Int32) - getArr t j))) with
    | ret r =>
      rw [hinner] at h; dsimp only at h
      exfalso
      have hretFalse : ∀ (m k : Nat) (d : Spec.GoModel.MLDSA.poly),
          forRangeCtl (k : Int) ((k + m : Nat) : Int) d (fun j d =>
            if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
            else LoopCtl.cont (setArr d (8 * (lo : Int) + j) ((2 : Int32) - getArr t j))) = LoopCtl.ret r → r.2 = false := by
        intro m; induction m with
        | zero => intro k d h'; rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)] at h'; cases h'
        | succ m' ihm =>
          intro k d h'
          rw [mldsa6_forRangeCtl_step (k : Int) ((k + (m' + 1) : Nat) : Int) d _ (by omega)] at h'
          by_cases hc : (4 : Int32) < getArr t (k : Int)
          · rw [decide_eq_true hc, if_pos rfl] at h'; cases h'; rfl
          · rw [decide_eq_false hc, if_neg Bool.false_ne_true] at h'; dsimp only at h'
            rw [show (k : Int) + 1 = ((k + 1 : Nat) : Int) by omega,
              show ((k + (m' + 1) : Nat) : Int) = (((k + 1) + m' : Nat) : Int) by omega] at h'
            exact ihm (k + 1) _ h'
      have hrf := hretFalse 8 0 dst hinner
      have hrt : r.2 = true := congrArg Prod.snd h
      rw [hrf] at hrt; cases hrt
    | brk d1 =>
      exfalso
      have hnoBrk : ∀ (m k : Nat) (d : Spec.GoModel.MLDSA.poly),
          forRangeCtl (k : Int) ((k + m : Nat) : Int) d (fun j d =>
            if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
            else LoopCtl.cont (setArr d (8 * (lo : Int) + j) ((2 : Int32) - getArr t j))) ≠ LoopCtl.brk d1 := by
        intro m; induction m with
        | zero => intro k d h'; rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)] at h'; cases h'
        | succ m' ihm =>
          intro k d h'
          rw [mldsa6_forRangeCtl_step (k : Int) ((k + (m' + 1) : Nat) : Int) d _ (by omega)] at h'
          by_cases hc : (4 : Int32) < getArr t (k : Int)
          · rw [decide_eq_true hc, if_pos rfl] at h'; cases h'
          · rw [decide_eq_false hc, if_neg Bool.false_ne_true] at h'; dsimp only at h'
            rw [show (k : Int) + 1 = ((k + 1 : Nat) : Int) by omega,
              show ((k + (m' + 1) : Nat) : Int) = (((k + 1) + m' : Nat) : Int) by omega] at h'
            exact ihm (k + 1) _ h'
      exact hnoBrk 8 0 dst hinner
    | cont d1 =>
      rw [hinner] at h; dsimp only at h
      rw [show (lo : Int) + 1 = ((lo + 1 : Nat) : Int) by omega,
        show ((lo + (n + 1) : Nat) : Int) = (((lo + 1) + n : Nat) : Int) by omega] at h
      have hd1 := mldsa6_unpackEta2_inner_sound lo (by omega) t ht0 8 0 dst d1 (by omega) hd hinner
      have ih := mldsa6_unpackEta2_outer_sound src n (lo + 1) d1 res (by omega) hd1.1 h
      refine ⟨ih.1, fun k hk => ?_, fun i h1 h2 j hj => ?_⟩
      · rw [ih.2.1 k (by omega), hd1.2.2 k (by omega)]
      · by_cases hilo : i = lo
        · subst hilo; rw [ih.2.1 (8 * i + j) (by omega)]; exact hd1.2.1 j (by omega) (by omega)
        · exact ih.2.2 i (by omega) (by omega) j hj

private theorem mldsa6_unpackEta2_outer_ok (src : GoSlice UInt8) (a : Spec.GoModel.MLDSA.poly)
    (ha : ∀ j : Nat, j < 256 → -2 ≤ (getArr a (j : Int)).toInt ∧ (getArr a (j : Int)).toInt ≤ 2)
    (hsrc : ∀ i : Nat, i < 32 →
      let t0 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i : Nat) : Int)))).toBitVec
      let t1 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 1 : Nat) : Int)))).toBitVec
      let t2 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 2 : Nat) : Int)))).toBitVec
      let t3 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 3 : Nat) : Int)))).toBitVec
      let t4 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 4 : Nat) : Int)))).toBitVec
      let t5 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 5 : Nat) : Int)))).toBitVec
      let t6 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 6 : Nat) : Int)))).toBitVec
      let t7 := (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * i + 7 : Nat) : Int)))).toBitVec
      (sGet src ((3 * i : Nat) : Int)).toBitVec = (t0 ||| (t1 <<< 3)) ||| (t2 <<< 6) ∧
      (sGet src ((3 * i + 1 : Nat) : Int)).toBitVec = (((t2 >>> 2) ||| (t3 <<< 1)) ||| (t4 <<< 4)) ||| (t5 <<< 7) ∧
      (sGet src ((3 * i + 2 : Nat) : Int)).toBitVec = ((t5 >>> 1) ||| (t6 <<< 2)) ||| (t7 <<< 5)) :
    ∀ (n lo : Nat) (dst : Spec.GoModel.MLDSA.poly),
      lo + n ≤ 32 → dst.size = 256 →
      ∃ res : Spec.GoModel.MLDSA.poly,
        forRangeCtl (lo : Int) ((lo + n : Nat) : Int) dst (fun i d =>
          let off : Int := 3 * i
          let b0 := sGet src off; let b1 := sGet src (off + 1); let b2 := sGet src (off + 2)
          let p0 := Spec.GoModel.MLDSA.unpackEta2Pair0 b0
          let p1 := Spec.GoModel.MLDSA.unpackEta2Pair1 b0 b1
          let p2 := Spec.GoModel.MLDSA.unpackEta2Pair2 b1 b2
          let p3 := Spec.GoModel.MLDSA.unpackEta2Pair3 b2
          let t : Array Int32 := #[i32 (u16ToInt (remU16 p0 256)), i32 (u16ToInt (divU16 p0 256)),
            i32 (u16ToInt (remU16 p1 256)), i32 (u16ToInt (divU16 p1 256)),
            i32 (u16ToInt (remU16 p2 256)), i32 (u16ToInt (divU16 p2 256)),
            i32 (u16ToInt (remU16 p3 256)), i32 (u16ToInt (divU16 p3 256))]
          match forRangeCtl (0 : Int) (8 : Int) d (fun j d =>
            if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
            else LoopCtl.cont (setArr d (8 * i + j) ((2 : Int32) - getArr t j))) with
          | LoopCtl.ret r => LoopCtl.ret r
          | LoopCtl.brk d | LoopCtl.cont d => LoopCtl.cont d) = LoopCtl.cont res ∧
        res.size = 256 ∧
        (∀ i : Nat, lo ≤ i → i < lo + n → ∀ j : Nat, j < 8 →
          getArr res ((8 * i + j : Nat) : Int) = getArr a ((8 * i + j : Nat) : Int)) ∧
        (∀ k : Nat, k < 8 * lo → getArr res (k : Int) = getArr dst (k : Int))
  | 0, lo, dst, _, hd => by
    rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)]
    exact ⟨dst, rfl, hd, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | n + 1, lo, dst, hbound, hd => by
    have hstepEq := mldsa6_forRangeCtl_step (lo : Int) ((lo + (n + 1) : Nat) : Int) dst
      (fun i d =>
        let off : Int := 3 * i
        let b0 := sGet src off; let b1 := sGet src (off + 1); let b2 := sGet src (off + 2)
        let p0 := Spec.GoModel.MLDSA.unpackEta2Pair0 b0
        let p1 := Spec.GoModel.MLDSA.unpackEta2Pair1 b0 b1
        let p2 := Spec.GoModel.MLDSA.unpackEta2Pair2 b1 b2
        let p3 := Spec.GoModel.MLDSA.unpackEta2Pair3 b2
        let t : Array Int32 := #[i32 (u16ToInt (remU16 p0 256)), i32 (u16ToInt (divU16 p0 256)),
          i32 (u16ToInt (remU16 p1 256)), i32 (u16ToInt (divU16 p1 256)),
          i32 (u16ToInt (remU16 p2 256)), i32 (u16ToInt (divU16 p2 256)),
          i32 (u16ToInt (remU16 p3 256)), i32 (u16ToInt (divU16 p3 256))]
        match forRangeCtl (0 : Int) (8 : Int) d (fun j d =>
          if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
          else LoopCtl.cont (setArr d (8 * i + j) ((2 : Int32) - getArr t j))) with
        | LoopCtl.ret r => LoopCtl.ret r
        | LoopCtl.brk d | LoopCtl.cont d => LoopCtl.cont d) (by omega)
    dsimp only at hstepEq
    have ho0 : (3 : Int) * (lo : Int) = ((3 * lo : Nat) : Int) := by omega
    have ho1 : (3 : Int) * (lo : Int) + 1 = ((3 * lo + 1 : Nat) : Int) := by omega
    have ho2 : (3 : Int) * (lo : Int) + 2 = ((3 * lo + 2 : Nat) : Int) := by omega
    rw [ho2, ho1, ho0] at hstepEq
    have hs := hsrc lo (by omega); dsimp only at hs
    have hlt8 : ∀ j : Nat, j < 8 → BitVec.ult (u8 (i32ToInt ((2 : Int32) - getArr a ((8 * lo + j : Nat) : Int)))).toBitVec 8#8 = true := by
      intro j hj
      have hsub := mldsa6_eta2_sub_props _ (ha (8 * lo + j) (by omega)).1 (ha (8 * lo + j) (by omega)).2
      have hu := mldsa6_u8_of_i32_small _ hsub.1 (by omega)
      rw [bv8_ult_iff, ← uint8_toNat_eq_bv, hu.1]; change _ < 8; omega
    have hrt := mldsa6_eta2_pairs_roundtrip_bv _ _ _ _ _ _ _ _
      (hlt8 0 (by decide)) (hlt8 1 (by decide)) (hlt8 2 (by decide)) (hlt8 3 (by decide))
      (hlt8 4 (by decide)) (hlt8 5 (by decide)) (hlt8 6 (by decide)) (hlt8 7 (by decide))
    dsimp only at hrt
    have hPairBv0 : (Spec.GoModel.MLDSA.unpackEta2Pair0 (sGet src ((3 * lo : Nat) : Int))).toBitVec =
        (((sGet src ((3 * lo : Nat) : Int)).toBitVec &&& 7#8).zeroExtend 16) |||
        ((((sGet src ((3 * lo : Nat) : Int)).toBitVec >>> 3) &&& 7#8).zeroExtend 16 <<< 8) := by
      unfold Spec.GoModel.MLDSA.unpackEta2Pair0; dsimp only
      simp only [UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide), u8ToU16_toBitVec,
        UInt8.toBitVec_and, shrU8_toBitVec _ 3 (by decide)]; rfl
    have hPairBv1 : (Spec.GoModel.MLDSA.unpackEta2Pair1 (sGet src ((3 * lo : Nat) : Int)) (sGet src ((3 * lo + 1 : Nat) : Int))).toBitVec =
        ((((sGet src ((3 * lo : Nat) : Int)).toBitVec.zeroExtend 16 >>> 6) |||
          ((sGet src ((3 * lo + 1 : Nat) : Int)).toBitVec.zeroExtend 16 <<< 2)) &&& 7#16) |||
        ((((sGet src ((3 * lo + 1 : Nat) : Int)).toBitVec >>> 1) &&& 7#8).zeroExtend 16 <<< 8) := by
      unfold Spec.GoModel.MLDSA.unpackEta2Pair1; dsimp only
      simp only [UInt16.toBitVec_or, UInt16.toBitVec_and, shrU16_toBitVec _ 6 (by decide),
        shlU16_toBitVec _ 2 (by decide), shlU16_toBitVec _ 8 (by decide), u8ToU16_toBitVec,
        UInt8.toBitVec_and, shrU8_toBitVec _ 1 (by decide)]; rfl
    have hPairBv2 : (Spec.GoModel.MLDSA.unpackEta2Pair2 (sGet src ((3 * lo + 1 : Nat) : Int)) (sGet src ((3 * lo + 2 : Nat) : Int))).toBitVec =
        ((((sGet src ((3 * lo + 1 : Nat) : Int)).toBitVec >>> 4) &&& 7#8).zeroExtend 16) |||
        (((((sGet src ((3 * lo + 1 : Nat) : Int)).toBitVec.zeroExtend 16 >>> 7) |||
           ((sGet src ((3 * lo + 2 : Nat) : Int)).toBitVec.zeroExtend 16 <<< 1)) &&& 7#16) <<< 8) := by
      unfold Spec.GoModel.MLDSA.unpackEta2Pair2; dsimp only
      simp only [UInt16.toBitVec_or, UInt16.toBitVec_and, shrU16_toBitVec _ 7 (by decide),
        shlU16_toBitVec _ 1 (by decide), shlU16_toBitVec _ 8 (by decide), u8ToU16_toBitVec,
        UInt8.toBitVec_and, shrU8_toBitVec _ 4 (by decide)]; rfl
    have hPairBv3 : (Spec.GoModel.MLDSA.unpackEta2Pair3 (sGet src ((3 * lo + 2 : Nat) : Int))).toBitVec =
        ((((sGet src ((3 * lo + 2 : Nat) : Int)).toBitVec >>> 2) &&& 7#8).zeroExtend 16) |||
        ((((sGet src ((3 * lo + 2 : Nat) : Int)).toBitVec >>> 5) &&& 7#8).zeroExtend 16 <<< 8) := by
      unfold Spec.GoModel.MLDSA.unpackEta2Pair3; dsimp only
      simp only [UInt16.toBitVec_or, shlU16_toBitVec _ 8 (by decide), u8ToU16_toBitVec,
        UInt8.toBitVec_and, shrU8_toBitVec _ 2 (by decide), shrU8_toBitVec _ 5 (by decide)]; rfl
    have hU16Eq : ∀ (w : UInt16) (u : UInt8), w.toBitVec = u.toBitVec.zeroExtend 16 →
        i32 (u16ToInt w) = i32 (u8ToInt u) := by
      intro w u hwu; congr 1; unfold u16ToInt u8ToInt
      have hn : w.toNat = u.toNat := by
        change w.toBitVec.toNat = u.toBitVec.toNat
        rw [hwu, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans u.toBitVec.isLt (by decide))]
      rw [hn]
    generalize htDef : (#[
      i32 (u16ToInt (remU16 (Spec.GoModel.MLDSA.unpackEta2Pair0 (sGet src ((3 * lo : Nat) : Int))) 256)),
      i32 (u16ToInt (divU16 (Spec.GoModel.MLDSA.unpackEta2Pair0 (sGet src ((3 * lo : Nat) : Int))) 256)),
      i32 (u16ToInt (remU16 (Spec.GoModel.MLDSA.unpackEta2Pair1 (sGet src ((3 * lo : Nat) : Int)) (sGet src ((3 * lo + 1 : Nat) : Int))) 256)),
      i32 (u16ToInt (divU16 (Spec.GoModel.MLDSA.unpackEta2Pair1 (sGet src ((3 * lo : Nat) : Int)) (sGet src ((3 * lo + 1 : Nat) : Int))) 256)),
      i32 (u16ToInt (remU16 (Spec.GoModel.MLDSA.unpackEta2Pair2 (sGet src ((3 * lo + 1 : Nat) : Int)) (sGet src ((3 * lo + 2 : Nat) : Int))) 256)),
      i32 (u16ToInt (divU16 (Spec.GoModel.MLDSA.unpackEta2Pair2 (sGet src ((3 * lo + 1 : Nat) : Int)) (sGet src ((3 * lo + 2 : Nat) : Int))) 256)),
      i32 (u16ToInt (remU16 (Spec.GoModel.MLDSA.unpackEta2Pair3 (sGet src ((3 * lo + 2 : Nat) : Int))) 256)),
      i32 (u16ToInt (divU16 (Spec.GoModel.MLDSA.unpackEta2Pair3 (sGet src ((3 * lo + 2 : Nat) : Int))) 256))] : Array Int32) = t at hstepEq
    have htEq : ∀ j : Nat, j < 8 → getArr t (j : Int) = (2 : Int32) - getArr a ((8 * lo + j : Nat) : Int) := by
      intro j hj
      have hsub := mldsa6_eta2_sub_props _ (ha (8 * lo + j) (by omega)).1 (ha (8 * lo + j) (by omega)).2
      have hback := (mldsa6_u8_of_i32_small _ hsub.1 (by omega)).2.2
      rw [← hback, ← htDef]
      match j with
      | 0 => exact hU16Eq _ _ (by rw [remU16_256_toBitVec, hPairBv0, hs.1]; exact hrt.1)
      | 1 => exact hU16Eq _ _ (by rw [divU16_256_toBitVec, hPairBv0, hs.1]; exact hrt.2.1)
      | 2 => exact hU16Eq _ _ (by rw [remU16_256_toBitVec, hPairBv1, hs.1, hs.2.1]; exact hrt.2.2.1)
      | 3 => exact hU16Eq _ _ (by rw [divU16_256_toBitVec, hPairBv1, hs.1, hs.2.1]; exact hrt.2.2.2.1)
      | 4 => exact hU16Eq _ _ (by rw [remU16_256_toBitVec, hPairBv2, hs.2.1, hs.2.2]; exact hrt.2.2.2.2.1)
      | 5 => exact hU16Eq _ _ (by rw [divU16_256_toBitVec, hPairBv2, hs.2.1, hs.2.2]; exact hrt.2.2.2.2.2.1)
      | 6 => exact hU16Eq _ _ (by rw [remU16_256_toBitVec, hPairBv3, hs.2.2]; exact hrt.2.2.2.2.2.2.1)
      | 7 => exact hU16Eq _ _ (by rw [divU16_256_toBitVec, hPairBv3, hs.2.2]; exact hrt.2.2.2.2.2.2.2)
      | _ + 8 => omega
    have hinner := mldsa6_unpackEta2_inner_ok lo (by omega) t 8 0 dst (by omega) hd (fun j _ hj => by
      rw [htEq j hj]; exact (mldsa6_eta2_sub_props _ (ha (8 * lo + j) (by omega)).1 (ha (8 * lo + j) (by omega)).2).2.1)
    rcases hinner with ⟨d1, hd1Loop, hd1Sz, hd1Get, hd1Pres⟩
    rw [show ((0 : Nat) : Int) = 0 from rfl, show ((0 + 8 : Nat) : Int) = 8 from rfl] at hd1Loop
    rw [hd1Loop] at hstepEq
    dsimp only at hstepEq
    rw [show (lo : Int) + 1 = ((lo + 1 : Nat) : Int) by omega] at hstepEq
    rcases mldsa6_unpackEta2_outer_ok src a ha hsrc n (lo + 1) d1 (by omega) hd1Sz
      with ⟨res, hres, hsz, hget, hpres⟩
    rw [show (((lo + 1) + n : Nat) : Int) = ((lo + (n + 1) : Nat) : Int) by omega] at hres
    refine ⟨res, hstepEq.trans hres, hsz, fun i h1 h2 j hj => ?_, fun k hk => ?_⟩
    · by_cases hilo : i = lo
      · subst hilo
        rw [hpres (8 * i + j) (by omega), hd1Get j (by omega) hj, htEq j hj]
        exact (mldsa6_eta2_sub_props _ (ha (8 * i + j) (by omega)).1 (ha (8 * i + j) (by omega)).2).2.2
      · exact hget i (by omega) (by omega) j hj
    · rw [hpres k (by omega), hd1Pres k (by omega)]

theorem mldsa_packEta_unpackEta_refines (dstBuf2 dstBuf4 srcBuf2 srcBuf4 : GoSlice UInt8)
    (dstPoly a2 a4 : Spec.GoModel.MLDSA.poly) (c : Nat → Int)
    (hlen2 : 96 ≤ sLen dstBuf2) (hbuf2 : dstBuf2.off + dstBuf2.len ≤ dstBuf2.data.size)
    (hlen4 : 128 ≤ sLen dstBuf4) (hbuf4 : dstBuf4.off + dstBuf4.len ≤ dstBuf4.data.size)
    (hd : dstPoly.size = 256)
    (ha2 : ∀ j : Nat, j < 256 → -2 ≤ (getArr a2 (j : Int)).toInt ∧ (getArr a2 (j : Int)).toInt ≤ 2)
    (ha4 : ∀ j : Nat, j < 256 → -4 ≤ (getArr a4 (j : Int)).toInt ∧ (getArr a4 (j : Int)).toInt ≤ 4)
    (hc : ∀ j : Nat, j < 256 → c j = -1 ∨ c j = 0 ∨ c j = 1) :
    let rt2 := Spec.GoModel.MLDSA.unpackEta dstPoly (Spec.GoModel.MLDSA.packEta dstBuf2 a2 2) 2
    let rt4 := Spec.GoModel.MLDSA.unpackEta dstPoly (Spec.GoModel.MLDSA.packEta dstBuf4 a4 4) 4
    let u2 := Spec.GoModel.MLDSA.unpackEta dstPoly srcBuf2 2
    let u4 := Spec.GoModel.MLDSA.unpackEta dstPoly srcBuf4 4
    (rt2.2 = true ∧ rt2.1.size = 256 ∧ ∀ j : Fin 256, getArr rt2.1 (j.val : Int) = getArr a2 (j.val : Int)) ∧
    (rt4.2 = true ∧ rt4.1.size = 256 ∧ ∀ j : Fin 256, getArr rt4.1 (j.val : Int) = getArr a4 (j.val : Int)) ∧
    (u2.2 = true → 96 ≤ sLen srcBuf2 ∧ u2.1.size = 256 ∧
      (∀ j : Fin 256, -2 ≤ (getArr u2.1 (j.val : Int)).toInt ∧ (getArr u2.1 (j.val : Int)).toInt ≤ 2) ∧
      (Spec.ProbabilisticCT.weightCount 256 c ≤ Spec.ProbabilisticCT.mldsa44Tau →
        -(Spec.ProbabilisticCT.mldsa44Beta : Int) ≤ Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr u2.1 (j : Int)).toInt) ∧
        Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr u2.1 (j : Int)).toInt) ≤ (Spec.ProbabilisticCT.mldsa44Beta : Int)) ∧
      (Spec.ProbabilisticCT.weightCount 256 c ≤ Spec.ProbabilisticCT.mldsa87Tau →
        -(Spec.ProbabilisticCT.mldsa87Beta : Int) ≤ Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr u2.1 (j : Int)).toInt) ∧
        Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr u2.1 (j : Int)).toInt) ≤ (Spec.ProbabilisticCT.mldsa87Beta : Int))) ∧
    (u4.2 = true → 128 ≤ sLen srcBuf4 ∧ u4.1.size = 256 ∧
      (∀ j : Fin 256, -4 ≤ (getArr u4.1 (j.val : Int)).toInt ∧ (getArr u4.1 (j.val : Int)).toInt ≤ 4) ∧
      (Spec.ProbabilisticCT.weightCount 256 c ≤ Spec.ProbabilisticCT.mldsa65Tau →
        -(Spec.ProbabilisticCT.mldsa65Beta : Int) ≤ Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr u4.1 (j : Int)).toInt) ∧
        Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr u4.1 (j : Int)).toInt) ≤ (Spec.ProbabilisticCT.mldsa65Beta : Int))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- eta = 2 roundtrip
    unfold Spec.GoModel.MLDSA.packEta
    rw [show ((2 : Int32) == (4 : Int32)) = false from rfl, if_neg Bool.false_ne_true,
      if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have h32 : (32 : Int) = ((32 : Nat) : Int) := rfl; rw [h32]
    have hp := mldsa6_packEta2_loop dstBuf2 a2 hlen2 hbuf2 32 (Nat.le_refl 32); dsimp only at hp
    generalize hpkDef : forRange (0 : Int) ((32 : Nat) : Int) dstBuf2 _ = pk at hp ⊢
    dsimp only
    have hlenP : 96 ≤ sLen pk := by rw [sLen_eq_coe] at hlen2 ⊢; rw [hp.1]; exact hlen2
    rcases mldsa6_unpackEta2_outer_ok pk a2 ha2 hp.2.2.2 32 0 dstPoly (by omega) hd with ⟨res, hres, hsz, hget, _⟩
    rw [show ((0 : Nat) : Int) = 0 from rfl, show ((0 + 32 : Nat) : Int) = 32 from rfl] at hres
    have hu2Eq : Spec.GoModel.MLDSA.unpackEta2 dstPoly pk = (res, true) := by
      unfold Spec.GoModel.MLDSA.unpackEta2
      rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
      have hmatchEq : ∀ x : LoopCtl Spec.GoModel.MLDSA.poly (Spec.GoModel.MLDSA.poly × Bool),
          x = LoopCtl.cont res →
          (match x with | LoopCtl.ret _r => _r | LoopCtl.brk dst | LoopCtl.cont dst => (dst, true)) = (res, true) := by
        intro x hx; rw [hx]
      apply hmatchEq
      have hbody : (fun (i : Int) (dst : Spec.GoModel.MLDSA.poly) =>
          let off : Int := 3 * i
          let _a16 : UInt8 := sGet pk off
          let _a17 : UInt8 := sGet pk (off + 1)
          let _a18 : UInt8 := sGet pk (off + 2)
          let b0 : UInt8 := _a16
          let b1 : UInt8 := _a17
          let b2 : UInt8 := _a18
          let p0 : UInt16 := Spec.GoModel.MLDSA.unpackEta2Pair0 b0
          let p1 : UInt16 := Spec.GoModel.MLDSA.unpackEta2Pair1 b0 b1
          let p2 : UInt16 := Spec.GoModel.MLDSA.unpackEta2Pair2 b1 b2
          let p3 : UInt16 := Spec.GoModel.MLDSA.unpackEta2Pair3 b2
          let t : Array Int32 := #[i32 (u16ToInt (remU16 p0 256)), i32 (u16ToInt (divU16 p0 256)),
            i32 (u16ToInt (remU16 p1 256)), i32 (u16ToInt (divU16 p1 256)),
            i32 (u16ToInt (remU16 p2 256)), i32 (u16ToInt (divU16 p2 256)),
            i32 (u16ToInt (remU16 p3 256)), i32 (u16ToInt (divU16 p3 256))]
          match (forRangeCtl (0 : Int) (8 : Int) dst (fun (j : Int) dst =>
            if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (dst, false)
            else
              let dst : Spec.GoModel.MLDSA.poly := setArr dst (8 * i + j) ((2 : Int32) - getArr t j)
              LoopCtl.cont dst) : LoopCtl Spec.GoModel.MLDSA.poly (Spec.GoModel.MLDSA.poly × Bool)) with
          | LoopCtl.ret _r => LoopCtl.ret _r
          | LoopCtl.brk dst | LoopCtl.cont dst => LoopCtl.cont dst) =
          (fun (i : Int) (d : Spec.GoModel.MLDSA.poly) =>
          let off : Int := 3 * i
          let b0 := sGet pk off; let b1 := sGet pk (off + 1); let b2 := sGet pk (off + 2)
          let p0 := Spec.GoModel.MLDSA.unpackEta2Pair0 b0
          let p1 := Spec.GoModel.MLDSA.unpackEta2Pair1 b0 b1
          let p2 := Spec.GoModel.MLDSA.unpackEta2Pair2 b1 b2
          let p3 := Spec.GoModel.MLDSA.unpackEta2Pair3 b2
          let t : Array Int32 := #[i32 (u16ToInt (remU16 p0 256)), i32 (u16ToInt (divU16 p0 256)),
            i32 (u16ToInt (remU16 p1 256)), i32 (u16ToInt (divU16 p1 256)),
            i32 (u16ToInt (remU16 p2 256)), i32 (u16ToInt (divU16 p2 256)),
            i32 (u16ToInt (remU16 p3 256)), i32 (u16ToInt (divU16 p3 256))]
          match forRangeCtl (0 : Int) (8 : Int) d (fun j d =>
            if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
            else LoopCtl.cont (setArr d (8 * i + j) ((2 : Int32) - getArr t j))) with
          | LoopCtl.ret r => LoopCtl.ret r
          | LoopCtl.brk d | LoopCtl.cont d => LoopCtl.cont d) := by
        funext i dst; rfl
      exact (congrArg (fun f => forRangeCtl (0 : Int) (32 : Int) dstPoly f) hbody).trans hres
    clear hp
    unfold Spec.GoModel.MLDSA.unpackEta
    rw [show ((2 : Int32) == (4 : Int32)) = false from rfl, if_neg Bool.false_ne_true, hu2Eq]
    refine ⟨rfl, hsz, fun j => ?_⟩
    rw [show j.val = 8 * (j.val / 8) + (j.val % 8) by omega]; exact hget (j.val / 8) (by omega) (by omega) (j.val % 8) (by omega)
  · -- eta = 4 roundtrip
    unfold Spec.GoModel.MLDSA.packEta
    rw [show ((4 : Int32) == (4 : Int32)) = true from rfl, if_pos rfl,
      if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have h128 : (128 : Int) = ((128 : Nat) : Int) := rfl; rw [h128]
    have hp := mldsa6_packEta4_loop dstBuf4 a4 hlen4 hbuf4 128 (Nat.le_refl 128); dsimp only at hp
    generalize hpkDef : forRange (0 : Int) ((128 : Nat) : Int) dstBuf4 _ = pk at hp ⊢
    dsimp only
    have hlenP : 128 ≤ sLen pk := by rw [sLen_eq_coe] at hlen4 ⊢; rw [hp.1]; exact hlen4
    unfold Spec.GoModel.MLDSA.unpackEta Spec.GoModel.MLDSA.unpackEta4
    rw [show ((4 : Int32) == (4 : Int32)) = true from rfl, if_pos rfl,
      if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have hnib : ∀ i : Nat, i < 128 →
        (Spec.GoModel.MLDSA.unpackNibbles (sGet pk (i : Int))).1 = u8 (i32ToInt ((4 : Int32) - getArr a4 ((2 * i : Nat) : Int))) ∧
        (Spec.GoModel.MLDSA.unpackNibbles (sGet pk (i : Int))).2 = u8 (i32ToInt ((4 : Int32) - getArr a4 ((2 * i + 1 : Nat) : Int))) := by
      intro i hi; rw [hp.2.2.2 i hi]
      have hs0 := mldsa6_eta4_sub_props _ (ha4 (2 * i) (by omega)).1 (ha4 (2 * i) (by omega)).2
      have hs1 := mldsa6_eta4_sub_props _ (ha4 (2 * i + 1) (by omega)).1 (ha4 (2 * i + 1) (by omega)).2
      have hu0 := (mldsa6_u8_of_i32_small _ hs0.1 (by omega)).2.1
      have hu1 := (mldsa6_u8_of_i32_small _ hs1.1 (by omega)).2.1
      have hn := mldsa6_unpackNibbles_bv (u8 (i32ToInt ((4 : Int32) - getArr a4 ((2 * i : Nat) : Int))) |||
        shlU8 (u8 (i32ToInt ((4 : Int32) - getArr a4 ((2 * i + 1 : Nat) : Int)))) 4)
      refine ⟨UInt8.toBitVec_inj.mp ?_, UInt8.toBitVec_inj.mp ?_⟩
      · rw [hn.1, UInt8.toBitVec_or, shlU8_toBitVec _ 4 (by decide)]; bv_decide
      · rw [hn.2.1, UInt8.toBitVec_or, shlU8_toBitVec _ 4 (by decide)]; bv_decide
    have hval : ∀ i : Nat, 0 ≤ i → i < 0 + 128 →
        (Spec.GoModel.MLDSA.unpackNibbles (sGet pk (i : Int))).1.toNat ≤ 8 ∧
        (Spec.GoModel.MLDSA.unpackNibbles (sGet pk (i : Int))).2.toNat ≤ 8 := by
      intro i _ hi; rw [(hnib i hi).1, (hnib i hi).2]
      have hs0 := mldsa6_eta4_sub_props _ (ha4 (2 * i) (by omega)).1 (ha4 (2 * i) (by omega)).2
      have hs1 := mldsa6_eta4_sub_props _ (ha4 (2 * i + 1) (by omega)).1 (ha4 (2 * i + 1) (by omega)).2
      rw [(mldsa6_u8_of_i32_small _ hs0.1 (by omega)).1, (mldsa6_u8_of_i32_small _ hs1.1 (by omega)).1]; omega
    rcases mldsa6_unpackEta4_loop_ok pk 128 0 dstPoly (by omega) hd hval with ⟨res, hres, hsz, hget, _⟩
    dsimp only
    rw [show ((0 : Nat) : Int) = 0 from rfl, show ((0 + 128 : Nat) : Int) = 128 from rfl] at hres
    rw [hres]
    refine ⟨rfl, hsz, fun j => ?_⟩
    let q := j.val / 2; have hg := hget q (by omega) (by omega)
    rw [(hnib q (by omega)).1, (hnib q (by omega)).2] at hg
    by_cases heven : j.val % 2 = 0
    · have hs0 := mldsa6_eta4_sub_props _ (ha4 (2 * q) (by omega)).1 (ha4 (2 * q) (by omega)).2
      rw [show j.val = 2 * q by omega, hg.1, (mldsa6_u8_of_i32_small _ hs0.1 (by omega)).2.2, hs0.2.2]
    · have hs1 := mldsa6_eta4_sub_props _ (ha4 (2 * q + 1) (by omega)).1 (ha4 (2 * q + 1) (by omega)).2
      rw [show j.val = 2 * q + 1 by omega, hg.2, (mldsa6_u8_of_i32_small _ hs1.1 (by omega)).2.2, hs1.2.2]
  · -- eta = 2 soundness + ProbabilisticCT negacyclicDot shift bound
    intro hok
    generalize hpair : Spec.GoModel.MLDSA.unpackEta dstPoly srcBuf2 2 = u at hok ⊢
    rcases u with ⟨res, flag⟩; dsimp only at hok ⊢; subst hok
    unfold Spec.GoModel.MLDSA.unpackEta at hpair
    rw [show ((2 : Int32) == (4 : Int32)) = false from rfl, if_neg Bool.false_ne_true] at hpair
    generalize hu2 : Spec.GoModel.MLDSA.unpackEta2 dstPoly srcBuf2 = p2 at hpair
    rcases p2 with ⟨p2a, p2b⟩; dsimp only at hpair
    have hpair2 : Spec.GoModel.MLDSA.unpackEta2 dstPoly srcBuf2 = (res, true) := hu2.trans hpair
    unfold Spec.GoModel.MLDSA.unpackEta2 at hpair2
    by_cases hlt : sLen srcBuf2 < 96
    · rw [if_pos (by rw [decide_eq_true hlt])] at hpair2; have hf : false = true := congrArg Prod.snd hpair2; cases hf
    · rw [if_neg (by rw [decide_eq_false hlt]; exact Bool.false_ne_true)] at hpair2
      generalize hctl2 : forRangeCtl (0 : Int) (32 : Int) dstPoly _ = x at hpair2
      have hpair2_x : (match (generalizing := false) x with | LoopCtl.ret r => r | LoopCtl.brk d | LoopCtl.cont d => (d, true)) = (res, true) := by
        cases x <;> exact hpair2
      have hxEq : forRangeCtl ((0 : Nat) : Int) ((0 + 32 : Nat) : Int) dstPoly (fun i d =>
          let off : Int := 3 * i
          let b0 := sGet srcBuf2 off; let b1 := sGet srcBuf2 (off + 1); let b2 := sGet srcBuf2 (off + 2)
          let p0 := Spec.GoModel.MLDSA.unpackEta2Pair0 b0
          let p1 := Spec.GoModel.MLDSA.unpackEta2Pair1 b0 b1
          let p2 := Spec.GoModel.MLDSA.unpackEta2Pair2 b1 b2
          let p3 := Spec.GoModel.MLDSA.unpackEta2Pair3 b2
          let t : Array Int32 := #[i32 (u16ToInt (remU16 p0 256)), i32 (u16ToInt (divU16 p0 256)),
            i32 (u16ToInt (remU16 p1 256)), i32 (u16ToInt (divU16 p1 256)),
            i32 (u16ToInt (remU16 p2 256)), i32 (u16ToInt (divU16 p2 256)),
            i32 (u16ToInt (remU16 p3 256)), i32 (u16ToInt (divU16 p3 256))]
          match forRangeCtl (0 : Int) (8 : Int) d (fun j d =>
            if decide ((4 : Int32) < getArr t j) then LoopCtl.ret (d, false)
            else LoopCtl.cont (setArr d (8 * i + j) ((2 : Int32) - getArr t j))) with
          | LoopCtl.ret r => LoopCtl.ret r
          | LoopCtl.brk d | LoopCtl.cont d => LoopCtl.cont d) = x := by
        rw [← hctl2]
        apply congrArg (forRangeCtl (0 : Int) (32 : Int) dstPoly)
        funext i d; dsimp only
        generalize forRangeCtl (0 : Int) (8 : Int) d _ = y
        cases y <;> rfl
      rw [← hxEq] at hpair2_x
      have hsnd := mldsa6_unpackEta2_outer_sound srcBuf2 32 0 dstPoly res (by omega) hd hpair2_x
      have hrng : ∀ j : Fin 256, -2 ≤ (getArr res (j.val : Int)).toInt ∧ (getArr res (j.val : Int)).toInt ≤ 2 := by
        intro j; rw [show j.val = 8 * (j.val / 8) + (j.val % 8) by omega]
        exact hsnd.2.2 (j.val / 8) (by omega) (by omega) (j.val % 8) (by omega)
      have hdot := mldsa6_negacyclicDot_bound c (fun j => (getArr res (j : Int)).toInt) 2 (by omega) 256
        (fun j hj => ⟨hc j hj, hrng ⟨j, hj⟩⟩)
      refine ⟨by omega, hsnd.1, hrng, fun hw => ?_, fun hw => ?_⟩
      · unfold Spec.ProbabilisticCT.mldsa44Tau at hw; unfold Spec.ProbabilisticCT.mldsa44Beta; omega
      · unfold Spec.ProbabilisticCT.mldsa87Tau at hw; unfold Spec.ProbabilisticCT.mldsa87Beta; omega
  · -- eta = 4 soundness + ProbabilisticCT negacyclicDot shift bound
    intro hok
    generalize hpair : Spec.GoModel.MLDSA.unpackEta dstPoly srcBuf4 4 = u at hok ⊢
    rcases u with ⟨res, flag⟩; dsimp only at hok ⊢; subst hok
    unfold Spec.GoModel.MLDSA.unpackEta at hpair
    rw [show ((4 : Int32) == (4 : Int32)) = true from rfl, if_pos rfl] at hpair
    generalize hu4 : Spec.GoModel.MLDSA.unpackEta4 dstPoly srcBuf4 = p4 at hpair
    rcases p4 with ⟨p4a, p4b⟩; dsimp only at hpair
    have hpair4 : Spec.GoModel.MLDSA.unpackEta4 dstPoly srcBuf4 = (res, true) := hu4.trans hpair
    unfold Spec.GoModel.MLDSA.unpackEta4 at hpair4
    by_cases hlt : sLen srcBuf4 < 128
    · rw [if_pos (by rw [decide_eq_true hlt])] at hpair4; have hf : false = true := congrArg Prod.snd hpair4; cases hf
    · rw [if_neg (by rw [decide_eq_false hlt]; exact Bool.false_ne_true)] at hpair4
      generalize hctl4 : forRangeCtl (0 : Int) (128 : Int) dstPoly _ = x at hpair4
      have hpair4_x : (match (generalizing := false) x with | LoopCtl.ret r => r | LoopCtl.brk d | LoopCtl.cont d => (d, true)) = (res, true) := by
        cases x <;> exact hpair4
      have hxEq : forRangeCtl ((0 : Nat) : Int) ((0 + 128 : Nat) : Int) dstPoly (fun i d =>
          let (loN, hiN) := Spec.GoModel.MLDSA.unpackNibbles (sGet srcBuf4 i)
          let t0 : Int32 := i32 (u8ToInt loN)
          let t1 : Int32 := i32 (u8ToInt hiN)
          if (decide ((8 : Int32) < t0) || decide ((8 : Int32) < t1)) then LoopCtl.ret (d, false)
          else
            let d := setArr d (2 * i) ((4 : Int32) - t0)
            let d := setArr d (2 * i + 1) ((4 : Int32) - t1)
            LoopCtl.cont d) = x := by
        rw [← hctl4]
        apply congrArg (forRangeCtl (0 : Int) (128 : Int) dstPoly)
        funext i d
        generalize Spec.GoModel.MLDSA.unpackNibbles (sGet srcBuf4 i) = p
        cases p; rfl
      rw [← hxEq] at hpair4_x
      have hsnd := mldsa6_unpackEta4_loop_sound srcBuf4 128 0 dstPoly res (by omega) hd hpair4_x
      have hrng : ∀ j : Fin 256, -4 ≤ (getArr res (j.val : Int)).toInt ∧ (getArr res (j.val : Int)).toInt ≤ 4 := by
        intro j; have hpairJ := hsnd.2.2 (j.val / 2) (by omega) (by omega)
        by_cases heven : j.val % 2 = 0
        · rw [show j.val = 2 * (j.val / 2) by omega]; exact ⟨hpairJ.1, hpairJ.2.1⟩
        · rw [show j.val = 2 * (j.val / 2) + 1 by omega]; exact ⟨hpairJ.2.2.1, hpairJ.2.2.2⟩
      have hdot := mldsa6_negacyclicDot_bound c (fun j => (getArr res (j : Int)).toInt) 4 (by omega) 256
        (fun j hj => ⟨hc j hj, hrng ⟨j, hj⟩⟩)
      refine ⟨by omega, hsnd.1, hrng, fun hw => ?_⟩
      unfold Spec.ProbabilisticCT.mldsa65Tau at hw; unfold Spec.ProbabilisticCT.mldsa65Beta; omega

#print axioms Spec.Refinement.RootKEMSign.mldsa_packEta_unpackEta_refines

-- -----------------------------------------------------------------------------
-- 6.4 packW1 Refinement (6-bit for gamma2 = 95232, 4-bit for gamma2 = 261888)
-- -----------------------------------------------------------------------------

private theorem mldsa6_packW1_6bit_inv_bv (c0 c1 c2 c3 : BitVec 8)
    (h0 : BitVec.ult c0 64#8 = true) (h1 : BitVec.ult c1 64#8 = true)
    (h2 : BitVec.ult c2 64#8 = true) (h3 : BitVec.ult c3 64#8 = true) :
    let b0 := c0 ||| (c1 <<< 6)
    let b1 := (c1 >>> 2) ||| (c2 <<< 4)
    let b2 := (c2 >>> 4) ||| (c3 <<< 2)
    (b0 &&& 63#8) = c0 ∧
    ((b0 >>> 6) ||| ((b1 &&& 15#8) <<< 2)) = c1 ∧
    ((b1 >>> 4) ||| ((b2 &&& 3#8) <<< 4)) = c2 ∧
    (b2 >>> 2) = c3 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

private theorem mldsa6_packW1_low_loop (dst : GoSlice UInt8) (a : Array UInt32)
    (hlen : 192 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 64 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let c0 := u32ToU8 (getArr a (4 * i) &&& 63)
        let c1 := u32ToU8 (getArr a (4 * i + 1) &&& 63)
        let c2 := u32ToU8 (getArr a (4 * i + 2) &&& 63)
        let c3 := u32ToU8 (getArr a (4 * i + 3) &&& 63)
        let off : Int := 3 * i
        let d := sSet d off (c0 ||| shlU8 c1 6)
        let d := sSet d (off + 1) (shrU8 c1 2 ||| shlU8 c2 4)
        sSet d (off + 2) (shrU8 c2 4 ||| shlU8 c3 2))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        let c0 := (getArr a ((4 * i : Nat) : Int)).toBitVec.truncate 8 &&& 63#8
        let c1 := (getArr a ((4 * i + 1 : Nat) : Int)).toBitVec.truncate 8 &&& 63#8
        let c2 := (getArr a ((4 * i + 2 : Nat) : Int)).toBitVec.truncate 8 &&& 63#8
        let c3 := (getArr a ((4 * i + 3 : Nat) : Int)).toBitVec.truncate 8 &&& 63#8
        (sGet r ((3 * i : Nat) : Int)).toBitVec = c0 ||| (c1 <<< 6) ∧
        (sGet r ((3 * i + 1 : Nat) : Int)).toBitVec = (c1 >>> 2) ||| (c2 <<< 4) ∧
        (sGet r ((3 * i + 2 : Nat) : Int)).toBitVec = (c2 >>> 4) ||| (c3 <<< 2)
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_packW1_low_loop dst a hlen hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    rw [sLen_eq_coe] at hlen
    have htrunc : ∀ x : UInt32, (u32ToU8 (x &&& 63)).toBitVec = x.toBitVec.truncate 8 &&& 63#8 := by
      intro x; rw [u32ToU8_toBitVec, UInt32.toBitVec_and]; change (x.toBitVec &&& 63#32).truncate 8 = _; bv_decide
    have hs := mldsa6_sSet3_get prev (3 * (n : Int)) (by omega)
      (by rw [sLen_eq_coe, ih.1]; omega) (by rw [ih.1, ih.2.1, ih.2.2.1]; exact hd)
      (u32ToU8 (getArr a (4 * (n : Int)) &&& 63) ||| shlU8 (u32ToU8 (getArr a (4 * (n : Int) + 1) &&& 63)) 6)
      (shrU8 (u32ToU8 (getArr a (4 * (n : Int) + 1) &&& 63)) 2 ||| shlU8 (u32ToU8 (getArr a (4 * (n : Int) + 2) &&& 63)) 4)
      (shrU8 (u32ToU8 (getArr a (4 * (n : Int) + 2) &&& 63)) 4 ||| shlU8 (u32ToU8 (getArr a (4 * (n : Int) + 3) &&& 63)) 2)
    dsimp only at hs
    rcases hs with ⟨sl, so, sd, g0, g1, g2, go⟩
    refine ⟨by rw [sl, ih.1], by rw [so, ih.2.1], by rw [sd, ih.2.2.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      have hi0 : (4 : Int) * (i : Int) = ((4 * i : Nat) : Int) := by omega
      have hi1 : (4 : Int) * (i : Int) + 1 = ((4 * i + 1 : Nat) : Int) := by omega
      have hi2 : (4 : Int) * (i : Int) + 2 = ((4 * i + 2 : Nat) : Int) := by omega
      have hi3 : (4 : Int) * (i : Int) + 3 = ((4 * i + 3 : Nat) : Int) := by omega
      rw [show ((3 * i : Nat) : Int) = 3 * (i : Int) by omega,
        show ((3 * i + 1 : Nat) : Int) = 3 * (i : Int) + 1 by omega,
        show ((3 * i + 2 : Nat) : Int) = 3 * (i : Int) + 2 by omega, g0, g1, g2, hi3, hi2, hi1, hi0]
      exact ⟨by rw [UInt8.toBitVec_or, shlU8_toBitVec _ 6 (by decide), htrunc, htrunc],
        by rw [UInt8.toBitVec_or, shrU8_toBitVec _ 2 (by decide), shlU8_toBitVec _ 4 (by decide), htrunc, htrunc],
        by rw [UInt8.toBitVec_or, shrU8_toBitVec _ 4 (by decide), shlU8_toBitVec _ 2 (by decide), htrunc, htrunc]⟩
    · rw [go ((3 * i : Nat) : Int) (Or.inl (by omega)), go ((3 * i + 1 : Nat) : Int) (Or.inl (by omega)),
        go ((3 * i + 2 : Nat) : Int) (Or.inl (by omega))]
      exact ih.2.2.2 i (by omega)

private theorem mldsa6_packW1_high_loop (dst : GoSlice UInt8) (a : Array UInt32)
    (hlen : 128 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 128 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        sSet d i (u32ToU8 (getArr a (2 * i) &&& 15) ||| shlU8 (u32ToU8 (getArr a (2 * i + 1) &&& 15)) 4))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        sGet r (i : Int) =
          (u32ToU8 (getArr a ((2 * i : Nat) : Int) &&& 15) |||
           shlU8 (u32ToU8 (getArr a ((2 * i + 1 : Nat) : Int) &&& 15)) 4)
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_packW1_high_loop dst a hlen hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    rw [sLen_eq_coe] at hlen
    refine ⟨by rw [sSet_len, ih.1], by rw [sSet_off, ih.2.1], by rw [sSet_data_size, ih.2.2.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      rw [sGet_sSet_same _ _ _ (by omega) (by rw [sLen_eq_coe, ih.1]; omega) (by rw [ih.2.1, ih.2.2.1]; omega)]
      rw [show (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) by omega,
        show (2 : Int) * (i : Int) = ((2 * i : Nat) : Int) by omega]
    · rw [sGet_sSet_other _ _ _ _ (by omega)]; exact ih.2.2.2 i (by omega)

theorem mldsa_packW1_refines (dstLow dstHigh : GoSlice UInt8) (wLow wHigh : Array UInt32)
    (hlenLow : 192 ≤ sLen dstLow) (hbufLow : dstLow.off + dstLow.len ≤ dstLow.data.size)
    (hlenHigh : 128 ≤ sLen dstHigh) (hbufHigh : dstHigh.off + dstHigh.len ≤ dstHigh.data.size)
    (hwLow : ∀ j : Nat, j < 256 → ((getArr wLow (j : Int)).toNat : Int) < Spec.ProbabilisticCT.mldsaMLow)
    (hwHigh : ∀ j : Nat, j < 256 → ((getArr wHigh (j : Int)).toNat : Int) < Spec.ProbabilisticCT.mldsaMHigh) :
    let pLow := Spec.GoModel.MLDSA.packW1 dstLow wLow (i32 Spec.MLDSA.gamma2Low)
    let pHigh := Spec.GoModel.MLDSA.packW1 dstHigh wHigh (i32 Spec.MLDSA.gamma2High)
    pLow.len = dstLow.len ∧ pHigh.len = dstHigh.len ∧
    (∀ i : Fin 64,
      let b0 := (sGet pLow ((3 * i.val : Nat) : Int)).toBitVec
      let b1 := (sGet pLow ((3 * i.val + 1 : Nat) : Int)).toBitVec
      let b2 := (sGet pLow ((3 * i.val + 2 : Nat) : Int)).toBitVec
      (b0 &&& 63#8).toNat = (getArr wLow ((4 * i.val : Nat) : Int)).toNat ∧
      ((b0 >>> 6) ||| ((b1 &&& 15#8) <<< 2)).toNat = (getArr wLow ((4 * i.val + 1 : Nat) : Int)).toNat ∧
      ((b1 >>> 4) ||| ((b2 &&& 3#8) <<< 4)).toNat = (getArr wLow ((4 * i.val + 2 : Nat) : Int)).toNat ∧
      (b2 >>> 2).toNat = (getArr wLow ((4 * i.val + 3 : Nat) : Int)).toNat) ∧
    (∀ i : Fin 128,
      let (lo, hi) := Spec.GoModel.MLDSA.unpackNibbles (sGet pHigh (i.val : Int))
      lo.toNat = (getArr wHigh ((2 * i.val : Nat) : Int)).toNat ∧
      hi.toNat = (getArr wHigh ((2 * i.val + 1 : Nat) : Int)).toNat) := by
  have hgLow : i32 Spec.MLDSA.gamma2Low = (95232 : Int32) := by decide
  have hgHigh : (i32 Spec.MLDSA.gamma2High == (95232 : Int32)) = false := by decide
  unfold Spec.GoModel.MLDSA.packW1
  rw [hgLow, if_pos (by decide), if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
  rw [hgHigh, if_neg Bool.false_ne_true, if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
  have h64 : (64 : Int) = ((64 : Nat) : Int) := rfl
  have h128 : (128 : Int) = ((128 : Nat) : Int) := rfl
  rw [h64, h128]
  have hpL := mldsa6_packW1_low_loop dstLow wLow hlenLow hbufLow 64 (Nat.le_refl 64)
  have hpH := mldsa6_packW1_high_loop dstHigh wHigh hlenHigh hbufHigh 128 (Nat.le_refl 128)
  dsimp only at hpL hpH
  refine ⟨hpL.1, hpH.1, fun i => ?_, fun i => ?_⟩
  · have hi := hpL.2.2.2 i.val i.isLt
    have h63 : ∀ x : UInt32, (x.toNat : Int) < Spec.ProbabilisticCT.mldsaMLow →
        BitVec.ult (x.toBitVec.truncate 8 &&& 63#8) 64#8 = true ∧
        (x.toBitVec.truncate 8 &&& 63#8).toNat = x.toNat := by
      intro x hx; unfold Spec.ProbabilisticCT.mldsaMLow at hx
      have hxBv : BitVec.ult x.toBitVec 64#32 = true :=
        (bv32_ult_iff _ _).mpr (by rw [← uint32_toNat_eq_bv]; change x.toNat < 64; omega)
      have h1 : BitVec.ult (x.toBitVec.truncate 8 &&& 63#8) 64#8 = true := by bv_decide
      have h2 : (x.toBitVec.truncate 8 &&& 63#8).zeroExtend 32 = x.toBitVec := by bv_decide
      refine ⟨h1, ?_⟩
      have hnat := congrArg BitVec.toNat h2
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))] at hnat
      exact hnat
    have ha0 := h63 _ (hwLow (4 * i.val) (by omega))
    have ha1 := h63 _ (hwLow (4 * i.val + 1) (by omega))
    have ha2 := h63 _ (hwLow (4 * i.val + 2) (by omega))
    have ha3 := h63 _ (hwLow (4 * i.val + 3) (by omega))
    have hinv := mldsa6_packW1_6bit_inv_bv _ _ _ _ ha0.1 ha1.1 ha2.1 ha3.1
    dsimp only at hinv ⊢
    rw [hi.1, hi.2.1, hi.2.2, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2]
    exact ⟨ha0.2, ha1.2, ha2.2, ha3.2⟩
  · rw [hpH.2.2.2 i.val i.isLt]
    have hnib := mldsa6_unpackNibbles_bv (u32ToU8 (getArr wHigh ((2 * i.val : Nat) : Int) &&& 15) |||
      shlU8 (u32ToU8 (getArr wHigh ((2 * i.val + 1 : Nat) : Int) &&& 15)) 4)
    have h0Lt : (getArr wHigh ((2 * i.val : Nat) : Int)).toNat < 16 := by
      have h := hwHigh (2 * i.val) (by omega); unfold Spec.ProbabilisticCT.mldsaMHigh at h; omega
    have h1Lt : (getArr wHigh ((2 * i.val + 1 : Nat) : Int)).toNat < 16 := by
      have h := hwHigh (2 * i.val + 1) (by omega); unfold Spec.ProbabilisticCT.mldsaMHigh at h; omega
    have hu15 : ∀ x : UInt32, x.toNat < 16 →
        BitVec.ult (u32ToU8 (x &&& 15)).toBitVec 16#8 = true ∧ (u32ToU8 (x &&& 15)).toNat = x.toNat := by
      intro x hx
      have hxBv : BitVec.ult x.toBitVec 16#32 = true := (bv32_ult_iff _ _).mpr hx
      have h1 : BitVec.ult ((x.toBitVec &&& 15#32).truncate 8) 16#8 = true := by bv_decide
      have h2 : (x.toBitVec &&& 15#32) = x.toBitVec := by bv_decide
      refine ⟨by rw [u32ToU8_toBitVec, UInt32.toBitVec_and]; exact h1, ?_⟩
      change ((x.toBitVec &&& 15#32).truncate 8).toNat = x.toBitVec.toNat
      rw [h2, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [← uint32_toNat_eq_bv]; omega)]
    have ha0 := hu15 _ h0Lt; have ha1 := hu15 _ h1Lt
    have heq0 : (Spec.GoModel.MLDSA.unpackNibbles (u32ToU8 (getArr wHigh ((2 * i.val : Nat) : Int) &&& 15) |||
        shlU8 (u32ToU8 (getArr wHigh ((2 * i.val + 1 : Nat) : Int) &&& 15)) 4)).1.toBitVec =
        (u32ToU8 (getArr wHigh ((2 * i.val : Nat) : Int) &&& 15)).toBitVec := by
      rw [hnib.1, UInt8.toBitVec_or, shlU8_toBitVec _ 4 (by decide)]
      have := ha0.1; have := ha1.1; bv_decide
    have heq1 : (Spec.GoModel.MLDSA.unpackNibbles (u32ToU8 (getArr wHigh ((2 * i.val : Nat) : Int) &&& 15) |||
        shlU8 (u32ToU8 (getArr wHigh ((2 * i.val + 1 : Nat) : Int) &&& 15)) 4)).2.toBitVec =
        (u32ToU8 (getArr wHigh ((2 * i.val + 1 : Nat) : Int) &&& 15)).toBitVec := by
      rw [hnib.2.1, UInt8.toBitVec_or, shlU8_toBitVec _ 4 (by decide)]
      have := ha0.1; have := ha1.1; bv_decide
    exact ⟨by change (Spec.GoModel.MLDSA.unpackNibbles _).1.toNat = _; rw [uint8_toNat_eq_bv, heq0, ← uint8_toNat_eq_bv, ha0.2],
           by change (Spec.GoModel.MLDSA.unpackNibbles _).2.toNat = _; rw [uint8_toNat_eq_bv, heq1, ← uint8_toNat_eq_bv, ha1.2]⟩

#print axioms Spec.Refinement.RootKEMSign.mldsa_packW1_refines

-- -----------------------------------------------------------------------------
-- 6.5 packZ18/unpackZ18, packZ20/unpackZ20, packZ/unpackZ + z-rejection CT
-- -----------------------------------------------------------------------------

private theorem mldsa6_packZ18_lane0_bv (t0 t1 : BitVec 32)
    (h0 : BitVec.ult t0 262144#32 = true) (h1 : BitVec.ult t1 262144#32 = true) :
    let b0 := (t0 &&& 255#32).truncate 8
    let b1 := ((t0 >>> 8) &&& 255#32).truncate 8
    let b2 := (((t0 >>> 16) ||| (t1 <<< 2)) &&& 255#32).truncate 8
    ((b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16)) &&& 262143#32) = t0 := by
  dsimp only; bv_decide

private theorem mldsa6_packZ18_lane1_bv (t0 t1 t2 : BitVec 32)
    (h0 : BitVec.ult t0 262144#32 = true) (h1 : BitVec.ult t1 262144#32 = true) (h2 : BitVec.ult t2 262144#32 = true) :
    let b2 := (((t0 >>> 16) ||| (t1 <<< 2)) &&& 255#32).truncate 8
    let b3 := ((t1 >>> 6) &&& 255#32).truncate 8
    let b4 := (((t1 >>> 14) ||| (t2 <<< 4)) &&& 255#32).truncate 8
    (((b2.zeroExtend 32 >>> 2) ||| (b3.zeroExtend 32 <<< 6) ||| (b4.zeroExtend 32 <<< 14)) &&& 262143#32) = t1 := by
  dsimp only; bv_decide

private theorem mldsa6_packZ18_lane2_bv (t1 t2 t3 : BitVec 32)
    (h1 : BitVec.ult t1 262144#32 = true) (h2 : BitVec.ult t2 262144#32 = true) (h3 : BitVec.ult t3 262144#32 = true) :
    let b4 := (((t1 >>> 14) ||| (t2 <<< 4)) &&& 255#32).truncate 8
    let b5 := ((t2 >>> 4) &&& 255#32).truncate 8
    let b6 := (((t2 >>> 12) ||| (t3 <<< 6)) &&& 255#32).truncate 8
    (((b4.zeroExtend 32 >>> 4) ||| (b5.zeroExtend 32 <<< 4) ||| (b6.zeroExtend 32 <<< 12)) &&& 262143#32) = t2 := by
  dsimp only; bv_decide

private theorem mldsa6_packZ18_lane3_bv (t2 t3 : BitVec 32)
    (h2 : BitVec.ult t2 262144#32 = true) (h3 : BitVec.ult t3 262144#32 = true) :
    let b6 := (((t2 >>> 12) ||| (t3 <<< 6)) &&& 255#32).truncate 8
    let b7 := ((t3 >>> 2) &&& 255#32).truncate 8
    let b8 := ((t3 >>> 10) &&& 255#32).truncate 8
    (((b6.zeroExtend 32 >>> 6) ||| (b7.zeroExtend 32 <<< 2) ||| (b8.zeroExtend 32 <<< 10)) &&& 262143#32) = t3 := by
  dsimp only; bv_decide

private theorem mldsa6_packZ20_lanes_bv (t0 t1 : BitVec 32)
    (h0 : BitVec.ult t0 1048576#32 = true) (h1 : BitVec.ult t1 1048576#32 = true) :
    let b0 := (t0 &&& 255#32).truncate 8
    let b1 := ((t0 >>> 8) &&& 255#32).truncate 8
    let b2 := (((t0 >>> 16) ||| (t1 <<< 4)) &&& 255#32).truncate 8
    let b3 := ((t1 >>> 4) &&& 255#32).truncate 8
    let b4 := ((t1 >>> 12) &&& 255#32).truncate 8
    ((b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16)) &&& 1048575#32) = t0 ∧
    (((b2.zeroExtend 32 >>> 4) ||| (b3.zeroExtend 32 <<< 4) ||| (b4.zeroExtend 32 <<< 12)) &&& 1048575#32) = t1 := by
  dsimp only; constructor <;> bv_decide

private theorem mldsa6_z18_sub_props (x : Int32) (hlo : -131071 ≤ x.toInt) (hhi : x.toInt ≤ 131072) :
    BitVec.ult (i32ToU32 ((131072 : Int32) - x)).toBitVec 262144#32 = true ∧
    (131072 : Int32) - u32ToI32 (i32ToU32 ((131072 : Int32) - x)) = x := by
  have hs1 : BitVec.sle (BitVec.ofInt 32 (-131071)) x.toBitVec = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hlo)
  have hs2 : BitVec.sle x.toBitVec 131072#32 = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hhi)
  refine ⟨by change BitVec.ult (131072#32 - x.toBitVec) 262144#32 = true; bv_decide,
    int32_toBitVec_inj (by change 131072#32 - (131072#32 - x.toBitVec) = x.toBitVec; bv_decide)⟩

private theorem mldsa6_z20_sub_props (x : Int32) (hlo : -524287 ≤ x.toInt) (hhi : x.toInt ≤ 524288) :
    BitVec.ult (i32ToU32 ((524288 : Int32) - x)).toBitVec 1048576#32 = true ∧
    (524288 : Int32) - u32ToI32 (i32ToU32 ((524288 : Int32) - x)) = x := by
  have hs1 : BitVec.sle (BitVec.ofInt 32 (-524287)) x.toBitVec = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hlo)
  have hs2 : BitVec.sle x.toBitVec 524288#32 = true :=
    (bv32_sle_iff _ _).mpr (by simpa [int32_toInt_eq_bv] using hhi)
  refine ⟨by change BitVec.ult (524288#32 - x.toBitVec) 1048576#32 = true; bv_decide,
    int32_toBitVec_inj (by change 524288#32 - (524288#32 - x.toBitVec) = x.toBitVec; bv_decide)⟩

private theorem mldsa6_z18_unpacked_range (u : UInt32) (hu : BitVec.ult u.toBitVec 262144#32 = true) :
    -131071 ≤ ((131072 : Int32) - u32ToI32 u).toInt ∧ ((131072 : Int32) - u32ToI32 u).toInt ≤ 131072 := by
  have hlo : BitVec.sle (BitVec.ofInt 32 (-131071)) (131072#32 - u.toBitVec) = true := by bv_decide
  have hhi : BitVec.sle (131072#32 - u.toBitVec) 131072#32 = true := by bv_decide
  have h1 := (bv32_sle_iff _ _).mp hlo; have h2 := (bv32_sle_iff _ _).mp hhi
  have hc1 : (BitVec.ofInt 32 (-131071)).toInt = -131071 := by decide
  rw [hc1] at h1; exact ⟨h1, h2⟩

private theorem mldsa6_z20_unpacked_range (u : UInt32) (hu : BitVec.ult u.toBitVec 1048576#32 = true) :
    -524287 ≤ ((524288 : Int32) - u32ToI32 u).toInt ∧ ((524288 : Int32) - u32ToI32 u).toInt ≤ 524288 := by
  have hlo : BitVec.sle (BitVec.ofInt 32 (-524287)) (524288#32 - u.toBitVec) = true := by bv_decide
  have hhi : BitVec.sle (524288#32 - u.toBitVec) 524288#32 = true := by bv_decide
  have h1 := (bv32_sle_iff _ _).mp hlo; have h2 := (bv32_sle_iff _ _).mp hhi
  have hc1 : (BitVec.ofInt 32 (-524287)).toInt = -524287 := by decide
  rw [hc1] at h1; exact ⟨h1, h2⟩

private theorem mldsa6_packZ18_loop (dst : GoSlice UInt8) (a : Spec.GoModel.MLDSA.poly)
    (hlen : 576 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 64 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let t0 := i32ToU32 ((131072 : Int32) - getArr a (4 * i))
        let t1 := i32ToU32 ((131072 : Int32) - getArr a (4 * i + 1))
        let t2 := i32ToU32 ((131072 : Int32) - getArr a (4 * i + 2))
        let t3 := i32ToU32 ((131072 : Int32) - getArr a (4 * i + 3))
        let off : Int := 9 * i
        let d := sSet d off (u32ToU8 (t0 &&& 255))
        let d := sSet d (off + 1) (u32ToU8 (shrU32 t0 8 &&& 255))
        let d := sSet d (off + 2) (u32ToU8 ((shrU32 t0 16 ||| shlU32 t1 2) &&& 255))
        let d := sSet d (off + 3) (u32ToU8 (shrU32 t1 6 &&& 255))
        let d := sSet d (off + 4) (u32ToU8 ((shrU32 t1 14 ||| shlU32 t2 4) &&& 255))
        let d := sSet d (off + 5) (u32ToU8 (shrU32 t2 4 &&& 255))
        let d := sSet d (off + 6) (u32ToU8 ((shrU32 t2 12 ||| shlU32 t3 6) &&& 255))
        let d := sSet d (off + 7) (u32ToU8 (shrU32 t3 2 &&& 255))
        sSet d (off + 8) (u32ToU8 (shrU32 t3 10 &&& 255)))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        let t0 := (i32ToU32 ((131072 : Int32) - getArr a ((4 * i : Nat) : Int))).toBitVec
        let t1 := (i32ToU32 ((131072 : Int32) - getArr a ((4 * i + 1 : Nat) : Int))).toBitVec
        let t2 := (i32ToU32 ((131072 : Int32) - getArr a ((4 * i + 2 : Nat) : Int))).toBitVec
        let t3 := (i32ToU32 ((131072 : Int32) - getArr a ((4 * i + 3 : Nat) : Int))).toBitVec
        (sGet r ((9 * i : Nat) : Int)).toBitVec = (t0 &&& 255#32).truncate 8 ∧
        (sGet r ((9 * i + 1 : Nat) : Int)).toBitVec = ((t0 >>> 8) &&& 255#32).truncate 8 ∧
        (sGet r ((9 * i + 2 : Nat) : Int)).toBitVec = (((t0 >>> 16) ||| (t1 <<< 2)) &&& 255#32).truncate 8 ∧
        (sGet r ((9 * i + 3 : Nat) : Int)).toBitVec = ((t1 >>> 6) &&& 255#32).truncate 8 ∧
        (sGet r ((9 * i + 4 : Nat) : Int)).toBitVec = (((t1 >>> 14) ||| (t2 <<< 4)) &&& 255#32).truncate 8 ∧
        (sGet r ((9 * i + 5 : Nat) : Int)).toBitVec = ((t2 >>> 4) &&& 255#32).truncate 8 ∧
        (sGet r ((9 * i + 6 : Nat) : Int)).toBitVec = (((t2 >>> 12) ||| (t3 <<< 6)) &&& 255#32).truncate 8 ∧
        (sGet r ((9 * i + 7 : Nat) : Int)).toBitVec = ((t3 >>> 2) &&& 255#32).truncate 8 ∧
        (sGet r ((9 * i + 8 : Nat) : Int)).toBitVec = ((t3 >>> 10) &&& 255#32).truncate 8
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_packZ18_loop dst a hlen hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    rw [sLen_eq_coe] at hlen
    let t0 := i32ToU32 ((131072 : Int32) - getArr a (4 * (n : Int)))
    let t1 := i32ToU32 ((131072 : Int32) - getArr a (4 * (n : Int) + 1))
    let t2 := i32ToU32 ((131072 : Int32) - getArr a (4 * (n : Int) + 2))
    let t3 := i32ToU32 ((131072 : Int32) - getArr a (4 * (n : Int) + 3))
    have hs := mldsa6_sSet9_get prev (9 * (n : Int)) (by omega)
      (by rw [sLen_eq_coe, ih.1]; omega) (by rw [ih.1, ih.2.1, ih.2.2.1]; exact hd)
      (u32ToU8 (t0 &&& 255)) (u32ToU8 (shrU32 t0 8 &&& 255))
      (u32ToU8 ((shrU32 t0 16 ||| shlU32 t1 2) &&& 255)) (u32ToU8 (shrU32 t1 6 &&& 255))
      (u32ToU8 ((shrU32 t1 14 ||| shlU32 t2 4) &&& 255)) (u32ToU8 (shrU32 t2 4 &&& 255))
      (u32ToU8 ((shrU32 t2 12 ||| shlU32 t3 6) &&& 255)) (u32ToU8 (shrU32 t3 2 &&& 255))
      (u32ToU8 (shrU32 t3 10 &&& 255))
    dsimp only at hs
    rcases hs with ⟨sl, so, sd, g0, g1, g2, g3, g4, g5, g6, g7, g8, go⟩
    refine ⟨by rw [sl, ih.1], by rw [so, ih.2.1], by rw [sd, ih.2.2.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      have hi0 : (4 : Int) * (i : Int) = ((4 * i : Nat) : Int) := by omega
      have hi1 : (4 : Int) * (i : Int) + 1 = ((4 * i + 1 : Nat) : Int) := by omega
      have hi2 : (4 : Int) * (i : Int) + 2 = ((4 * i + 2 : Nat) : Int) := by omega
      have hi3 : (4 : Int) * (i : Int) + 3 = ((4 * i + 3 : Nat) : Int) := by omega
      rw [show ((9 * i : Nat) : Int) = 9 * (i : Int) by omega,
        show ((9 * i + 1 : Nat) : Int) = 9 * (i : Int) + 1 by omega,
        show ((9 * i + 2 : Nat) : Int) = 9 * (i : Int) + 2 by omega,
        show ((9 * i + 3 : Nat) : Int) = 9 * (i : Int) + 3 by omega,
        show ((9 * i + 4 : Nat) : Int) = 9 * (i : Int) + 4 by omega,
        show ((9 * i + 5 : Nat) : Int) = 9 * (i : Int) + 5 by omega,
        show ((9 * i + 6 : Nat) : Int) = 9 * (i : Int) + 6 by omega,
        show ((9 * i + 7 : Nat) : Int) = 9 * (i : Int) + 7 by omega,
        show ((9 * i + 8 : Nat) : Int) = 9 * (i : Int) + 8 by omega,
        g0, g1, g2, g3, g4, g5, g6, g7, g8]
      dsimp only [t0, t1, t2, t3]; rw [hi3, hi2, hi1, hi0]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 8 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 16 (by decide), shlU32_toBitVec _ 2 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 6 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 14 (by decide), shlU32_toBitVec _ 4 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 4 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 12 (by decide), shlU32_toBitVec _ 6 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 2 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 10 (by decide)]; rfl
    · rw [go ((9 * i : Nat) : Int) (Or.inl (by omega)), go ((9 * i + 1 : Nat) : Int) (Or.inl (by omega)),
        go ((9 * i + 2 : Nat) : Int) (Or.inl (by omega)), go ((9 * i + 3 : Nat) : Int) (Or.inl (by omega)),
        go ((9 * i + 4 : Nat) : Int) (Or.inl (by omega)), go ((9 * i + 5 : Nat) : Int) (Or.inl (by omega)),
        go ((9 * i + 6 : Nat) : Int) (Or.inl (by omega)), go ((9 * i + 7 : Nat) : Int) (Or.inl (by omega)),
        go ((9 * i + 8 : Nat) : Int) (Or.inl (by omega))]
      exact ih.2.2.2 i (by omega)

private theorem mldsa6_unpackZ18_loop (dst : Spec.GoModel.MLDSA.poly) (src : GoSlice UInt8)
    (hd : dst.size = 256) :
    ∀ (n : Nat), n ≤ 64 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let off : Int := 9 * i
        let t0 := Spec.GoModel.MLDSA.unpackZ18Lane0 (sGet src off) (sGet src (off + 1)) (sGet src (off + 2))
        let t1 := Spec.GoModel.MLDSA.unpackZ18Lane1 (sGet src (off + 2)) (sGet src (off + 3)) (sGet src (off + 4))
        let t2 := Spec.GoModel.MLDSA.unpackZ18Lane2 (sGet src (off + 4)) (sGet src (off + 5)) (sGet src (off + 6))
        let t3 := Spec.GoModel.MLDSA.unpackZ18Lane3 (sGet src (off + 6)) (sGet src (off + 7)) (sGet src (off + 8))
        let d := setArr d (4 * i) ((131072 : Int32) - u32ToI32 t0)
        let d := setArr d (4 * i + 1) ((131072 : Int32) - u32ToI32 t1)
        let d := setArr d (4 * i + 2) ((131072 : Int32) - u32ToI32 t2)
        setArr d (4 * i + 3) ((131072 : Int32) - u32ToI32 t3))
      r.size = 256 ∧
      ∀ i : Nat, i < n →
        getArr r ((4 * i : Nat) : Int) = (131072 : Int32) - u32ToI32 (Spec.GoModel.MLDSA.unpackZ18Lane0
          (sGet src ((9 * i : Nat) : Int)) (sGet src ((9 * i + 1 : Nat) : Int)) (sGet src ((9 * i + 2 : Nat) : Int))) ∧
        getArr r ((4 * i + 1 : Nat) : Int) = (131072 : Int32) - u32ToI32 (Spec.GoModel.MLDSA.unpackZ18Lane1
          (sGet src ((9 * i + 2 : Nat) : Int)) (sGet src ((9 * i + 3 : Nat) : Int)) (sGet src ((9 * i + 4 : Nat) : Int))) ∧
        getArr r ((4 * i + 2 : Nat) : Int) = (131072 : Int32) - u32ToI32 (Spec.GoModel.MLDSA.unpackZ18Lane2
          (sGet src ((9 * i + 4 : Nat) : Int)) (sGet src ((9 * i + 5 : Nat) : Int)) (sGet src ((9 * i + 6 : Nat) : Int))) ∧
        getArr r ((4 * i + 3 : Nat) : Int) = (131072 : Int32) - u32ToI32 (Spec.GoModel.MLDSA.unpackZ18Lane3
          (sGet src ((9 * i + 6 : Nat) : Int)) (sGet src ((9 * i + 7 : Nat) : Int)) (sGet src ((9 * i + 8 : Nat) : Int)))
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_unpackZ18_loop dst src hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    rw [show (4 : Int) * (n : Int) + 3 = ((4 * n + 3 : Nat) : Int) by omega,
      show (4 : Int) * (n : Int) + 2 = ((4 * n + 2 : Nat) : Int) by omega,
      show (4 : Int) * (n : Int) + 1 = ((4 * n + 1 : Nat) : Int) by omega,
      show (4 : Int) * (n : Int) = ((4 * n : Nat) : Int) by omega,
      show (9 : Int) * (n : Int) + 8 = ((9 * n + 8 : Nat) : Int) by omega,
      show (9 : Int) * (n : Int) + 7 = ((9 * n + 7 : Nat) : Int) by omega,
      show (9 : Int) * (n : Int) + 6 = ((9 * n + 6 : Nat) : Int) by omega,
      show (9 : Int) * (n : Int) + 5 = ((9 * n + 5 : Nat) : Int) by omega,
      show (9 : Int) * (n : Int) + 4 = ((9 * n + 4 : Nat) : Int) by omega,
      show (9 : Int) * (n : Int) + 3 = ((9 * n + 3 : Nat) : Int) by omega,
      show (9 : Int) * (n : Int) + 2 = ((9 * n + 2 : Nat) : Int) by omega,
      show (9 : Int) * (n : Int) + 1 = ((9 * n + 1 : Nat) : Int) by omega,
      show (9 : Int) * (n : Int) = ((9 * n : Nat) : Int) by omega]
    refine ⟨by simp only [size_setArr, ih.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      exact ⟨by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_same prev _ _ (by rw [ih.1]; omega)],
        by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_same _ _ _ (by rw [size_setArr, ih.1]; omega)],
        by rw [getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_same _ _ _ (by rw [size_setArr, size_setArr, ih.1]; omega)],
        getArr_setArr_same _ _ _ (by rw [size_setArr, size_setArr, size_setArr, ih.1]; omega)⟩
    · have hp := ih.2 i (by omega)
      exact ⟨by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.1,
        by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.2.1,
        by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.2.2.1,
        by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega),
          getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.2.2.2⟩

private theorem mldsa6_packZ20_loop (dst : GoSlice UInt8) (a : Spec.GoModel.MLDSA.poly)
    (hlen : 640 ≤ sLen dst) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 128 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let t0 := i32ToU32 ((524288 : Int32) - getArr a (2 * i))
        let t1 := i32ToU32 ((524288 : Int32) - getArr a (2 * i + 1))
        let off : Int := 5 * i
        let d := sSet d off (u32ToU8 (t0 &&& 255))
        let d := sSet d (off + 1) (u32ToU8 (shrU32 t0 8 &&& 255))
        let d := sSet d (off + 2) (u32ToU8 ((shrU32 t0 16 ||| shlU32 t1 4) &&& 255))
        let d := sSet d (off + 3) (u32ToU8 (shrU32 t1 4 &&& 255))
        sSet d (off + 4) (u32ToU8 (shrU32 t1 12 &&& 255)))
      r.len = dst.len ∧ r.off = dst.off ∧ r.data.size = dst.data.size ∧
      ∀ i : Nat, i < n →
        let t0 := (i32ToU32 ((524288 : Int32) - getArr a ((2 * i : Nat) : Int))).toBitVec
        let t1 := (i32ToU32 ((524288 : Int32) - getArr a ((2 * i + 1 : Nat) : Int))).toBitVec
        (sGet r ((5 * i : Nat) : Int)).toBitVec = (t0 &&& 255#32).truncate 8 ∧
        (sGet r ((5 * i + 1 : Nat) : Int)).toBitVec = ((t0 >>> 8) &&& 255#32).truncate 8 ∧
        (sGet r ((5 * i + 2 : Nat) : Int)).toBitVec = (((t0 >>> 16) ||| (t1 <<< 4)) &&& 255#32).truncate 8 ∧
        (sGet r ((5 * i + 3 : Nat) : Int)).toBitVec = ((t1 >>> 4) &&& 255#32).truncate 8 ∧
        (sGet r ((5 * i + 4 : Nat) : Int)).toBitVec = ((t1 >>> 12) &&& 255#32).truncate 8
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_packZ20_loop dst a hlen hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    rw [sLen_eq_coe] at hlen
    let t0 := i32ToU32 ((524288 : Int32) - getArr a (2 * (n : Int)))
    let t1 := i32ToU32 ((524288 : Int32) - getArr a (2 * (n : Int) + 1))
    have hs := mldsa6_sSet5_get prev (5 * (n : Int)) (by omega)
      (by rw [sLen_eq_coe, ih.1]; omega) (by rw [ih.1, ih.2.1, ih.2.2.1]; exact hd)
      (u32ToU8 (t0 &&& 255)) (u32ToU8 (shrU32 t0 8 &&& 255))
      (u32ToU8 ((shrU32 t0 16 ||| shlU32 t1 4) &&& 255))
      (u32ToU8 (shrU32 t1 4 &&& 255)) (u32ToU8 (shrU32 t1 12 &&& 255))
    dsimp only at hs
    rcases hs with ⟨sl, so, sd, g0, g1, g2, g3, g4, go⟩
    refine ⟨by rw [sl, ih.1], by rw [so, ih.2.1], by rw [sd, ih.2.2.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      have hi0 : (2 : Int) * (i : Int) = ((2 * i : Nat) : Int) := by omega
      have hi1 : (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) := by omega
      rw [show ((5 * i : Nat) : Int) = 5 * (i : Int) by omega,
        show ((5 * i + 1 : Nat) : Int) = 5 * (i : Int) + 1 by omega,
        show ((5 * i + 2 : Nat) : Int) = 5 * (i : Int) + 2 by omega,
        show ((5 * i + 3 : Nat) : Int) = 5 * (i : Int) + 3 by omega,
        show ((5 * i + 4 : Nat) : Int) = 5 * (i : Int) + 4 by omega,
        g0, g1, g2, g3, g4]
      dsimp only [t0, t1]; rw [hi1, hi0]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 8 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 16 (by decide), shlU32_toBitVec _ 4 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 4 (by decide)]; rfl
      · rw [u32ToU8_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 12 (by decide)]; rfl
    · rw [go ((5 * i : Nat) : Int) (Or.inl (by omega)), go ((5 * i + 1 : Nat) : Int) (Or.inl (by omega)),
        go ((5 * i + 2 : Nat) : Int) (Or.inl (by omega)), go ((5 * i + 3 : Nat) : Int) (Or.inl (by omega)),
        go ((5 * i + 4 : Nat) : Int) (Or.inl (by omega))]
      exact ih.2.2.2 i (by omega)

private theorem mldsa6_unpackZ20_loop (dst : Spec.GoModel.MLDSA.poly) (src : GoSlice UInt8)
    (hd : dst.size = 256) :
    ∀ (n : Nat), n ≤ 128 →
      let r := forRange (0 : Int) (n : Int) dst (fun i d =>
        let off : Int := 5 * i
        let t0 := Spec.GoModel.MLDSA.unpackZ20Lane0 (sGet src off) (sGet src (off + 1)) (sGet src (off + 2))
        let t1 := Spec.GoModel.MLDSA.unpackZ20Lane1 (sGet src (off + 2)) (sGet src (off + 3)) (sGet src (off + 4))
        let d := setArr d (2 * i) ((524288 : Int32) - u32ToI32 t0)
        setArr d (2 * i + 1) ((524288 : Int32) - u32ToI32 t1))
      r.size = 256 ∧
      ∀ i : Nat, i < n →
        getArr r ((2 * i : Nat) : Int) = (524288 : Int32) - u32ToI32 (Spec.GoModel.MLDSA.unpackZ20Lane0
          (sGet src ((5 * i : Nat) : Int)) (sGet src ((5 * i + 1 : Nat) : Int)) (sGet src ((5 * i + 2 : Nat) : Int))) ∧
        getArr r ((2 * i + 1 : Nat) : Int) = (524288 : Int32) - u32ToI32 (Spec.GoModel.MLDSA.unpackZ20Lane1
          (sGet src ((5 * i + 2 : Nat) : Int)) (sGet src ((5 * i + 3 : Nat) : Int)) (sGet src ((5 * i + 4 : Nat) : Int)))
  | 0, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hd, fun _ hi => by omega⟩
  | n + 1, hn => by
    have ih := mldsa6_unpackZ20_loop dst src hd n (by omega); dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) dst _ (by omega)]
    generalize hprev : forRange (0 : Int) (n : Int) dst _ = prev at ih ⊢
    rw [show (2 : Int) * (n : Int) + 1 = ((2 * n + 1 : Nat) : Int) by omega,
      show (2 : Int) * (n : Int) = ((2 * n : Nat) : Int) by omega,
      show (5 : Int) * (n : Int) + 4 = ((5 * n + 4 : Nat) : Int) by omega,
      show (5 : Int) * (n : Int) + 3 = ((5 * n + 3 : Nat) : Int) by omega,
      show (5 : Int) * (n : Int) + 2 = ((5 * n + 2 : Nat) : Int) by omega,
      show (5 : Int) * (n : Int) + 1 = ((5 * n + 1 : Nat) : Int) by omega,
      show (5 : Int) * (n : Int) = ((5 * n : Nat) : Int) by omega]
    refine ⟨by simp only [size_setArr, ih.1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      exact ⟨by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_same prev _ _ (by rw [ih.1]; omega)],
        getArr_setArr_same _ _ _ (by rw [size_setArr, ih.1]; omega)⟩
    · have hp := ih.2 i (by omega)
      exact ⟨by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.1,
        by rw [getArr_setArr_ne _ _ _ _ (by omega), getArr_setArr_ne _ _ _ _ (by omega)]; exact hp.2⟩

theorem mldsa_packZ_unpackZ_refines (dst18 dst20 src18 src20 : GoSlice UInt8)
    (dstPoly a18 a20 : Spec.GoModel.MLDSA.poly) (shift44 shift65 shift87 : Int)
    (hlen18 : 576 ≤ sLen dst18) (hbuf18 : dst18.off + dst18.len ≤ dst18.data.size)
    (hlen20 : 640 ≤ sLen dst20) (hbuf20 : dst20.off + dst20.len ≤ dst20.data.size)
    (hsrc18 : 576 ≤ sLen src18) (hsrc20 : 640 ≤ sLen src20) (hd : dstPoly.size = 256)
    (ha18 : ∀ j : Nat, j < 256 →
      -((Spec.ProbabilisticCT.mldsa44Gamma1 : Int) - 1) ≤ (getArr a18 (j : Int)).toInt ∧
      (getArr a18 (j : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsa44Gamma1 : Int))
    (ha20 : ∀ j : Nat, j < 256 →
      -((Spec.ProbabilisticCT.mldsa65Gamma1 : Int) - 1) ≤ (getArr a20 (j : Int)).toInt ∧
      (getArr a20 (j : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsa65Gamma1 : Int))
    (hs44 : -(Spec.ProbabilisticCT.mldsa44Beta : Int) ≤ shift44 ∧ shift44 ≤ (Spec.ProbabilisticCT.mldsa44Beta : Int))
    (hs65 : -(Spec.ProbabilisticCT.mldsa65Beta : Int) ≤ shift65 ∧ shift65 ≤ (Spec.ProbabilisticCT.mldsa65Beta : Int))
    (hs87 : -(Spec.ProbabilisticCT.mldsa87Beta : Int) ≤ shift87 ∧ shift87 ≤ (Spec.ProbabilisticCT.mldsa87Beta : Int)) :
    let rt18 := Spec.GoModel.MLDSA.unpackZ dstPoly (Spec.GoModel.MLDSA.packZ dst18 a18 Spec.GoModel.MLDSA.packZ18Gamma1) Spec.GoModel.MLDSA.packZ18Gamma1
    let rt20 := Spec.GoModel.MLDSA.unpackZ dstPoly (Spec.GoModel.MLDSA.packZ dst20 a20 Spec.GoModel.MLDSA.packZ20Gamma1) Spec.GoModel.MLDSA.packZ20Gamma1
    let u18 := Spec.GoModel.MLDSA.unpackZ18 dstPoly src18
    let u20 := Spec.GoModel.MLDSA.unpackZ20 dstPoly src20
    (rt18.size = 256 ∧ ∀ j : Fin 256, getArr rt18 (j.val : Int) = getArr a18 (j.val : Int)) ∧
    (rt20.size = 256 ∧ ∀ j : Fin 256, getArr rt20 (j.val : Int) = getArr a20 (j.val : Int)) ∧
    (u18.size = 256 ∧ ∀ j : Fin 256,
      -((Spec.ProbabilisticCT.mldsa44Gamma1 : Int) - 1) ≤ (getArr u18 (j.val : Int)).toInt ∧
      (getArr u18 (j.val : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsa44Gamma1 : Int)) ∧
    (u20.size = 256 ∧ ∀ j : Fin 256,
      -((Spec.ProbabilisticCT.mldsa65Gamma1 : Int) - 1) ≤ (getArr u20 (j.val : Int)).toInt ∧
      (getArr u20 (j.val : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsa65Gamma1 : Int)) ∧
    (Spec.ProbabilisticCT.countRange (2 * Spec.ProbabilisticCT.mldsa44Gamma1)
        (Spec.ProbabilisticCT.mldsaZAccept Spec.ProbabilisticCT.mldsa44Gamma1 Spec.ProbabilisticCT.mldsa44Beta shift44) = 261987 ∧
     Spec.ProbabilisticCT.countRange (2 * Spec.ProbabilisticCT.mldsa65Gamma1)
        (Spec.ProbabilisticCT.mldsaZAccept Spec.ProbabilisticCT.mldsa65Gamma1 Spec.ProbabilisticCT.mldsa65Beta shift65) = 1048183 ∧
     Spec.ProbabilisticCT.countRange (2 * Spec.ProbabilisticCT.mldsa87Gamma1)
        (Spec.ProbabilisticCT.mldsaZAccept Spec.ProbabilisticCT.mldsa87Gamma1 Spec.ProbabilisticCT.mldsa87Beta shift87) = 1048335 ∧
     (∀ (k : Fin 256 → Nat),
       (∀ j : Fin 256, Spec.ProbabilisticCT.mldsaZAccept Spec.ProbabilisticCT.mldsa44Gamma1 Spec.ProbabilisticCT.mldsa44Beta shift44 (k j) = true) →
       let zPoly : Spec.GoModel.MLDSA.poly := Array.ofFn fun j : Fin 256 =>
         i32 (Spec.ProbabilisticCT.mldsaMaskCoeff Spec.ProbabilisticCT.mldsa44Gamma1 (k j) + shift44)
       let rtZ := Spec.GoModel.MLDSA.unpackZ dstPoly (Spec.GoModel.MLDSA.packZ dst18 zPoly Spec.GoModel.MLDSA.packZ18Gamma1) Spec.GoModel.MLDSA.packZ18Gamma1
       ∀ j : Fin 256, (getArr rtZ (j.val : Int)).toInt =
         Spec.ProbabilisticCT.mldsaMaskCoeff Spec.ProbabilisticCT.mldsa44Gamma1 (k j) + shift44) ∧
     (∀ (k : Fin 256 → Nat),
       (∀ j : Fin 256, Spec.ProbabilisticCT.mldsaZAccept Spec.ProbabilisticCT.mldsa65Gamma1 Spec.ProbabilisticCT.mldsa65Beta shift65 (k j) = true) →
       let zPoly : Spec.GoModel.MLDSA.poly := Array.ofFn fun j : Fin 256 =>
         i32 (Spec.ProbabilisticCT.mldsaMaskCoeff Spec.ProbabilisticCT.mldsa65Gamma1 (k j) + shift65)
       let rtZ := Spec.GoModel.MLDSA.unpackZ dstPoly (Spec.GoModel.MLDSA.packZ dst20 zPoly Spec.GoModel.MLDSA.packZ20Gamma1) Spec.GoModel.MLDSA.packZ20Gamma1
       ∀ j : Fin 256, (getArr rtZ (j.val : Int)).toInt =
         Spec.ProbabilisticCT.mldsaMaskCoeff Spec.ProbabilisticCT.mldsa65Gamma1 (k j) + shift65)) := by
  have hrt18Gen : ∀ (p : Spec.GoModel.MLDSA.poly),
      (∀ j : Nat, j < 256 → -131071 ≤ (getArr p (j : Int)).toInt ∧ (getArr p (j : Int)).toInt ≤ 131072) →
      (Spec.GoModel.MLDSA.unpackZ dstPoly (Spec.GoModel.MLDSA.packZ dst18 p Spec.GoModel.MLDSA.packZ18Gamma1) Spec.GoModel.MLDSA.packZ18Gamma1).size = 256 ∧
      ∀ j : Fin 256, getArr (Spec.GoModel.MLDSA.unpackZ dstPoly (Spec.GoModel.MLDSA.packZ dst18 p Spec.GoModel.MLDSA.packZ18Gamma1) Spec.GoModel.MLDSA.packZ18Gamma1) (j.val : Int) =
        getArr p (j.val : Int) := by
    intro p hp
    unfold Spec.GoModel.MLDSA.packZ Spec.GoModel.MLDSA.packZ18Gamma1 Spec.GoModel.MLDSA.packZ18
    rw [show ((131072 : Int32) == 131072) = true from rfl, if_pos rfl,
      if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have h64 : (64 : Int) = ((64 : Nat) : Int) := rfl; rw [h64]
    have hpL := mldsa6_packZ18_loop dst18 p hlen18 hbuf18 64 (Nat.le_refl 64); dsimp only at hpL
    generalize hpDef : forRange (0 : Int) ((64 : Nat) : Int) dst18 _ = pk at hpL ⊢
    dsimp only
    have hlenP : 576 ≤ sLen pk := by rw [sLen_eq_coe] at hlen18 ⊢; rw [hpL.1]; exact hlen18
    unfold Spec.GoModel.MLDSA.unpackZ Spec.GoModel.MLDSA.unpackZ18
    rw [show ((131072 : Int32) == 131072) = true from rfl, if_pos rfl,
      if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true), h64]
    have huL := mldsa6_unpackZ18_loop dstPoly pk hd 64 (Nat.le_refl 64); dsimp only at huL
    refine ⟨huL.1, fun j => ?_⟩
    let q := j.val / 4; have hq : q < 64 := by omega
    have hpq := hpL.2.2.2 q hq; have huq := huL.2 q hq
    have hs0 := mldsa6_z18_sub_props _ (hp (4 * q) (by omega)).1 (hp (4 * q) (by omega)).2
    have hs1 := mldsa6_z18_sub_props _ (hp (4 * q + 1) (by omega)).1 (hp (4 * q + 1) (by omega)).2
    have hs2 := mldsa6_z18_sub_props _ (hp (4 * q + 2) (by omega)).1 (hp (4 * q + 2) (by omega)).2
    have hs3 := mldsa6_z18_sub_props _ (hp (4 * q + 3) (by omega)).1 (hp (4 * q + 3) (by omega)).2
    by_cases hr0 : j.val % 4 = 0
    · rw [show j.val = 4 * q by omega, huq.1]
      have hlane : Spec.GoModel.MLDSA.unpackZ18Lane0 (sGet pk ((9 * q : Nat) : Int))
          (sGet pk ((9 * q + 1 : Nat) : Int)) (sGet pk ((9 * q + 2 : Nat) : Int)) =
          i32ToU32 ((131072 : Int32) - getArr p ((4 * q : Nat) : Int)) := by
        apply UInt32.toBitVec_inj.mp; unfold Spec.GoModel.MLDSA.unpackZ18Lane0
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, shlU32_toBitVec _ 8 (by decide),
          shlU32_toBitVec _ 16 (by decide), u8ToU32_toBitVec]
        rw [hpq.1, hpq.2.1, hpq.2.2.1]; exact mldsa6_packZ18_lane0_bv _ _ hs0.1 hs1.1
      rw [hlane]; exact hs0.2
    · by_cases hr1 : j.val % 4 = 1
      · rw [show j.val = 4 * q + 1 by omega, huq.2.1]
        have hlane : Spec.GoModel.MLDSA.unpackZ18Lane1 (sGet pk ((9 * q + 2 : Nat) : Int))
            (sGet pk ((9 * q + 3 : Nat) : Int)) (sGet pk ((9 * q + 4 : Nat) : Int)) =
            i32ToU32 ((131072 : Int32) - getArr p ((4 * q + 1 : Nat) : Int)) := by
          apply UInt32.toBitVec_inj.mp; unfold Spec.GoModel.MLDSA.unpackZ18Lane1
          simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 2 (by decide),
            shlU32_toBitVec _ 6 (by decide), shlU32_toBitVec _ 14 (by decide), u8ToU32_toBitVec]
          rw [hpq.2.2.1, hpq.2.2.2.1, hpq.2.2.2.2.1]; exact mldsa6_packZ18_lane1_bv _ _ _ hs0.1 hs1.1 hs2.1
        rw [hlane]; exact hs1.2
      · by_cases hr2 : j.val % 4 = 2
        · rw [show j.val = 4 * q + 2 by omega, huq.2.2.1]
          have hlane : Spec.GoModel.MLDSA.unpackZ18Lane2 (sGet pk ((9 * q + 4 : Nat) : Int))
              (sGet pk ((9 * q + 5 : Nat) : Int)) (sGet pk ((9 * q + 6 : Nat) : Int)) =
              i32ToU32 ((131072 : Int32) - getArr p ((4 * q + 2 : Nat) : Int)) := by
            apply UInt32.toBitVec_inj.mp; unfold Spec.GoModel.MLDSA.unpackZ18Lane2
            simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 4 (by decide),
              shlU32_toBitVec _ 4 (by decide), shlU32_toBitVec _ 12 (by decide), u8ToU32_toBitVec]
            rw [hpq.2.2.2.2.1, hpq.2.2.2.2.2.1, hpq.2.2.2.2.2.2.1]; exact mldsa6_packZ18_lane2_bv _ _ _ hs1.1 hs2.1 hs3.1
          rw [hlane]; exact hs2.2
        · rw [show j.val = 4 * q + 3 by omega, huq.2.2.2]
          have hlane : Spec.GoModel.MLDSA.unpackZ18Lane3 (sGet pk ((9 * q + 6 : Nat) : Int))
              (sGet pk ((9 * q + 7 : Nat) : Int)) (sGet pk ((9 * q + 8 : Nat) : Int)) =
              i32ToU32 ((131072 : Int32) - getArr p ((4 * q + 3 : Nat) : Int)) := by
            apply UInt32.toBitVec_inj.mp; unfold Spec.GoModel.MLDSA.unpackZ18Lane3
            simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 6 (by decide),
              shlU32_toBitVec _ 2 (by decide), shlU32_toBitVec _ 10 (by decide), u8ToU32_toBitVec]
            rw [hpq.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.1, hpq.2.2.2.2.2.2.2.2]; exact mldsa6_packZ18_lane3_bv _ _ hs2.1 hs3.1
          rw [hlane]; exact hs3.2
  have hrt20Gen : ∀ (p : Spec.GoModel.MLDSA.poly),
      (∀ j : Nat, j < 256 → -524287 ≤ (getArr p (j : Int)).toInt ∧ (getArr p (j : Int)).toInt ≤ 524288) →
      (Spec.GoModel.MLDSA.unpackZ dstPoly (Spec.GoModel.MLDSA.packZ dst20 p Spec.GoModel.MLDSA.packZ20Gamma1) Spec.GoModel.MLDSA.packZ20Gamma1).size = 256 ∧
      ∀ j : Fin 256, getArr (Spec.GoModel.MLDSA.unpackZ dstPoly (Spec.GoModel.MLDSA.packZ dst20 p Spec.GoModel.MLDSA.packZ20Gamma1) Spec.GoModel.MLDSA.packZ20Gamma1) (j.val : Int) =
        getArr p (j.val : Int) := by
    intro p hp
    unfold Spec.GoModel.MLDSA.packZ Spec.GoModel.MLDSA.packZ20Gamma1 Spec.GoModel.MLDSA.packZ20
    rw [show ((524288 : Int32) == 131072) = false from rfl, if_neg Bool.false_ne_true,
      if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have h128 : (128 : Int) = ((128 : Nat) : Int) := rfl; rw [h128]
    have hpL := mldsa6_packZ20_loop dst20 p hlen20 hbuf20 128 (Nat.le_refl 128); dsimp only at hpL
    generalize hpDef : forRange (0 : Int) ((128 : Nat) : Int) dst20 _ = pk at hpL ⊢
    dsimp only
    have hlenP : 640 ≤ sLen pk := by rw [sLen_eq_coe] at hlen20 ⊢; rw [hpL.1]; exact hlen20
    unfold Spec.GoModel.MLDSA.unpackZ Spec.GoModel.MLDSA.unpackZ20
    rw [show ((524288 : Int32) == 131072) = false from rfl, if_neg Bool.false_ne_true,
      if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true), h128]
    have huL := mldsa6_unpackZ20_loop dstPoly pk hd 128 (Nat.le_refl 128); dsimp only at huL
    refine ⟨huL.1, fun j => ?_⟩
    let q := j.val / 2; have hq : q < 128 := by omega
    have hpq := hpL.2.2.2 q hq; have huq := huL.2 q hq
    have hs0 := mldsa6_z20_sub_props _ (hp (2 * q) (by omega)).1 (hp (2 * q) (by omega)).2
    have hs1 := mldsa6_z20_sub_props _ (hp (2 * q + 1) (by omega)).1 (hp (2 * q + 1) (by omega)).2
    by_cases hr0 : j.val % 2 = 0
    · rw [show j.val = 2 * q by omega, huq.1]
      have hlane : Spec.GoModel.MLDSA.unpackZ20Lane0 (sGet pk ((5 * q : Nat) : Int))
          (sGet pk ((5 * q + 1 : Nat) : Int)) (sGet pk ((5 * q + 2 : Nat) : Int)) =
          i32ToU32 ((524288 : Int32) - getArr p ((2 * q : Nat) : Int)) := by
        apply UInt32.toBitVec_inj.mp; unfold Spec.GoModel.MLDSA.unpackZ20Lane0
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, shlU32_toBitVec _ 8 (by decide),
          shlU32_toBitVec _ 16 (by decide), u8ToU32_toBitVec]
        rw [hpq.1, hpq.2.1, hpq.2.2.1]; exact (mldsa6_packZ20_lanes_bv _ _ hs0.1 hs1.1).1
      rw [hlane]; exact hs0.2
    · rw [show j.val = 2 * q + 1 by omega, huq.2]
      have hlane : Spec.GoModel.MLDSA.unpackZ20Lane1 (sGet pk ((5 * q + 2 : Nat) : Int))
          (sGet pk ((5 * q + 3 : Nat) : Int)) (sGet pk ((5 * q + 4 : Nat) : Int)) =
          i32ToU32 ((524288 : Int32) - getArr p ((2 * q + 1 : Nat) : Int)) := by
        apply UInt32.toBitVec_inj.mp; unfold Spec.GoModel.MLDSA.unpackZ20Lane1
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, shrU32_toBitVec _ 4 (by decide),
          shlU32_toBitVec _ 4 (by decide), shlU32_toBitVec _ 12 (by decide), u8ToU32_toBitVec]
        rw [hpq.2.2.1, hpq.2.2.2.1, hpq.2.2.2.2]; exact (mldsa6_packZ20_lanes_bv _ _ hs0.1 hs1.1).2
      rw [hlane]; exact hs1.2
  have hu18B : (Spec.GoModel.MLDSA.unpackZ18 dstPoly src18).size = 256 ∧
      ∀ j : Fin 256, -((Spec.ProbabilisticCT.mldsa44Gamma1 : Int) - 1) ≤ (getArr (Spec.GoModel.MLDSA.unpackZ18 dstPoly src18) (j.val : Int)).toInt ∧
        (getArr (Spec.GoModel.MLDSA.unpackZ18 dstPoly src18) (j.val : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsa44Gamma1 : Int) := by
    unfold Spec.GoModel.MLDSA.unpackZ18
    rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have h64 : (64 : Int) = ((64 : Nat) : Int) := rfl; rw [h64]
    have huL := mldsa6_unpackZ18_loop dstPoly src18 hd 64 (Nat.le_refl 64); dsimp only at huL
    have hmask : ∀ x : BitVec 32, BitVec.ult (x &&& 262143#32) 262144#32 = true := fun x => by bv_decide
    refine ⟨huL.1, fun j => ?_⟩
    let q := j.val / 4; have huq := huL.2 q (by omega)
    unfold Spec.ProbabilisticCT.mldsa44Gamma1
    by_cases hr0 : j.val % 4 = 0
    · rw [show j.val = 4 * q by omega, huq.1]
      exact mldsa6_z18_unpacked_range _ (by unfold Spec.GoModel.MLDSA.unpackZ18Lane0; rw [UInt32.toBitVec_and]; exact hmask _)
    · by_cases hr1 : j.val % 4 = 1
      · rw [show j.val = 4 * q + 1 by omega, huq.2.1]
        exact mldsa6_z18_unpacked_range _ (by unfold Spec.GoModel.MLDSA.unpackZ18Lane1; rw [UInt32.toBitVec_and]; exact hmask _)
      · by_cases hr2 : j.val % 4 = 2
        · rw [show j.val = 4 * q + 2 by omega, huq.2.2.1]
          exact mldsa6_z18_unpacked_range _ (by unfold Spec.GoModel.MLDSA.unpackZ18Lane2; rw [UInt32.toBitVec_and]; exact hmask _)
        · rw [show j.val = 4 * q + 3 by omega, huq.2.2.2]
          exact mldsa6_z18_unpacked_range _ (by unfold Spec.GoModel.MLDSA.unpackZ18Lane3; rw [UInt32.toBitVec_and]; exact hmask _)
  have hu20B : (Spec.GoModel.MLDSA.unpackZ20 dstPoly src20).size = 256 ∧
      ∀ j : Fin 256, -((Spec.ProbabilisticCT.mldsa65Gamma1 : Int) - 1) ≤ (getArr (Spec.GoModel.MLDSA.unpackZ20 dstPoly src20) (j.val : Int)).toInt ∧
        (getArr (Spec.GoModel.MLDSA.unpackZ20 dstPoly src20) (j.val : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsa65Gamma1 : Int) := by
    unfold Spec.GoModel.MLDSA.unpackZ20
    rw [if_neg (by rw [decide_eq_false (by omega)]; exact Bool.false_ne_true)]
    have h128 : (128 : Int) = ((128 : Nat) : Int) := rfl; rw [h128]
    have huL := mldsa6_unpackZ20_loop dstPoly src20 hd 128 (Nat.le_refl 128); dsimp only at huL
    have hmask : ∀ x : BitVec 32, BitVec.ult (x &&& 1048575#32) 1048576#32 = true := fun x => by bv_decide
    refine ⟨huL.1, fun j => ?_⟩
    let q := j.val / 2; have huq := huL.2 q (by omega)
    unfold Spec.ProbabilisticCT.mldsa65Gamma1
    by_cases hr0 : j.val % 2 = 0
    · rw [show j.val = 2 * q by omega, huq.1]
      exact mldsa6_z20_unpacked_range _ (by unfold Spec.GoModel.MLDSA.unpackZ20Lane0; rw [UInt32.toBitVec_and]; exact hmask _)
    · rw [show j.val = 2 * q + 1 by omega, huq.2]
      exact mldsa6_z20_unpacked_range _ (by unfold Spec.GoModel.MLDSA.unpackZ20Lane1; rw [UInt32.toBitVec_and]; exact hmask _)
  have hpct := Spec.ProbabilisticCT.mldsa_z_rejection_independent
  have hc44 := (hpct.2.2.2.1 shift44 hs44.1 hs44.2).1
  have hc65 := (hpct.2.2.2.2.1 shift65 hs65.1 hs65.2).1
  have hc87 := (hpct.2.2.2.2.2 shift87 hs87.1 hs87.2).1
  have hi32Small : ∀ z : Int, -1000000 ≤ z → z ≤ 1000000 → (i32 z).toInt = z := by
    intro z h1 h2; unfold i32; change (BitVec.ofInt 32 z).toInt = z
    rw [BitVec.toInt_ofInt]; unfold Int.bmod
    by_cases hz : 0 ≤ z
    · rw [Int.emod_eq_of_lt hz (by omega)]; dsimp only; split <;> omega
    · have hm : z % (2 ^ 32 : Nat) = z + (2 ^ 32 : Nat) := by
        calc z % (2 ^ 32 : Nat) = ((z + (2 ^ 32 : Nat)) + (2 ^ 32 : Nat) * (-1)) % (2 ^ 32 : Nat) := by congr 1; omega
          _ = (z + (2 ^ 32 : Nat)) % (2 ^ 32 : Nat) := Int.add_mul_emod_self_left _ _ _
          _ = z + (2 ^ 32 : Nat) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm]; dsimp only; split <;> omega
  refine ⟨hrt18Gen a18 (fun j hj => by have h := ha18 j hj; unfold Spec.ProbabilisticCT.mldsa44Gamma1 at h; omega),
    hrt20Gen a20 (fun j hj => by have h := ha20 j hj; unfold Spec.ProbabilisticCT.mldsa65Gamma1 at h; omega),
    hu18B, hu20B, hc44, hc65, hc87, ?_, ?_⟩
  · intro k hk
    dsimp only
    let zPoly : Spec.GoModel.MLDSA.poly := Array.ofFn fun j : Fin 256 =>
      i32 (Spec.ProbabilisticCT.mldsaMaskCoeff Spec.ProbabilisticCT.mldsa44Gamma1 (k j) + shift44)
    have hzGet : ∀ j : Nat, (hj : j < 256) →
        getArr zPoly (j : Int) = i32 (Spec.ProbabilisticCT.mldsaMaskCoeff Spec.ProbabilisticCT.mldsa44Gamma1 (k ⟨j, hj⟩) + shift44) := by
      intro j hj; rw [getArr_ofNat]; unfold Array.getD
      have hs : j < zPoly.size := by simp [zPoly, Array.size_ofFn, hj]
      rw [dif_pos hs]; exact Array.getElem_ofFn _ j hs
    have hzB : ∀ j : Nat, j < 256 → -131071 ≤ (getArr zPoly (j : Int)).toInt ∧ (getArr zPoly (j : Int)).toInt ≤ 131072 := by
      intro j hj; have hacc := hk ⟨j, hj⟩
      unfold Spec.ProbabilisticCT.mldsaZAccept Spec.ProbabilisticCT.mldsa44Gamma1 Spec.ProbabilisticCT.mldsa44Beta at hacc
      dsimp only at hacc
      split at hacc
      · rename_i hcond
        rw [hzGet j hj]; unfold Spec.ProbabilisticCT.mldsa44Gamma1
        rw [hi32Small _ (by omega) (by omega)]; omega
      · cases hacc
    have hrt := (hrt18Gen zPoly hzB).2
    intro j; rw [hrt j, hzGet j.val j.isLt, show (⟨j.val, j.isLt⟩ : Fin 256) = j from rfl]
    have hacc := hk j
    unfold Spec.ProbabilisticCT.mldsaZAccept Spec.ProbabilisticCT.mldsa44Gamma1 Spec.ProbabilisticCT.mldsa44Beta at hacc
    dsimp only at hacc
    split at hacc
    · rename_i hcond; unfold Spec.ProbabilisticCT.mldsa44Gamma1; exact hi32Small _ (by omega) (by omega)
    · cases hacc
  · intro k hk
    dsimp only
    let zPoly : Spec.GoModel.MLDSA.poly := Array.ofFn fun j : Fin 256 =>
      i32 (Spec.ProbabilisticCT.mldsaMaskCoeff Spec.ProbabilisticCT.mldsa65Gamma1 (k j) + shift65)
    have hzGet : ∀ j : Nat, (hj : j < 256) →
        getArr zPoly (j : Int) = i32 (Spec.ProbabilisticCT.mldsaMaskCoeff Spec.ProbabilisticCT.mldsa65Gamma1 (k ⟨j, hj⟩) + shift65) := by
      intro j hj; rw [getArr_ofNat]; unfold Array.getD
      have hs : j < zPoly.size := by simp [zPoly, Array.size_ofFn, hj]
      rw [dif_pos hs]; exact Array.getElem_ofFn _ j hs
    have hzB : ∀ j : Nat, j < 256 → -524287 ≤ (getArr zPoly (j : Int)).toInt ∧ (getArr zPoly (j : Int)).toInt ≤ 524288 := by
      intro j hj; have hacc := hk ⟨j, hj⟩
      unfold Spec.ProbabilisticCT.mldsaZAccept Spec.ProbabilisticCT.mldsa65Gamma1 Spec.ProbabilisticCT.mldsa65Beta at hacc
      dsimp only at hacc
      split at hacc
      · rename_i hcond
        rw [hzGet j hj]; unfold Spec.ProbabilisticCT.mldsa65Gamma1
        rw [hi32Small _ (by omega) (by omega)]; omega
      · cases hacc
    have hrt := (hrt20Gen zPoly hzB).2
    intro j; rw [hrt j, hzGet j.val j.isLt, show (⟨j.val, j.isLt⟩ : Fin 256) = j from rfl]
    have hacc := hk j
    unfold Spec.ProbabilisticCT.mldsaZAccept Spec.ProbabilisticCT.mldsa65Gamma1 Spec.ProbabilisticCT.mldsa65Beta at hacc
    dsimp only at hacc
    split at hacc
    · rename_i hcond; unfold Spec.ProbabilisticCT.mldsa65Gamma1; exact hi32Small _ (by omega) (by omega)
    · cases hacc

#print axioms Spec.Refinement.RootKEMSign.mldsa_packZ_unpackZ_refines

-- -----------------------------------------------------------------------------
-- 6.6 packHints / unpackHints / validHintBounds Refinement
-- -----------------------------------------------------------------------------

def mldsaPolyHintWeight (h : Array UInt8) (n : Nat) : Nat :=
  Spec.ProbabilisticCT.countRange n (fun j => getArr h (j : Int) != (0 : UInt8))

def mldsaTotalHintWeight (h : Array (Array UInt8)) : Nat → Nat
  | 0 => 0
  | k + 1 => mldsaTotalHintWeight h k + mldsaPolyHintWeight (getArr h (k : Int)) 256

private theorem mldsa6_u8_ofNat_small (n : Nat) (hn : n < 256) : (u8 (n : Int)).toNat = n := by
  unfold u8; change (BitVec.ofInt 8 (n : Int)).toNat = n; rw [BitVec.toNat_ofInt]; omega

private theorem mldsa6_u16_ofNat_small (n : Nat) (hn : n < 65536) : (u16 (n : Int)).toNat = n := by
  unfold u16; change (BitVec.ofInt 16 (n : Int)).toNat = n; rw [BitVec.toNat_ofInt]; omega

private theorem mldsa6_packPolyHints_loop (dst : GoSlice UInt8) (h : Array UInt8)
    (idx omega : Nat) (hdom : omega ≤ dst.len) (hd : dst.off + dst.len ≤ dst.data.size) :
    ∀ (n : Nat), n ≤ 256 → idx + mldsaPolyHintWeight h n ≤ omega →
      let r := forRange (0 : Int) (n : Int) ((idx : Int), dst) (fun j (cur, d) =>
        if (((((getArr h j != (0 : UInt8)) && decide ((0 : Int) ≤ cur)) && decide (cur < (omega : Int))) && decide (cur < sLen d))) then
          (cur + 1, sSet d cur (u8 j))
        else (cur, d))
      r.1 = ((idx + mldsaPolyHintWeight h n : Nat) : Int) ∧
      r.2.len = dst.len ∧ r.2.off = dst.off ∧ r.2.data.size = dst.data.size ∧
      (∀ p : Int, (p < (idx : Int) ∨ ((idx + mldsaPolyHintWeight h n : Nat) : Int) ≤ p) → sGet r.2 p = sGet dst p) ∧
      (∀ p : Nat, idx ≤ p → p < idx + mldsaPolyHintWeight h n → (sGet r.2 (p : Int)).toNat < n) ∧
      (∀ p q : Nat, idx ≤ p → p < q → q < idx + mldsaPolyHintWeight h n →
        (sGet r.2 (p : Int)).toNat < (sGet r.2 (q : Int)).toNat) ∧
      (∀ j : Nat, j < n →
        ((getArr h (j : Int) != (0 : UInt8)) = true ↔
          ∃ p : Nat, idx ≤ p ∧ p < idx + mldsaPolyHintWeight h n ∧ (sGet r.2 (p : Int)).toNat = j))
  | 0, _, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
    unfold mldsaPolyHintWeight Spec.ProbabilisticCT.countRange
    refine ⟨by omega, rfl, rfl, rfl, fun _ _ => rfl, fun _ h1 h2 => by omega,
      fun _ _ h1 h2 h3 => by omega, fun _ hj => by omega⟩
  | n + 1, hn, hwt => by
    have hstepW : mldsaPolyHintWeight h (n + 1) =
        mldsaPolyHintWeight h n + Spec.ProbabilisticCT.boolToNat (getArr h (n : Int) != (0 : UInt8)) := rfl
    have hleN : idx + mldsaPolyHintWeight h n ≤ omega := by
      cases getArr h (n : Int) != (0 : UInt8) <;> simp [Spec.ProbabilisticCT.boolToNat] at hstepW <;> omega
    have ih := mldsa6_packPolyHints_loop dst h idx omega hdom hd n (by omega) hleN
    dsimp only at ih ⊢
    rw [Int.ofNat_succ n, forRange_succ 0 (n : Int) _ _ (by omega)]
    generalize hrPrev : forRange (0 : Int) (n : Int) ((idx : Int), dst) _ = prev at ih ⊢
    rcases prev with ⟨cur, d⟩; dsimp only at ih ⊢
    have hcurEq := ih.1; subst hcurEq
    by_cases hnz : (getArr h (n : Int) != (0 : UInt8)) = true
    · have hW1 : mldsaPolyHintWeight h (n + 1) = mldsaPolyHintWeight h n + 1 := by rw [hstepW, hnz]; rfl
      have hcond : (((((getArr h (n : Int) != (0 : UInt8)) && decide ((0 : Int) ≤ ((idx + mldsaPolyHintWeight h n : Nat) : Int))) &&
          decide (((idx + mldsaPolyHintWeight h n : Nat) : Int) < (omega : Int))) &&
          decide (((idx + mldsaPolyHintWeight h n : Nat) : Int) < sLen d))) = true := by
        rw [hnz, decide_eq_true (by omega), decide_eq_true (by omega),
          decide_eq_true (by rw [sLen_eq_coe, ih.2.1]; omega)]; rfl
      rw [if_pos hcond]; dsimp only
      let pos := idx + mldsaPolyHintWeight h n
      have hwrite : sGet (sSet d (pos : Int) (u8 (n : Int))) (pos : Int) = u8 (n : Int) :=
        sGet_sSet_same d (pos : Int) (u8 (n : Int)) (by omega)
          (by rw [sLen_eq_coe, ih.2.1]; omega) (by rw [ih.2.2.1, ih.2.2.2.1]; omega)
      refine ⟨by omega, by rw [sSet_len, ih.2.1], by rw [sSet_off, ih.2.2.1],
        by rw [sSet_data_size, ih.2.2.2.1], ?_, ?_, ?_, ?_⟩
      · intro p hp; rw [sGet_sSet_other d (pos : Int) p _ (by omega)]; exact ih.2.2.2.2.1 p (by omega)
      · intro p hp1 hp2
        by_cases hpe : p = pos
        · subst hpe; rw [hwrite, mldsa6_u8_ofNat_small n (by omega)]; omega
        · rw [sGet_sSet_other d (pos : Int) (p : Int) _ (by omega)]
          exact Nat.lt_trans (ih.2.2.2.2.2.1 p hp1 (by omega)) (by omega)
      · intro p q hp1 hpq hq2
        by_cases hqe : q = pos
        · subst hqe
          rw [hwrite, mldsa6_u8_ofNat_small n (by omega), sGet_sSet_other d (pos : Int) (p : Int) _ (by omega)]
          exact ih.2.2.2.2.2.1 p hp1 (by omega)
        · rw [sGet_sSet_other d (pos : Int) (p : Int) _ (by omega), sGet_sSet_other d (pos : Int) (q : Int) _ (by omega)]
          exact ih.2.2.2.2.2.2.1 p q hp1 hpq (by omega)
      · intro j hj
        by_cases hjn : j = n
        · subst hjn
          constructor
          · intro _; exact ⟨pos, by omega, by omega, by rw [hwrite, mldsa6_u8_ofNat_small j (by omega)]⟩
          · intro _; exact hnz
        · constructor
          · intro hjnz
            rcases (ih.2.2.2.2.2.2.2 j (by omega)).mp hjnz with ⟨p, hp1, hp2, hpg⟩
            exact ⟨p, hp1, by omega, by rw [sGet_sSet_other d (pos : Int) (p : Int) _ (by omega)]; exact hpg⟩
          · intro ⟨p, hp1, hp2, hpg⟩
            by_cases hpe : p = pos
            · subst hpe; rw [hwrite, mldsa6_u8_ofNat_small n (by omega)] at hpg; omega
            · rw [sGet_sSet_other d (pos : Int) (p : Int) _ (by omega)] at hpg
              exact (ih.2.2.2.2.2.2.2 j (by omega)).mpr ⟨p, hp1, by omega, hpg⟩
    · have hnzF : (getArr h (n : Int) != (0 : UInt8)) = false := by
        cases hc : (getArr h (n : Int) != (0 : UInt8))
        · rfl
        · exact absurd hc hnz
      have hW0 : mldsaPolyHintWeight h (n + 1) = mldsaPolyHintWeight h n := by rw [hstepW, hnzF]; rfl
      rw [hnzF]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2.1, fun p hp => ih.2.2.2.2.1 p (by omega),
        fun p h1 h2 => Nat.lt_trans (ih.2.2.2.2.2.1 p h1 (by omega)) (by omega),
        fun p q h1 h2 h3 => ih.2.2.2.2.2.2.1 p q h1 h2 (by omega), fun j hj => ?_⟩
      by_cases hjn : j = n
      · subst hjn; rw [hnzF]; constructor
        · intro hf; cases hf
        · intro ⟨p, hp1, hp2, hpg⟩; have hlt := ih.2.2.2.2.2.1 p hp1 (by omega); omega
      · rw [hW0]; exact ih.2.2.2.2.2.2.2 j (by omega)

private theorem mldsa6_packPolyHints_spec (dst : GoSlice UInt8) (h : Array UInt8)
    (idx omega : Nat) (hdom : omega ≤ dst.len) (hd : dst.off + dst.len ≤ dst.data.size)
    (hwt : idx + mldsaPolyHintWeight h 256 ≤ omega) :
    let r := Spec.GoModel.MLDSA.packPolyHints dst h (idx : Int) (omega : Int)
    r.2 = ((idx + mldsaPolyHintWeight h 256 : Nat) : Int) ∧
    r.1.len = dst.len ∧ r.1.off = dst.off ∧ r.1.data.size = dst.data.size ∧
    (∀ p : Int, (p < (idx : Int) ∨ ((idx + mldsaPolyHintWeight h 256 : Nat) : Int) ≤ p) → sGet r.1 p = sGet dst p) ∧
    (∀ p : Nat, idx ≤ p → p < idx + mldsaPolyHintWeight h 256 → (sGet r.1 (p : Int)).toNat < 256) ∧
    (∀ p q : Nat, idx ≤ p → p < q → q < idx + mldsaPolyHintWeight h 256 →
      (sGet r.1 (p : Int)).toNat < (sGet r.1 (q : Int)).toNat) ∧
    (∀ j : Nat, j < 256 →
      ((getArr h (j : Int) != (0 : UInt8)) = true ↔
        ∃ p : Nat, idx ≤ p ∧ p < idx + mldsaPolyHintWeight h 256 ∧ (sGet r.1 (p : Int)).toNat = j)) := by
  unfold Spec.GoModel.MLDSA.packPolyHints
  dsimp only
  have hp := mldsa6_packPolyHints_loop dst h idx omega hdom hd 256 (Nat.le_refl 256) hwt
  dsimp only at hp
  rw [show ((256 : Nat) : Int) = 256 from rfl] at hp
  exact hp

private theorem mldsa6_packHints_body_eq_gen
    (f : GoSlice UInt8 → Array UInt8 → Int → Int → GoSlice UInt8 × Int)
    (h : Array (Array UInt8)) (omega : Int) :
    (fun (i : Int) (st : GoSlice UInt8 × Int) =>
      let (dst, idx) := st
      let (_m2, _r1) := f dst (getArr h i) idx omega
      if decide (omega + i < sLen _m2) then (sSet _m2 (omega + i) (u8 _r1), _r1) else (_m2, _r1)) =
    (fun (i : Int) (st : GoSlice UInt8 × Int) =>
      let p := f st.1 (getArr h i) st.2 omega
      if decide (omega + i < sLen p.1) then (sSet p.1 (omega + i) (u8 p.2), p.2) else p) := by
  funext i st
  rcases st with ⟨d, idx⟩
  rfl

private theorem mldsa6_packHints_body_eq (h : Array (Array UInt8)) (omega : Int) :
    (fun (i : Int) (st : GoSlice UInt8 × Int) =>
      let (dst, idx) := st
      let (_m2, _r1) := Spec.GoModel.MLDSA.packPolyHints dst (getArr h i) idx omega
      if decide (omega + i < sLen _m2) then (sSet _m2 (omega + i) (u8 _r1), _r1) else (_m2, _r1)) =
    (fun (i : Int) (st : GoSlice UInt8 × Int) =>
      let p := Spec.GoModel.MLDSA.packPolyHints st.1 (getArr h i) st.2 omega
      if decide (omega + i < sLen p.1) then (sSet p.1 (omega + i) (u8 p.2), p.2) else p) :=
  mldsa6_packHints_body_eq_gen Spec.GoModel.MLDSA.packPolyHints h omega

private theorem mldsa6_packHints_loop (dst : GoSlice UInt8) (h : Array (Array UInt8))
    (k omega : Nat) (hk : k ≤ 8) (homega : omega ≤ 128) (hdom : omega + k ≤ dst.len)
    (hd : dst.off + dst.len ≤ dst.data.size)
    (hzero : ∀ p : Nat, p < omega → sGet dst (p : Int) = 0) :
    ∀ (m : Nat), m ≤ k → mldsaTotalHintWeight h m ≤ omega →
      let r := forRange (0 : Int) (m : Int) (dst, (0 : Int)) (fun i st =>
        let p := Spec.GoModel.MLDSA.packPolyHints st.1 (getArr h i) st.2 (omega : Int)
        if decide ((omega : Int) + i < sLen p.1) then (sSet p.1 ((omega : Int) + i) (u8 p.2), p.2)
        else p)
      r.2 = (mldsaTotalHintWeight h m : Int) ∧
      r.1.len = dst.len ∧ r.1.off = dst.off ∧ r.1.data.size = dst.data.size ∧
      (∀ p : Nat, mldsaTotalHintWeight h m ≤ p → p < omega → sGet r.1 (p : Int) = 0) ∧
      (∀ i : Nat, i < m →
        (sGet r.1 ((omega + i : Nat) : Int)).toNat = mldsaTotalHintWeight h (i + 1) ∧
        (∀ p q : Nat, mldsaTotalHintWeight h i ≤ p → p < q → q < mldsaTotalHintWeight h (i + 1) →
          (sGet r.1 (p : Int)).toNat < (sGet r.1 (q : Int)).toNat) ∧
        (∀ j : Nat, j < 256 →
          ((getArr (getArr h (i : Int)) (j : Int) != (0 : UInt8)) = true ↔
            ∃ p : Nat, mldsaTotalHintWeight h i ≤ p ∧ p < mldsaTotalHintWeight h (i + 1) ∧
              (sGet r.1 (p : Int)).toNat = j)))
  | 0, _, _ => by
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
    exact ⟨rfl, rfl, rfl, rfl, fun p _ hp => hzero p hp, fun _ hi => by omega⟩
  | m + 1, hm, hwt => by
    have hleM : mldsaTotalHintWeight h m ≤ omega := by unfold mldsaTotalHintWeight at hwt; omega
    have ih := mldsa6_packHints_loop dst h k omega hk homega hdom hd hzero m (by omega) hleM
    dsimp only at ih ⊢
    rw [Int.ofNat_succ m, forRange_succ 0 (m : Int) _ _ (by omega)]
    generalize hrPrev : forRange (0 : Int) (m : Int) (dst, (0 : Int)) _ = prev at ih ⊢
    rcases prev with ⟨d, idx⟩; dsimp only at ih ⊢
    have hidxEq := ih.1; subst hidxEq
    have hp := mldsa6_packPolyHints_spec d (getArr h (m : Int)) (mldsaTotalHintWeight h m) omega
      (by rw [ih.2.1]; omega) (by rw [ih.2.1, ih.2.2.1, ih.2.2.2.1]; exact hd) hwt
    dsimp only at hp
    generalize hpack : Spec.GoModel.MLDSA.packPolyHints d (getArr h (m : Int)) (mldsaTotalHintWeight h m : Int) (omega : Int) = pp at hp ⊢
    rcases pp with ⟨d1, cur1⟩; dsimp only at hp ⊢
    have hcur1 : cur1 = (mldsaTotalHintWeight h (m + 1) : Int) := by unfold mldsaTotalHintWeight; exact hp.1
    rw [hcur1]
    have hcond : decide ((omega : Int) + (m : Int) < sLen d1) = true :=
      decide_eq_true (by rw [sLen_eq_coe, hp.2.1, ih.2.1]; omega)
    rw [if_pos hcond]; dsimp only
    rw [show (omega : Int) + (m : Int) = ((omega + m : Nat) : Int) by omega]
    have htailWrite : sGet (sSet d1 ((omega + m : Nat) : Int) (u8 (mldsaTotalHintWeight h (m + 1) : Int))) ((omega + m : Nat) : Int) =
        u8 (mldsaTotalHintWeight h (m + 1) : Int) :=
      sGet_sSet_same d1 _ _ (by omega) (by rw [sLen_eq_coe, hp.2.1, ih.2.1]; omega)
        (by rw [hp.2.2.1, hp.2.2.2.1, ih.2.2.1, ih.2.2.2.1]; omega)
    refine ⟨rfl, by rw [sSet_len, hp.2.1, ih.2.1], by rw [sSet_off, hp.2.2.1, ih.2.2.1],
      by rw [sSet_data_size, hp.2.2.2.1, ih.2.2.2.1], ?_, ?_⟩
    · intro p hp1 hp2
      rw [sGet_sSet_other d1 ((omega + m : Nat) : Int) (p : Int) _ (by omega),
        hp.2.2.2.2.1 (p : Int) (Or.inr (by unfold mldsaTotalHintWeight at hp1; omega))]
      exact ih.2.2.2.2.1 p (by unfold mldsaTotalHintWeight at hp1; omega) hp2
    · intro i hi
      by_cases him : i = m
      · subst him
        refine ⟨by rw [htailWrite, mldsa6_u8_ofNat_small _ (by omega)], ?_, ?_⟩
        · intro p q hp1 hpq hq2
          rw [sGet_sSet_other d1 ((omega + i : Nat) : Int) (p : Int) _ (by omega),
            sGet_sSet_other d1 ((omega + i : Nat) : Int) (q : Int) _ (by omega)]
          exact hp.2.2.2.2.2.2.1 p q hp1 hpq hq2
        · intro j hj
          have hmem := hp.2.2.2.2.2.2.2 j hj
          constructor
          · intro hnz; rcases hmem.mp hnz with ⟨p, hp1, hp2, hpg⟩
            exact ⟨p, hp1, hp2, by rw [sGet_sSet_other d1 ((omega + i : Nat) : Int) (p : Int) _ (by omega)]; exact hpg⟩
          · intro ⟨p, hp1, hp2, hpg⟩
            rw [sGet_sSet_other d1 ((omega + i : Nat) : Int) (p : Int) _ (by omega)] at hpg
            exact hmem.mpr ⟨p, hp1, hp2, hpg⟩
      · have hprev := ih.2.2.2.2.2 i (by omega)
        have hltW : mldsaTotalHintWeight h (i + 1) ≤ mldsaTotalHintWeight h m := by
          clear hprev hp htailWrite hpack hrPrev ih
          have hmono : ∀ a b : Nat, a ≤ b → mldsaTotalHintWeight h a ≤ mldsaTotalHintWeight h b := by
            intro a b hab; induction b with
            | zero =>
              have : a = 0 := by omega
              subst this; exact Nat.le_refl _
            | succ b' ihb =>
              by_cases ha : a = b' + 1
              · subst ha; exact Nat.le_refl _
              · show mldsaTotalHintWeight h a ≤ mldsaTotalHintWeight h b' + mldsaPolyHintWeight (getArr h (b' : Int)) 256
                have := ihb (by omega); omega
          exact hmono (i + 1) m (by omega)
        have hwt' : mldsaTotalHintWeight h m + mldsaPolyHintWeight (getArr h (m : Int)) 256 ≤ omega := hwt
        refine ⟨?_, ?_, ?_⟩
        · rw [sGet_sSet_other d1 ((omega + m : Nat) : Int) ((omega + i : Nat) : Int) _ (by omega),
            hp.2.2.2.2.1 ((omega + i : Nat) : Int) (Or.inr (by omega))]; exact hprev.1
        · intro p q hp1 hpq hq2
          rw [sGet_sSet_other d1 ((omega + m : Nat) : Int) (p : Int) _ (by omega),
            sGet_sSet_other d1 ((omega + m : Nat) : Int) (q : Int) _ (by omega),
            hp.2.2.2.2.1 (p : Int) (Or.inl (by omega)), hp.2.2.2.2.1 (q : Int) (Or.inl (by omega))]
          exact hprev.2.1 p q hp1 hpq hq2
        · intro j hj
          have hm0 := hprev.2.2 j hj
          constructor
          · intro hnz; rcases hm0.mp hnz with ⟨p, hp1, hp2, hpg⟩
            exact ⟨p, hp1, hp2, by
              rw [sGet_sSet_other d1 ((omega + m : Nat) : Int) (p : Int) _ (by omega),
                hp.2.2.2.2.1 (p : Int) (Or.inl (by omega))]; exact hpg⟩
          · intro ⟨p, hp1, hp2, hpg⟩
            rw [sGet_sSet_other d1 ((omega + m : Nat) : Int) (p : Int) _ (by omega),
              hp.2.2.2.2.1 (p : Int) (Or.inl (by omega))] at hpg
            exact hm0.mpr ⟨p, hp1, hp2, hpg⟩

private theorem mldsa6_unpackPolyHintSlice_ok (indices : GoSlice UInt8)
    (hinc : ∀ p q : Nat, p < q → q < indices.len → (sGet indices (p : Int)).toNat < (sGet indices (q : Int)).toNat) :
    ∀ (m lo : Nat) (dst : Array UInt8),
      lo + m = indices.len → dst.size = 256 →
      ∃ res : Array UInt8,
        forRangeCtl (lo : Int) ((lo + m : Nat) : Int) dst (fun j d =>
          let pos := sGet indices j
          let posInt := u8ToInt pos
          if (((decide (posInt < 0) || decide (256 ≤ posInt)) ||
              (decide (0 < j) && decide (pos ≤ sGet indices (j - 1))))) then
            LoopCtl.ret (d, false)
          else LoopCtl.cont (setArr d posInt 1)) = LoopCtl.cont res ∧
        res.size = 256 ∧
        (∀ k : Nat, k < 256 →
          ((∃ p : Nat, lo ≤ p ∧ p < lo + m ∧ (sGet indices (p : Int)).toNat = k) → getArr res (k : Int) = 1) ∧
          (¬(∃ p : Nat, lo ≤ p ∧ p < lo + m ∧ (sGet indices (p : Int)).toNat = k) → getArr res (k : Int) = getArr dst (k : Int)))
  | 0, lo, dst, _, hd => by
    rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)]
    exact ⟨dst, rfl, hd, fun _ _ => ⟨fun ⟨_, h1, h2, _⟩ => by omega, fun _ => rfl⟩⟩
  | m + 1, lo, dst, hlen, hd => by
    rw [mldsa6_forRangeCtl_step (lo : Int) ((lo + (m + 1) : Nat) : Int) dst _ (by omega)]
    dsimp only
    have hposLt : (sGet indices (lo : Int)).toNat < 256 := (sGet indices (lo : Int)).toBitVec.isLt
    have h1 : decide (u8ToInt (sGet indices (lo : Int)) < 0) = false :=
      decide_eq_false (by unfold u8ToInt; rw [Int.ofNat_eq_coe]; omega)
    have h2 : decide (256 ≤ u8ToInt (sGet indices (lo : Int))) = false :=
      decide_eq_false (by unfold u8ToInt; rw [Int.ofNat_eq_coe]; omega)
    have h3 : (decide (0 < (lo : Int)) && decide (sGet indices (lo : Int) ≤ sGet indices ((lo : Int) - 1))) = false := by
      by_cases hlo0 : lo = 0
      · subst hlo0; rw [decide_eq_false (by omega), Bool.false_and]
      · rw [decide_eq_true (by omega), Bool.true_and]
        have hlt := hinc (lo - 1) lo (by omega) (by omega)
        rw [show (lo : Int) - 1 = ((lo - 1 : Nat) : Int) by omega]
        exact decide_eq_false (by change ¬ ((sGet indices (lo : Int)).toNat ≤ (sGet indices ((lo - 1 : Nat) : Int)).toNat); omega)
    rw [h1, h2, h3, show (false || false || false) = false from rfl, if_neg Bool.false_ne_true]
    let d1 := setArr dst (u8ToInt (sGet indices (lo : Int))) (1 : UInt8)
    rw [show (lo : Int) + 1 = ((lo + 1 : Nat) : Int) by omega,
      show ((lo + (m + 1) : Nat) : Int) = (((lo + 1) + m : Nat) : Int) by omega]
    rcases mldsa6_unpackPolyHintSlice_ok indices hinc m (lo + 1) d1 (by omega) (by rw [size_setArr, hd])
      with ⟨res, hres, hsz, hget⟩
    refine ⟨res, hres, hsz, fun k hk => ⟨?_, ?_⟩⟩
    · intro ⟨p, hp1, hp2, hpg⟩
      by_cases hplo : p = lo
      · subst hplo
        by_cases htail : ∃ q : Nat, p + 1 ≤ q ∧ q < p + 1 + m ∧ (sGet indices (q : Int)).toNat = k
        · exact (hget k hk).1 htail
        · rw [(hget k hk).2 htail]; dsimp only [d1]; unfold u8ToInt; rw [Int.ofNat_eq_coe, hpg]
          exact getArr_setArr_same dst k 1 (by omega)
      · exact (hget k hk).1 ⟨p, by omega, by omega, hpg⟩
    · intro hnot
      have hnotTail : ¬(∃ q : Nat, lo + 1 ≤ q ∧ q < lo + 1 + m ∧ (sGet indices (q : Int)).toNat = k) := by
        intro ⟨q, hq1, hq2, hqg⟩; exact hnot ⟨q, by omega, by omega, hqg⟩
      have hne : (sGet indices (lo : Int)).toNat ≠ k := by
        intro heq; exact hnot ⟨lo, by omega, by omega, heq⟩
      rw [(hget k hk).2 hnotTail]; dsimp only [d1]; unfold u8ToInt; rw [Int.ofNat_eq_coe]
      exact getArr_setArr_ne dst _ k 1 hne

private theorem mldsa6_unpackHints_loop_ok (src : GoSlice UInt8) (h : Array (Array UInt8))
    (k omega : Nat) (hk : k ≤ 8) (homega : omega ≤ 128) (hslen : sLen src = (omega + k : Nat))
    (hwt : mldsaTotalHintWeight h k ≤ omega)
    (hbin : ∀ i : Nat, i < k → ∀ j : Nat, j < 256 → getArr (getArr h (i : Int)) (j : Int) = 0 ∨ getArr (getArr h (i : Int)) (j : Int) = 1)
    (hsrcProps : ∀ i : Nat, i < k →
      (sGet src ((omega + i : Nat) : Int)).toNat = mldsaTotalHintWeight h (i + 1) ∧
      (∀ p q : Nat, mldsaTotalHintWeight h i ≤ p → p < q → q < mldsaTotalHintWeight h (i + 1) →
        (sGet src (p : Int)).toNat < (sGet src (q : Int)).toNat) ∧
      (∀ j : Nat, j < 256 →
        ((getArr (getArr h (i : Int)) (j : Int) != (0 : UInt8)) = true ↔
          ∃ p : Nat, mldsaTotalHintWeight h i ≤ p ∧ p < mldsaTotalHintWeight h (i + 1) ∧
            (sGet src (p : Int)).toNat = j))) :
    ∀ (m lo : Nat) (hAcc : Array (Array UInt8)),
      lo + m = k → k ≤ hAcc.size →
      (∀ i : Nat, lo ≤ i → i < k → (getArr hAcc (i : Int)).size = 256 ∧ ∀ j : Nat, j < 256 → getArr (getArr hAcc (i : Int)) (j : Int) = 0) →
      ∃ hOut : Array (Array UInt8),
        forRangeCtl (lo : Int) ((lo + m : Nat) : Int) (hAcc, (mldsaTotalHintWeight h lo : Int)) (fun i (hA, idx) =>
          let tail := Spec.GoModel.MLDSA.sliceRange src (omega : Int) (sLen src)
          let end_go := u8ToInt (sGet tail i)
          let (m33, cond32) := Spec.GoModel.MLDSA.unpackPolyHintStep (getArr hA i) src #[u16 idx, u16 end_go, u16 (omega : Int)]
          let hA := setArr hA i m33
          if !cond32 then LoopCtl.ret (hA, false)
          else LoopCtl.cont (hA, end_go)) = LoopCtl.cont (hOut, (mldsaTotalHintWeight h k : Int)) ∧
        hOut.size = hAcc.size ∧
        (∀ i : Nat, lo ≤ i → i < k → (getArr hOut (i : Int)).size = 256 ∧
          ∀ j : Nat, j < 256 → getArr (getArr hOut (i : Int)) (j : Int) = getArr (getArr h (i : Int)) (j : Int)) ∧
        (∀ i : Nat, i < lo → getArr hOut (i : Int) = getArr hAcc (i : Int))
  | 0, lo, hAcc, hsum, _, _ => by
    have hEq : lo = k := by omega
    rw [Nat.add_zero, mldsa6_forRangeCtl_empty _ _ _ _ (by omega)]
    exact ⟨hAcc, by rw [hEq], rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | m + 1, lo, hAcc, hsum, hsz, hzeroAcc => by
    rw [mldsa6_forRangeCtl_step (lo : Int) ((lo + (m + 1) : Nat) : Int) _ _ (by omega)]
    dsimp only
    have htailEq : Spec.GoModel.MLDSA.sliceRange src (omega : Int) (sLen src) = subSlice src (omega : Int) (sLen src) :=
      mldsa6_sliceRange_eq src (omega : Int) (sLen src) (by omega) (by omega) (by omega)
    rw [htailEq, sGet_subSlice src (omega : Int) (sLen src) (lo : Int) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hloProps := hsrcProps lo (by omega)
    rw [show (omega : Int) + (lo : Int) = ((omega + lo : Nat) : Int) by omega]
    have hendEq : u8ToInt (sGet src ((omega + lo : Nat) : Int)) = (mldsaTotalHintWeight h (lo + 1) : Int) := by
      unfold u8ToInt; rw [hloProps.1]; rfl
    rw [hendEq]
    have hmono : mldsaTotalHintWeight h (lo + 1) ≤ mldsaTotalHintWeight h k := by
      have hm : ∀ a b : Nat, a ≤ b → mldsaTotalHintWeight h a ≤ mldsaTotalHintWeight h b := by
        intro a b hab; induction b with
        | zero =>
          have : a = 0 := by omega
          subst this; exact Nat.le_refl _
        | succ b' ihb =>
          by_cases ha : a = b' + 1
          · subst ha; exact Nat.le_refl _
          · show mldsaTotalHintWeight h a ≤ mldsaTotalHintWeight h b' + mldsaPolyHintWeight (getArr h (b' : Int)) 256
            have := ihb (by omega); omega
      exact hm (lo + 1) k (by omega)
    have hle1 : mldsaTotalHintWeight h lo ≤ mldsaTotalHintWeight h (lo + 1) := by
      show mldsaTotalHintWeight h lo ≤ mldsaTotalHintWeight h lo + mldsaPolyHintWeight (getArr h (lo : Int)) 256; omega
    have hstepUnpack : ∃ polyOut : Array UInt8,
        Spec.GoModel.MLDSA.unpackPolyHintStep (getArr hAcc (lo : Int)) src
          #[u16 (mldsaTotalHintWeight h lo : Int), u16 (mldsaTotalHintWeight h (lo + 1) : Int), u16 (omega : Int)] = (polyOut, true) ∧
        polyOut.size = 256 ∧
        ∀ j : Nat, j < 256 → getArr polyOut (j : Int) = getArr (getArr h (lo : Int)) (j : Int) := by
      unfold Spec.GoModel.MLDSA.unpackPolyHintStep; dsimp only
      have ha0 : u16ToInt (getArr #[u16 (mldsaTotalHintWeight h lo : Int), u16 (mldsaTotalHintWeight h (lo + 1) : Int), u16 (omega : Int)] 0) =
          (mldsaTotalHintWeight h lo : Int) := by
        change u16ToInt (u16 (mldsaTotalHintWeight h lo : Int)) = _; unfold u16ToInt; rw [mldsa6_u16_ofNat_small _ (by omega)]; rfl
      have ha1 : u16ToInt (getArr #[u16 (mldsaTotalHintWeight h lo : Int), u16 (mldsaTotalHintWeight h (lo + 1) : Int), u16 (omega : Int)] 1) =
          (mldsaTotalHintWeight h (lo + 1) : Int) := by
        change u16ToInt (u16 (mldsaTotalHintWeight h (lo + 1) : Int)) = _; unfold u16ToInt; rw [mldsa6_u16_ofNat_small _ (by omega)]; rfl
      have ha2 : u16ToInt (getArr #[u16 (mldsaTotalHintWeight h lo : Int), u16 (mldsaTotalHintWeight h (lo + 1) : Int), u16 (omega : Int)] 2) =
          (omega : Int) := by
        change u16ToInt (u16 (omega : Int)) = _; unfold u16ToInt; rw [mldsa6_u16_ofNat_small _ (by omega)]; rfl
      rw [ha0, ha1, ha2]
      have hbadF : ((((decide ((mldsaTotalHintWeight h lo : Int) < 0) ||
          decide ((mldsaTotalHintWeight h (lo + 1) : Int) < (mldsaTotalHintWeight h lo : Int))) ||
          decide ((omega : Int) < (mldsaTotalHintWeight h (lo + 1) : Int))) ||
          decide (sLen src < (mldsaTotalHintWeight h (lo + 1) : Int)))) = false := by
        rw [decide_eq_false (by omega), decide_eq_false (by omega),
          decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      rw [hbadF, if_neg Bool.false_ne_true]
      rw [mldsa6_sliceRange_eq src _ _ (by omega) (by omega) (by omega)]
      unfold Spec.GoModel.MLDSA.unpackPolyHintSlice
      let sub := subSlice src (mldsaTotalHintWeight h lo : Int) (mldsaTotalHintWeight h (lo + 1) : Int)
      have hsubLen : sub.len = mldsaTotalHintWeight h (lo + 1) - mldsaTotalHintWeight h lo := by
        unfold sub subSlice; dsimp only; simp only [Int.toNat_ofNat]
      have hsubInc : ∀ p q : Nat, p < q → q < sub.len → (sGet sub (p : Int)).toNat < (sGet sub (q : Int)).toNat := by
        intro p q hpq hq
        rw [sGet_subSlice src _ _ (p : Int) (by omega) (by omega) (by omega) (by omega) (by omega),
          sGet_subSlice src _ _ (q : Int) (by omega) (by omega) (by omega) (by omega) (by omega)]
        rw [show (mldsaTotalHintWeight h lo : Int) + (p : Int) = ((mldsaTotalHintWeight h lo + p : Nat) : Int) by omega,
          show (mldsaTotalHintWeight h lo : Int) + (q : Int) = ((mldsaTotalHintWeight h lo + q : Nat) : Int) by omega]
        exact hloProps.2.1 _ _ (by omega) (by omega) (by omega)
      rcases mldsa6_unpackPolyHintSlice_ok sub hsubInc sub.len 0 (getArr hAcc (lo : Int)) (by omega)
        (hzeroAcc lo (Nat.le_refl lo) (by omega)).1 with ⟨polyOut, hpolyLoop, hpolySz, hpolyGet⟩
      dsimp only at hpolyLoop ⊢
      rw [show ((0 : Nat) : Int) = 0 from rfl, show ((0 + sub.len : Nat) : Int) = sLen sub by rw [sLen_eq_coe, Nat.zero_add]] at hpolyLoop
      have hsubEq : forRangeCtl (0 : Int) (sLen sub) (getArr hAcc (lo : Int)) (fun j d =>
          if (((decide (u8ToInt (sGet sub j) < 0) || decide (256 ≤ u8ToInt (sGet sub j))) ||
              (decide (0 < j) && decide (sGet sub j ≤ sGet sub (j - 1))))) then
            LoopCtl.ret (d, false)
          else LoopCtl.cont (setArr d (u8ToInt (sGet sub j)) 1)) = LoopCtl.cont polyOut := hpolyLoop
      rw [hsubEq]
      refine ⟨polyOut, rfl, hpolySz, fun j hj => ?_⟩
      have hmem := hloProps.2.2 j hj
      rcases hbin lo (by omega) j hj with hz | ho
      · have hnot : ¬ (∃ p : Nat, 0 ≤ p ∧ p < 0 + sub.len ∧ (sGet sub (p : Int)).toNat = j) := by
          intro ⟨p, _, hp2, hpg⟩
          rw [sGet_subSlice src _ _ (p : Int) (by omega) (by omega) (by omega) (by omega) (by omega),
            show (mldsaTotalHintWeight h lo : Int) + (p : Int) = ((mldsaTotalHintWeight h lo + p : Nat) : Int) by omega] at hpg
          have htrue := hmem.mpr ⟨mldsaTotalHintWeight h lo + p, by omega, by omega, hpg⟩
          rw [hz] at htrue; cases htrue
        rw [(hpolyGet j hj).2 hnot, (hzeroAcc lo (Nat.le_refl lo) (by omega)).2 j hj, hz]
      · have hex : ∃ p : Nat, 0 ≤ p ∧ p < 0 + sub.len ∧ (sGet sub (p : Int)).toNat = j := by
          have htrue : (getArr (getArr h (lo : Int)) (j : Int) != (0 : UInt8)) = true := by rw [ho]; decide
          rcases hmem.mp htrue with ⟨p, hp1, hp2, hpg⟩
          refine ⟨p - mldsaTotalHintWeight h lo, by omega, by omega, ?_⟩
          rw [sGet_subSlice src _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
          rw [show (mldsaTotalHintWeight h lo : Int) + ((p - mldsaTotalHintWeight h lo : Nat) : Int) = (p : Int) by omega]
          exact hpg
        rw [(hpolyGet j hj).1 hex, ho]
    rcases hstepUnpack with ⟨polyOut, hstepEq, hpolySz, hpolyGet⟩
    rw [hstepEq]; dsimp only
    rw [show (!true) = false from rfl, if_neg Bool.false_ne_true]
    dsimp only
    rw [show (lo : Int) + 1 = ((lo + 1 : Nat) : Int) by omega,
      show ((lo + (m + 1) : Nat) : Int) = (((lo + 1) + m : Nat) : Int) by omega]
    let hAcc1 := setArr hAcc (lo : Int) polyOut
    rcases mldsa6_unpackHints_loop_ok src h k omega hk homega hslen hwt hbin hsrcProps m (lo + 1) hAcc1
        (by omega) (by rw [size_setArr]; exact hsz)
        (fun i h1 h2 => by rw [getArr_setArr_ne hAcc lo i _ (by omega)]; exact hzeroAcc i (by omega) h2)
      with ⟨hOut, hOutLoop, hOutSz, hOutGet, hOutPres⟩
    rw [htailEq] at hOutLoop
    refine ⟨hOut, hOutLoop, by rw [hOutSz, size_setArr], fun i h1 h2 => ?_, fun i hi => ?_⟩
    · by_cases hilo : i = lo
      · subst hilo; rw [hOutPres i (by omega), getArr_setArr_same hAcc i _ (by omega)]; exact ⟨hpolySz, hpolyGet⟩
      · exact hOutGet i (by omega) h2
    · rw [hOutPres i (by omega), getArr_setArr_ne hAcc lo i _ (by omega)]

theorem mldsa_packHints_unpackHints_refines (dstBuf : GoSlice UInt8)
    (h hInit : Array (Array UInt8)) (k omega : Nat)
    (hk : k ≤ 8) (homega : omega ≤ 128)
    (hdstLen : sLen dstBuf = (omega + k : Nat)) (hdstBuf : dstBuf.off + dstBuf.len ≤ dstBuf.data.size)
    (hhInit : k ≤ hInit.size ∧ ∀ i : Nat, i < k →
      (getArr hInit (i : Int)).size = 256 ∧ ∀ j : Nat, j < 256 → getArr (getArr hInit (i : Int)) (j : Int) = 0)
    (hbin : ∀ i : Nat, i < k → ∀ j : Nat, j < 256 →
      getArr (getArr h (i : Int)) (j : Int) = 0 ∨ getArr (getArr h (i : Int)) (j : Int) = 1)
    (hwt : mldsaTotalHintWeight h k ≤ omega) :
    (Spec.GoModel.MLDSA.validHintBounds 4 80 84 = true ∧
     Spec.GoModel.MLDSA.validHintBounds 6 55 61 = true ∧
     Spec.GoModel.MLDSA.validHintBounds 8 75 83 = true ∧
     Spec.GoModel.MLDSA.validHintBounds (k : Int) (omega : Int) (sLen dstBuf) = true) ∧
    (let packed := Spec.GoModel.MLDSA.packHints dstBuf h (k : Int) (omega : Int)
     let (unpacked, ok) := Spec.GoModel.MLDSA.unpackHints hInit packed (k : Int) (omega : Int)
     let totalW := mldsaTotalHintWeight h k
     packed.len = dstBuf.len ∧ ok = true ∧
     Spec.SubtleExt.isZeroized (0 : UInt8) (omega - totalW) (fun p => sGet packed ((totalW + p : Nat) : Int)) ∧
     ∀ i : Nat, i < k →
       (getArr unpacked (i : Int)).size = 256 ∧
       Spec.ProbabilisticCT.countRange 256 (fun j => getArr (getArr unpacked (i : Int)) (j : Int) != (0 : UInt8)) =
         Spec.ProbabilisticCT.countRange 256 (fun j => getArr (getArr h (i : Int)) (j : Int) != (0 : UInt8)) ∧
       ∀ j : Fin 256, getArr (getArr unpacked (i : Int)) (j.val : Int) = getArr (getArr h (i : Int)) (j.val : Int)) ∧
    (∀ badSrc : GoSlice UInt8, sLen badSrc ≠ (omega + k : Nat) →
      (Spec.GoModel.MLDSA.unpackHints hInit badSrc (k : Int) (omega : Int)).2 = false) := by
  have hvalid : Spec.GoModel.MLDSA.validHintBounds (k : Int) (omega : Int) (sLen dstBuf) = true := by
    unfold Spec.GoModel.MLDSA.validHintBounds
    rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_true (by omega),
      decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
  refine ⟨⟨by decide, by decide, by decide, hvalid⟩, ?_, ?_⟩
  · unfold Spec.GoModel.MLDSA.packHints
    have hnotBad : (!(Spec.GoModel.MLDSA.validHintBounds (k : Int) (omega : Int) (sLen dstBuf)) ||
        decide (sLen dstBuf < (omega : Int))) = false := by
      rw [hvalid, decide_eq_false (by omega)]; rfl
    rw [hnotBad, if_neg Bool.false_ne_true]
    have hclrBound : (if decide (((omega : Int) + (k : Int)) < sLen dstBuf) then ((omega : Int) + (k : Int)) else sLen dstBuf) =
        ((omega + k : Nat) : Int) := by
      rw [hdstLen, decide_eq_false (by omega), if_neg Bool.false_ne_true]
    have hkBound : (if decide ((k : Int) < 8) then (k : Int) else 8) = (k : Int) := by
      by_cases hlt : (k : Int) < 8
      · rw [decide_eq_true hlt, if_pos rfl]
      · rw [decide_eq_false hlt, if_neg Bool.false_ne_true]; omega
    rw [hclrBound, hkBound]
    have hclr := forRange_clearBytes_loop dstBuf hdstBuf (omega + k) (by rw [sLen_eq_coe] at hdstLen; omega)
    dsimp only at hclr
    generalize hclrDef : forRange (0 : Int) ((omega + k : Nat) : Int) dstBuf (fun i s => sSet s i 0) = cleared at hclr ⊢
    dsimp (config := { iota := false }) only
    have hbodyEq := mldsa6_packHints_body_eq h (omega : Int)
    have hpackL := mldsa6_packHints_loop cleared h k omega hk homega (by rw [hclr.1]; rw [sLen_eq_coe] at hdstLen; omega)
      (by rw [hclr.1, hclr.2.1, hclr.2.2.1]; exact hdstBuf) (fun p hp => hclr.2.2.2 p (by omega)) k (Nat.le_refl k) hwt
    dsimp only at hpackL
    rw [hbodyEq]
    generalize hpackDef : forRange (0 : Int) (k : Int) (cleared, (0 : Int)) _ = packRes at hpackL ⊢
    rcases packRes with ⟨packed, finalIdx⟩; dsimp only at hpackL ⊢
    have hpackedLen : sLen packed = (omega + k : Nat) := by
      rw [sLen_eq_coe, hpackL.2.1, hclr.1]; rw [sLen_eq_coe] at hdstLen; exact hdstLen
    unfold Spec.GoModel.MLDSA.unpackHints
    have hvP : Spec.GoModel.MLDSA.validHintBounds (k : Int) (omega : Int) (sLen packed) = true := by
      rw [hpackedLen, ← hdstLen]; exact hvalid
    have hnotBadU : (!(Spec.GoModel.MLDSA.validHintBounds (k : Int) (omega : Int) (sLen packed)) ||
        (sLen packed != ((omega : Int) + (k : Int)))) = false := by
      rw [hvP, hpackedLen, show ((omega + k : Nat) : Int) = (omega : Int) + (k : Int) by omega, bne_self_eq_false]; rfl
    rw [hnotBadU, if_neg Bool.false_ne_true]
    have htailEq : Spec.GoModel.MLDSA.sliceRange packed (omega : Int) (sLen packed) =
        subSlice packed (omega : Int) (sLen packed) :=
      mldsa6_sliceRange_eq packed (omega : Int) (sLen packed) (by omega) (by omega) (by omega)
    have htailLen : sLen (Spec.GoModel.MLDSA.sliceRange packed (omega : Int) (sLen packed)) = (k : Int) := by
      rw [htailEq, sLen_subSlice packed _ _ (by omega) (by omega), hpackedLen]; omega
    have hnotBadT : (decide (sLen (Spec.GoModel.MLDSA.sliceRange packed (omega : Int) (sLen packed)) < (k : Int)) ||
        decide (8 < (k : Int))) = false := by
      rw [htailLen, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    dsimp only
    rw [hnotBadT, if_neg Bool.false_ne_true]
    rcases mldsa6_unpackHints_loop_ok packed h k omega hk homega hpackedLen hwt hbin hpackL.2.2.2.2.2 k 0 hInit
      (by omega) hhInit.1 (fun i _ hi => hhInit.2 i hi) with ⟨hOut, hOutLoop, _, hOutGet, _⟩
    have hloopM : forRangeCtl (0 : Int) (k : Int) (hInit, (0 : Int)) (fun i (hA, idx) =>
        let end_go := u8ToInt (sGet (Spec.GoModel.MLDSA.sliceRange packed (omega : Int) (sLen packed)) i)
        let (m33, cond32) := Spec.GoModel.MLDSA.unpackPolyHintStep (getArr hA i) packed #[u16 idx, u16 end_go, u16 (omega : Int)]
        let hA := setArr hA i m33
        if !cond32 then LoopCtl.ret (hA, false) else LoopCtl.cont (hA, end_go)) =
        LoopCtl.cont (hOut, (mldsaTotalHintWeight h k : Int)) := by
      have hkEq : (k : Int) = ((0 + k : Nat) : Int) := by omega
      rw [hkEq]
      exact hOutLoop
    rw [hloopM]
    dsimp only
    have hpadZero : Spec.GoModel.MLDSA.allZeroBytes (Spec.GoModel.MLDSA.sliceRange packed (mldsaTotalHintWeight h k : Int) (omega : Int)) = true := by
      rw [mldsa6_sliceRange_eq packed _ _ (by omega) (by omega) (by omega)]
      rw [(mldsa_constants_and_allZeroBytes_refines _ 0 0).2.2.2.2.2.2.2.2.1]
      unfold Spec.SubtleExt.isZeroized
      intro p hp
      have hlenSub : (subSlice packed (mldsaTotalHintWeight h k : Int) (omega : Int)).len = omega - mldsaTotalHintWeight h k := by
        unfold subSlice; dsimp only; simp only [Int.toNat_ofNat]
      rw [hlenSub] at hp
      dsimp only
      rw [sGet_subSlice packed _ _ (p : Int) (by omega) (by omega) (by omega) (by omega) (by omega),
        show (mldsaTotalHintWeight h k : Int) + (p : Int) = ((mldsaTotalHintWeight h k + p : Nat) : Int) by omega]
      exact hpackL.2.2.2.2.1 _ (by omega) (by omega)
    refine ⟨by rw [hpackL.2.1, hclr.1], hpadZero, ?_, ?_⟩
    · unfold Spec.SubtleExt.isZeroized
      intro p hp; exact hpackL.2.2.2.2.1 (mldsaTotalHintWeight h k + p) (by omega) (by omega)
    · intro i hi
      have hgi := hOutGet i (by omega) hi
      refine ⟨hgi.1, ?_, fun j => hgi.2 j.val j.isLt⟩
      have hcongr : ∀ m : Nat, m ≤ 256 →
          Spec.ProbabilisticCT.countRange m (fun j => getArr (getArr hOut (i : Int)) (j : Int) != (0 : UInt8)) =
          Spec.ProbabilisticCT.countRange m (fun j => getArr (getArr h (i : Int)) (j : Int) != (0 : UInt8)) := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m' ihm => intro hm; simp only [Spec.ProbabilisticCT.countRange, ihm (by omega), hgi.2 m' (by omega)]
      exact hcongr 256 (Nat.le_refl 256)
  · intro badSrc hne
    unfold Spec.GoModel.MLDSA.unpackHints
    have hneq : (sLen badSrc != ((omega : Int) + (k : Int))) = true := by
      simp only [bne_iff_ne, ne_eq]; intro heq; apply hne; omega
    rw [hneq, Bool.or_true, if_pos rfl]

#print axioms Spec.Refinement.RootKEMSign.mldsa_packHints_unpackHints_refines

-- -----------------------------------------------------------------------------
-- 6.7 MLDSADecompose / MLDSAUseHint / unpackT0 <-> Spec.ProbabilisticCT Bridge
-- -----------------------------------------------------------------------------

private theorem mldsa6_decompose95232_eq_int (r : UInt32) (hr : r.toNat < Spec.MLDSA.qNat) :
    ((Spec.GoModel.Kernels.MLDSADecompose95232 r).1.toNat : Int) =
      Spec.ProbabilisticCT.mldsaHighBitsInt Spec.MLDSA.gamma2Low (r.toNat : Int) ∧
    (Spec.GoModel.Kernels.MLDSADecompose95232 r).2.toInt =
      Spec.ProbabilisticCT.mldsaLowBitsInt Spec.MLDSA.gamma2Low (r.toNat : Int) := by
  have hkd := kernels_mldsa_decompose_refines r hr
  have hrBv : BitVec.ult r.toBitVec (BitVec.ofNat 32 8380417) = true := (bv32_ult_iff _ _).mpr hr
  have hc := Spec.mldsaDecompose95232Packed_correct r.toBitVec hrBv
  dsimp only at hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  unfold Spec.GoModel.Kernels.MLDSADecompose95232; dsimp only
  have h1Bv : (u64ToU32 (shrU64 (Spec.GoModel.Kernels.MLDSADecompose95232Packed r) 32)).toBitVec =
      (Spec.mldsaDecompose95232Packed r.toBitVec >>> 32).truncate 32 := by
    rw [u64ToU32_toBitVec, shrU64_toBitVec _ 32 (by decide), hkd.1]
  have h0Bv : (u32ToI32 (u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose95232Packed r))).toBitVec =
      (Spec.mldsaDecompose95232Packed r.toBitVec).truncate 32 := by
    change (u64ToU32 _).toBitVec = _; rw [u64ToU32_toBitVec, hkd.1]
  have hr1Lt : (Spec.mldsaDecompose95232Packed r.toBitVec >>> 32).toNat < 44 :=
    (bv64_ult_iff _ _).mp hc.1.1.1.1.2
  have h1Nat : (u64ToU32 (shrU64 (Spec.GoModel.Kernels.MLDSADecompose95232Packed r) 32)).toNat =
      (Spec.mldsaDecompose95232Packed r.toBitVec >>> 32).toNat := by
    rw [uint32_toNat_eq_bv, h1Bv, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32)]
  have h0Sign : (((Spec.mldsaDecompose95232Packed r.toBitVec).truncate 32).signExtend 64).toInt =
      ((Spec.mldsaDecompose95232Packed r.toBitVec).truncate 32).toInt := by
    rw [BitVec.toInt_signExtend, show min 64 32 = 32 from rfl, BitVec.toInt_eq_toNat_cond]
    have hx := ((Spec.mldsaDecompose95232Packed r.toBitVec).truncate 32).isLt
    split
    · unfold Int.bmod; rw [Int.emod_eq_of_lt (by omega) (by omega)]; dsimp only; split <;> omega
    · unfold Int.bmod; rw [Int.emod_eq_of_lt (by omega) (by omega)]; dsimp only; split <;> omega
  have hr0Lo : -95232 ≤ (u32ToI32 (u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose95232Packed r))).toInt := by
    rw [int32_toInt_eq_bv, h0Bv, ← h0Sign]
    have h := (bv64_sle_iff _ _).mp hc.1.1.1.2; rw [show (BitVec.ofInt 64 (-95232)).toInt = -95232 by decide] at h; exact h
  have hr0Hi : (u32ToI32 (u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose95232Packed r))).toInt ≤ 95232 := by
    rw [int32_toInt_eq_bv, h0Bv, ← h0Sign]
    have h := (bv64_sle_iff _ _).mp hc.1.1.2; rw [show (95232#64).toInt = 95232 by decide] at h; exact h
  have hr1or0 : (u64ToU32 (shrU64 (Spec.GoModel.Kernels.MLDSADecompose95232Packed r) 32)).toNat = 0 ∨
      -95232 < (u32ToI32 (u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose95232Packed r))).toInt := by
    rcases hc.1.2 with hz | hgt
    · left; rw [h1Nat, hz]; rfl
    · right; rw [int32_toInt_eq_bv, h0Bv, ← h0Sign]
      have h := (bv64_slt_iff _ _).mp hgt; rw [show (BitVec.ofInt 64 (-95232)).toInt = -95232 by decide] at h; exact h
  have hrecBv : ∀ (u : BitVec 64) (v : BitVec 64),
      u.toNat < 44 → -95232 ≤ v.toInt → v.toInt ≤ 95232 →
      ((u * 190464#64 + v = r.toBitVec.zeroExtend 64) ∨ (u * 190464#64 + v + 8380417#64 = r.toBitVec.zeroExtend 64)) →
      (u.toNat : Int) * 190464 + v.toInt = (r.toNat : Int) ∨
      (u.toNat : Int) * 190464 + v.toInt + 8380417 = (r.toNat : Int) := by
    intro u v hu hv1 hv2 hor
    have hrZ : (r.toBitVec.zeroExtend 64).toInt = (r.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
      rw [if_pos (by omega)]; rfl
    have huInt : u.toInt = (u.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
    have hmul : (u * 190464#64).toInt = (u.toNat : Int) * 190464 := by
      rw [BitVec.toInt_mul, huInt, show (190464#64).toInt = 190464 by decide]
      unfold Int.bmod; rw [Int.emod_eq_of_lt (by omega) (by omega)]; dsimp only; split <;> omega
    have h1m : Int.bmod ((u.toNat : Int) * 190464 + v.toInt) (2 ^ 64) = (u.toNat : Int) * 190464 + v.toInt := by
      unfold Int.bmod
      by_cases hnn : 0 ≤ (u.toNat : Int) * 190464 + v.toInt
      · rw [Int.emod_eq_of_lt hnn (by omega)]; dsimp only; split <;> omega
      · have hm : ((u.toNat : Int) * 190464 + v.toInt) % (2 ^ 64 : Nat) =
            (u.toNat : Int) * 190464 + v.toInt + (2 ^ 64 : Nat) := by
          calc _ = (((u.toNat : Int) * 190464 + v.toInt + (2 ^ 64 : Nat)) + (2 ^ 64 : Nat) * (-1)) % (2 ^ 64 : Nat) := by congr 1; omega
            _ = ((u.toNat : Int) * 190464 + v.toInt + (2 ^ 64 : Nat)) % (2 ^ 64 : Nat) := Int.add_mul_emod_self_left _ _ _
            _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hm]; dsimp only; split <;> omega
    rcases hor with h1 | h2
    · left; have hi := congrArg BitVec.toInt h1; rw [BitVec.toInt_add, hmul, hrZ, h1m] at hi; exact hi
    · right; have hi := congrArg BitVec.toInt h2
      rw [BitVec.toInt_add, BitVec.toInt_add, hmul, show (8380417#64).toInt = 8380417 by decide, hrZ, h1m] at hi
      unfold Int.bmod at hi; rw [Int.emod_eq_of_lt (by omega) (by omega)] at hi; dsimp only at hi; split at hi <;> omega
  have hrec := hrecBv (Spec.mldsaDecompose95232Packed r.toBitVec >>> 32)
    (((Spec.mldsaDecompose95232Packed r.toBitVec).truncate 32).signExtend 64)
    hr1Lt (by rw [h0Sign, ← h0Bv]; exact hr0Lo) (by rw [h0Sign, ← h0Bv]; exact hr0Hi) hc.2
  rw [← h1Nat, h0Sign, ← h0Bv, ← int32_toInt_eq_bv] at hrec
  rw [← h1Nat] at hr1Lt
  unfold Spec.MLDSA.qNat at hr
  have hspec := Spec.ProbabilisticCT.mldsa_r0_lowbits_boundary_and_invariance.2.2.2.2.2.2.2.1 (r.toNat : Int) (by omega)
    (by unfold Spec.ProbabilisticCT.mldsaQ; omega)
  dsimp only at hspec
  unfold Spec.ProbabilisticCT.mldsaHighBitsInt Spec.ProbabilisticCT.mldsaLowBitsInt Spec.MLDSA.gamma2Low
  unfold Spec.ProbabilisticCT.mldsaGamma2Low Spec.ProbabilisticCT.mldsaMLow Spec.ProbabilisticCT.mldsaQ at hspec
  rw [show ((95232 : Nat) : Int) = 95232 from rfl] at hspec
  by_cases hwrap : 8380417 - 95232 ≤ (r.toNat : Int)
  · have hsp := hspec.2.2.2 hwrap; rcases hr1or0 with hr1z | hr0gt <;> rcases hrec with h1 | h2 <;> omega
  · have hsp := hspec.2.2.1 (by omega); rcases hr1or0 with hr1z | hr0gt <;> rcases hrec with h1 | h2 <;> omega

private theorem mldsa6_decompose261888_eq_int (r : UInt32) (hr : r.toNat < Spec.MLDSA.qNat) :
    ((Spec.GoModel.Kernels.MLDSADecompose261888 r).1.toNat : Int) =
      Spec.ProbabilisticCT.mldsaHighBitsInt Spec.MLDSA.gamma2High (r.toNat : Int) ∧
    (Spec.GoModel.Kernels.MLDSADecompose261888 r).2.toInt =
      Spec.ProbabilisticCT.mldsaLowBitsInt Spec.MLDSA.gamma2High (r.toNat : Int) := by
  have hkd := kernels_mldsa_decompose_refines r hr
  have hrBv : BitVec.ult r.toBitVec (BitVec.ofNat 32 8380417) = true := (bv32_ult_iff _ _).mpr hr
  have hc := Spec.mldsaDecompose261888Packed_correct r.toBitVec hrBv
  dsimp only at hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  unfold Spec.GoModel.Kernels.MLDSADecompose261888; dsimp only
  have h1Bv : (u64ToU32 (shrU64 (Spec.GoModel.Kernels.MLDSADecompose261888Packed r) 32)).toBitVec =
      (Spec.mldsaDecompose261888Packed r.toBitVec >>> 32).truncate 32 := by
    rw [u64ToU32_toBitVec, shrU64_toBitVec _ 32 (by decide), hkd.2.2.1]
  have h0Bv : (u32ToI32 (u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose261888Packed r))).toBitVec =
      (Spec.mldsaDecompose261888Packed r.toBitVec).truncate 32 := by
    change (u64ToU32 _).toBitVec = _; rw [u64ToU32_toBitVec, hkd.2.2.1]
  have hr1Lt : (Spec.mldsaDecompose261888Packed r.toBitVec >>> 32).toNat < 16 :=
    (bv64_ult_iff _ _).mp hc.1.1.1.1.2
  have h1Nat : (u64ToU32 (shrU64 (Spec.GoModel.Kernels.MLDSADecompose261888Packed r) 32)).toNat =
      (Spec.mldsaDecompose261888Packed r.toBitVec >>> 32).toNat := by
    rw [uint32_toNat_eq_bv, h1Bv, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32)]
  have h0Sign : (((Spec.mldsaDecompose261888Packed r.toBitVec).truncate 32).signExtend 64).toInt =
      ((Spec.mldsaDecompose261888Packed r.toBitVec).truncate 32).toInt := by
    rw [BitVec.toInt_signExtend, show min 64 32 = 32 from rfl, BitVec.toInt_eq_toNat_cond]
    have hx := ((Spec.mldsaDecompose261888Packed r.toBitVec).truncate 32).isLt
    split
    · unfold Int.bmod; rw [Int.emod_eq_of_lt (by omega) (by omega)]; dsimp only; split <;> omega
    · unfold Int.bmod; rw [Int.emod_eq_of_lt (by omega) (by omega)]; dsimp only; split <;> omega
  have hr0Lo : -261888 ≤ (u32ToI32 (u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose261888Packed r))).toInt := by
    rw [int32_toInt_eq_bv, h0Bv, ← h0Sign]
    have h := (bv64_sle_iff _ _).mp hc.1.1.1.2; rw [show (BitVec.ofInt 64 (-261888)).toInt = -261888 by decide] at h; exact h
  have hr0Hi : (u32ToI32 (u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose261888Packed r))).toInt ≤ 261888 := by
    rw [int32_toInt_eq_bv, h0Bv, ← h0Sign]
    have h := (bv64_sle_iff _ _).mp hc.1.1.2; rw [show (261888#64).toInt = 261888 by decide] at h; exact h
  have hr1or0 : (u64ToU32 (shrU64 (Spec.GoModel.Kernels.MLDSADecompose261888Packed r) 32)).toNat = 0 ∨
      -261888 < (u32ToI32 (u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose261888Packed r))).toInt := by
    rcases hc.1.2 with hz | hgt
    · left; rw [h1Nat, hz]; rfl
    · right; rw [int32_toInt_eq_bv, h0Bv, ← h0Sign]
      have h := (bv64_slt_iff _ _).mp hgt; rw [show (BitVec.ofInt 64 (-261888)).toInt = -261888 by decide] at h; exact h
  have hrecBv : ∀ (u : BitVec 64) (v : BitVec 64),
      u.toNat < 16 → -261888 ≤ v.toInt → v.toInt ≤ 261888 →
      ((u * 523776#64 + v = r.toBitVec.zeroExtend 64) ∨ (u * 523776#64 + v + 8380417#64 = r.toBitVec.zeroExtend 64)) →
      (u.toNat : Int) * 523776 + v.toInt = (r.toNat : Int) ∨
      (u.toNat : Int) * 523776 + v.toInt + 8380417 = (r.toNat : Int) := by
    intro u v hu hv1 hv2 hor
    have hrZ : (r.toBitVec.zeroExtend 64).toInt = (r.toNat : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)]
      rw [if_pos (by omega)]; rfl
    have huInt : u.toInt = (u.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
    have hmul : (u * 523776#64).toInt = (u.toNat : Int) * 523776 := by
      rw [BitVec.toInt_mul, huInt, show (523776#64).toInt = 523776 by decide]
      unfold Int.bmod; rw [Int.emod_eq_of_lt (by omega) (by omega)]; dsimp only; split <;> omega
    have h1m : Int.bmod ((u.toNat : Int) * 523776 + v.toInt) (2 ^ 64) = (u.toNat : Int) * 523776 + v.toInt := by
      unfold Int.bmod
      by_cases hnn : 0 ≤ (u.toNat : Int) * 523776 + v.toInt
      · rw [Int.emod_eq_of_lt hnn (by omega)]; dsimp only; split <;> omega
      · have hm : ((u.toNat : Int) * 523776 + v.toInt) % (2 ^ 64 : Nat) =
            (u.toNat : Int) * 523776 + v.toInt + (2 ^ 64 : Nat) := by
          calc _ = (((u.toNat : Int) * 523776 + v.toInt + (2 ^ 64 : Nat)) + (2 ^ 64 : Nat) * (-1)) % (2 ^ 64 : Nat) := by congr 1; omega
            _ = ((u.toNat : Int) * 523776 + v.toInt + (2 ^ 64 : Nat)) % (2 ^ 64 : Nat) := Int.add_mul_emod_self_left _ _ _
            _ = _ := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hm]; dsimp only; split <;> omega
    rcases hor with h1 | h2
    · left; have hi := congrArg BitVec.toInt h1; rw [BitVec.toInt_add, hmul, hrZ, h1m] at hi; exact hi
    · right; have hi := congrArg BitVec.toInt h2
      rw [BitVec.toInt_add, BitVec.toInt_add, hmul, show (8380417#64).toInt = 8380417 by decide, hrZ, h1m] at hi
      unfold Int.bmod at hi; rw [Int.emod_eq_of_lt (by omega) (by omega)] at hi; dsimp only at hi; split at hi <;> omega
  have hrec := hrecBv (Spec.mldsaDecompose261888Packed r.toBitVec >>> 32)
    (((Spec.mldsaDecompose261888Packed r.toBitVec).truncate 32).signExtend 64)
    hr1Lt (by rw [h0Sign, ← h0Bv]; exact hr0Lo) (by rw [h0Sign, ← h0Bv]; exact hr0Hi) hc.2
  rw [← h1Nat, h0Sign, ← h0Bv, ← int32_toInt_eq_bv] at hrec
  rw [← h1Nat] at hr1Lt
  unfold Spec.MLDSA.qNat at hr
  have hspec := Spec.ProbabilisticCT.mldsa_r0_lowbits_boundary_and_invariance.2.2.2.2.2.2.2.2.1 (r.toNat : Int) (by omega)
    (by unfold Spec.ProbabilisticCT.mldsaQ; omega)
  dsimp only at hspec
  unfold Spec.ProbabilisticCT.mldsaHighBitsInt Spec.ProbabilisticCT.mldsaLowBitsInt Spec.MLDSA.gamma2High
  unfold Spec.ProbabilisticCT.mldsaGamma2High Spec.ProbabilisticCT.mldsaMHigh Spec.ProbabilisticCT.mldsaQ at hspec
  rw [show ((261888 : Nat) : Int) = 261888 from rfl] at hspec
  by_cases hwrap : 8380417 - 261888 ≤ (r.toNat : Int)
  · have hsp := hspec.2.2.2 hwrap; rcases hr1or0 with hr1z | hr0gt <;> rcases hrec with h1 | h2 <;> omega
  · have hsp := hspec.2.2.1 (by omega); rcases hr1or0 with hr1z | hr0gt <;> rcases hrec with h1 | h2 <;> omega

private theorem mldsa6_useHint95232_eq_int (hint : UInt8) (r : UInt32)
    (hh : hint.toNat < 2) (hr : r.toNat < Spec.MLDSA.qNat) :
    ((Spec.GoModel.Kernels.MLDSAUseHint95232 hint r).toNat : Int) =
      Spec.ProbabilisticCT.mldsaUseHintInt Spec.MLDSA.gamma2Low Spec.ProbabilisticCT.mldsaMLow hint.toNat (r.toNat : Int) := by
  have hu := (kernels_mldsa_useHint_refines hint r hh hr).2.1
  have hd := kernels_mldsa_decompose_refines r hr
  have hdec := mldsa6_decompose95232_eq_int r hr
  unfold Spec.GoModel.Kernels.MLDSADecompose95232 at hdec; dsimp only at hdec
  have h0Eq : ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232)).truncate 32).toInt =
      (Spec.ProbabilisticCT.mldsaDecomposeInt Spec.MLDSA.gamma2Low (r.toNat : Int)).2 := by
    have h0 := hdec.2; rw [int32_toInt_eq_bv] at h0
    change ((u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose95232Packed r)).toBitVec).toInt = _ at h0
    rw [u64ToU32_toBitVec, hd.2.1] at h0; exact h0
  have hr1Range := (Spec.ProbabilisticCT.mldsa_r0_lowbits_boundary_and_invariance.2.2.2.2.2.2.2.1
    (r.toNat : Int) (by omega) (by unfold Spec.ProbabilisticCT.mldsaQ; unfold Spec.MLDSA.qNat at hr; omega)).1
  have hr1N : (((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232) >>> 32).truncate 32).toNat : Int) =
      (Spec.ProbabilisticCT.mldsaDecomposeInt Spec.MLDSA.gamma2Low (r.toNat : Int)).1 := by
    have h := hdec.1; rw [uint32_toNat_eq_bv, u64ToU32_toBitVec, shrU64_toBitVec _ 32 (by decide), hd.2.1] at h; exact h
  rw [uint32_toNat_eq_bv, hu]
  unfold Spec.mldsaUseHintReference Spec.ProbabilisticCT.mldsaUseHintInt; dsimp only
  have hhintCases : hint.toNat = 0 ∨ hint.toNat = 1 := by omega
  rcases hhintCases with hh0 | hh1
  · have hbv0 : hint.toBitVec = 0#8 := BitVec.eq_of_toNat_eq hh0
    rw [hbv0, hh0]; simp only [show (0#8 &&& BitVec.ofNat 8 1) == BitVec.ofNat 8 0 from rfl, ↓reduceIte]; exact hr1N
  · have hbv1 : hint.toBitVec = 1#8 := BitVec.eq_of_toNat_eq hh1
    rw [hbv1, hh1]
    simp only [show ((1#8 &&& BitVec.ofNat 8 1) == BitVec.ofNat 8 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, show ¬ ((1 : Nat) = 0) by omega]
    by_cases hpos : 0 < (Spec.ProbabilisticCT.mldsaDecomposeInt Spec.MLDSA.gamma2Low (r.toNat : Int)).2
    · have hslt : BitVec.slt (BitVec.ofNat 32 0) ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232)).truncate 32) = true := by
        simp [BitVec.slt, h0Eq, hpos]
      rw [if_pos hslt, if_pos hpos, BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold Spec.ProbabilisticCT.mldsaMLow at hr1Range ⊢
      unfold Spec.ProbabilisticCT.mldsaGamma2Low at hr1Range; unfold Spec.MLDSA.gamma2Low at hr1N ⊢
      rw [show ((95232 : Nat) : Int) = 95232 from rfl] at hr1Range
      have hmod32 : (((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232) >>> 32).truncate 32).toNat + 1 % 2 ^ 32) % 2 ^ 32 =
          ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232) >>> 32).truncate 32).toNat + 1 := by omega
      rw [hmod32, Nat.mod_eq_of_lt (by decide : 44 < 2 ^ 32)]; omega
    · have hslt : BitVec.slt (BitVec.ofNat 32 0) ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232)).truncate 32) = false := by
        simp [BitVec.slt, h0Eq]; omega
      rw [hslt, if_neg Bool.false_ne_true, if_neg hpos, BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold Spec.ProbabilisticCT.mldsaMLow at hr1Range ⊢
      unfold Spec.ProbabilisticCT.mldsaGamma2Low at hr1Range; unfold Spec.MLDSA.gamma2Low at hr1N ⊢
      rw [show ((95232 : Nat) : Int) = 95232 from rfl] at hr1Range
      have h1 : (((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232) >>> 32).truncate 32).toNat + 44 % 2 ^ 32) % 2 ^ 32 =
          ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232) >>> 32).truncate 32).toNat + 44 := by omega
      rw [h1, show (2 ^ 32 - 1 % 2 ^ 32 + (((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232) >>> 32).truncate 32).toNat + 44)) % 2 ^ 32 =
          ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 95232) >>> 32).truncate 32).toNat + 43 by omega,
        Nat.mod_eq_of_lt (by decide : 44 < 2 ^ 32)]; omega

private theorem mldsa6_useHint261888_eq_int (hint : UInt8) (r : UInt32)
    (hh : hint.toNat < 2) (hr : r.toNat < Spec.MLDSA.qNat) :
    ((Spec.GoModel.Kernels.MLDSAUseHint261888 hint r).toNat : Int) =
      Spec.ProbabilisticCT.mldsaUseHintInt Spec.MLDSA.gamma2High Spec.ProbabilisticCT.mldsaMHigh hint.toNat (r.toNat : Int) := by
  have hu := (kernels_mldsa_useHint_refines hint r hh hr).2.2.2
  have hd := kernels_mldsa_decompose_refines r hr
  have hdec := mldsa6_decompose261888_eq_int r hr
  unfold Spec.GoModel.Kernels.MLDSADecompose261888 at hdec; dsimp only at hdec
  have h0Eq : ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888)).truncate 32).toInt =
      (Spec.ProbabilisticCT.mldsaDecomposeInt Spec.MLDSA.gamma2High (r.toNat : Int)).2 := by
    have h0 := hdec.2; rw [int32_toInt_eq_bv] at h0
    change ((u64ToU32 (Spec.GoModel.Kernels.MLDSADecompose261888Packed r)).toBitVec).toInt = _ at h0
    rw [u64ToU32_toBitVec, hd.2.2.2] at h0; exact h0
  have hr1Range := (Spec.ProbabilisticCT.mldsa_r0_lowbits_boundary_and_invariance.2.2.2.2.2.2.2.2.1
    (r.toNat : Int) (by omega) (by unfold Spec.ProbabilisticCT.mldsaQ; unfold Spec.MLDSA.qNat at hr; omega)).1
  have hr1N : (((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888) >>> 32).truncate 32).toNat : Int) =
      (Spec.ProbabilisticCT.mldsaDecomposeInt Spec.MLDSA.gamma2High (r.toNat : Int)).1 := by
    have h := hdec.1; rw [uint32_toNat_eq_bv, u64ToU32_toBitVec, shrU64_toBitVec _ 32 (by decide), hd.2.2.2] at h; exact h
  rw [uint32_toNat_eq_bv, hu]
  unfold Spec.mldsaUseHintReference Spec.ProbabilisticCT.mldsaUseHintInt; dsimp only
  have hhintCases : hint.toNat = 0 ∨ hint.toNat = 1 := by omega
  rcases hhintCases with hh0 | hh1
  · have hbv0 : hint.toBitVec = 0#8 := BitVec.eq_of_toNat_eq hh0
    rw [hbv0, hh0]; simp only [show (0#8 &&& BitVec.ofNat 8 1) == BitVec.ofNat 8 0 from rfl, ↓reduceIte]; exact hr1N
  · have hbv1 : hint.toBitVec = 1#8 := BitVec.eq_of_toNat_eq hh1
    rw [hbv1, hh1]
    simp only [show ((1#8 &&& BitVec.ofNat 8 1) == BitVec.ofNat 8 0) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, show ¬ ((1 : Nat) = 0) by omega]
    by_cases hpos : 0 < (Spec.ProbabilisticCT.mldsaDecomposeInt Spec.MLDSA.gamma2High (r.toNat : Int)).2
    · have hslt : BitVec.slt (BitVec.ofNat 32 0) ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888)).truncate 32) = true := by
        simp [BitVec.slt, h0Eq, hpos]
      rw [if_pos hslt, if_pos hpos, BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold Spec.ProbabilisticCT.mldsaMHigh at hr1Range ⊢
      unfold Spec.ProbabilisticCT.mldsaGamma2High at hr1Range; unfold Spec.MLDSA.gamma2High at hr1N ⊢
      rw [show ((261888 : Nat) : Int) = 261888 from rfl] at hr1Range
      have hmod32 : (((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888) >>> 32).truncate 32).toNat + 1 % 2 ^ 32) % 2 ^ 32 =
          ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888) >>> 32).truncate 32).toNat + 1 := by omega
      rw [hmod32, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 32)]; omega
    · have hslt : BitVec.slt (BitVec.ofNat 32 0) ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888)).truncate 32) = false := by
        simp [BitVec.slt, h0Eq]; omega
      rw [hslt, if_neg Bool.false_ne_true, if_neg hpos, BitVec.toNat_umod, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold Spec.ProbabilisticCT.mldsaMHigh at hr1Range ⊢
      unfold Spec.ProbabilisticCT.mldsaGamma2High at hr1Range; unfold Spec.MLDSA.gamma2High at hr1N ⊢
      rw [show ((261888 : Nat) : Int) = 261888 from rfl] at hr1Range
      have h1 : (((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888) >>> 32).truncate 32).toNat + 16 % 2 ^ 32) % 2 ^ 32 =
          ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888) >>> 32).truncate 32).toNat + 16 := by omega
      rw [h1, show (2 ^ 32 - 1 % 2 ^ 32 + (((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888) >>> 32).truncate 32).toNat + 16)) % 2 ^ 32 =
          ((Spec.mldsaDecomposeReference r.toBitVec (BitVec.ofNat 32 261888) >>> 32).truncate 32).toNat + 15 by omega,
        Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 32)]; omega

private theorem mldsa6_u32_ofInt_modQ (x : Int) :
    (u32 (x % Spec.ProbabilisticCT.mldsaQ)).toNat < Spec.MLDSA.qNat ∧
    ((u32 (x % Spec.ProbabilisticCT.mldsaQ)).toNat : Int) = x % Spec.ProbabilisticCT.mldsaQ := by
  have h0 : 0 ≤ x % Spec.ProbabilisticCT.mldsaQ := Int.emod_nonneg x (by decide)
  have h1 : x % Spec.ProbabilisticCT.mldsaQ < Spec.ProbabilisticCT.mldsaQ := Int.emod_lt_of_pos x (by decide)
  unfold Spec.MLDSA.qNat Spec.ProbabilisticCT.mldsaQ at h0 h1 ⊢
  have htoNat : (u32 (x % 8380417)).toNat = (x % 8380417).toNat := by
    unfold u32; change (BitVec.ofInt 32 (x % 8380417)).toNat = _
    rw [BitVec.toNat_ofInt]; omega
  exact ⟨by omega, by omega⟩

private theorem mldsa6_countRange_congr (n : Nat) (p q : Nat → Bool)
    (h : ∀ j : Nat, j < n → p j = q j) :
    Spec.ProbabilisticCT.countRange n p = Spec.ProbabilisticCT.countRange n q := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Spec.ProbabilisticCT.countRange, ih (fun j hj => h j (by omega)), h k (by omega)]

theorem mldsa_decompose_useHint_ct0_probabilisticCT_refines (r : UInt32) (hint : UInt8)
    (shift44 shift65 shift87 zLow zHigh : Int)
    (dstPoly : Spec.GoModel.MLDSA.poly) (srcT0 : GoSlice UInt8) (c : Nat → Int)
    (hr : r.toNat < Spec.MLDSA.qNat) (hh : hint.toNat < 2)
    (hs44 : -(Spec.ProbabilisticCT.mldsa44Beta : Int) ≤ shift44 ∧ shift44 ≤ (Spec.ProbabilisticCT.mldsa44Beta : Int))
    (hs65 : -(Spec.ProbabilisticCT.mldsa65Beta : Int) ≤ shift65 ∧ shift65 ≤ (Spec.ProbabilisticCT.mldsa65Beta : Int))
    (hs87 : -(Spec.ProbabilisticCT.mldsa87Beta : Int) ≤ shift87 ∧ shift87 ≤ (Spec.ProbabilisticCT.mldsa87Beta : Int))
    (hzL : -Spec.MLDSA.gamma2Low < zLow ∧ zLow < Spec.MLDSA.gamma2Low)
    (hzH : -Spec.MLDSA.gamma2High < zHigh ∧ zHigh < Spec.MLDSA.gamma2High)
    (hd : dstPoly.size = 256) (hsrcT0 : 416 ≤ sLen srcT0)
    (hc : ∀ j : Nat, j < 256 → c j = -1 ∨ c j = 0 ∨ c j = 1) :
    ((Spec.GoModel.Kernels.MLDSADecompose95232 r).1.toNat =
        (Spec.ProbabilisticCT.mldsaHighBitsInt Spec.MLDSA.gamma2Low (r.toNat : Int)).toNat ∧
     (Spec.GoModel.Kernels.MLDSADecompose95232 r).2.toInt =
        Spec.ProbabilisticCT.mldsaLowBitsInt Spec.MLDSA.gamma2Low (r.toNat : Int) ∧
     (Spec.GoModel.Kernels.MLDSADecompose261888 r).1.toNat =
        (Spec.ProbabilisticCT.mldsaHighBitsInt Spec.MLDSA.gamma2High (r.toNat : Int)).toNat ∧
     (Spec.GoModel.Kernels.MLDSADecompose261888 r).2.toInt =
        Spec.ProbabilisticCT.mldsaLowBitsInt Spec.MLDSA.gamma2High (r.toNat : Int) ∧
     ((Spec.GoModel.Kernels.MLDSAUseHint95232 hint r).toNat : Int) =
        Spec.ProbabilisticCT.mldsaUseHintInt Spec.MLDSA.gamma2Low Spec.ProbabilisticCT.mldsaMLow hint.toNat (r.toNat : Int) ∧
     ((Spec.GoModel.Kernels.MLDSAUseHint261888 hint r).toNat : Int) =
        Spec.ProbabilisticCT.mldsaUseHintInt Spec.MLDSA.gamma2High Spec.ProbabilisticCT.mldsaMHigh hint.toNat (r.toNat : Int)) ∧
    (Spec.ProbabilisticCT.countRange (2 * Spec.ProbabilisticCT.mldsaGamma2Low + 1) (fun j =>
        let r0 := (Spec.GoModel.Kernels.MLDSADecompose95232
          (u32 ((Spec.ProbabilisticCT.mldsaWrapBucket0Elem Spec.ProbabilisticCT.mldsaGamma2Low j + shift44) % Spec.ProbabilisticCT.mldsaQ))).2.toInt
        let bnd : Int := (Spec.ProbabilisticCT.mldsaGamma2Low : Int) - (Spec.ProbabilisticCT.mldsa44Beta : Int)
        if -bnd < r0 ∧ r0 < bnd then true else false) = 190307 ∧
     Spec.ProbabilisticCT.countRange (2 * Spec.ProbabilisticCT.mldsaGamma2High + 1) (fun j =>
        let r0 := (Spec.GoModel.Kernels.MLDSADecompose261888
          (u32 ((Spec.ProbabilisticCT.mldsaWrapBucket0Elem Spec.ProbabilisticCT.mldsaGamma2High j + shift65) % Spec.ProbabilisticCT.mldsaQ))).2.toInt
        let bnd : Int := (Spec.ProbabilisticCT.mldsaGamma2High : Int) - (Spec.ProbabilisticCT.mldsa65Beta : Int)
        if -bnd < r0 ∧ r0 < bnd then true else false) = 523383 ∧
     Spec.ProbabilisticCT.countRange (2 * Spec.ProbabilisticCT.mldsaGamma2High + 1) (fun j =>
        let r0 := (Spec.GoModel.Kernels.MLDSADecompose261888
          (u32 ((Spec.ProbabilisticCT.mldsaWrapBucket0Elem Spec.ProbabilisticCT.mldsaGamma2High j + shift87) % Spec.ProbabilisticCT.mldsaQ))).2.toInt
        let bnd : Int := (Spec.ProbabilisticCT.mldsaGamma2High : Int) - (Spec.ProbabilisticCT.mldsa87Beta : Int)
        if -bnd < r0 ∧ r0 < bnd then true else false) = 523535) ∧
    (let hLow := u8 (Spec.ProbabilisticCT.mldsaMakeHintInt Spec.MLDSA.gamma2Low zLow (r.toNat : Int) : Int)
     let vLow := u32 (((r.toNat : Int) + zLow) % Spec.ProbabilisticCT.mldsaQ)
     let hHigh := u8 (Spec.ProbabilisticCT.mldsaMakeHintInt Spec.MLDSA.gamma2High zHigh (r.toNat : Int) : Int)
     let vHigh := u32 (((r.toNat : Int) + zHigh) % Spec.ProbabilisticCT.mldsaQ)
     Spec.GoModel.Kernels.MLDSAUseHint95232 hLow r = (Spec.GoModel.Kernels.MLDSADecompose95232 vLow).1 ∧
     Spec.GoModel.Kernels.MLDSAUseHint95232 0 r ≠ Spec.GoModel.Kernels.MLDSAUseHint95232 1 r ∧
     Spec.GoModel.Kernels.MLDSAUseHint261888 hHigh r = (Spec.GoModel.Kernels.MLDSADecompose261888 vHigh).1 ∧
     Spec.GoModel.Kernels.MLDSAUseHint261888 0 r ≠ Spec.GoModel.Kernels.MLDSAUseHint261888 1 r) ∧
    (let t0 := Spec.GoModel.MLDSA.unpackT0 dstPoly srcT0
     (Spec.ProbabilisticCT.weightCount 256 c ≤ Spec.ProbabilisticCT.mldsa65Tau →
       -Spec.MLDSA.gamma2High < Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr t0 (j : Int)).toInt) ∧
       Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr t0 (j : Int)).toInt) < Spec.MLDSA.gamma2High) ∧
     (Spec.ProbabilisticCT.weightCount 256 c ≤ Spec.ProbabilisticCT.mldsa87Tau →
       -Spec.MLDSA.gamma2High < Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr t0 (j : Int)).toInt) ∧
       Spec.ProbabilisticCT.negacyclicDot 256 c (fun j => (getArr t0 (j : Int)).toInt) < Spec.MLDSA.gamma2High)) := by
  have hdL := mldsa6_decompose95232_eq_int r hr
  have hdH := mldsa6_decompose261888_eq_int r hr
  have huL := mldsa6_useHint95232_eq_int hint r hh hr
  have huH := mldsa6_useHint261888_eq_int hint r hh hr
  have hinv := Spec.ProbabilisticCT.mldsa_r0_lowbits_boundary_and_invariance
  have hhs := Spec.ProbabilisticCT.mldsa_hint_soundness_and_public_reconstruct
  have hct0 := Spec.ProbabilisticCT.mldsa65_87_ct0_never_rejects
  refine ⟨⟨by omega, hdL.2, by omega, hdH.2, huL, huH⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [mldsa6_countRange_congr _ _ (Spec.ProbabilisticCT.mldsaWrapBucket0ShiftedAccept Spec.ProbabilisticCT.mldsaGamma2Low Spec.ProbabilisticCT.mldsa44Beta shift44)]
      · exact (hinv.2.2.2.2.2.2.2.2.2.1 shift44 hs44.1 hs44.2).2.2.2.2.1
      · intro j _
        have hm := mldsa6_u32_ofInt_modQ (Spec.ProbabilisticCT.mldsaWrapBucket0Elem Spec.ProbabilisticCT.mldsaGamma2Low j + shift44)
        have hdeq := (mldsa6_decompose95232_eq_int _ hm.1).2; rw [hm.2] at hdeq
        unfold Spec.ProbabilisticCT.mldsaWrapBucket0ShiftedAccept; dsimp only; rw [hdeq]; rfl
    · rw [mldsa6_countRange_congr _ _ (Spec.ProbabilisticCT.mldsaWrapBucket0ShiftedAccept Spec.ProbabilisticCT.mldsaGamma2High Spec.ProbabilisticCT.mldsa65Beta shift65)]
      · exact (hinv.2.2.2.2.2.2.2.2.2.2.1 shift65 hs65.1 hs65.2).2.2.2.2.1
      · intro j _
        have hm := mldsa6_u32_ofInt_modQ (Spec.ProbabilisticCT.mldsaWrapBucket0Elem Spec.ProbabilisticCT.mldsaGamma2High j + shift65)
        have hdeq := (mldsa6_decompose261888_eq_int _ hm.1).2; rw [hm.2] at hdeq
        unfold Spec.ProbabilisticCT.mldsaWrapBucket0ShiftedAccept; dsimp only; rw [hdeq]; rfl
    · rw [mldsa6_countRange_congr _ _ (Spec.ProbabilisticCT.mldsaWrapBucket0ShiftedAccept Spec.ProbabilisticCT.mldsaGamma2High Spec.ProbabilisticCT.mldsa87Beta shift87)]
      · exact (hinv.2.2.2.2.2.2.2.2.2.2.2 shift87 hs87.1 hs87.2).2.2.2.2.1
      · intro j _
        have hm := mldsa6_u32_ofInt_modQ (Spec.ProbabilisticCT.mldsaWrapBucket0Elem Spec.ProbabilisticCT.mldsaGamma2High j + shift87)
        have hdeq := (mldsa6_decompose261888_eq_int _ hm.1).2; rw [hm.2] at hdeq
        unfold Spec.ProbabilisticCT.mldsaWrapBucket0ShiftedAccept; dsimp only; rw [hdeq]; rfl
  · have hrQ : (r.toNat : Int) < Spec.ProbabilisticCT.mldsaQ := by
      unfold Spec.ProbabilisticCT.mldsaQ; unfold Spec.MLDSA.qNat at hr; omega
    have hlowP := hhs.1 (r.toNat : Int) zLow (by omega) hrQ hzL.1 hzL.2
    have hhighP := hhs.2.1 (r.toNat : Int) zHigh (by omega) hrQ hzH.1 hzH.2
    have hmkBound : ∀ (g z w : Int), Spec.ProbabilisticCT.mldsaMakeHintInt g z w < 2 := by
      intro g z w; unfold Spec.ProbabilisticCT.mldsaMakeHintInt; dsimp only; split <;> omega
    have hLowLt := hmkBound Spec.MLDSA.gamma2Low zLow (r.toNat : Int)
    have hHighLt := hmkBound Spec.MLDSA.gamma2High zHigh (r.toNat : Int)
    have hu8L : (u8 (Spec.ProbabilisticCT.mldsaMakeHintInt Spec.MLDSA.gamma2Low zLow (r.toNat : Int) : Int)).toNat =
        Spec.ProbabilisticCT.mldsaMakeHintInt Spec.MLDSA.gamma2Low zLow (r.toNat : Int) := mldsa6_u8_ofNat_small _ (by omega)
    have hu8H : (u8 (Spec.ProbabilisticCT.mldsaMakeHintInt Spec.MLDSA.gamma2High zHigh (r.toNat : Int) : Int)).toNat =
        Spec.ProbabilisticCT.mldsaMakeHintInt Spec.MLDSA.gamma2High zHigh (r.toNat : Int) := mldsa6_u8_ofNat_small _ (by omega)
    have hvL := mldsa6_u32_ofInt_modQ ((r.toNat : Int) + zLow)
    have hvH := mldsa6_u32_ofInt_modQ ((r.toNat : Int) + zHigh)
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      have h1 := mldsa6_useHint95232_eq_int (u8 (Spec.ProbabilisticCT.mldsaMakeHintInt Spec.MLDSA.gamma2Low zLow (r.toNat : Int) : Int)) r (by omega) hr
      have h2 := (mldsa6_decompose95232_eq_int _ hvL.1).1
      rw [hu8L] at h1; rw [hvL.2] at h2
      have h3 := hlowP.1
      change (Spec.GoModel.Kernels.MLDSAUseHint95232 _ r).toNat = (Spec.GoModel.Kernels.MLDSADecompose95232 _).1.toNat
      unfold Spec.MLDSA.gamma2Low at h1 h2 ⊢; unfold Spec.ProbabilisticCT.mldsaGamma2Low at h3
      rw [show ((95232 : Nat) : Int) = 95232 from rfl] at h3
      omega
    · intro heq
      have h0 := mldsa6_useHint95232_eq_int 0 r (by decide) hr
      have h1 := mldsa6_useHint95232_eq_int 1 r (by decide) hr
      rw [heq] at h0
      have hne := hlowP.2.1
      unfold Spec.MLDSA.gamma2Low at h0 h1; unfold Spec.ProbabilisticCT.mldsaGamma2Low at hne
      rw [show ((95232 : Nat) : Int) = 95232 from rfl] at hne
      exact hne (h0.symm.trans h1)
    · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      have h1 := mldsa6_useHint261888_eq_int (u8 (Spec.ProbabilisticCT.mldsaMakeHintInt Spec.MLDSA.gamma2High zHigh (r.toNat : Int) : Int)) r (by omega) hr
      have h2 := (mldsa6_decompose261888_eq_int _ hvH.1).1
      rw [hu8H] at h1; rw [hvH.2] at h2
      have h3 := hhighP.1
      change (Spec.GoModel.Kernels.MLDSAUseHint261888 _ r).toNat = (Spec.GoModel.Kernels.MLDSADecompose261888 _).1.toNat
      unfold Spec.MLDSA.gamma2High at h1 h2 ⊢; unfold Spec.ProbabilisticCT.mldsaGamma2High at h3
      rw [show ((261888 : Nat) : Int) = 261888 from rfl] at h3
      omega
    · intro heq
      have h0 := mldsa6_useHint261888_eq_int 0 r (by decide) hr
      have h1 := mldsa6_useHint261888_eq_int 1 r (by decide) hr
      rw [heq] at h0
      have hne := hhighP.2.1
      unfold Spec.MLDSA.gamma2High at h0 h1; unfold Spec.ProbabilisticCT.mldsaGamma2High at hne
      rw [show ((261888 : Nat) : Int) = 261888 from rfl] at hne
      exact hne (h0.symm.trans h1)
  · have hzeroT0 : ∀ j : Nat, j < 256 →
        -(Spec.ProbabilisticCT.mldsaHalfPowD : Int) < (getArr (mkArr 256 (0 : Int32)) (j : Int)).toInt ∧
        (getArr (mkArr 256 (0 : Int32)) (j : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsaHalfPowD : Int) := by
      intro j hj
      have hget : getArr (mkArr 256 (0 : Int32)) (j : Int) = 0 := by
        rw [getArr_ofNat]; unfold mkArr Array.getD; simp [hj]
      rw [hget]; unfold Spec.ProbabilisticCT.mldsaHalfPowD; decide
    have h416Len : 416 ≤ sLen (sliceOf (mkArr 416 (0 : UInt8))) := by
      rw [sLen_eq_coe]; unfold sliceOf; dsimp only; rw [mkArr_size]; omega
    have h416Buf : (sliceOf (mkArr 416 (0 : UInt8))).off + (sliceOf (mkArr 416 (0 : UInt8))).len ≤
        (sliceOf (mkArr 416 (0 : UInt8))).data.size := by unfold sliceOf; simp
    have h320Len : 320 ≤ sLen (sliceOf (mkArr 320 (0 : UInt8))) := by
      rw [sLen_eq_coe]; unfold sliceOf; dsimp only; rw [mkArr_size]; omega
    have h320Buf : (sliceOf (mkArr 320 (0 : UInt8))).off + (sliceOf (mkArr 320 (0 : UInt8))).len ≤
        (sliceOf (mkArr 320 (0 : UInt8))).data.size := by unfold sliceOf; simp
    have ht0B := (mldsa_packT0_unpackT0_refines (sliceOf (mkArr 416 0)) (sliceOf (mkArr 320 0)) srcT0
      dstPoly (mkArr 256 0) (fun _ => 0)
      h416Len h416Buf h320Len h320Buf hsrcT0 hd hzeroT0
      (fun _ => by show (0 : UInt32).toNat < Spec.MLDSA.qNat; decide)).2.2.2.2.1
    have hct : ∀ j : Nat, j < 256 → (c j = -1 ∨ c j = 0 ∨ c j = 1) ∧
        -(Spec.ProbabilisticCT.mldsaHalfPowD : Int) ≤ (getArr (Spec.GoModel.MLDSA.unpackT0 dstPoly srcT0) (j : Int)).toInt ∧
        (getArr (Spec.GoModel.MLDSA.unpackT0 dstPoly srcT0) (j : Int)).toInt ≤ (Spec.ProbabilisticCT.mldsaHalfPowD : Int) := by
      intro j hj; have hb := ht0B ⟨j, hj⟩; dsimp only at hb; exact ⟨hc j hj, by omega, hb.2⟩
    exact ⟨fun hw => hct0.2.2.2.2.1 c (fun j => (getArr (Spec.GoModel.MLDSA.unpackT0 dstPoly srcT0) (j : Int)).toInt) hw hct,
           fun hw => hct0.2.2.2.2.2 c (fun j => (getArr (Spec.GoModel.MLDSA.unpackT0 dstPoly srcT0) (j : Int)).toInt) hw hct⟩

#print axioms Spec.Refinement.RootKEMSign.mldsa_decompose_useHint_ct0_probabilisticCT_refines

end Spec.Refinement.RootKEMSign
