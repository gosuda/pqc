import Std.Tactic.BVDecide
import Spec.Scalar
import Spec.Phase2
import Spec.SNTRUPNTT
import Spec.McEliece
import Spec.ProbabilisticCT
import Spec.StatefulHBS
import Spec.GoModel.Runtime
import Spec.GoModel.Kernels
import Spec.GoModel.SNTRUP
import Spec.GoModel.HQC
import Spec.GoModel.Frodo
import Spec.GoModel.McEliece
import Spec.GoModel.StateCore
import Spec.GoModel.LMS
import Spec.GoModel.XMSS

set_option autoImplicit false

namespace Spec.Refinement.Conservative

open Spec.GoModel.Runtime

-- =============================================================================
-- 0. Private Runtime / BitVec / Array / Slice / Loop Bridge Lemmas
-- =============================================================================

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

private theorem getArr_setArr_same_int {α : Type} [Inhabited α] (a : Array α) (i : Int) (v : α)
    (hi0 : 0 ≤ i) (hi : i.toNat < a.size) :
    getArr (setArr a i v) i = v := by
  unfold getArr setArr
  have hn : ¬ (i < 0) := by omega
  rw [if_neg hn, if_neg hn]
  exact getD_setIfInBounds_self a i.toNat v default hi

private theorem getArr_setArr_ne_int {α : Type} [Inhabited α] (a : Array α) (i j : Int) (v : α)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hne : i ≠ j) :
    getArr (setArr a i v) j = getArr a j := by
  unfold getArr setArr
  have hni : ¬ (i < 0) := by omega
  have hnj : ¬ (j < 0) := by omega
  rw [if_neg hni, if_neg hnj, if_neg hnj]
  exact getD_setIfInBounds_ne a i.toNat j.toNat v default (by omega)

private theorem vec_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Array.ofFn f)[i.val]'(by rw [Array.size_ofFn]; exact i.isLt) = f i
  exact Array.getElem_ofFn f i.val _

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

private theorem u8ToU16_toBitVec (x : UInt8) : (u8ToU16 x).toBitVec = x.toBitVec.zeroExtend 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toNat = x.toNat % 65536
  have hx : x.toNat < 256 := x.toBitVec.isLt
  omega

private theorem u16ToU32_toBitVec (x : UInt16) : (u16ToU32 x).toBitVec = x.toBitVec.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  change x.toNat = x.toNat % 4294967296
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

private theorem u8ToU32_toBitVec (x : UInt8) : (u8ToU32 x).toBitVec = x.toBitVec.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  unfold u8ToU32
  rw [BitVec.toNat_setWidth]
  have hx : x.toBitVec.toNat < 256 := x.toBitVec.isLt
  change x.toBitVec.toNat = x.toBitVec.toNat % 4294967296
  omega

private theorem u8ToU64_toBitVec (x : UInt8) : (u8ToU64 x).toBitVec = x.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  unfold u8ToU64
  rw [BitVec.toNat_setWidth]
  have hx : x.toBitVec.toNat < 256 := x.toBitVec.isLt
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hp64]
  change x.toBitVec.toNat = x.toBitVec.toNat % 18446744073709551616
  omega

private theorem u16ToU64_toBitVec (x : UInt16) : (u16ToU64 x).toBitVec = x.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  unfold u16ToU64
  rw [BitVec.toNat_setWidth]
  have hx : x.toBitVec.toNat < 65536 := x.toBitVec.isLt
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [hp64]
  change x.toBitVec.toNat = x.toBitVec.toNat % 18446744073709551616
  omega

private theorem u64ToU16_toBitVec (x : UInt64) : (u64ToU16 x).toBitVec = x.toBitVec.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  rfl

private theorem u64ToU8_toBitVec (x : UInt64) : (u64ToU8 x).toBitVec = x.toBitVec.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  rfl

private theorem bitNotU16_toBitVec (x : UInt16) : (bitNotU16 x).toBitVec = ~~~x.toBitVec := rfl

private theorem bitNotU32_toBitVec (x : UInt32) : (bitNotU32 x).toBitVec = ~~~x.toBitVec := rfl

private theorem forFuel_succ_eq {α : Type} (fuel : Nat) (st : α) (step : α → Option α) :
    forFuel (fuel + 1) st step =
      match step st with
      | none => st
      | some next => forFuel fuel next step := rfl

private theorem u8_zero_toBitVec : (0 : UInt8).toBitVec = 0#8 := rfl
private theorem u16_zero_toBitVec : (0 : UInt16).toBitVec = 0#16 := rfl
private theorem u32_zero_toBitVec : (0 : UInt32).toBitVec = 0#32 := rfl
private theorem u32_one_toBitVec : (1 : UInt32).toBitVec = 1#32 := rfl
private theorem u64_zero_toBitVec : (0 : UInt64).toBitVec = 0#64 := rfl

private theorem forRange_zero_nat {α : Type} (init : α) (body : Int → α → α) :
    forRange (0 : Int) ((0 : Nat) : Int) init body = init :=
  forRange_empty (0 : Int) ((0 : Nat) : Int) init body (by omega)

private theorem forRange_succ_nat {α : Type} (k : Nat) (init : α) (body : Int → α → α) :
    forRange (0 : Int) (((k + 1 : Nat) : Int)) init body =
      body (k : Int) (forRange (0 : Int) (k : Int) init body) := by
  have h : (((k + 1 : Nat) : Int)) = (k : Int) + 1 := by omega
  rw [h]
  exact forRange_succ (0 : Int) (k : Int) init body (by omega)

private theorem u32ToU8_toBitVec (x : UInt32) : (u32ToU8 x).toBitVec = x.toBitVec.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  rfl

private theorem u32ToU16_toBitVec (x : UInt32) : (u32ToU16 x).toBitVec = x.toBitVec.truncate 16 := by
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

private theorem i64ToI16_toBitVec (x : Int64) :
    (i16 (i64ToInt x)).toBitVec = x.toBitVec.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 16 x.toBitVec.toInt).toNat = (x.toBitVec.setWidth 16).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have hx : x.toBitVec.toNat < 18446744073709551616 := x.toBitVec.isLt
  split <;> omega

private theorem i32ToU8_toBitVec (x : Int32) :
    (u8 (i32ToInt x)).toBitVec = x.toBitVec.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofInt 8 x.toBitVec.toInt).toNat = (x.toBitVec.setWidth 8).toNat
  rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
  have hx : x.toBitVec.toNat < 4294967296 := x.toBitVec.isLt
  split <;> omega

private theorem i16ToU16_toBitVec (a : Int16) : (i16ToU16 a).toBitVec = a.toBitVec := rfl
private theorem i32ToU32_toBitVec (a : Int32) : (i32ToU32 a).toBitVec = a.toBitVec := rfl
private theorem u32ToI32_toBitVec (a : UInt32) : (u32ToI32 a).toBitVec = a.toBitVec := rfl
private theorem u64ToI64_toBitVec (a : UInt64) : (u64ToI64 a).toBitVec = a.toBitVec := rfl
private theorem bitNotU64_toBitVec (a : UInt64) : (bitNotU64 a).toBitVec = BitVec.not a.toBitVec := rfl

private theorem getArr_setArr_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hne : i ≠ j) :
    getArr (setArr a (i : Int) v) (j : Int) = getArr a (j : Int) := by
  rw [getArr_ofNat, setArr_ofNat, getArr_ofNat]
  exact getD_setIfInBounds_ne a i j v default hne

private theorem int8_ofInt_toInt (x : Int8) : Int8.ofInt x.toInt = x := by
  apply int8_toBitVec_inj
  exact BitVec.ofInt_toInt

private theorem int32_ofInt_toInt (x : Int32) : Int32.ofInt x.toInt = x := by
  apply int32_toBitVec_inj
  exact BitVec.ofInt_toInt

private theorem u16_add_toBitVec (a b : UInt16) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem u16_sub_toBitVec (a b : UInt16) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem u16_mul_toBitVec (a b : UInt16) : (a * b).toBitVec = a.toBitVec * b.toBitVec := rfl
private theorem u32_add_toBitVec (a b : UInt32) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem u32_sub_toBitVec (a b : UInt32) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem u32_mul_toBitVec (a b : UInt32) : (a * b).toBitVec = a.toBitVec * b.toBitVec := rfl
private theorem u64_add_toBitVec (a b : UInt64) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem u64_sub_toBitVec (a b : UInt64) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem u64_mul_toBitVec (a b : UInt64) : (a * b).toBitVec = a.toBitVec * b.toBitVec := rfl

private theorem i16_add_toBitVec (a b : Int16) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem i16_sub_toBitVec (a b : Int16) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem i32_add_toBitVec (a b : Int32) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem i32_sub_toBitVec (a b : Int32) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem i32_mul_toBitVec (a b : Int32) : (a * b).toBitVec = a.toBitVec * b.toBitVec := rfl
private theorem i32_and_toBitVec (a b : Int32) : (a &&& b).toBitVec = a.toBitVec &&& b.toBitVec := rfl
private theorem i32_xor_toBitVec (a b : Int32) : (a ^^^ b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl
private theorem i64_add_toBitVec (a b : Int64) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem i64_sub_toBitVec (a b : Int64) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem i64_mul_toBitVec (a b : Int64) : (a * b).toBitVec = a.toBitVec * b.toBitVec := rfl

private theorem subtle_toI8_toBitVec (u : UInt8) :
    (Spec.GoModel.SubtleExt.ToI8 u).toBitVec = u.toBitVec := by
  unfold Spec.GoModel.SubtleExt.ToI8
  dsimp only
  change (((u.toBitVec &&& 127#8) - (shrU8 (u &&& 128) 1).toBitVec) -
    (shrU8 (u &&& 128) 1).toBitVec) = u.toBitVec
  rw [shrU8_toBitVec _ 1 (by decide)]
  change (((u.toBitVec &&& 127#8) - ((u.toBitVec &&& 128#8) >>> 1)) -
    ((u.toBitVec &&& 128#8) >>> 1)) = u.toBitVec
  bv_decide

private theorem subtle_toI16_toBitVec (u : UInt16) :
    (Spec.GoModel.SubtleExt.ToI16 u).toBitVec = u.toBitVec := by
  unfold Spec.GoModel.SubtleExt.ToI16
  dsimp only
  change (((u.toBitVec &&& 32767#16) - (shrU16 (u &&& 32768) 1).toBitVec) -
    (shrU16 (u &&& 32768) 1).toBitVec) = u.toBitVec
  rw [shrU16_toBitVec _ 1 (by decide)]
  change (((u.toBitVec &&& 32767#16) - ((u.toBitVec &&& 32768#16) >>> 1)) -
    ((u.toBitVec &&& 32768#16) >>> 1)) = u.toBitVec
  bv_decide

private theorem subtle_isNonZeroU32_eq (v : UInt32) :
    Spec.GoModel.SubtleExt.IsNonZeroU32 v = if v = 0 then 0 else 1 := by
  unfold Spec.GoModel.SubtleExt.IsNonZeroU32
  apply UInt8.toBitVec_inj.mp
  rw [u32ToU8_toBitVec, shrU32_toBitVec _ 31 (by decide)]
  by_cases hv : v = 0
  · subst hv
    rw [if_pos rfl]
    decide
  · rw [if_neg hv]
    have hbv : v.toBitVec ≠ 0#32 := fun h => hv (UInt32.toBitVec_inj.mp h)
    change (((v.toBitVec ||| (~~~v.toBitVec + 1#32)) >>> 31).truncate 8) = 1#8
    bv_decide

private theorem mul64_bv128_eq (a b : UInt64) :
    let ab : BitVec 128 := a.toBitVec.zeroExtend 128 * b.toBitVec.zeroExtend 128
    (mul64 a b).1.toBitVec = (ab >>> 64).truncate 64 ∧
    (mul64 a b).2.toBitVec = ab.truncate 64 := by
  dsimp only
  have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 128 := by
    have h1 := Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
    have h2 : (2 ^ 64 - 1) * (2 ^ 64 - 1) < 2 ^ 128 := by decide
    exact Nat.lt_of_le_of_lt h1 h2
  have hab : (a.toBitVec.zeroExtend 128 * b.toBitVec.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have ha128 : a.toBitVec.toNat % 2 ^ 128 = a.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide))
    have hb128 : b.toBitVec.toNat % 2 ^ 128 = b.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))
    rw [ha128, hb128, Nat.mod_eq_of_lt hprod]
  constructor
  · apply BitVec.eq_of_toNat_eq
    unfold mul64
    dsimp only
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hab]
    rfl
  · apply BitVec.eq_of_toNat_eq
    unfold mul64
    dsimp only
    rw [BitVec.toNat_setWidth, hab]
    change (a.toNat * b.toNat % 2 ^ 64) % 2 ^ 64 = a.toNat * b.toNat % 2 ^ 64
    exact Nat.mod_mod _ _

private theorem forRange_congr_nat {σ : Type} (n : Nat) (init : σ) (f g : Int → σ → σ)
    (h : ∀ k : Nat, k < n → ∀ s : σ, f (k : Int) s = g (k : Int) s) :
    forRange (0 : Int) (n : Int) init f = forRange (0 : Int) (n : Int) init g := by
  induction n with
  | zero => rw [forRange_zero_nat, forRange_zero_nat]
  | succ k ih =>
    rw [forRange_succ_nat, forRange_succ_nat, ih (fun j hj => h j (by omega)), h k (by omega)]

private theorem sSet_sLen {α : Type} (s : GoSlice α) (i : Int) (v : α) :
    sLen (sSet s i v) = sLen s := by
  unfold sLen
  rw [sSet_len]

private theorem u8ToU32_toNat (b : UInt8) : (u8ToU32 b).toNat = b.toNat := by
  unfold u8ToU32
  change (b.toBitVec.setWidth 32).toNat = b.toBitVec.toNat
  rw [BitVec.toNat_setWidth]
  have h := b.toBitVec.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_mul_const_toNat (b : UInt8) (c : Nat) (hc : c ≤ 16777216) :
    (u8ToU32 b * UInt32.ofNat c).toNat = b.toNat * c := by
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hmul : (u8ToU32 b * UInt32.ofNat c).toNat =
      ((u8ToU32 b).toNat * (UInt32.ofNat c).toNat) % 4294967296 := rfl
  have hc32 : (UInt32.ofNat c).toNat = c := by
    change c % 4294967296 = c; omega
  have hle : b.toNat * c ≤ 255 * 16777216 := Nat.mul_le_mul (by omega) hc
  rw [hmul, u8ToU32_toNat, hc32]
  exact Nat.mod_eq_of_lt (by omega)

private theorem u32_add_toNat_no_overflow (x y : UInt32) (h : x.toNat + y.toNat < 4294967296) :
    (x + y).toNat = x.toNat + y.toNat := by
  have hadd : (x + y).toNat = (x.toNat + y.toNat) % 4294967296 := rfl
  rw [hadd]
  exact Nat.mod_eq_of_lt h

private theorem u32_sub_toNat_of_le (x y : UInt32) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  have hsub : (x - y).toNat = (4294967296 - y.toNat + x.toNat) % 4294967296 := by
    change (x.toBitVec - y.toBitVec).toNat = (4294967296 - y.toBitVec.toNat + x.toBitVec.toNat) % 4294967296
    rw [BitVec.toNat_sub]
  have hx : x.toNat < 4294967296 := x.toBitVec.isLt
  rw [hsub]
  omega

private theorem i32_le_iff (a b : Int32) : (a ≤ b) ↔ a.toInt ≤ b.toInt :=
  Iff.of_eq (@decide_eq_true_eq (a.toInt ≤ b.toInt) _)

private theorem i32_lt_iff (a b : Int32) : (a < b) ↔ a.toInt < b.toInt :=
  Iff.of_eq (@decide_eq_true_eq (a.toInt < b.toInt) _)

-- =============================================================================
-- 1. SNTRUP Refinement (Kernels + SNTRUP <-> Phase2 + SNTRUPNTT + ProbabilisticCT)
-- =============================================================================

private theorem kernels_f3Freeze_bv (a : Int16) :
    (Spec.GoModel.Kernels.F3Freeze a).toBitVec = Spec.Phase2.f3Freeze a.toBitVec := by
  unfold Spec.GoModel.Kernels.F3Freeze Spec.Phase2.f3Freeze
  dsimp only
  rw [i32ToI16_toBitVec, i32_sub_toBitVec, i32_mul_toBitVec, sarI32_toBitVec _ 17 (by decide),
    i32_add_toBitVec, i32_mul_toBitVec, i16ToI32_toBitVec]
  rfl

theorem sntrup_f3Freeze_and_f3ToI8_refines (a : Int16) :
    (Spec.GoModel.Kernels.F3Freeze a).toBitVec = Spec.Phase2.f3Freeze a.toBitVec ∧
    BitVec.sle (BitVec.ofInt 16 (-1)) (Spec.GoModel.Kernels.F3Freeze a).toBitVec = true ∧
    BitVec.sle (Spec.GoModel.Kernels.F3Freeze a).toBitVec (BitVec.ofNat 16 1) = true ∧
    (Spec.GoModel.SNTRUP.f3ToI8 (Spec.GoModel.Kernels.F3Freeze a)).toBitVec =
      (Spec.Phase2.f3Freeze a.toBitVec).truncate 8 ∧
    ((Spec.GoModel.SNTRUP.f3ToI8 (Spec.GoModel.Kernels.F3Freeze a)).toInt = -1 ∨
     (Spec.GoModel.SNTRUP.f3ToI8 (Spec.GoModel.Kernels.F3Freeze a)).toInt = 0 ∨
     (Spec.GoModel.SNTRUP.f3ToI8 (Spec.GoModel.Kernels.F3Freeze a)).toInt = 1) := by
  have hbv := kernels_f3Freeze_bv a
  have hsp := Spec.Phase2.f3Freeze_spec a.toBitVec
  dsimp only at hsp
  have hto8 : (Spec.GoModel.SNTRUP.f3ToI8 (Spec.GoModel.Kernels.F3Freeze a)).toBitVec =
      (Spec.Phase2.f3Freeze a.toBitVec).truncate 8 := by
    unfold Spec.GoModel.SNTRUP.f3ToI8
    rw [subtle_toI8_toBitVec, i32ToU8_toBitVec, i32_and_toBitVec, i16ToI32_toBitVec, hbv]
    change (((Spec.Phase2.f3Freeze a.toBitVec).signExtend 32 &&& 255#32).truncate 8) = _
    bv_decide
  have htrit : (Spec.GoModel.SNTRUP.f3ToI8 (Spec.GoModel.Kernels.F3Freeze a)).toBitVec = BitVec.ofInt 8 (-1) ∨
      (Spec.GoModel.SNTRUP.f3ToI8 (Spec.GoModel.Kernels.F3Freeze a)).toBitVec = 0#8 ∨
      (Spec.GoModel.SNTRUP.f3ToI8 (Spec.GoModel.Kernels.F3Freeze a)).toBitVec = 1#8 := by
    rw [hto8]
    have hlo := hsp.1
    have hhi := hsp.2.1
    bv_decide
  refine ⟨hbv, hbv ▸ hsp.1, hbv ▸ hsp.2.1, hto8, ?_⟩
  rcases htrit with hm1 | h0 | h1
  · left; exact congrArg BitVec.toInt hm1
  · right; left; exact congrArg BitVec.toInt h0
  · right; right; exact congrArg BitVec.toInt h1

#print axioms Spec.Refinement.Conservative.sntrup_f3Freeze_and_f3ToI8_refines

private theorem kernels_fqFreeze4591_bv (a : Int32) :
    (Spec.GoModel.Kernels.FqFreeze4591 a).toBitVec = Spec.Phase2.fqFreeze4591 a.toBitVec := by
  unfold Spec.GoModel.Kernels.FqFreeze4591 Spec.Phase2.fqFreeze4591 Spec.Phase2.fqFreezeAux
    Spec.Phase2.fq4591Q Spec.Phase2.fq4591Mult
  dsimp only
  rw [i64ToI16_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, sarI64_toBitVec _ 40 (by decide),
    i64_add_toBitVec, i64_mul_toBitVec, i32ToI64_toBitVec]
  rfl

private theorem kernels_fqFreeze7177_bv (a : Int32) :
    (Spec.GoModel.Kernels.FqFreeze7177 a).toBitVec = Spec.Phase2.fqFreeze7177 a.toBitVec := by
  unfold Spec.GoModel.Kernels.FqFreeze7177 Spec.Phase2.fqFreeze7177 Spec.Phase2.fqFreezeAux
    Spec.Phase2.fq7177Q Spec.Phase2.fq7177Mult
  dsimp only
  rw [i64ToI16_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, sarI64_toBitVec _ 40 (by decide),
    i64_add_toBitVec, i64_mul_toBitVec, i32ToI64_toBitVec]
  rfl

private theorem kernels_fqFreeze7879_bv (a : Int32) :
    (Spec.GoModel.Kernels.FqFreeze7879 a).toBitVec = Spec.Phase2.fqFreeze7879 a.toBitVec := by
  unfold Spec.GoModel.Kernels.FqFreeze7879 Spec.Phase2.fqFreeze7879 Spec.Phase2.fqFreezeAux
    Spec.Phase2.fq7879Q Spec.Phase2.fq7879Mult
  dsimp only
  rw [i64ToI16_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, sarI64_toBitVec _ 40 (by decide),
    i64_add_toBitVec, i64_mul_toBitVec, i32ToI64_toBitVec]
  rfl

theorem sntrup_fqFreeze_refines (p : Spec.GoModel.SNTRUP.Parameters) (a : Int32)
    (hlo : BitVec.sle (BitVec.ofInt 32 (-33554432)) a.toBitVec = true)
    (hhi : BitVec.sle a.toBitVec (BitVec.ofNat 32 33554432) = true) :
    (Spec.GoModel.Kernels.FqFreeze4591 a).toBitVec = Spec.Phase2.fqFreeze4591 a.toBitVec ∧
    (Spec.GoModel.Kernels.FqFreeze7177 a).toBitVec = Spec.Phase2.fqFreeze7177 a.toBitVec ∧
    (Spec.GoModel.Kernels.FqFreeze7879 a).toBitVec = Spec.Phase2.fqFreeze7879 a.toBitVec ∧
    (p.id = 1 → (Spec.GoModel.SNTRUP.fqFreeze p a).toBitVec = Spec.Phase2.fqFreeze4591 a.toBitVec ∧
      BitVec.sle (BitVec.ofInt 16 (-2295)) (Spec.GoModel.SNTRUP.fqFreeze p a).toBitVec = true ∧
      BitVec.sle (Spec.GoModel.SNTRUP.fqFreeze p a).toBitVec (BitVec.ofNat 16 2295) = true) ∧
    (p.id = 2 → (Spec.GoModel.SNTRUP.fqFreeze p a).toBitVec = Spec.Phase2.fqFreeze7177 a.toBitVec ∧
      BitVec.sle (BitVec.ofInt 16 (-3588)) (Spec.GoModel.SNTRUP.fqFreeze p a).toBitVec = true ∧
      BitVec.sle (Spec.GoModel.SNTRUP.fqFreeze p a).toBitVec (BitVec.ofNat 16 3588) = true) ∧
    (p.id = 3 → (Spec.GoModel.SNTRUP.fqFreeze p a).toBitVec = Spec.Phase2.fqFreeze7879 a.toBitVec ∧
      BitVec.sle (BitVec.ofInt 16 (-3939)) (Spec.GoModel.SNTRUP.fqFreeze p a).toBitVec = true ∧
      BitVec.sle (Spec.GoModel.SNTRUP.fqFreeze p a).toBitVec (BitVec.ofNat 16 3939) = true) := by
  have h4 := kernels_fqFreeze4591_bv a
  have h7 := kernels_fqFreeze7177_bv a
  have h8 := kernels_fqFreeze7879_bv a
  have s4 := Spec.Phase2.fqFreeze4591_spec a.toBitVec hlo hhi
  have s7 := Spec.Phase2.fqFreeze7177_spec a.toBitVec hlo hhi
  have s8 := Spec.Phase2.fqFreeze7879_spec a.toBitVec hlo hhi
  dsimp only at s4 s7 s8
  refine ⟨h4, h7, h8, ?_, ?_, ?_⟩
  · intro hid
    unfold Spec.GoModel.SNTRUP.fqFreeze
    rw [hid]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ⟨h4, h4 ▸ s4.1, h4 ▸ s4.2.1⟩
  · intro hid
    unfold Spec.GoModel.SNTRUP.fqFreeze
    rw [hid]
    have h21 : ((2 : UInt8) == 1) = false := by decide
    rw [h21]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact ⟨h7, h7 ▸ s7.1, h7 ▸ s7.2.1⟩
  · intro hid
    unfold Spec.GoModel.SNTRUP.fqFreeze
    rw [hid]
    have h31 : ((3 : UInt8) == 1) = false := by decide
    have h32 : ((3 : UInt8) == 2) = false := by decide
    rw [h31, h32]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨h8, h8 ▸ s8.1, h8 ▸ s8.2.1⟩

#print axioms Spec.Refinement.Conservative.sntrup_fqFreeze_refines

private theorem kernels_divStepInner_bv (delta : Int32) (g0 : Int16) :
    (Spec.GoModel.Kernels.DivStepInner delta g0).toBitVec =
      Spec.Phase2.divStepInner delta.toBitVec g0.toBitVec := by
  unfold Spec.GoModel.Kernels.DivStepInner Spec.Phase2.divStepInner
  dsimp only
  rw [UInt32.toBitVec_or, shlU32_toBitVec _ 31 (by decide), u16ToU32_toBitVec,
    i32ToU16_toBitVec, i32_add_toBitVec, i32_mul_toBitVec, i32_sub_toBitVec, i32_mul_toBitVec,
    u32ToI32_toBitVec, UInt32.toBitVec_and,
    shrU32_toBitVec _ 31 (by decide), shrU32_toBitVec _ 31 (by decide),
    UInt32.toBitVec_or, i32ToU32_toBitVec, i32ToU32_toBitVec, i32ToU32_toBitVec,
    i32_sub_toBitVec, i32_sub_toBitVec, i16ToI32_toBitVec]
  rfl

theorem sntrup_divStepInner_and_r3Coeffs_refines (delta : Int32) (g0 : Int16)
    (lane0 : Spec.GoModel.SNTRUP.r3Lane)
    (hdlo : BitVec.sle (BitVec.ofInt 32 (-4096)) delta.toBitVec = true)
    (hdhi : BitVec.sle delta.toBitVec (BitVec.ofNat 32 4096) = true)
    (hglo : BitVec.sle (BitVec.ofInt 16 (-4096)) g0.toBitVec = true)
    (hghi : BitVec.sle g0.toBitVec (BitVec.ofNat 16 4096) = true) :
    (Spec.GoModel.Kernels.DivStepInner delta g0).toBitVec =
      Spec.Phase2.divStepInnerRef delta.toBitVec g0.toBitVec ∧
    let g0Init : Int16 := (i16 (u64ToInt (lane0.gp &&& 1))) - (i16 (u64ToInt (lane0.gm &&& 1)))
    let (newDelta, swapMask, _) := Spec.GoModel.SNTRUP.r3DivStepCoeffs lane0 delta
    let ref := Spec.Phase2.divStepInnerRef delta.toBitVec g0Init.toBitVec
    newDelta.toBitVec = (ref.truncate 16).signExtend 32 ∧
    swapMask.toBitVec = 0#64 - (ref >>> 31).zeroExtend 64 := by
  have hbv := kernels_divStepInner_bv delta g0
  have href := Spec.Phase2.divStepInner_spec delta.toBitVec g0.toBitVec hdlo hdhi hglo hghi
  refine ⟨hbv.trans href, ?_⟩
  dsimp only
  let g0Init : Int16 := (i16 (u64ToInt (lane0.gp &&& 1))) - (i16 (u64ToInt (lane0.gm &&& 1)))
  have hg0Range : BitVec.sle (BitVec.ofInt 16 (-4096)) g0Init.toBitVec = true ∧
      BitVec.sle g0Init.toBitVec (BitVec.ofNat 16 4096) = true := by
    have hbit : ∀ w : UInt64, (i16 (u64ToInt (w &&& 1))).toBitVec = (w.toBitVec &&& 1#64).truncate 16 := by
      intro w
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofInt 16 ((w.toBitVec &&& 1#64).toNat : Int)).toNat = ((w.toBitVec &&& 1#64).truncate 16).toNat
      rw [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
      have hlt : (w.toBitVec &&& 1#64).toNat < 2 := by
        have h1 : BitVec.ult (w.toBitVec &&& 1#64) 2#64 = true := by bv_decide
        simp only [BitVec.ult, decide_eq_true_eq] at h1
        exact h1
      omega
    have heq : g0Init.toBitVec = (lane0.gp.toBitVec &&& 1#64).truncate 16 - (lane0.gm.toBitVec &&& 1#64).truncate 16 := by
      dsimp only [g0Init]
      rw [i16_sub_toBitVec, hbit, hbit]
    rw [heq]
    constructor <;> bv_decide
  have hpacked : (Spec.GoModel.Kernels.DivStepInner delta g0Init).toBitVec =
      Spec.Phase2.divStepInnerRef delta.toBitVec g0Init.toBitVec :=
    (kernels_divStepInner_bv delta g0Init).trans
      (Spec.Phase2.divStepInner_spec delta.toBitVec g0Init.toBitVec hdlo hdhi hg0Range.1 hg0Range.2)
  unfold Spec.GoModel.SNTRUP.r3DivStepCoeffs
  dsimp only
  constructor
  · rw [i16ToI32_toBitVec, subtle_toI16_toBitVec, u32ToU16_toBitVec, UInt32.toBitVec_and]
    change (((Spec.GoModel.Kernels.DivStepInner delta g0Init).toBitVec &&& 65535#32).truncate 16).signExtend 32 = _
    rw [hpacked]
    bv_decide
  · rw [u64_sub_toBitVec, u32ToU64_toBitVec, UInt32.toBitVec_and, shrU32_toBitVec _ 31 (by decide)]
    change 0#64 - (((Spec.GoModel.Kernels.DivStepInner delta g0Init).toBitVec >>> 31) &&& 1#32).zeroExtend 64 = _
    rw [hpacked]
    bv_decide

#print axioms Spec.Refinement.Conservative.sntrup_divStepInner_and_r3Coeffs_refines

private theorem polyMulAcc16_loop (dst : Array Int32) (a : Array Int16) (b : Int16)
    (hdst : dst.size = 16) :
    ∀ k : Nat, k ≤ 16 →
      let out := forRange (0 : Int) (k : Int) dst (fun i acc =>
        setArr acc i (getArr acc i + i32 (i16ToInt (getArr a i)) * i32 (i16ToInt b)))
      out.size = 16 ∧
      (∀ j : Nat, j < k →
        (getArr out (j : Int)).toBitVec =
          Spec.Phase2.sntrupPolyMulAccLane (getArr dst (j : Int)).toBitVec (getArr a (j : Int)).toBitVec b.toBitVec) ∧
      (∀ j : Nat, k ≤ j → j < 16 → getArr out (j : Int) = getArr dst (j : Int))
  | 0, _ => by
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 dst _ (by omega)]
    exact ⟨hdst, fun _ hj => by omega, fun _ _ _ => rfl⟩
  | k + 1, hk => by
    have ih := polyMulAcc16_loop dst a b hdst k (by omega)
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.ofNat_succ k
    rw [hsucc, forRange_succ 0 (k : Int) dst _ (by omega)]
    dsimp only at ih ⊢
    refine ⟨by rw [size_setArr, ih.1], ?_, ?_⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk
        rw [getArr_setArr_same _ j _ (by rw [ih.1]; omega)]
        rw [ih.2.2 j (Nat.le_refl j) (by omega)]
        unfold Spec.Phase2.sntrupPolyMulAccLane
        rw [i32_add_toBitVec, i32_mul_toBitVec, i16ToI32_toBitVec, i16ToI32_toBitVec]
      · rw [getArr_setArr_ne _ k j _ (by omega)]
        exact ih.2.1 j (by omega)
    · intro j hge hlt
      rw [getArr_setArr_ne _ k j _ (by omega)]
      exact ih.2.2 j (by omega) hlt

theorem sntrup_polyMulAcc16_refines (dst : Array Int32) (a : Array Int16) (b : Int16)
    (hdst : dst.size = 16)
    (hd : ∀ i : Fin 16,
      BitVec.sle (BitVec.ofInt 32 (-1000000000)) (getArr dst (i.val : Int)).toBitVec = true ∧
      BitVec.sle (getArr dst (i.val : Int)).toBitVec (BitVec.ofNat 32 1000000000) = true)
    (ha : ∀ i : Fin 16,
      BitVec.sle (BitVec.ofInt 16 (-4095)) (getArr a (i.val : Int)).toBitVec = true ∧
      BitVec.sle (getArr a (i.val : Int)).toBitVec (BitVec.ofNat 16 4095) = true)
    (hb : BitVec.sle (BitVec.ofInt 16 (-4095)) b.toBitVec = true ∧
      BitVec.sle b.toBitVec (BitVec.ofNat 16 4095) = true) :
    let out := Spec.GoModel.Kernels.SNTRUPPolyMulAcc16 dst a b
    out.size = 16 ∧
    ∀ i : Fin 16,
      let r := (getArr out (i.val : Int)).toBitVec
      r = Spec.Phase2.sntrupPolyMulAcc16
        (fun k => (getArr dst (k.val : Int)).toBitVec)
        (fun k => (getArr a (k.val : Int)).toBitVec) b.toBitVec i ∧
      r.signExtend 64 = (getArr dst (i.val : Int)).toBitVec.signExtend 64 +
        (getArr a (i.val : Int)).toBitVec.signExtend 64 * b.toBitVec.signExtend 64 ∧
      BitVec.sle (BitVec.ofInt 32 (-1020000000)) r = true ∧
      BitVec.sle r (BitVec.ofNat 32 1020000000) = true := by
  have hloop := polyMulAcc16_loop dst a b hdst 16 (Nat.le_refl 16)
  unfold Spec.GoModel.Kernels.SNTRUPPolyMulAcc16 Spec.GoModel.Kernels.SNTRUPPolyMulAcc16PureGo
  dsimp only at hloop ⊢
  refine ⟨hloop.1, ?_⟩
  intro i
  have hlane : (getArr (forRange (0 : Int) (16 : Int) dst (fun j acc =>
      setArr acc j (getArr acc j + i32 (i16ToInt (getArr a j)) * i32 (i16ToInt b))))
      (i.val : Int)).toBitVec =
      Spec.Phase2.sntrupPolyMulAcc16
        (fun k => (getArr dst (k.val : Int)).toBitVec)
        (fun k => (getArr a (k.val : Int)).toBitVec) b.toBitVec i := by
    unfold Spec.Phase2.sntrupPolyMulAcc16
    exact hloop.2.1 i.val i.isLt
  have hsp := Spec.Phase2.sntrupPolyMulAcc16_spec
    (fun k => (getArr dst (k.val : Int)).toBitVec)
    (fun k => (getArr a (k.val : Int)).toBitVec) b.toBitVec hd ha hb i
  dsimp only at hsp
  rw [hlane]
  exact ⟨rfl, hsp.1, hsp.2.1, hsp.2.2⟩

#print axioms Spec.Refinement.Conservative.sntrup_polyMulAcc16_refines

private theorem kernels_fqReduce64_bv (v : Int64) :
    (Spec.GoModel.Kernels.SNTRUPFqReduce64_4591 v).toBitVec =
      Spec.SNTRUPNTT.sntrupFqReduce64_4591 v.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPFqReduce64_7177 v).toBitVec =
      Spec.SNTRUPNTT.sntrupFqReduce64_7177 v.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPFqReduce64_7879 v).toBitVec =
      Spec.SNTRUPNTT.sntrupFqReduce64_7879 v.toBitVec := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Spec.GoModel.Kernels.SNTRUPFqReduce64_4591 Spec.SNTRUPNTT.sntrupFqReduce64_4591
      Spec.SNTRUPNTT.sntrupFqReduce64Aux Spec.SNTRUPNTT.fq4591Q Spec.SNTRUPNTT.fq4591Mult
    dsimp only
    rw [i64ToI16_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, sarI64_toBitVec _ 40 (by decide),
      i64_add_toBitVec, i64_mul_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec,
      sarI64_toBitVec _ 40 (by decide), i64_add_toBitVec, i64_mul_toBitVec]
    rfl
  · unfold Spec.GoModel.Kernels.SNTRUPFqReduce64_7177 Spec.SNTRUPNTT.sntrupFqReduce64_7177
      Spec.SNTRUPNTT.sntrupFqReduce64Aux Spec.SNTRUPNTT.fq7177Q Spec.SNTRUPNTT.fq7177Mult
    dsimp only
    rw [i64ToI16_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, sarI64_toBitVec _ 40 (by decide),
      i64_add_toBitVec, i64_mul_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec,
      sarI64_toBitVec _ 40 (by decide), i64_add_toBitVec, i64_mul_toBitVec]
    rfl
  · unfold Spec.GoModel.Kernels.SNTRUPFqReduce64_7879 Spec.SNTRUPNTT.sntrupFqReduce64_7879
      Spec.SNTRUPNTT.sntrupFqReduce64Aux Spec.SNTRUPNTT.fq7879Q Spec.SNTRUPNTT.fq7879Mult
    dsimp only
    rw [i64ToI16_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec, sarI64_toBitVec _ 40 (by decide),
      i64_add_toBitVec, i64_mul_toBitVec, i64_sub_toBitVec, i64_mul_toBitVec,
      sarI64_toBitVec _ 40 (by decide), i64_add_toBitVec, i64_mul_toBitVec]
    rfl

theorem sntrup_fqReduce64_refines (v : Int64) :
    (Spec.GoModel.Kernels.SNTRUPFqReduce64_4591 v).toBitVec =
      Spec.SNTRUPNTT.sntrupFqReduce64_4591 v.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPFqReduce64_7177 v).toBitVec =
      Spec.SNTRUPNTT.sntrupFqReduce64_7177 v.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPFqReduce64_7879 v).toBitVec =
      Spec.SNTRUPNTT.sntrupFqReduce64_7879 v.toBitVec ∧
    (BitVec.sle (BitVec.ofInt 64 (-38000000000)) v.toBitVec = true →
      BitVec.sle v.toBitVec (BitVec.ofNat 64 38000000000) = true →
      (Spec.GoModel.Kernels.SNTRUPFqReduce64_4591 v).toBitVec.toInt % (Spec.SNTRUPNTT.fq4591Q : Int) =
        v.toBitVec.toInt % (Spec.SNTRUPNTT.fq4591Q : Int)) ∧
    (BitVec.sle (BitVec.ofInt 64 (-55000000000)) v.toBitVec = true →
      BitVec.sle v.toBitVec (BitVec.ofNat 64 55000000000) = true →
      (Spec.GoModel.Kernels.SNTRUPFqReduce64_7177 v).toBitVec.toInt % (Spec.SNTRUPNTT.fq7177Q : Int) =
        v.toBitVec.toInt % (Spec.SNTRUPNTT.fq7177Q : Int)) ∧
    (BitVec.sle (BitVec.ofInt 64 (-60000000000)) v.toBitVec = true →
      BitVec.sle v.toBitVec (BitVec.ofNat 64 60000000000) = true →
      (Spec.GoModel.Kernels.SNTRUPFqReduce64_7879 v).toBitVec.toInt % (Spec.SNTRUPNTT.fq7879Q : Int) =
        v.toBitVec.toInt % (Spec.SNTRUPNTT.fq7879Q : Int)) := by
  have hbv := kernels_fqReduce64_bv v
  refine ⟨hbv.1, hbv.2.1, hbv.2.2, ?_, ?_, ?_⟩
  · intro hlo hhi
    rw [hbv.1]
    exact (Spec.SNTRUPNTT.sntrupFqReduce64_4591_spec v.toBitVec hlo hhi).2.2.2
  · intro hlo hhi
    rw [hbv.2.1]
    exact (Spec.SNTRUPNTT.sntrupFqReduce64_7177_spec v.toBitVec hlo hhi).2.2.2
  · intro hlo hhi
    rw [hbv.2.2]
    exact (Spec.SNTRUPNTT.sntrupFqReduce64_7879_spec v.toBitVec hlo hhi).2.2.2

#print axioms Spec.Refinement.Conservative.sntrup_fqReduce64_refines

theorem sntrup_nttScalar_refines (a b s u v x : UInt64) (w : Int16) :
    (Spec.GoModel.Kernels.SNTRUPNTTMontMul a b).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTMontMul a.toBitVec b.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPNTTReduce2P s).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTReduce2P s.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPNTTSub2P u v).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTSub2P u.toBitVec v.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPNTTCanon x).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTCanon x.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPNTTFromI16 w).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTFromI16 w.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPNTTToI64 x).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTToI64 x.toBitVec ∧
    (Spec.GoModel.Kernels.SNTRUPNTTToI64 (Spec.GoModel.Kernels.SNTRUPNTTFromI16 w)).toBitVec =
      w.toBitVec.signExtend 64 := by
  have hmont : (Spec.GoModel.Kernels.SNTRUPNTTMontMul a b).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTMontMul a.toBitVec b.toBitVec := by
    unfold Spec.GoModel.Kernels.SNTRUPNTTMontMul Spec.SNTRUPNTT.sntrupNTTMontMul
      Spec.SNTRUPNTT.nttPInvNat Spec.SNTRUPNTT.nttPNat
    dsimp only
    rw [u64_add_toBitVec, u64_sub_toBitVec]
    have hab := mul64_bv128_eq a b
    have hmp := mul64_bv128_eq ((mul64 a b).2 * (13835058132591575041 : UInt64)) (4611685941117976577 : UInt64)
    dsimp only at hab hmp
    rw [hab.1, hmp.1]
    rw [u64_mul_toBitVec, hab.2]
    rfl
  have hred : (Spec.GoModel.Kernels.SNTRUPNTTReduce2P s).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTReduce2P s.toBitVec := by
    unfold Spec.GoModel.Kernels.SNTRUPNTTReduce2P Spec.SNTRUPNTT.sntrupNTTReduce2P
      Spec.SNTRUPNTT.nttTwoPNat
    dsimp only
    simp only [u64_add_toBitVec, u64_sub_toBitVec, UInt64.toBitVec_and,
      shrU64_toBitVec _ 63 (by decide)]
    rfl
  have hsub : (Spec.GoModel.Kernels.SNTRUPNTTSub2P u v).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTSub2P u.toBitVec v.toBitVec := by
    unfold Spec.GoModel.Kernels.SNTRUPNTTSub2P Spec.SNTRUPNTT.sntrupNTTSub2P
      Spec.SNTRUPNTT.nttTwoPNat
    dsimp only
    simp only [u64_add_toBitVec, u64_sub_toBitVec, UInt64.toBitVec_and,
      shrU64_toBitVec _ 63 (by decide)]
    rfl
  have hcan : (Spec.GoModel.Kernels.SNTRUPNTTCanon x).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTCanon x.toBitVec := by
    unfold Spec.GoModel.Kernels.SNTRUPNTTCanon Spec.SNTRUPNTT.sntrupNTTCanon
      Spec.SNTRUPNTT.nttPNat
    dsimp only
    simp only [u64_add_toBitVec, u64_sub_toBitVec, UInt64.toBitVec_and,
      shrU64_toBitVec _ 63 (by decide)]
    rfl
  have hfrom : (Spec.GoModel.Kernels.SNTRUPNTTFromI16 w).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTFromI16 w.toBitVec := by
    unfold Spec.GoModel.Kernels.SNTRUPNTTFromI16 Spec.SNTRUPNTT.sntrupNTTFromI16
      Spec.SNTRUPNTT.nttPNat
    dsimp only
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, u64_sub_toBitVec, bitNotU64_toBitVec,
      u32ToU64_toBitVec, UInt32.toBitVec_and, i32ToU32_toBitVec, i32_sub_toBitVec,
      i32_xor_toBitVec, sarI32_toBitVec _ 31 (by decide), i16ToI32_toBitVec]
    rfl
  have hto : ∀ y : UInt64, (Spec.GoModel.Kernels.SNTRUPNTTToI64 y).toBitVec =
      Spec.SNTRUPNTT.sntrupNTTToI64 y.toBitVec := by
    intro y
    unfold Spec.GoModel.Kernels.SNTRUPNTTToI64 Spec.SNTRUPNTT.sntrupNTTToI64
      Spec.SNTRUPNTT.nttPNat Spec.SNTRUPNTT.nttHalfPNat
    dsimp only
    simp only [u64ToI64_toBitVec, u64_sub_toBitVec, u64_add_toBitVec, UInt64.toBitVec_and,
      UInt64.toBitVec_xor, shrU64_toBitVec _ 63 (by decide)]
    rfl
  have hrt : (Spec.GoModel.Kernels.SNTRUPNTTToI64 (Spec.GoModel.Kernels.SNTRUPNTTFromI16 w)).toBitVec =
      w.toBitVec.signExtend 64 := by
    rw [hto, hfrom]
    exact Spec.SNTRUPNTT.sntrupNTT_roundtrip_i16 w.toBitVec
  exact ⟨hmont, hred, hsub, hcan, hfrom, hto x, hrt⟩

#print axioms Spec.Refinement.Conservative.sntrup_nttScalar_refines

theorem sntrup_r3LinComb_refines (gp gm fp fm fp0 fm0 gp0 gm0 : UInt64)
    (hg : (gp &&& gm) = 0) (hf : (fp &&& fm) = 0)
    (hf0 : (fp0 &&& fm0) = 0) (hg0 : (gp0 &&& gm0) = 0) :
    let c : Spec.GoModel.SNTRUP.r3Coeffs := { fp0 := fp0, fm0 := fm0, gp0 := gp0, gm0 := gm0 }
    let (pos, neg) := Spec.GoModel.SNTRUP.r3Coeffs_linComb c #[gp, gm] #[fp, fm]
    pos.toBitVec = Spec.SNTRUPNTT.sntrupR3LinCombPos
      gp.toBitVec gm.toBitVec fp.toBitVec fm.toBitVec
      fp0.toBitVec fm0.toBitVec gp0.toBitVec gm0.toBitVec ∧
    neg.toBitVec = Spec.SNTRUPNTT.sntrupR3LinCombNeg
      gp.toBitVec gm.toBitVec fp.toBitVec fm.toBitVec
      fp0.toBitVec fm0.toBitVec gp0.toBitVec gm0.toBitVec ∧
    (pos &&& neg) = 0 := by
  have hpos : (Spec.GoModel.Kernels.SNTRUPR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0).toBitVec =
      Spec.SNTRUPNTT.sntrupR3LinCombPos gp.toBitVec gm.toBitVec fp.toBitVec fm.toBitVec
        fp0.toBitVec fm0.toBitVec gp0.toBitVec gm0.toBitVec := by
    unfold Spec.GoModel.Kernels.SNTRUPR3LinCombPos Spec.SNTRUPNTT.sntrupR3LinCombPos
    dsimp only
    rw [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_and, bitNotU64_toBitVec,
      UInt64.toBitVec_xor, UInt64.toBitVec_xor,
      UInt64.toBitVec_or, UInt64.toBitVec_or, UInt64.toBitVec_or, UInt64.toBitVec_or,
      UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and,
      UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and]
  have hneg : (Spec.GoModel.Kernels.SNTRUPR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0).toBitVec =
      Spec.SNTRUPNTT.sntrupR3LinCombNeg gp.toBitVec gm.toBitVec fp.toBitVec fm.toBitVec
        fp0.toBitVec fm0.toBitVec gp0.toBitVec gm0.toBitVec := by
    unfold Spec.GoModel.Kernels.SNTRUPR3LinCombNeg Spec.SNTRUPNTT.sntrupR3LinCombNeg
    dsimp only
    rw [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_and, bitNotU64_toBitVec,
      UInt64.toBitVec_xor, UInt64.toBitVec_xor,
      UInt64.toBitVec_or, UInt64.toBitVec_or, UInt64.toBitVec_or, UInt64.toBitVec_or,
      UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and,
      UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and, UInt64.toBitVec_and]
  unfold Spec.GoModel.SNTRUP.r3Coeffs_linComb
  dsimp only
  have hg0' : getArr #[gp, gm] 0 = gp := rfl
  have hg1' : getArr #[gp, gm] 1 = gm := rfl
  have hf0' : getArr #[fp, fm] 0 = fp := rfl
  have hf1' : getArr #[fp, fm] 1 = fm := rfl
  rw [hg0', hg1', hf0', hf1']
  refine ⟨hpos, hneg, ?_⟩
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_and, hpos, hneg]
  exact Spec.SNTRUPNTT.sntrupR3LinComb_disjoint _ _ _ _ _ _ _ _
    (congrArg UInt64.toBitVec hg) (congrArg UInt64.toBitVec hf)
    (congrArg UInt64.toBitVec hf0) (congrArg UInt64.toBitVec hg0)

#print axioms Spec.Refinement.Conservative.sntrup_r3LinComb_refines

private theorem roundPoly_loop (out in_go : Array Int16) (n : Nat)
    (hout : n ≤ out.size) :
    ∀ k : Nat, k ≤ n →
      let res := forRange (0 : Int) (k : Int) out (fun i acc =>
        setArr acc i (getArr in_go i - Spec.GoModel.Kernels.F3Freeze (getArr in_go i)))
      res.size = out.size ∧
      (∀ j : Nat, j < k →
        (getArr res (j : Int)).toBitVec =
          (getArr in_go (j : Int)).toBitVec - Spec.Phase2.f3Freeze (getArr in_go (j : Int)).toBitVec)
  | 0, _ => by
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 out _ (by omega)]
    exact ⟨rfl, fun _ hj => by omega⟩
  | k + 1, hk => by
    have ih := roundPoly_loop out in_go n hout k (by omega)
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.ofNat_succ k
    rw [hsucc, forRange_succ 0 (k : Int) out _ (by omega)]
    dsimp only at ih ⊢
    refine ⟨by rw [size_setArr, ih.1], ?_⟩
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [getArr_setArr_same _ j _ (by rw [ih.1]; omega)]
      rw [i16_sub_toBitVec, kernels_f3Freeze_bv]
    · rw [getArr_setArr_ne _ k j _ (by omega)]
      exact ih.2 j (by omega)

private theorem smallFromList_elem_trit (x : UInt32) :
    let v : UInt64 := shrU64 ((u32ToU64 (x &&& 1073741823)) * 3) 30
    let c : Int8 := i8 (u64ToInt (v &&& 3)) - 1
    (c.toInt = -1 ∨ c.toInt = 0 ∨ c.toInt = 1) ∧
    Spec.Phase2.f3Freeze (c.toBitVec.signExtend 16) = c.toBitVec.signExtend 16 := by
  dsimp only
  have hvBv : (shrU64 ((u32ToU64 (x &&& 1073741823)) * 3) 30 &&& 3).toBitVec =
      ((((x.toBitVec &&& 1073741823#32).zeroExtend 64) * 3#64) >>> 30) &&& 3#64 := by
    rw [UInt64.toBitVec_and, shrU64_toBitVec _ 30 (by decide), u64_mul_toBitVec,
      u32ToU64_toBitVec, UInt32.toBitVec_and]
    rfl
  have hvLt : (shrU64 ((u32ToU64 (x &&& 1073741823)) * 3) 30 &&& 3).toNat < 3 := by
    have hbv : BitVec.ult (((((x.toBitVec &&& 1073741823#32).zeroExtend 64) * 3#64) >>> 30) &&& 3#64) 3#64 = true := by
      bv_decide
    rw [← hvBv] at hbv
    simp only [BitVec.ult, decide_eq_true_eq] at hbv
    exact hbv
  have hcBv : (i8 (u64ToInt (shrU64 ((u32ToU64 (x &&& 1073741823)) * 3) 30 &&& 3)) - (1 : Int8)).toBitVec =
      BitVec.ofInt 8 (-1) ∨
      (i8 (u64ToInt (shrU64 ((u32ToU64 (x &&& 1073741823)) * 3) 30 &&& 3)) - (1 : Int8)).toBitVec = 0#8 ∨
      (i8 (u64ToInt (shrU64 ((u32ToU64 (x &&& 1073741823)) * 3) 30 &&& 3)) - (1 : Int8)).toBitVec = 1#8 := by
    let k := (shrU64 ((u32ToU64 (x &&& 1073741823)) * 3) 30 &&& 3).toNat
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    have hval : (i8 (u64ToInt (shrU64 ((u32ToU64 (x &&& 1073741823)) * 3) 30 &&& 3)) - (1 : Int8)).toBitVec =
        BitVec.ofInt 8 (Int.ofNat k) - 1#8 := rfl
    rw [hval]
    rcases hk with h0 | h1 | h2
    · left; rw [h0]; decide
    · right; left; rw [h1]; decide
    · right; right; rw [h2]; decide
  rcases hcBv with hm1 | h0 | h1
  · refine ⟨Or.inl (congrArg BitVec.toInt hm1), ?_⟩
    rw [hm1]; decide
  · refine ⟨Or.inr (Or.inl (congrArg BitVec.toInt h0)), ?_⟩
    rw [h0]; decide
  · refine ⟨Or.inr (Or.inr (congrArg BitVec.toInt h1)), ?_⟩
    rw [h1]; decide

private theorem smallFromList_loop (out : Array Int8) (list : Array UInt32) (n : Nat)
    (hout : n ≤ out.size) :
    ∀ k : Nat, k ≤ n →
      let res := forRange (0 : Int) (k : Int) out (fun i acc =>
        let v := shrU64 ((u32ToU64 (getArr list i &&& 1073741823)) * 3) 30
        setArr acc i (i8 (u64ToInt (v &&& 3)) - 1))
      res.size = out.size ∧
      ∀ j : Nat, j < k →
        let c := getArr res (j : Int)
        (c.toInt = -1 ∨ c.toInt = 0 ∨ c.toInt = 1) ∧
        Spec.Phase2.f3Freeze (c.toBitVec.signExtend 16) = c.toBitVec.signExtend 16
  | 0, _ => by
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 out _ (by omega)]
    exact ⟨rfl, fun _ hj => by omega⟩
  | k + 1, hk => by
    have ih := smallFromList_loop out list n hout k (by omega)
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.ofNat_succ k
    rw [hsucc, forRange_succ 0 (k : Int) out _ (by omega)]
    dsimp only at ih ⊢
    refine ⟨by rw [size_setArr, ih.1], ?_⟩
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [getArr_setArr_same _ j _ (by rw [ih.1]; omega)]
      exact smallFromList_elem_trit (getArr list (j : Int))
    · rw [getArr_setArr_ne _ k j _ (by omega)]
      exact ih.2 j (by omega)

theorem sntrup_roundPoly_smallFromList_minmax_refines
    (p : Spec.GoModel.SNTRUP.Parameters) (n : Nat)
    (hp : p.p = (n : Int)) (hn1 : 1 ≤ n) (hn2 : n ≤ 1277)
    (out16 in16 : Array Int16) (hout16 : n ≤ out16.size)
    (out8 : Array Int8) (list : Array UInt32) (hout8 : n ≤ out8.size)
    (a b : UInt32) :
    (∀ j : Nat, j < n →
      (getArr (Spec.GoModel.SNTRUP.roundPoly p out16 in16) (j : Int)).toBitVec =
        (getArr in16 (j : Int)).toBitVec - Spec.Phase2.f3Freeze (getArr in16 (j : Int)).toBitVec) ∧
    (∀ j : Nat, j < n →
      let c := getArr (Spec.GoModel.SNTRUP.smallFromList p out8 list) (j : Int)
      (c.toInt = -1 ∨ c.toInt = 0 ∨ c.toInt = 1) ∧
      Spec.Phase2.f3Freeze (c.toBitVec.signExtend 16) = c.toBitVec.signExtend 16) ∧
    Spec.GoModel.SNTRUP.minmaxU32 a b = (if a ≤ b then (a, b) else (b, a)) := by
  have hguard : (decide (p.p ≤ 0) || decide (1277 < p.p)) = false := by
    rw [hp]
    have h1 : decide ((n : Int) ≤ 0) = false := decide_eq_false (by omega)
    have h2 : decide ((1277 : Int) < (n : Int)) = false := decide_eq_false (by omega)
    rw [h1, h2]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold Spec.GoModel.SNTRUP.roundPoly
    dsimp only
    rw [hguard]
    simp only [Bool.false_eq_true, ↓reduceIte, hp]
    exact (roundPoly_loop out16 in16 n hout16 n (Nat.le_refl n)).2
  · unfold Spec.GoModel.SNTRUP.smallFromList
    dsimp only
    rw [hguard]
    simp only [Bool.false_eq_true, ↓reduceIte, hp]
    exact (smallFromList_loop out8 list n hout8 n (Nat.le_refl n)).2
  · unfold Spec.GoModel.SNTRUP.minmaxU32
    dsimp only
    by_cases hle : a ≤ b
    · rw [if_pos hle]
      have hbv : BitVec.ule a.toBitVec b.toBitVec = true := by
        simp only [BitVec.ule, decide_eq_true_eq]
        exact hle
      have h1 : (a ^^^ ((a ^^^ b) &&& (0 - u64ToU32 (shrU64 (u32ToU64 b - u32ToU64 a) 63)))).toBitVec = a.toBitVec := by
        simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, u32_sub_toBitVec,
          u64ToU32_toBitVec, shrU64_toBitVec _ 63 (by decide), u64_sub_toBitVec,
          u32ToU64_toBitVec, u32_zero_toBitVec]
        bv_decide
      have h2 : (b ^^^ ((a ^^^ b) &&& (0 - u64ToU32 (shrU64 (u32ToU64 b - u32ToU64 a) 63)))).toBitVec = b.toBitVec := by
        simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, u32_sub_toBitVec,
          u64ToU32_toBitVec, shrU64_toBitVec _ 63 (by decide), u64_sub_toBitVec,
          u32ToU64_toBitVec, u32_zero_toBitVec]
        bv_decide
      exact Prod.ext (UInt32.toBitVec_inj.mp h1) (UInt32.toBitVec_inj.mp h2)
    · rw [if_neg hle]
      have hbv : BitVec.ult b.toBitVec a.toBitVec = true := by
        simp only [BitVec.ult, decide_eq_true_eq]
        have hlt : b.toNat < a.toNat := Nat.lt_of_not_ge hle
        exact hlt
      have h1 : (a ^^^ ((a ^^^ b) &&& (0 - u64ToU32 (shrU64 (u32ToU64 b - u32ToU64 a) 63)))).toBitVec = b.toBitVec := by
        simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, u32_sub_toBitVec,
          u64ToU32_toBitVec, shrU64_toBitVec _ 63 (by decide), u64_sub_toBitVec,
          u32ToU64_toBitVec, u32_zero_toBitVec]
        bv_decide
      have h2 : (b ^^^ ((a ^^^ b) &&& (0 - u64ToU32 (shrU64 (u32ToU64 b - u32ToU64 a) 63)))).toBitVec = a.toBitVec := by
        simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, u32_sub_toBitVec,
          u64ToU32_toBitVec, shrU64_toBitVec _ 63 (by decide), u64_sub_toBitVec,
          u32ToU64_toBitVec, u32_zero_toBitVec]
        bv_decide
      exact Prod.ext (UInt32.toBitVec_inj.mp h1) (UInt32.toBitVec_inj.mp h2)

#print axioms Spec.Refinement.Conservative.sntrup_roundPoly_smallFromList_minmax_refines

private theorem forFuel_ntt_step (fuel : Nat) (logN logN' : UInt8) (nttN nttN' need : Int)
    (h : nttN < need) (hlog : logN + 1 = logN') (hntt : nttN * 2 = nttN') :
    forFuel (fuel + 1) (logN, nttN)
      (fun (l, n) => if decide (n < need) then some (l + 1, n * 2) else none) =
    forFuel fuel (logN', nttN')
      (fun (l, n) => if decide (n < need) then some (l + 1, n * 2) else none) := by
  rw [forFuel_succ_eq]
  dsimp only
  rw [decide_eq_true h, if_pos rfl, hlog, hntt]

private theorem forFuel_ntt_stop (fuel : Nat) (logN : UInt8) (nttN need : Int)
    (h : need ≤ nttN) :
    forFuel (fuel + 1) (logN, nttN)
      (fun (l, n) => if decide (n < need) then some (l + 1, n * 2) else none) =
    (logN, nttN) := by
  rw [forFuel_succ_eq]
  dsimp only
  rw [decide_eq_false (by omega), if_neg (by decide)]

private theorem planSNTRUPNTTLen_interval (need : Int) (h1 : 1 ≤ need) (h2 : need ≤ 4096) :
    let (nttN, logN, ok) := Spec.GoModel.SNTRUP.planSNTRUPNTTLenCore need
    ok = true ∧ 4 ≤ nttN ∧ nttN ≤ 4096 ∧ need ≤ nttN ∧
    nttN = ((2 ^ logN.toNat : Nat) : Int) ∧
    (need ≤ 2048 → nttN ≤ 2048) ∧
    (2048 < need → nttN = 4096) := by
  unfold Spec.GoModel.SNTRUP.planSNTRUPNTTLenCore
  have hg : (decide (need < 1) || decide (4096 < need)) = false := by
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  dsimp only
  rw [hg, if_neg (by decide)]
  by_cases c4 : need ≤ 4
  · rw [forFuel_ntt_stop 63 2 4 need c4]
    exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
  · rw [forFuel_ntt_step 63 2 3 4 8 need (by omega) rfl rfl]
    by_cases c8 : need ≤ 8
    · rw [forFuel_ntt_stop 62 3 8 need c8]
      exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
    · rw [forFuel_ntt_step 62 3 4 8 16 need (by omega) rfl rfl]
      by_cases c16 : need ≤ 16
      · rw [forFuel_ntt_stop 61 4 16 need c16]
        exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
      · rw [forFuel_ntt_step 61 4 5 16 32 need (by omega) rfl rfl]
        by_cases c32 : need ≤ 32
        · rw [forFuel_ntt_stop 60 5 32 need c32]
          exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
        · rw [forFuel_ntt_step 60 5 6 32 64 need (by omega) rfl rfl]
          by_cases c64 : need ≤ 64
          · rw [forFuel_ntt_stop 59 6 64 need c64]
            exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
          · rw [forFuel_ntt_step 59 6 7 64 128 need (by omega) rfl rfl]
            by_cases c128 : need ≤ 128
            · rw [forFuel_ntt_stop 58 7 128 need c128]
              exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
            · rw [forFuel_ntt_step 58 7 8 128 256 need (by omega) rfl rfl]
              by_cases c256 : need ≤ 256
              · rw [forFuel_ntt_stop 57 8 256 need c256]
                exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
              · rw [forFuel_ntt_step 57 8 9 256 512 need (by omega) rfl rfl]
                by_cases c512 : need ≤ 512
                · rw [forFuel_ntt_stop 56 9 512 need c512]
                  exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
                · rw [forFuel_ntt_step 56 9 10 512 1024 need (by omega) rfl rfl]
                  by_cases c1024 : need ≤ 1024
                  · rw [forFuel_ntt_stop 55 10 1024 need c1024]
                    exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
                  · rw [forFuel_ntt_step 55 10 11 1024 2048 need (by omega) rfl rfl]
                    by_cases c2048 : need ≤ 2048
                    · rw [forFuel_ntt_stop 54 11 2048 need c2048]
                      exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => by omega, fun hc => by omega⟩
                    · rw [forFuel_ntt_step 54 11 12 2048 4096 need (by omega) rfl rfl]
                      rw [forFuel_ntt_stop 53 12 4096 need h2]
                      exact ⟨rfl, by omega, by omega, by omega, rfl, fun hc => by omega, fun _ => rfl⟩

theorem sntrup_paramLayout_and_plans_refines (id : UInt8) (need : Int) :
    (Spec.GoModel.SNTRUP.lookupSNTRUPParamLayoutCore id).2 =
      Spec.GoModel.SNTRUP.validSNTRUPParamIDCore id ∧
    (id = 1 →
      let (lay, ok) := Spec.GoModel.SNTRUP.lookupSNTRUPParamLayoutCore id
      ok = true ∧ lay.Q.toNat = Spec.Phase2.fq4591Q ∧ lay.Q12.toNat = Spec.SNTRUPNTT.fq4591Half ∧
      lay.DivSteps.toNat = 2 * lay.P.toNat - 1 ∧
      (Spec.GoModel.SNTRUP.computeSNTRUPSKLayoutCore id (u16ToInt lay.SKBytes)).1.HashEnd.toInt =
        u16ToInt lay.SKBytes ∧
      (Spec.GoModel.SNTRUP.planSNTRUPJumpWorkCore id).1.Use2048 = true) ∧
    (id = 2 →
      let (lay, ok) := Spec.GoModel.SNTRUP.lookupSNTRUPParamLayoutCore id
      ok = true ∧ lay.Q.toNat = Spec.Phase2.fq7177Q ∧ lay.Q12.toNat = Spec.SNTRUPNTT.fq7177Half ∧
      lay.DivSteps.toNat = 2 * lay.P.toNat - 1 ∧
      (Spec.GoModel.SNTRUP.computeSNTRUPSKLayoutCore id (u16ToInt lay.SKBytes)).1.HashEnd.toInt =
        u16ToInt lay.SKBytes ∧
      (Spec.GoModel.SNTRUP.planSNTRUPJumpWorkCore id).1.Use2048 = true) ∧
    (id = 3 →
      let (lay, ok) := Spec.GoModel.SNTRUP.lookupSNTRUPParamLayoutCore id
      ok = true ∧ lay.Q.toNat = Spec.Phase2.fq7879Q ∧ lay.Q12.toNat = Spec.SNTRUPNTT.fq7879Half ∧
      lay.DivSteps.toNat = 2 * lay.P.toNat - 1 ∧
      (Spec.GoModel.SNTRUP.computeSNTRUPSKLayoutCore id (u16ToInt lay.SKBytes)).1.HashEnd.toInt =
        u16ToInt lay.SKBytes ∧
      (Spec.GoModel.SNTRUP.planSNTRUPJumpWorkCore id).1.Use2048 = false) ∧
    (1 ≤ need → need ≤ 4096 →
      let (nttN, logN, ok) := Spec.GoModel.SNTRUP.planSNTRUPNTTLenCore need
      ok = true ∧ 4 ≤ nttN ∧ nttN ≤ 4096 ∧ need ≤ nttN ∧
      nttN = ((2 ^ logN.toNat : Nat) : Int) ∧
      (need ≤ 2048 → nttN ≤ 2048) ∧ (2048 < need → nttN = 4096)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.SNTRUP.lookupSNTRUPParamLayoutCore Spec.GoModel.SNTRUP.validSNTRUPParamIDCore
    by_cases h1 : id = 1
    · subst h1; decide
    · by_cases h2 : id = 2
      · subst h2; decide
      · by_cases h3 : id = 3
        · subst h3; decide
        · have b1 : (id == 1) = false := beq_false_of_ne h1
          have b2 : (id == 2) = false := beq_false_of_ne h2
          have b3 : (id == 3) = false := beq_false_of_ne h3
          simp only [b1, b2, b3, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  · intro hid; subst hid; decide
  · intro hid; subst hid; decide
  · intro hid; subst hid; decide
  · intro h1 h2
    exact planSNTRUPNTTLen_interval need h1 h2

#print axioms Spec.Refinement.Conservative.sntrup_paramLayout_and_plans_refines

/-- Exact Hamming-weight sum over the first `n` coefficients of a small polynomial `r`
    matching `Spec.GoModel.SNTRUP.weightMask`. -/
def sntrupSmallWeight (r : Array Int8) : Nat → Nat
  | 0 => 0
  | k + 1 => sntrupSmallWeight r k + (if (getArr r (k : Int)).toInt = 0 then 0 else 1)

private theorem sntrup_small_lsb_eq (c : Int8) (hc : c.toInt = -1 ∨ c.toInt = 0 ∨ c.toInt = 1) :
    (u32 (i8ToInt (c &&& (1 : Int8)))).toNat = if c.toInt = 0 then 0 else 1 := by
  have hbv : c.toBitVec = BitVec.ofInt 8 (-1) ∨ c.toBitVec = 0#8 ∨ c.toBitVec = 1#8 := by
    have hto : c = Int8.ofInt c.toInt := (int8_ofInt_toInt c).symm
    rcases hc with hm1 | h0 | h1
    · left; rw [hto, hm1]; rfl
    · right; left; rw [hto, h0]; rfl
    · right; right; rw [hto, h1]; rfl
  rcases hbv with hm1 | h0 | h1
  · have hcEq : c = Int8.ofInt (-1) := int8_toBitVec_inj hm1
    subst hcEq; decide
  · have hcEq : c = 0 := int8_toBitVec_inj h0
    subst hcEq; decide
  · have hcEq : c = 1 := int8_toBitVec_inj h1
    subst hcEq; decide

private theorem sntrup_weight_loop (r : Array Int8) (n : Nat) (hn : n ≤ 1277)
    (hsmall : ∀ i : Nat, i < n →
      let c := (getArr r (i : Int)).toInt
      c = -1 ∨ c = 0 ∨ c = 1) :
    ∀ k : Nat, k ≤ n →
      (forRange (0 : Int) (k : Int) (0 : UInt32) (fun i wt =>
        wt + u32 (i8ToInt (getArr r i &&& (1 : Int8))))).toNat = sntrupSmallWeight r k ∧
      sntrupSmallWeight r k ≤ k
  | 0, _ => by
    have h0 : ((0 : Nat) : Int) = 0 := rfl
    rw [h0, forRange_empty 0 0 (0 : UInt32) _ (by omega)]
    exact ⟨rfl, Nat.le_refl 0⟩
  | k + 1, hk => by
    have ih := sntrup_weight_loop r n hn hsmall k (by omega)
    have hsucc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.ofNat_succ k
    rw [hsucc, forRange_succ 0 (k : Int) (0 : UInt32) _ (by omega)]
    have hbit := sntrup_small_lsb_eq (getArr r (k : Int)) (hsmall k (by omega))
    have hsum : (forRange (0 : Int) (k : Int) (0 : UInt32) (fun i wt =>
        wt + u32 (i8ToInt (getArr r i &&& (1 : Int8)))) +
        u32 (i8ToInt (getArr r (k : Int) &&& (1 : Int8)))).toNat =
      (forRange (0 : Int) (k : Int) (0 : UInt32) (fun i wt =>
        wt + u32 (i8ToInt (getArr r i &&& (1 : Int8))))).toNat +
        (u32 (i8ToInt (getArr r (k : Int) &&& (1 : Int8)))).toNat := by
      rw [UInt32.toNat_add]
      have hlt : (forRange (0 : Int) (k : Int) (0 : UInt32) (fun i wt =>
          wt + u32 (i8ToInt (getArr r i &&& (1 : Int8))))).toNat +
          (u32 (i8ToInt (getArr r (k : Int) &&& (1 : Int8)))).toNat < 4294967296 := by
        rw [ih.1, hbit]
        split <;> omega
      exact Nat.mod_eq_of_lt hlt
    unfold sntrupSmallWeight
    rw [hsum, ih.1, hbit]
    refine ⟨rfl, ?_⟩
    split <;> omega

/-- Semantic binding of `Spec.GoModel.SNTRUP.weightMask` to `Spec.ProbabilisticCT.sntrupInvertible`
    and `Spec.ProbabilisticCT.sntrup_recip_check_independent` across all 3 SNTRUP parameter sets. -/
theorem sntrup_weightMask_probabilisticCT_refines
    (p : Spec.GoModel.SNTRUP.Parameters)
    (hid : p.id = 1 ∨ p.id = 2 ∨ p.id = 3)
    (D : List (Array Int8)) (wDist : Array Int8 → Nat) (T : Nat)
    (u1 u2 : Array Int8)
    (hu1 : Spec.GoModel.SNTRUP.weightMask p u1 = 1)
    (hu2 : Spec.GoModel.SNTRUP.weightMask p u2 = 1) :
    let (nI, wI, ok) := Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id
    let deltaOf : Array Int8 → Int := fun r =>
      if Spec.GoModel.SNTRUP.weightMask p r == 1 then 0 else 1
    let valid := Spec.ProbabilisticCT.sntrupInvertible deltaOf
    ok = true ∧
    (∀ r : Array Int8,
      (∀ i : Nat, i < nI.toNat →
        let c := (getArr r (i : Int)).toInt; c = -1 ∨ c = 0 ∨ c = 1) →
      (Spec.GoModel.SNTRUP.weightMask p r = 1 ↔ sntrupSmallWeight r nI.toNat = wI.toNat)) ∧
    (∀ r : Array Int8, valid r = (Spec.GoModel.SNTRUP.weightMask p r == 1)) ∧
    Spec.ProbabilisticCT.validWeight wDist valid D +
      Spec.ProbabilisticCT.rejectWeight wDist valid D =
      Spec.ProbabilisticCT.sumWeight wDist D ∧
    Spec.ProbabilisticCT.resampleMassAt D wDist valid T u1 * wDist u2 =
      Spec.ProbabilisticCT.resampleMassAt D wDist valid T u2 * wDist u1 ∧
    (∀ u : Array Int8, Spec.GoModel.SNTRUP.weightMask p u ≠ 1 →
      Spec.ProbabilisticCT.resampleMassAt D wDist valid T u = 0) := by
  dsimp only
  let deltaOf : Array Int8 → Int := fun r =>
    if Spec.GoModel.SNTRUP.weightMask p r == 1 then 0 else 1
  have hparam : (Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id).2.2 = true ∧
      1 ≤ (Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id).1 ∧
      (Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id).1 ≤ 1277 ∧
      0 ≤ (Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id).2.1 ∧
      (Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id).2.1 < 65536 := by
    rcases hid with h1 | h2 | h3
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [h3]; decide
  have hwmIff : ∀ r : Array Int8,
      (∀ i : Nat, i < (Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id).1.toNat →
        let c := (getArr r (i : Int)).toInt; c = -1 ∨ c = 0 ∨ c = 1) →
      (Spec.GoModel.SNTRUP.weightMask p r = 1 ↔
        sntrupSmallWeight r (Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id).1.toNat =
        (Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id).2.1.toNat) := by
    intro r hr
    unfold Spec.GoModel.SNTRUP.weightMask
    let bnd := Spec.GoModel.SNTRUP.validateSNTRUPShortPolyBoundsCore p.id
    have hok : bnd.2.2 = true := hparam.1
    have hb1 : 1 ≤ bnd.1 := hparam.2.1
    have hb2 : bnd.1 ≤ 1277 := hparam.2.2.1
    have hg : (((!bnd.2.2) || decide (bnd.1 ≤ 0)) || decide (1277 < bnd.1)) = false := by
      have h1 : decide (bnd.1 ≤ 0) = false := decide_eq_false (by omega)
      have h2 : decide (1277 < bnd.1) = false := decide_eq_false (by omega)
      rw [hok, h1, h2]; rfl
    change (if (((!bnd.2.2) || decide (bnd.1 ≤ 0)) || decide (1277 < bnd.1)) = true then 0
      else 1 ^^^ Spec.GoModel.SubtleExt.IsNonZeroU32
        (forRange 0 bnd.1 0 (fun i wt => wt + u32 (i8ToInt (getArr r i &&& 1))) ^^^
          u32 (i64ToInt (i64 bnd.2.1 &&& i64 65535)))) = 1 ↔ _
    rw [hg]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [subtle_isNonZeroU32_eq]
    have hloop := sntrup_weight_loop r bnd.1.toNat (by omega) hr bnd.1.toNat (Nat.le_refl _)
    have hcast : (bnd.1.toNat : Int) = bnd.1 := by omega
    rw [hcast] at hloop
    have hwVal : (u32 (i64ToInt (i64 bnd.2.1 &&& i64 65535))).toNat = bnd.2.1.toNat := by
      dsimp only [bnd]
      rcases hid with h1 | h2 | h3
      · rw [h1]; decide
      · rw [h2]; decide
      · rw [h3]; decide
    let wt := forRange (0 : Int) bnd.1 (0 : UInt32) (fun i wt => wt + u32 (i8ToInt (getArr r i &&& 1)))
    let wU32 := u32 (i64ToInt (i64 bnd.2.1 &&& i64 65535))
    have hxor0 : (wt ^^^ wU32) = 0 ↔ wt = wU32 := by
      constructor
      · intro hx
        apply UInt32.toBitVec_inj.mp
        have hx' : wt.toBitVec ^^^ wU32.toBitVec = 0#32 := congrArg UInt32.toBitVec hx
        bv_decide
      · intro heq; rw [heq]; apply UInt32.toBitVec_inj.mp; change wU32.toBitVec ^^^ wU32.toBitVec = 0#32; bv_decide
    by_cases hxz : (wt ^^^ wU32) = 0
    · rw [if_pos hxz]
      have hweq : wt = wU32 := hxor0.mp hxz
      have hnat : wt.toNat = wU32.toNat := congrArg UInt32.toNat hweq
      rw [hloop.1, hwVal] at hnat
      exact ⟨fun _ => hnat, fun _ => rfl⟩
    · rw [if_neg hxz]
      have hne : wt.toNat ≠ wU32.toNat := by
        intro hnat
        exact hxz (hxor0.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)))
      rw [hloop.1, hwVal] at hne
      exact ⟨fun h01 => (by cases h01), fun heq => absurd heq hne⟩
  have hvalEq : ∀ r : Array Int8,
      Spec.ProbabilisticCT.sntrupInvertible deltaOf r = (Spec.GoModel.SNTRUP.weightMask p r == 1) := by
    intro r
    unfold Spec.ProbabilisticCT.sntrupInvertible
    dsimp only [deltaOf]
    cases hb : (Spec.GoModel.SNTRUP.weightMask p r == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      decide
    · simp only [↓reduceIte]
  have hd1 : deltaOf u1 = 0 := by dsimp only [deltaOf]; rw [hu1]; rfl
  have hd2 : deltaOf u2 = 0 := by dsimp only [deltaOf]; rw [hu2]; rfl
  have hprob := Spec.ProbabilisticCT.sntrup_recip_check_independent D wDist deltaOf T u1 u2 hd1 hd2
  dsimp only at hprob
  refine ⟨hparam.1, hwmIff, hvalEq, hprob.1, hprob.2.2.2.1, ?_⟩
  intro u hne
  apply hprob.2.2.2.2.2 u
  dsimp only [deltaOf]
  rw [beq_false_of_ne hne]
  decide

#print axioms Spec.Refinement.Conservative.sntrup_weightMask_probabilisticCT_refines

/-- Extracted GoModel R3 inversion divsteps loop iterating `Spec.GoModel.SNTRUP.r3DivStepBit`
    for `iters = DivSteps` starting from `initR3BitState` and `delta = 1`. -/
def sntrupGoModelR3RecipFinalDelta (id : UInt8) (f : Array Int8) : Int32 :=
  let (n, _, iters, ok) := Spec.GoModel.SNTRUP.validateSNTRUPR3RecipPlanCore id
  if !ok then 1
  else
    let (st0, _) := Spec.GoModel.SNTRUP.initR3BitState (mkArr 20 ({} : Spec.GoModel.SNTRUP.r3Lane)) f n
    let (_, deltaFinal) := forRange (0 : Int) iters (st0, (1 : Int32)) (fun _ (st, d) =>
      Spec.GoModel.SNTRUP.r3DivStepBit st d)
    deltaFinal

/-- Semantic binding of the actual extracted SNTRUP `r3DivStepBit` / `initR3BitState` /
    `validateSNTRUPR3RecipPlanCore` invertibility predicate (`deltaFinal == 0`) to
    `Spec.ProbabilisticCT.sntrup_recip_check_independent`. -/
theorem sntrup_recip3_divStep_probabilisticCT_refines
    (id : UInt8) (hid : id = 1 ∨ id = 2 ∨ id = 3)
    (D : List (Array Int8)) (wDist : Array Int8 → Nat) (T : Nat)
    (f1 f2 : Array Int8)
    (hf1 : sntrupGoModelR3RecipFinalDelta id f1 = 0)
    (hf2 : sntrupGoModelR3RecipFinalDelta id f2 = 0) :
    let deltaOf : Array Int8 → Int := fun f => (sntrupGoModelR3RecipFinalDelta id f).toInt
    let valid := Spec.ProbabilisticCT.sntrupInvertible deltaOf
    (Spec.GoModel.SNTRUP.validateSNTRUPR3RecipPlanCore id).2.2.2 = true ∧
    (∀ f : Array Int8, valid f = true ↔ sntrupGoModelR3RecipFinalDelta id f = 0) ∧
    Spec.ProbabilisticCT.validWeight wDist valid D +
      Spec.ProbabilisticCT.rejectWeight wDist valid D =
      Spec.ProbabilisticCT.sumWeight wDist D ∧
    Spec.ProbabilisticCT.resampleMassAt D wDist valid T f1 =
      wDist f1 * Spec.ProbabilisticCT.acceptWithin
        (Spec.ProbabilisticCT.sumWeight wDist D) (Spec.ProbabilisticCT.validWeight wDist valid D) T ∧
    Spec.ProbabilisticCT.resampleMassAt D wDist valid T f1 * wDist f2 =
      Spec.ProbabilisticCT.resampleMassAt D wDist valid T f2 * wDist f1 ∧
    (∀ f : Array Int8, sntrupGoModelR3RecipFinalDelta id f ≠ 0 →
      Spec.ProbabilisticCT.resampleMassAt D wDist valid T f = 0) := by
  dsimp only
  let deltaOf : Array Int8 → Int := fun f => (sntrupGoModelR3RecipFinalDelta id f).toInt
  have hok : (Spec.GoModel.SNTRUP.validateSNTRUPR3RecipPlanCore id).2.2.2 = true := by
    rcases hid with rfl | rfl | rfl <;> decide
  have hiff : ∀ f : Array Int8,
      Spec.ProbabilisticCT.sntrupInvertible deltaOf f = true ↔
        sntrupGoModelR3RecipFinalDelta id f = 0 := by
    intro f
    unfold Spec.ProbabilisticCT.sntrupInvertible
    dsimp only [deltaOf]
    by_cases hz : (sntrupGoModelR3RecipFinalDelta id f).toInt = 0
    · rw [if_pos hz]
      have h0 : sntrupGoModelR3RecipFinalDelta id f = 0 := by
        have h := int32_ofInt_toInt (sntrupGoModelR3RecipFinalDelta id f)
        rw [hz] at h
        exact h.symm
      exact ⟨fun _ => h0, fun _ => rfl⟩
    · rw [if_neg hz]
      exact ⟨fun hc => (by cases hc), fun h0 => absurd (by rw [h0]; rfl) hz⟩
  have hd1 : deltaOf f1 = 0 := by dsimp only [deltaOf]; rw [hf1]; rfl
  have hd2 : deltaOf f2 = 0 := by dsimp only [deltaOf]; rw [hf2]; rfl
  have hprob := Spec.ProbabilisticCT.sntrup_recip_check_independent D wDist deltaOf T f1 f2 hd1 hd2
  dsimp only at hprob
  refine ⟨hok, hiff, hprob.1, hprob.2.1, hprob.2.2.2.1, ?_⟩
  intro f hne
  apply hprob.2.2.2.2.2 f
  intro hz
  exact hne ((hiff f).mp (by unfold Spec.ProbabilisticCT.sntrupInvertible; rw [if_pos hz]))

#print axioms Spec.Refinement.Conservative.sntrup_recip3_divStep_probabilisticCT_refines

-- =============================================================================
-- 2. HQC v5.1 Refinement (Kernels + HQC <-> Phase2 + Scalar + ProbabilisticCT)
-- =============================================================================

private theorem kernels_hqcGFMul_bv (a b : UInt8) :
    (Spec.GoModel.Kernels.HQCGFMul a b).toBitVec = Spec.Phase2.hqcGFMul a.toBitVec b.toBitVec := by
  unfold Spec.GoModel.Kernels.HQCGFMul Spec.Phase2.hqcGFMul
  dsimp only
  simp only [u16ToU8_toBitVec, UInt16.toBitVec_xor, UInt16.toBitVec_and, u16_sub_toBitVec,
    u8ToU16_toBitVec,
    shlU16_toBitVec _ 1 (by decide), shlU16_toBitVec _ 2 (by decide),
    shlU16_toBitVec _ 3 (by decide), shlU16_toBitVec _ 4 (by decide),
    shlU16_toBitVec _ 5 (by decide), shlU16_toBitVec _ 6 (by decide),
    shlU16_toBitVec _ 7 (by decide),
    shrU16_toBitVec _ 1 (by decide), shrU16_toBitVec _ 2 (by decide),
    shrU16_toBitVec _ 3 (by decide), shrU16_toBitVec _ 4 (by decide),
    shrU16_toBitVec _ 5 (by decide), shrU16_toBitVec _ 6 (by decide),
    shrU16_toBitVec _ 7 (by decide), shrU16_toBitVec _ 8 (by decide),
    shrU16_toBitVec _ 9 (by decide), shrU16_toBitVec _ 10 (by decide),
    shrU16_toBitVec _ 11 (by decide), shrU16_toBitVec _ 12 (by decide),
    shrU16_toBitVec _ 13 (by decide), shrU16_toBitVec _ 14 (by decide)]
  rfl

private def gf256XTime (x : BitVec 8) : BitVec 8 :=
  (x <<< 1) ^^^ (0x1b#8 &&& (0#8 - (x >>> 7)))

private def gf256MulStep (p a b : BitVec 8) : BitVec 8 × BitVec 8 × BitVec 8 :=
  (p ^^^ (a &&& (0#8 - (b &&& 1#8))), gf256XTime a, b >>> 1)

private def gf256Mul8 (a b : BitVec 8) : BitVec 8 :=
  let s1 := gf256MulStep 0#8 a b
  let s2 := gf256MulStep s1.1 s1.2.1 s1.2.2
  let s3 := gf256MulStep s2.1 s2.2.1 s2.2.2
  let s4 := gf256MulStep s3.1 s3.2.1 s3.2.2
  let s5 := gf256MulStep s4.1 s4.2.1 s4.2.2
  let s6 := gf256MulStep s5.1 s5.2.1 s5.2.2
  let s7 := gf256MulStep s6.1 s6.2.1 s6.2.2
  (gf256MulStep s7.1 s7.2.1 s7.2.2).1

private theorem hqcGFMul_eq_gf256Mul8 (a b : BitVec 8) :
    Spec.Phase2.hqcGFMul a b = gf256Mul8 a b := by
  simp only [Spec.Phase2.hqcGFMul, gf256Mul8, gf256MulStep, gf256XTime]
  bv_decide

private def gf256SqLin (x : BitVec 8) : BitVec 8 :=
  ((0#8 - ((x >>> 0) &&& 1#8)) &&& 0x01#8) ^^^
  ((0#8 - ((x >>> 1) &&& 1#8)) &&& 0x04#8) ^^^
  ((0#8 - ((x >>> 2) &&& 1#8)) &&& 0x10#8) ^^^
  ((0#8 - ((x >>> 3) &&& 1#8)) &&& 0x40#8) ^^^
  ((0#8 - ((x >>> 4) &&& 1#8)) &&& 0x1b#8) ^^^
  ((0#8 - ((x >>> 5) &&& 1#8)) &&& 0x6c#8) ^^^
  ((0#8 - ((x >>> 6) &&& 1#8)) &&& 0xab#8) ^^^
  ((0#8 - ((x >>> 7) &&& 1#8)) &&& 0x9a#8)

private theorem hqcGFMul_sq_eq_lin (x : BitVec 8) :
    Spec.Phase2.hqcGFMul x x = gf256SqLin x := by
  rw [hqcGFMul_eq_gf256Mul8]
  simp only [gf256Mul8, gf256MulStep, gf256XTime, gf256SqLin]
  bv_decide

private theorem hqcGFMul_sq_mul (x y : BitVec 8) :
    gf256SqLin (Spec.Phase2.hqcGFMul x y) =
      Spec.Phase2.hqcGFMul (gf256SqLin x) (gf256SqLin y) := by
  rw [← hqcGFMul_sq_eq_lin, ← hqcGFMul_sq_eq_lin, ← hqcGFMul_sq_eq_lin]
  rw [Spec.Phase2.hqcGFMul_assoc, ← Spec.Phase2.hqcGFMul_assoc y x y,
    Spec.Phase2.hqcGFMul_comm y x, Spec.Phase2.hqcGFMul_assoc x y y,
    ← Spec.Phase2.hqcGFMul_assoc]

private def gf256Sq4Lin (x : BitVec 8) : BitVec 8 :=
  gf256SqLin (gf256SqLin (gf256SqLin (gf256SqLin x)))

private theorem hqcGFMul_sq4_mul (x y : BitVec 8) :
    gf256Sq4Lin (Spec.Phase2.hqcGFMul x y) =
      Spec.Phase2.hqcGFMul (gf256Sq4Lin x) (gf256Sq4Lin y) := by
  unfold gf256Sq4Lin
  rw [hqcGFMul_sq_mul, hqcGFMul_sq_mul, hqcGFMul_sq_mul, hqcGFMul_sq_mul]

private theorem hqc_a15_pow17_tseitin (a a1 a2 a3 x0 x1 x y1 y2 y3 y4 z : BitVec 8)
    (h1 : a1 = gf256SqLin a)
    (h2 : a2 = gf256SqLin a1)
    (h3 : a3 = gf256SqLin a2)
    (h4 : x0 = gf256Mul8 a a1)
    (h5 : x1 = gf256Mul8 a2 a3)
    (h6 : x = gf256Mul8 x0 x1)
    (h7 : y1 = gf256SqLin x)
    (h8 : y2 = gf256SqLin y1)
    (h9 : y3 = gf256SqLin y2)
    (h10 : y4 = gf256SqLin y3)
    (h11 : z = gf256Mul8 x y4) :
    (a == 0#8 || z == 1#8) = true := by
  simp only [gf256Mul8, gf256MulStep, gf256XTime, gf256SqLin] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  bv_decide

private theorem hqc_a15_pow17_bv (a : BitVec 8) :
    let x := gf256Mul8 (gf256Mul8 a (gf256SqLin a))
      (gf256Mul8 (gf256SqLin (gf256SqLin a)) (gf256SqLin (gf256SqLin (gf256SqLin a))))
    (a == 0#8 || gf256Mul8 x (gf256Sq4Lin x) == 1#8) = true :=
  hqc_a15_pow17_tseitin a _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem hqc_gfInv_mul_bv (a : BitVec 8) :
    let a2 := Spec.Phase2.hqcGFMul a a
    let a4 := Spec.Phase2.hqcGFMul a2 a2
    let a8 := Spec.Phase2.hqcGFMul a4 a4
    let a16 := Spec.Phase2.hqcGFMul a8 a8
    let a32 := Spec.Phase2.hqcGFMul a16 a16
    let a64 := Spec.Phase2.hqcGFMul a32 a32
    let a128 := Spec.Phase2.hqcGFMul a64 a64
    let inv := Spec.Phase2.hqcGFMul
      (Spec.Phase2.hqcGFMul (Spec.Phase2.hqcGFMul (Spec.Phase2.hqcGFMul
        (Spec.Phase2.hqcGFMul (Spec.Phase2.hqcGFMul a2 a4) a8) a16) a32) a64) a128
    (a == 0#8 || Spec.Phase2.hqcGFMul a inv == 1#8) = true := by
  dsimp only
  let m := Spec.Phase2.hqcGFMul
  have h1 : m a (m (m (m (m (m (m (gf256SqLin a) (gf256SqLin (gf256SqLin a)))
      (gf256SqLin (gf256SqLin (gf256SqLin a))))
      (gf256Sq4Lin a)) (gf256Sq4Lin (gf256SqLin a)))
      (gf256Sq4Lin (gf256SqLin (gf256SqLin a))))
      (gf256Sq4Lin (gf256SqLin (gf256SqLin (gf256SqLin a))))) =
      m (m (m a (gf256SqLin a)) (m (gf256SqLin (gf256SqLin a)) (gf256SqLin (gf256SqLin (gf256SqLin a)))))
        (gf256Sq4Lin (m (m a (gf256SqLin a)) (m (gf256SqLin (gf256SqLin a)) (gf256SqLin (gf256SqLin (gf256SqLin a)))))) := by
    rw [hqcGFMul_sq4_mul, hqcGFMul_sq4_mul, hqcGFMul_sq4_mul]
    simp only [m, Spec.Phase2.hqcGFMul_assoc]
  have hsq : ∀ z : BitVec 8, Spec.Phase2.hqcGFMul z z = gf256SqLin z := hqcGFMul_sq_eq_lin
  simp only [hsq]
  change (a == 0#8 || m a (m (m (m (m (m (m (gf256SqLin a) (gf256SqLin (gf256SqLin a)))
      (gf256SqLin (gf256SqLin (gf256SqLin a))))
      (gf256Sq4Lin a)) (gf256Sq4Lin (gf256SqLin a)))
      (gf256Sq4Lin (gf256SqLin (gf256SqLin a))))
      (gf256Sq4Lin (gf256SqLin (gf256SqLin (gf256SqLin a))))) == 1#8) = true
  rw [h1]
  simp only [m, hqcGFMul_eq_gf256Mul8]
  exact hqc_a15_pow17_bv a

private theorem hqc_gfPow254_eq_gfInv (a : UInt8) :
    Spec.GoModel.HQC.gfPow a 254 = Spec.GoModel.HQC.gfInv a := by
  unfold Spec.GoModel.HQC.gfPow Spec.GoModel.HQC.gfInv
  rw [if_neg (by decide)]
  dsimp only
  have h1 : ∀ (fuel : Nat) (b r : UInt8) (e eNext : Int) (odd : Bool),
      0 < e →
      (i64ToInt (i64 e &&& i64 1) != 0) = odd →
      i64ToInt (sarI64 (i64 e) 1) = eNext →
      forFuel (fuel + 1) (b, e, r) (fun (base, e, res) =>
        if decide ((0 : Int) < e) then
          let res := if (i64ToInt (i64 e &&& i64 1) != 0) then Spec.GoModel.Kernels.HQCGFMul res base else res
          let base := Spec.GoModel.Kernels.HQCGFMul base base
          let e := i64ToInt (sarI64 (i64 e) 1)
          some (base, e, res)
        else none) =
      forFuel fuel (Spec.GoModel.Kernels.HQCGFMul b b, eNext,
        if odd then Spec.GoModel.Kernels.HQCGFMul r b else r) (fun (base, e, res) =>
        if decide ((0 : Int) < e) then
          let res := if (i64ToInt (i64 e &&& i64 1) != 0) then Spec.GoModel.Kernels.HQCGFMul res base else res
          let base := Spec.GoModel.Kernels.HQCGFMul base base
          let e := i64ToInt (sarI64 (i64 e) 1)
          some (base, e, res)
        else none) := by
    intro fuel b r e eNext odd he hodd hnext
    rw [forFuel_succ_eq]
    dsimp only
    rw [decide_eq_true he, if_pos rfl, hodd, hnext]
  have h0 : ∀ (fuel : Nat) (b r : UInt8),
      forFuel (fuel + 1) (b, (0 : Int), r) (fun (base, e, res) =>
        if decide ((0 : Int) < e) then
          let res := if (i64ToInt (i64 e &&& i64 1) != 0) then Spec.GoModel.Kernels.HQCGFMul res base else res
          let base := Spec.GoModel.Kernels.HQCGFMul base base
          let e := i64ToInt (sarI64 (i64 e) 1)
          some (base, e, res)
        else none) = (b, (0 : Int), r) := by
    intro fuel b r
    rw [forFuel_succ_eq]
    dsimp only
    rw [decide_eq_false (by omega), if_neg (by decide)]
  generalize ha2 : Spec.GoModel.Kernels.HQCGFMul a a = a2
  generalize ha4 : Spec.GoModel.Kernels.HQCGFMul a2 a2 = a4
  generalize ha8 : Spec.GoModel.Kernels.HQCGFMul a4 a4 = a8
  generalize ha16 : Spec.GoModel.Kernels.HQCGFMul a8 a8 = a16
  generalize ha32 : Spec.GoModel.Kernels.HQCGFMul a16 a16 = a32
  generalize ha64 : Spec.GoModel.Kernels.HQCGFMul a32 a32 = a64
  generalize ha128 : Spec.GoModel.Kernels.HQCGFMul a64 a64 = a128
  rw [h1 63 a 1 254 127 false (by decide) (by decide) (by decide), if_neg (by decide), ha2]
  rw [h1 62 a2 1 127 63 true (by decide) (by decide) (by decide), if_pos rfl, ha4]
  have h1l : Spec.GoModel.Kernels.HQCGFMul 1 a2 = a2 := by
    apply UInt8.toBitVec_inj.mp
    rw [kernels_hqcGFMul_bv, Spec.Phase2.hqcGFMul_comm]
    exact Spec.Phase2.hqcGFMul_one_right a2.toBitVec
  rw [h1l]
  rw [h1 61 a4 a2 63 31 true (by decide) (by decide) (by decide), if_pos rfl, ha8]
  rw [h1 60 a8 _ 31 15 true (by decide) (by decide) (by decide), if_pos rfl, ha16]
  rw [h1 59 a16 _ 15 7 true (by decide) (by decide) (by decide), if_pos rfl, ha32]
  rw [h1 58 a32 _ 7 3 true (by decide) (by decide) (by decide), if_pos rfl, ha64]
  rw [h1 57 a64 _ 3 1 true (by decide) (by decide) (by decide), if_pos rfl, ha128]
  rw [h1 56 a128 _ 1 0 true (by decide) (by decide) (by decide), if_pos rfl]
  rw [h0 55 _ _]

theorem hqc_gfMul_and_gfInv_refines (a b c : UInt8) :
    (Spec.GoModel.Kernels.HQCGFMul a b).toBitVec = Spec.Phase2.hqcGFMulRef a.toBitVec b.toBitVec ∧
    Spec.GoModel.Kernels.HQCGFMul a b = Spec.GoModel.Kernels.HQCGFMul b a ∧
    Spec.GoModel.Kernels.HQCGFMul (Spec.GoModel.Kernels.HQCGFMul a b) c =
      Spec.GoModel.Kernels.HQCGFMul a (Spec.GoModel.Kernels.HQCGFMul b c) ∧
    Spec.GoModel.Kernels.HQCGFMul 0x80 0x02 = 0x1b ∧
    Spec.GoModel.HQC.gfInv 0 = 0 ∧
    (a ≠ 0 → Spec.GoModel.Kernels.HQCGFMul a (Spec.GoModel.HQC.gfInv a) = 1 ∧
      Spec.GoModel.HQC.gfPow a 254 = Spec.GoModel.HQC.gfInv a) := by
  have hab := kernels_hqcGFMul_bv a b
  have href := Spec.Phase2.hqcGFMul_eq_ref a.toBitVec b.toBitVec
  have hcomm : Spec.GoModel.Kernels.HQCGFMul a b = Spec.GoModel.Kernels.HQCGFMul b a := by
    apply UInt8.toBitVec_inj.mp
    rw [kernels_hqcGFMul_bv, kernels_hqcGFMul_bv]
    exact Spec.Phase2.hqcGFMul_comm a.toBitVec b.toBitVec
  have hassoc : Spec.GoModel.Kernels.HQCGFMul (Spec.GoModel.Kernels.HQCGFMul a b) c =
      Spec.GoModel.Kernels.HQCGFMul a (Spec.GoModel.Kernels.HQCGFMul b c) := by
    apply UInt8.toBitVec_inj.mp
    rw [kernels_hqcGFMul_bv, kernels_hqcGFMul_bv, kernels_hqcGFMul_bv, kernels_hqcGFMul_bv]
    exact Spec.Phase2.hqcGFMul_assoc a.toBitVec b.toBitVec c.toBitVec
  have hpoly : Spec.GoModel.Kernels.HQCGFMul 0x80 0x02 = 0x1b := by
    apply UInt8.toBitVec_inj.mp
    rw [kernels_hqcGFMul_bv]
    exact Spec.Phase2.hqcGFMul_mod_poly
  have hinv0 : Spec.GoModel.HQC.gfInv 0 = 0 := by
    apply UInt8.toBitVec_inj.mp
    unfold Spec.GoModel.HQC.gfInv
    dsimp only
    simp only [kernels_hqcGFMul_bv, u8_zero_toBitVec,
      show (0#8 : BitVec 8) = BitVec.ofNat 8 0 from rfl, Spec.Phase2.hqcGFMul_zero_right]
  refine ⟨hab.trans href, hcomm, hassoc, hpoly, hinv0, ?_⟩
  intro hne
  refine ⟨?_, hqc_gfPow254_eq_gfInv a⟩
  apply UInt8.toBitVec_inj.mp
  unfold Spec.GoModel.HQC.gfInv
  dsimp only
  simp only [kernels_hqcGFMul_bv]
  have hinv := hqc_gfInv_mul_bv a.toBitVec
  dsimp only at hinv
  have hneBv : (a.toBitVec == 0#8) = false := beq_false_of_ne (fun h => hne (UInt8.toBitVec_inj.mp h))
  rw [hneBv, Bool.false_or, beq_iff_eq] at hinv
  exact hinv

#print axioms Spec.Refinement.Conservative.hqc_gfMul_and_gfInv_refines

private theorem kernels_hqcBarrett17669_bv (x : UInt32) :
    (Spec.GoModel.Kernels.HQCBarrettReduce17669 x).toBitVec =
      Spec.Phase2.hqcBarrettReduce17669 x.toBitVec := by
  unfold Spec.GoModel.Kernels.HQCBarrettReduce17669 Spec.Phase2.hqcBarrettReduce17669
    Spec.Phase2.hqcBarrettAux Spec.Phase2.hqc17669N Spec.Phase2.hqc17669Mult
  dsimp only
  simp only [u32ToU16_toBitVec, u32_add_toBitVec, UInt32.toBitVec_and, u32_sub_toBitVec,
    shrU32_toBitVec _ 31 (by decide), u64ToU32_toBitVec,
    u64_sub_toBitVec, u64_mul_toBitVec, shrU64_toBitVec _ 40 (by decide),
    u32ToU64_toBitVec]
  rfl

private theorem kernels_hqcBarrett35851_bv (x : UInt32) :
    (Spec.GoModel.Kernels.HQCBarrettReduce35851 x).toBitVec =
      Spec.Phase2.hqcBarrettReduce35851 x.toBitVec := by
  unfold Spec.GoModel.Kernels.HQCBarrettReduce35851 Spec.Phase2.hqcBarrettReduce35851
    Spec.Phase2.hqcBarrettAux Spec.Phase2.hqc35851N Spec.Phase2.hqc35851Mult
  dsimp only
  simp only [u32ToU16_toBitVec, u32_add_toBitVec, UInt32.toBitVec_and, u32_sub_toBitVec,
    shrU32_toBitVec _ 31 (by decide), u64ToU32_toBitVec,
    u64_sub_toBitVec, u64_mul_toBitVec, shrU64_toBitVec _ 40 (by decide),
    u32ToU64_toBitVec]
  rfl

private theorem kernels_hqcBarrett57637_bv (x : UInt32) :
    (Spec.GoModel.Kernels.HQCBarrettReduce57637 x).toBitVec =
      Spec.Phase2.hqcBarrettReduce57637 x.toBitVec := by
  unfold Spec.GoModel.Kernels.HQCBarrettReduce57637 Spec.Phase2.hqcBarrettReduce57637
    Spec.Phase2.hqcBarrettAux Spec.Phase2.hqc57637N Spec.Phase2.hqc57637Mult
  dsimp only
  simp only [u32ToU16_toBitVec, u32_add_toBitVec, UInt32.toBitVec_and, u32_sub_toBitVec,
    shrU32_toBitVec _ 31 (by decide), u64ToU32_toBitVec,
    u64_sub_toBitVec, u64_mul_toBitVec, shrU64_toBitVec _ 40 (by decide),
    u32ToU64_toBitVec]
  rfl

private theorem barrett_bv64_eq_mod (x : BitVec 32) (r : BitVec 16) (q : BitVec 64)
    (n : Nat) (hnPos : 0 < n) (hnLt : n < 65536) (hqLt : q.toNat < 2000)
    (hx : x.toNat < 16777216)
    (hr : BitVec.ult r (BitVec.ofNat 16 n) = true)
    (heq : q * BitVec.ofNat 64 n + r.zeroExtend 64 = x.zeroExtend 64) :
    r.toNat = x.toNat % n := by
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hrLt : r.toNat < n := by
    simp only [BitVec.ult, decide_eq_true_eq] at hr
    have hn16 : (BitVec.ofNat 16 n).toNat = n := Nat.mod_eq_of_lt hnLt
    rw [hn16] at hr
    exact hr
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth] at hnat
  have hn64 : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have hr64 : r.toNat % 2 ^ 64 = r.toNat := Nat.mod_eq_of_lt (by omega)
  have hx64 : x.toNat % 2 ^ 64 = x.toNat := Nat.mod_eq_of_lt (by omega)
  have hqn : q.toNat * n < 2 ^ 64 := by
    have h1 := Nat.mul_le_mul (Nat.le_of_lt hqLt) (Nat.le_of_lt hnLt)
    have h2 : 2000 * 65536 < 2 ^ 64 := by decide
    exact Nat.lt_of_le_of_lt h1 h2
  have hsumLt : q.toNat * n + r.toNat < 2 ^ 64 := by
    have h1 := Nat.mul_le_mul (Nat.le_of_lt hqLt) (Nat.le_of_lt hnLt)
    omega
  rw [hn64, hr64, hx64, Nat.mod_eq_of_lt hqn, Nat.mod_eq_of_lt hsumLt] at hnat
  have hmod := congrArg (· % n) hnat.symm
  dsimp only at hmod
  rw [Nat.mul_comm q.toNat n, Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt] at hmod
  exact hmod.symm

private theorem hqcBarrett_mod_exact (x : UInt32) (hx : x.toNat < 16777216) :
    (Spec.GoModel.Kernels.HQCBarrettReduce17669 x).toNat = x.toNat % Spec.Phase2.hqc17669N ∧
    (Spec.GoModel.Kernels.HQCBarrettReduce35851 x).toNat = x.toNat % Spec.Phase2.hqc35851N ∧
    (Spec.GoModel.Kernels.HQCBarrettReduce57637 x).toNat = x.toNat % Spec.Phase2.hqc57637N := by
  have hxBv : BitVec.ult x.toBitVec (BitVec.ofNat 32 16777216) = true := by
    simp only [BitVec.ult, decide_eq_true_eq]
    exact hx
  refine ⟨?_, ?_, ?_⟩
  · have hsp := Spec.Phase2.hqcBarrettReduce17669_spec x.toBitVec hxBv
    dsimp only at hsp
    let x64 := x.toBitVec.zeroExtend 64
    let qh := (x64 * BitVec.ofNat 64 Spec.Phase2.hqc17669Mult) >>> 40
    let r0 := (x64 - qh * BitVec.ofNat 64 Spec.Phase2.hqc17669N).truncate 32
    let q := if BitVec.ule (BitVec.ofNat 32 Spec.Phase2.hqc17669N) r0 then qh + BitVec.ofNat 64 1 else qh
    have hqLt : q.toNat < 2000 := by
      have hbv : BitVec.ult q (BitVec.ofNat 64 2000) = true := by
        dsimp only [q, r0, qh, x64, Spec.Phase2.hqc17669N, Spec.Phase2.hqc17669Mult]
        bv_decide
      simp only [BitVec.ult, decide_eq_true_eq] at hbv
      exact hbv
    change (Spec.GoModel.Kernels.HQCBarrettReduce17669 x).toBitVec.toNat = _
    rw [kernels_hqcBarrett17669_bv]
    exact barrett_bv64_eq_mod x.toBitVec _ q Spec.Phase2.hqc17669N (by decide) (by decide) hqLt hx hsp.1 hsp.2
  · have hsp := Spec.Phase2.hqcBarrettReduce35851_spec x.toBitVec hxBv
    dsimp only at hsp
    let x64 := x.toBitVec.zeroExtend 64
    let qh := (x64 * BitVec.ofNat 64 Spec.Phase2.hqc35851Mult) >>> 40
    let r0 := (x64 - qh * BitVec.ofNat 64 Spec.Phase2.hqc35851N).truncate 32
    let q := if BitVec.ule (BitVec.ofNat 32 Spec.Phase2.hqc35851N) r0 then qh + BitVec.ofNat 64 1 else qh
    have hqLt : q.toNat < 2000 := by
      have hbv : BitVec.ult q (BitVec.ofNat 64 2000) = true := by
        dsimp only [q, r0, qh, x64, Spec.Phase2.hqc35851N, Spec.Phase2.hqc35851Mult]
        bv_decide
      simp only [BitVec.ult, decide_eq_true_eq] at hbv
      exact hbv
    change (Spec.GoModel.Kernels.HQCBarrettReduce35851 x).toBitVec.toNat = _
    rw [kernels_hqcBarrett35851_bv]
    exact barrett_bv64_eq_mod x.toBitVec _ q Spec.Phase2.hqc35851N (by decide) (by decide) hqLt hx hsp.1 hsp.2
  · have hsp := Spec.Phase2.hqcBarrettReduce57637_spec x.toBitVec hxBv
    dsimp only at hsp
    let x64 := x.toBitVec.zeroExtend 64
    let qh := (x64 * BitVec.ofNat 64 Spec.Phase2.hqc57637Mult) >>> 40
    let r0 := (x64 - qh * BitVec.ofNat 64 Spec.Phase2.hqc57637N).truncate 32
    let q := if BitVec.ule (BitVec.ofNat 32 Spec.Phase2.hqc57637N) r0 then qh + BitVec.ofNat 64 1 else qh
    have hqLt : q.toNat < 2000 := by
      have hbv : BitVec.ult q (BitVec.ofNat 64 2000) = true := by
        dsimp only [q, r0, qh, x64, Spec.Phase2.hqc57637N, Spec.Phase2.hqc57637Mult]
        bv_decide
      simp only [BitVec.ult, decide_eq_true_eq] at hbv
      exact hbv
    change (Spec.GoModel.Kernels.HQCBarrettReduce57637 x).toBitVec.toNat = _
    rw [kernels_hqcBarrett57637_bv]
    exact barrett_bv64_eq_mod x.toBitVec _ q Spec.Phase2.hqc57637N (by decide) (by decide) hqLt hx hsp.1 hsp.2

theorem hqc_barrettReduce_refines (x : UInt32) (hx : x.toNat < 16777216) :
    (Spec.GoModel.Kernels.HQCBarrettReduce17669 x).toBitVec = Spec.Phase2.hqcBarrettReduce17669 x.toBitVec ∧
    (Spec.GoModel.Kernels.HQCBarrettReduce35851 x).toBitVec = Spec.Phase2.hqcBarrettReduce35851 x.toBitVec ∧
    (Spec.GoModel.Kernels.HQCBarrettReduce57637 x).toBitVec = Spec.Phase2.hqcBarrettReduce57637 x.toBitVec ∧
    (Spec.GoModel.Kernels.HQCBarrettReduce17669 x).toNat = x.toNat % Spec.Phase2.hqc17669N ∧
    (Spec.GoModel.Kernels.HQCBarrettReduce35851 x).toNat = x.toNat % Spec.Phase2.hqc35851N ∧
    (Spec.GoModel.Kernels.HQCBarrettReduce57637 x).toNat = x.toNat % Spec.Phase2.hqc57637N := by
  have hmod := hqcBarrett_mod_exact x hx
  exact ⟨kernels_hqcBarrett17669_bv x, kernels_hqcBarrett35851_bv x, kernels_hqcBarrett57637_bv x,
    hmod.1, hmod.2.1, hmod.2.2⟩

#print axioms Spec.Refinement.Conservative.hqc_barrettReduce_refines

/-- Textbook RM(1, 7) codeword bit at index `idx in [0, 127]` for message byte `b`. -/
def rm17Bit (b : UInt8) (idx : Nat) : Bool :=
  let bit (v k : Nat) : Bool := ((v >>> k) &&& 1) == 1
  let b7 := bit b.toNat 7
  let c0 := bit b.toNat 0 && !(bit idx 0)
  let c1 := bit b.toNat 1 && !(bit idx 1)
  let c2 := bit b.toNat 2 && !(bit idx 2)
  let c3 := bit b.toNat 3 && bit idx 3
  let c4 := bit b.toNat 4 && bit idx 4
  let c5 := bit b.toNat 5 && bit idx 5
  let c6 := bit b.toNat 6 && bit idx 6
  xor (xor (xor (xor (xor (xor (xor b7 c0) c1) c2) c3) c4) c5) c6

/-- Textbook RM(1, 7) 128-bit generator rows (lo, hi) for each of the 8 message bits. -/
private def rm17GenLo (k : Fin 8) : UInt64 :=
  match k.val with
  | 0 => 0x5555555555555555
  | 1 => 0x3333333333333333
  | 2 => 0x0f0f0f0f0f0f0f0f
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | 6 => 0x0000000000000000
  | _ => 0xffffffffffffffff

private def rm17GenHi (k : Fin 8) : UInt64 :=
  match k.val with
  | 0 => 0x5555555555555555
  | 1 => 0x3333333333333333
  | 2 => 0x0f0f0f0f0f0f0f0f
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | 6 => 0xffffffffffffffff
  | _ => 0xffffffffffffffff

private def rm17WordLo (b : BitVec 8) : BitVec 64 :=
  let g (k : Fin 8) : BitVec 64 :=
    if ((b >>> k.val) &&& 1#8) != 0#8 then (rm17GenLo k).toBitVec else 0#64
  g ⟨0, by decide⟩ ^^^ g ⟨1, by decide⟩ ^^^ g ⟨2, by decide⟩ ^^^ g ⟨3, by decide⟩ ^^^
  g ⟨4, by decide⟩ ^^^ g ⟨5, by decide⟩ ^^^ g ⟨6, by decide⟩ ^^^ g ⟨7, by decide⟩

private def rm17WordHi (b : BitVec 8) : BitVec 64 :=
  let g (k : Fin 8) : BitVec 64 :=
    if ((b >>> k.val) &&& 1#8) != 0#8 then (rm17GenHi k).toBitVec else 0#64
  g ⟨0, by decide⟩ ^^^ g ⟨1, by decide⟩ ^^^ g ⟨2, by decide⟩ ^^^ g ⟨3, by decide⟩ ^^^
  g ⟨4, by decide⟩ ^^^ g ⟨5, by decide⟩ ^^^ g ⟨6, by decide⟩ ^^^ g ⟨7, by decide⟩

private theorem rm17Gen_eq_bit :
    (List.range 8).all (fun k =>
      let b : UInt8 := UInt8.ofNat (1 <<< k)
      let lo := rm17GenLo ⟨k % 8, Nat.mod_lt k (by decide)⟩
      let hi := rm17GenHi ⟨k % 8, Nat.mod_lt k (by decide)⟩
      (List.range 64).all (fun j =>
        (((lo.toNat >>> j) &&& 1) == 1) == rm17Bit b j &&
        (((hi.toNat >>> j) &&& 1) == 1) == rm17Bit b (j + 64))) = true := by
  decide

private theorem rmEncodeByte_bv_grid :
    ∀ hi lo : Fin 16,
      let msg : UInt8 := UInt8.ofNat (hi.val * 16 + lo.val)
      (Spec.GoModel.HQC.rmEncodeByte msg).1.toBitVec = rm17WordLo msg.toBitVec ∧
      (Spec.GoModel.HQC.rmEncodeByte msg).2.toBitVec = rm17WordHi msg.toBitVec := by
  decide

private theorem rmEncodeByte_bv (msg : UInt8) :
    (Spec.GoModel.HQC.rmEncodeByte msg).1.toBitVec = rm17WordLo msg.toBitVec ∧
    (Spec.GoModel.HQC.rmEncodeByte msg).2.toBitVec = rm17WordHi msg.toBitVec := by
  have hlt : msg.toNat < 256 := msg.toBitVec.isLt
  have hk := rmEncodeByte_bv_grid ⟨msg.toNat / 16, by omega⟩ ⟨msg.toNat % 16, Nat.mod_lt _ (by decide)⟩
  have hmsg : UInt8.ofNat (msg.toNat / 16 * 16 + msg.toNat % 16) = msg := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    change (msg.toNat / 16 * 16 + msg.toNat % 16) % 256 = msg.toNat
    omega
  dsimp only at hk
  rw [hmsg] at hk
  exact hk

theorem hqc_rmHadamard_and_rmEncode_refines (a b : Int16) (msg : UInt8)
    (halo : BitVec.sle (BitVec.ofInt 16 (-16383)) a.toBitVec = true)
    (hahi : BitVec.sle a.toBitVec (BitVec.ofNat 16 16383) = true)
    (hblo : BitVec.sle (BitVec.ofInt 16 (-16383)) b.toBitVec = true)
    (hbhi : BitVec.sle b.toBitVec (BitVec.ofNat 16 16383) = true) :
    (Spec.GoModel.Kernels.HQCRMHadamardStep a b).toBitVec =
      Spec.Phase2.hqcRMHadamardStep a.toBitVec b.toBitVec ∧
    let packed := Spec.GoModel.Kernels.HQCRMHadamardStep a b
    let sum16 := Spec.GoModel.SubtleExt.ToI16 (u32ToU16 ((shrU32 packed 16) &&& 65535))
    let diff16 := Spec.GoModel.SubtleExt.ToI16 (u32ToU16 (packed &&& 65535))
    sum16.toBitVec.signExtend 32 = a.toBitVec.signExtend 32 + b.toBitVec.signExtend 32 ∧
    diff16.toBitVec.signExtend 32 = a.toBitVec.signExtend 32 - b.toBitVec.signExtend 32 ∧
    let (lo, hi) := Spec.GoModel.HQC.rmEncodeByte msg
    lo.toBitVec = rm17WordLo msg.toBitVec ∧
    hi.toBitVec = rm17WordHi msg.toBitVec ∧
    (∀ k : Fin 8, ∀ j : Fin 64,
      let bk : UInt8 := UInt8.ofNat (1 <<< k.val)
      (((rm17GenLo k).toNat >>> j.val) &&& 1 == 1) = rm17Bit bk j.val ∧
      (((rm17GenHi k).toNat >>> j.val) &&& 1 == 1) = rm17Bit bk (j.val + 64)) := by
  have hstep : (Spec.GoModel.Kernels.HQCRMHadamardStep a b).toBitVec =
      Spec.Phase2.hqcRMHadamardStep a.toBitVec b.toBitVec := by
    unfold Spec.GoModel.Kernels.HQCRMHadamardStep Spec.Phase2.hqcRMHadamardStep
    dsimp only
    rw [UInt32.toBitVec_or, shlU32_toBitVec _ 16 (by decide), u16ToU32_toBitVec,
      u16ToU32_toBitVec, i16ToU16_toBitVec, i16ToU16_toBitVec,
      i16_add_toBitVec, i16_sub_toBitVec]
  have hsp := Spec.Phase2.hqcRMHadamardStep_spec a.toBitVec b.toBitVec halo hahi hblo hbhi
  dsimp only at hsp
  have hrm := rmEncodeByte_bv msg
  refine ⟨hstep, ?_, ?_, hrm.1, hrm.2, ?_⟩
  · rw [subtle_toI16_toBitVec, u32ToU16_toBitVec, UInt32.toBitVec_and,
      shrU32_toBitVec _ 16 (by decide), hstep]
    change (((Spec.Phase2.hqcRMHadamardStep a.toBitVec b.toBitVec >>> 16) &&& 65535#32).truncate 16).signExtend 32 = _
    have hmask : (((Spec.Phase2.hqcRMHadamardStep a.toBitVec b.toBitVec >>> 16) &&& 65535#32).truncate 16) =
        (Spec.Phase2.hqcRMHadamardStep a.toBitVec b.toBitVec >>> 16).truncate 16 := by bv_decide
    rw [hmask]; exact hsp.1
  · rw [subtle_toI16_toBitVec, u32ToU16_toBitVec, UInt32.toBitVec_and, hstep]
    change ((Spec.Phase2.hqcRMHadamardStep a.toBitVec b.toBitVec &&& 65535#32).truncate 16).signExtend 32 = _
    have hmask : ((Spec.Phase2.hqcRMHadamardStep a.toBitVec b.toBitVec &&& 65535#32).truncate 16) =
        (Spec.Phase2.hqcRMHadamardStep a.toBitVec b.toBitVec).truncate 16 := by bv_decide
    rw [hmask]; exact hsp.2
  · intro k j
    have hm1 := List.all_eq_true.mp rm17Gen_eq_bit k.val (List.mem_range.mpr k.isLt)
    dsimp only at hm1
    have hmod : (⟨k.val % 8, Nat.mod_lt k.val (by decide)⟩ : Fin 8) = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rw [hmod] at hm1
    have hm2 := List.all_eq_true.mp hm1 j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm2
    exact hm2

#print axioms Spec.Refinement.Conservative.hqc_rmHadamard_and_rmEncode_refines

theorem hqc_gf2XorBlock8_refines (dst src : Array UInt64)
    (hdst : dst.size = 8) (hsrc : src.size = 8) :
    let out := Spec.GoModel.Kernels.GF2XorBlock8 dst src
    let dVec : Vector (BitVec 64) 8 := Vector.ofFn (fun i => (getArr dst (i.val : Int)).toBitVec)
    let sVec : Vector (BitVec 64) 8 := Vector.ofFn (fun i => (getArr src (i.val : Int)).toBitVec)
    out.size = 8 ∧
    (∀ i : Fin 8, (getArr out (i.val : Int)).toBitVec = (Spec.gf2XorBlock8 dVec sVec).get i) ∧
    (∀ i : Fin 8, getArr (Spec.GoModel.Kernels.GF2XorBlock8 out src) (i.val : Int) = getArr dst (i.val : Int)) := by
  have h1 : ∀ a b : Array UInt64, a.size = 8 →
      (Spec.GoModel.Kernels.GF2XorBlock8 a b).size = 8 ∧
      ∀ i : Fin 8, getArr (Spec.GoModel.Kernels.GF2XorBlock8 a b) (i.val : Int) =
        getArr a (i.val : Int) ^^^ getArr b (i.val : Int) := by
    intro a b ha
    unfold Spec.GoModel.Kernels.GF2XorBlock8 Spec.GoModel.Kernels.GF2XorBlock8PureGo
    dsimp only
    have hsz : ∀ (x : Array UInt64) (i : Int) (v : UInt64), (setArr x i v).size = x.size :=
      fun x i v => size_setArr x i v
    refine ⟨by simp only [hsz, ha], ?_⟩
    intro i
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ =>
      change getArr _ (0 : Int) = getArr a (0 : Int) ^^^ getArr b (0 : Int)
      rw [getArr_setArr_ne_int _ 7 0 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 6 0 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 5 0 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 4 0 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 3 0 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 2 0 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 1 0 _ (by omega) (by omega) (by omega),
        getArr_setArr_same_int _ 0 _ (by omega) (by omega)]
    | 1, _ =>
      change getArr _ (1 : Int) = getArr a (1 : Int) ^^^ getArr b (1 : Int)
      rw [getArr_setArr_ne_int _ 7 1 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 6 1 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 5 1 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 4 1 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 3 1 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 2 1 _ (by omega) (by omega) (by omega),
        getArr_setArr_same_int _ 1 _ (by omega) (by simp only [hsz, ha]; omega),
        getArr_setArr_ne_int _ 0 1 _ (by omega) (by omega) (by omega)]
    | 2, _ =>
      change getArr _ (2 : Int) = getArr a (2 : Int) ^^^ getArr b (2 : Int)
      rw [getArr_setArr_ne_int _ 7 2 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 6 2 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 5 2 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 4 2 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 3 2 _ (by omega) (by omega) (by omega),
        getArr_setArr_same_int _ 2 _ (by omega) (by simp only [hsz, ha]; omega),
        getArr_setArr_ne_int _ 1 2 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 0 2 _ (by omega) (by omega) (by omega)]
    | 3, _ =>
      change getArr _ (3 : Int) = getArr a (3 : Int) ^^^ getArr b (3 : Int)
      rw [getArr_setArr_ne_int _ 7 3 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 6 3 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 5 3 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 4 3 _ (by omega) (by omega) (by omega),
        getArr_setArr_same_int _ 3 _ (by omega) (by simp only [hsz, ha]; omega),
        getArr_setArr_ne_int _ 2 3 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 1 3 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 0 3 _ (by omega) (by omega) (by omega)]
    | 4, _ =>
      change getArr _ (4 : Int) = getArr a (4 : Int) ^^^ getArr b (4 : Int)
      rw [getArr_setArr_ne_int _ 7 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 6 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 5 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_same_int _ 4 _ (by omega) (by simp only [hsz, ha]; omega),
        getArr_setArr_ne_int _ 3 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 2 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 1 4 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 0 4 _ (by omega) (by omega) (by omega)]
    | 5, _ =>
      change getArr _ (5 : Int) = getArr a (5 : Int) ^^^ getArr b (5 : Int)
      rw [getArr_setArr_ne_int _ 7 5 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 6 5 _ (by omega) (by omega) (by omega),
        getArr_setArr_same_int _ 5 _ (by omega) (by simp only [hsz, ha]; omega),
        getArr_setArr_ne_int _ 4 5 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 3 5 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 2 5 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 1 5 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 0 5 _ (by omega) (by omega) (by omega)]
    | 6, _ =>
      change getArr _ (6 : Int) = getArr a (6 : Int) ^^^ getArr b (6 : Int)
      rw [getArr_setArr_ne_int _ 7 6 _ (by omega) (by omega) (by omega),
        getArr_setArr_same_int _ 6 _ (by omega) (by simp only [hsz, ha]; omega),
        getArr_setArr_ne_int _ 5 6 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 4 6 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 3 6 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 2 6 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 1 6 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 0 6 _ (by omega) (by omega) (by omega)]
    | 7, _ =>
      change getArr _ (7 : Int) = getArr a (7 : Int) ^^^ getArr b (7 : Int)
      rw [getArr_setArr_same_int _ 7 _ (by omega) (by simp only [hsz, ha]; omega),
        getArr_setArr_ne_int _ 6 7 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 5 7 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 4 7 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 3 7 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 2 7 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 1 7 _ (by omega) (by omega) (by omega),
        getArr_setArr_ne_int _ 0 7 _ (by omega) (by omega) (by omega)]
  have ho := h1 dst src hdst
  have ho2 := h1 (Spec.GoModel.Kernels.GF2XorBlock8 dst src) src ho.1
  have _ := hsrc
  refine ⟨ho.1, ?_, ?_⟩
  · intro i
    rw [ho.2 i, UInt64.toBitVec_xor]
    unfold Spec.gf2XorBlock8
    rw [vec_get_ofFn, vec_get_ofFn, vec_get_ofFn]
  · intro i
    apply UInt64.toBitVec_inj.mp
    rw [ho2.2 i, ho.2 i, UInt64.toBitVec_xor, UInt64.toBitVec_xor]
    have hinv := Spec.gf2XorBlock8_involution
      (Vector.ofFn (fun k : Fin 8 => (getArr dst (k.val : Int)).toBitVec))
      (Vector.ofFn (fun k : Fin 8 => (getArr src (k.val : Int)).toBitVec))
    have hget := congrArg (fun v : Vector (BitVec 64) 8 => v.get i) hinv
    dsimp only at hget
    unfold Spec.gf2XorBlock8 at hget
    rw [vec_get_ofFn, vec_get_ofFn, vec_get_ofFn, vec_get_ofFn] at hget
    exact hget

#print axioms Spec.Refinement.Conservative.hqc_gf2XorBlock8_refines

theorem hqc_paramLayout_pkCanonical_karatsuba_refines (id : UInt8) (lastByte : UInt8) (n bLen dstLen scratchLen : Int) :
    (Spec.GoModel.HQC.lookupHQCParamLayoutCore id).2 = Spec.GoModel.HQC.validHQCParamIDCore id ∧
    (id = 1 ∨ id = 2 ∨ id = 3 →
      let (lay, ok) := Spec.GoModel.HQC.lookupHQCParamLayoutCore id
      ok = true ∧
      ((id = 1 ∧ lay.N.toInt = Spec.Phase2.hqc17669N ∧ lay.N.toInt = Spec.ProbabilisticCT.hqc1N) ∨
       (id = 2 ∧ lay.N.toInt = Spec.Phase2.hqc35851N ∧ lay.N.toInt = Spec.ProbabilisticCT.hqc3N) ∨
       (id = 3 ∧ lay.N.toInt = Spec.Phase2.hqc57637N ∧ lay.N.toInt = Spec.ProbabilisticCT.hqc5N)) ∧
      8 * lay.VecBytes.toNat - lay.N.toInt.toNat = lay.UnusedBits.toNat ∧
      ((Spec.GoModel.HQC.validateHQCPKCanonicalCore id (u16ToInt lay.PKBytes) lastByte).2 = true ↔
        lastByte.toNat < 2 ^ (8 - lay.UnusedBits.toNat))) ∧
    (17 ≤ n → n ≤ 901 → n ≤ bLen → 2 * n ≤ dstLen → 4 * (n - divInt n 2) ≤ scratchLen →
      let (sp, ok) := Spec.GoModel.HQC.planHQCKaratsubaStepCore n bLen dstLen scratchLen
      ok = true ∧ sp.UseBase = false ∧
      sp.Half.toInt + sp.High.toInt = n ∧ sp.Half.toInt ≤ sp.High.toInt ∧
      sp.High.toInt ≤ sp.Half.toInt + 1 ∧ sp.ScratchMin.toInt = 4 * sp.High.toInt) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Spec.GoModel.HQC.lookupHQCParamLayoutCore Spec.GoModel.HQC.validHQCParamIDCore
    by_cases h1 : id = 1
    · subst h1; decide
    · by_cases h2 : id = 2
      · subst h2; decide
      · by_cases h3 : id = 3
        · subst h3; decide
        · have b1 : (id == 1) = false := beq_false_of_ne h1
          have b2 : (id == 2) = false := beq_false_of_ne h2
          have b3 : (id == 3) = false := beq_false_of_ne h3
          simp only [b1, b2, b3, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  · intro hid
    rcases hid with rfl | rfl | rfl
    · refine ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩, by decide, ?_⟩
      unfold Spec.GoModel.HQC.validateHQCPKCanonicalCore Spec.GoModel.HQC.lookupHQCParamLayoutCore
      dsimp only
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte]
      have h5 : ((3 : UInt8) == 5) = false := by decide
      rw [h5]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (if decide (32 ≤ (lastByte.toNat : Int)) then (0, false) else (2241, true)).2 = true ↔ lastByte.toNat < 32
      by_cases hlt : lastByte.toNat < 32
      · have hnot : decide (32 ≤ (lastByte.toNat : Int)) = false := decide_eq_false (by omega)
        rw [hnot]; simp [hlt]
      · have hge : decide (32 ≤ (lastByte.toNat : Int)) = true := decide_eq_true (by omega)
        rw [hge]; simp [hlt]
    · refine ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by decide, ?_⟩
      unfold Spec.GoModel.HQC.validateHQCPKCanonicalCore Spec.GoModel.HQC.lookupHQCParamLayoutCore
      dsimp only
      have h21 : ((2 : UInt8) == 1) = false := by decide
      rw [h21]; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.not_true,
        Bool.false_or, bne_self_eq_false]
      change (if decide (8 ≤ (lastByte.toNat : Int)) then (0, false) else (4514, true)).2 = true ↔ lastByte.toNat < 8
      by_cases hlt : lastByte.toNat < 8
      · have hnot : decide (8 ≤ (lastByte.toNat : Int)) = false := decide_eq_false (by omega)
        rw [hnot]; simp [hlt]
      · have hge : decide (8 ≤ (lastByte.toNat : Int)) = true := decide_eq_true (by omega)
        rw [hge]; simp [hlt]
    · refine ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), by decide, ?_⟩
      unfold Spec.GoModel.HQC.validateHQCPKCanonicalCore Spec.GoModel.HQC.lookupHQCParamLayoutCore
      dsimp only
      have h31 : ((3 : UInt8) == 1) = false := by decide
      have h32 : ((3 : UInt8) == 2) = false := by decide
      rw [h31, h32]; simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.not_true,
        Bool.false_or, bne_self_eq_false]
      have h5 : ((3 : UInt8) == 5) = false := by decide
      rw [h5]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (if decide (32 ≤ (lastByte.toNat : Int)) then (0, false) else (7237, true)).2 = true ↔ lastByte.toNat < 32
      by_cases hlt : lastByte.toNat < 32
      · have hnot : decide (32 ≤ (lastByte.toNat : Int)) = false := decide_eq_false (by omega)
        rw [hnot]; simp [hlt]
      · have hge : decide (32 ≤ (lastByte.toNat : Int)) = true := decide_eq_true (by omega)
        rw [hge]; simp [hlt]
  · intro hn1 hn2 hb hd hs
    unfold Spec.GoModel.HQC.planHQCKaratsubaStepCore
    dsimp only
    have hg1 : (((decide (n < 1) || decide (901 < n)) || decide (bLen < n)) || decide (dstLen < 2 * n)) = false := by
      rw [decide_eq_false (by omega), decide_eq_false (by omega),
        decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    have hg2 : decide (n ≤ 16) = false := decide_eq_false (by omega)
    have hg3 : decide (scratchLen < 4 * (n - divInt n 2)) = false := decide_eq_false (by omega)
    rw [hg1, hg2, hg3]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hdiv : divInt n 2 = n / 2 := by
      unfold divInt
      rw [if_neg (by decide)]
      cases n with
      | ofNat m => rfl
      | negSucc _ => omega
    have hi32 : ∀ x : Int, 0 ≤ x → x ≤ 4000 → (i32 x).toInt = x := by
      intro x hx1 hx2
      change (BitVec.ofInt 32 x).toInt = x
      rw [BitVec.toInt_ofInt]
      unfold Int.bmod
      have hp32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
      have hmod : x % (2 ^ 32 : Nat) = x := Int.emod_eq_of_lt hx1 (by omega)
      rw [hmod]
      dsimp only
      rw [if_pos (by omega)]
    rw [hdiv] at hs ⊢
    rw [hi32 (n / 2) (by omega) (by omega), hi32 (n - n / 2) (by omega) (by omega),
      hi32 (4 * (n - n / 2)) (by omega) (by omega)]
    exact ⟨trivial, trivial, by omega, by omega, by omega, rfl⟩

#print axioms Spec.Refinement.Conservative.hqc_paramLayout_pkCanonical_karatsuba_refines

private theorem countRange_congr_local (p q : Nat → Bool) :
    ∀ n : Nat, (∀ k : Nat, k < n → p k = q k) →
      Spec.ProbabilisticCT.countRange n p = Spec.ProbabilisticCT.countRange n q
  | 0, _ => rfl
  | n + 1, h => by
    unfold Spec.ProbabilisticCT.countRange
    rw [countRange_congr_local p q n (fun k hk => h k (by omega)), h n (by omega)]

/-- Semantic binding of `Spec.GoModel.Kernels.HQCBarrettReduce17669/35851/57637` and
    `Spec.GoModel.HQC.lookupHQCParamLayoutCore` to `Spec.ProbabilisticCT.hqc_uniform_rejection_independent`. -/
theorem hqc_uniform_rejection_probabilisticCT_refines :
    (∀ r : Nat, r < (Spec.GoModel.HQC.lookupHQCParamLayoutCore 1).1.N.toInt.toNat →
      Spec.ProbabilisticCT.countRange (Spec.ProbabilisticCT.hqcBarrettThreshold Spec.ProbabilisticCT.hqc1N)
        (fun u => if (Spec.GoModel.Kernels.HQCBarrettReduce17669 (UInt32.ofNat u)).toNat = r then true else false) =
      Spec.ProbabilisticCT.hqcSampleSpace / Spec.ProbabilisticCT.hqc1N) ∧
    (∀ r : Nat, r < (Spec.GoModel.HQC.lookupHQCParamLayoutCore 2).1.N.toInt.toNat →
      Spec.ProbabilisticCT.countRange (Spec.ProbabilisticCT.hqcBarrettThreshold Spec.ProbabilisticCT.hqc3N)
        (fun u => if (Spec.GoModel.Kernels.HQCBarrettReduce35851 (UInt32.ofNat u)).toNat = r then true else false) =
      Spec.ProbabilisticCT.hqcSampleSpace / Spec.ProbabilisticCT.hqc3N) ∧
    (∀ r : Nat, r < (Spec.GoModel.HQC.lookupHQCParamLayoutCore 3).1.N.toInt.toNat →
      Spec.ProbabilisticCT.countRange (Spec.ProbabilisticCT.hqcBarrettThreshold Spec.ProbabilisticCT.hqc5N)
        (fun u => if (Spec.GoModel.Kernels.HQCBarrettReduce57637 (UInt32.ofNat u)).toNat = r then true else false) =
      Spec.ProbabilisticCT.hqcSampleSpace / Spec.ProbabilisticCT.hqc5N) := by
  have hct := Spec.ProbabilisticCT.hqc_uniform_rejection_independent
  have h1 : (Spec.GoModel.HQC.lookupHQCParamLayoutCore 1).1.N.toInt.toNat = Spec.ProbabilisticCT.hqc1N := by decide
  have h3 : (Spec.GoModel.HQC.lookupHQCParamLayoutCore 2).1.N.toInt.toNat = Spec.ProbabilisticCT.hqc3N := by decide
  have h5 : (Spec.GoModel.HQC.lookupHQCParamLayoutCore 3).1.N.toInt.toNat = Spec.ProbabilisticCT.hqc5N := by decide
  have hth1 : Spec.ProbabilisticCT.hqcBarrettThreshold Spec.ProbabilisticCT.hqc1N ≤ 16777216 := hct.2.1
  have hth3 : Spec.ProbabilisticCT.hqcBarrettThreshold Spec.ProbabilisticCT.hqc3N ≤ 16777216 := hct.2.2.1
  have hth5 : Spec.ProbabilisticCT.hqcBarrettThreshold Spec.ProbabilisticCT.hqc5N ≤ 16777216 := hct.2.2.2.1
  have hp32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [h1] at hr
    rw [countRange_congr_local _ (fun u => if u % Spec.ProbabilisticCT.hqc1N = r then true else false)]
    · exact hct.2.2.2.2.1 r hr
    · intro u hu
      have huEq : (UInt32.ofNat u).toNat = u := by
        rw [UInt32.toNat_ofNat, hp32]; exact Nat.mod_eq_of_lt (by omega)
      have hu24 : (UInt32.ofNat u).toNat < 16777216 := by rw [huEq]; omega
      have hmod := (hqcBarrett_mod_exact (UInt32.ofNat u) hu24).1
      rw [huEq] at hmod
      rw [hmod]
      rfl
  · intro r hr
    rw [h3] at hr
    rw [countRange_congr_local _ (fun u => if u % Spec.ProbabilisticCT.hqc3N = r then true else false)]
    · exact hct.2.2.2.2.2.1 r hr
    · intro u hu
      have huEq : (UInt32.ofNat u).toNat = u := by
        rw [UInt32.toNat_ofNat, hp32]; exact Nat.mod_eq_of_lt (by omega)
      have hu24 : (UInt32.ofNat u).toNat < 16777216 := by rw [huEq]; omega
      have hmod := (hqcBarrett_mod_exact (UInt32.ofNat u) hu24).2.1
      rw [huEq] at hmod
      rw [hmod]
      rfl
  · intro r hr
    rw [h5] at hr
    rw [countRange_congr_local _ (fun u => if u % Spec.ProbabilisticCT.hqc5N = r then true else false)]
    · exact hct.2.2.2.2.2.2 r hr
    · intro u hu
      have huEq : (UInt32.ofNat u).toNat = u := by
        rw [UInt32.toNat_ofNat, hp32]; exact Nat.mod_eq_of_lt (by omega)
      have hu24 : (UInt32.ofNat u).toNat < 16777216 := by rw [huEq]; omega
      have hmod := (hqcBarrett_mod_exact (UInt32.ofNat u) hu24).2.2
      rw [huEq] at hmod
      rw [hmod]
      rfl

#print axioms Spec.Refinement.Conservative.hqc_uniform_rejection_probabilisticCT_refines

/-- Extracted GoModel constant-time duplicate scan over prefix support list `S`
    folding `Spec.GoModel.Kernels.HQCCTDupCheckStep`. -/
def hqcGoModelDupScan (cand : UInt32) : List Nat → UInt32
  | [] => 0
  | x :: xs => Spec.GoModel.Kernels.HQCCTDupCheckStep cand (UInt32.ofNat x) (hqcGoModelDupScan cand xs)

private theorem kernels_hqcCTDupCheckStep_bv (cand existing found : UInt32) :
    (Spec.GoModel.Kernels.HQCCTDupCheckStep cand existing found).toBitVec =
      Spec.Phase2.hqcCTDupCheckStep cand.toBitVec existing.toBitVec found.toBitVec := by
  unfold Spec.GoModel.Kernels.HQCCTDupCheckStep Spec.Phase2.hqcCTDupCheckStep
  dsimp only
  rw [UInt32.toBitVec_or, UInt32.toBitVec_xor, shrU32_toBitVec _ 31 (by decide),
    UInt32.toBitVec_or, u32_sub_toBitVec, UInt32.toBitVec_xor]
  rfl

private theorem hqcGoModelDupScan_eq_memNat (cand : UInt32) (hc : cand.toNat < 65536) :
    ∀ S : List Nat, Spec.ProbabilisticCT.allLt 65536 S →
      hqcGoModelDupScan cand S = if Spec.ProbabilisticCT.memNat cand.toNat S then 1 else 0
  | [], _ => rfl
  | x :: xs, hall => by
    have ih := hqcGoModelDupScan_eq_memNat cand hc xs hall.2
    unfold hqcGoModelDupScan Spec.ProbabilisticCT.memNat
    rw [ih]
    apply UInt32.toBitVec_inj.mp
    rw [kernels_hqcCTDupCheckStep_bv]
    have hcBv : BitVec.ult cand.toBitVec (BitVec.ofNat 32 65536) = true := by
      simp only [BitVec.ult, decide_eq_true_eq]; exact hc
    have hxEq : (UInt32.ofNat x).toNat = x := by
      rw [UInt32.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hall.1; omega)
    have hxBv : BitVec.ult (UInt32.ofNat x).toBitVec (BitVec.ofNat 32 65536) = true := by
      simp only [BitVec.ult, decide_eq_true_eq]
      change (UInt32.ofNat x).toNat < 65536
      rw [hxEq]; exact hall.1
    have hfBv : BitVec.ule (if Spec.ProbabilisticCT.memNat cand.toNat xs = true then (1 : UInt32) else 0).toBitVec 1#32 = true := by
      cases Spec.ProbabilisticCT.memNat cand.toNat xs <;> decide
    have hsp := Spec.Phase2.hqcCTDupCheckStep_spec cand.toBitVec (UInt32.ofNat x).toBitVec _ hcBv hxBv hfBv
    rw [hsp]
    by_cases hcx : cand.toNat = x
    · rw [if_pos hcx]
      have hbvEq : cand.toBitVec == (UInt32.ofNat x).toBitVec := by
        apply beq_iff_eq.mpr
        apply BitVec.eq_of_toNat_eq
        change cand.toNat = (UInt32.ofNat x).toNat
        rw [hxEq, hcx]
      rw [hbvEq, Bool.or_true, if_pos rfl]
      rfl
    · rw [if_neg hcx]
      have hbvNe : (cand.toBitVec == (UInt32.ofNat x).toBitVec) = false := by
        apply beq_false_of_ne
        intro heq
        have hnat : cand.toNat = (UInt32.ofNat x).toNat := congrArg BitVec.toNat heq
        rw [hxEq] at hnat
        exact hcx hnat
      rw [hbvNe, Bool.or_false]
      cases Spec.ProbabilisticCT.memNat cand.toNat xs <;> decide

/-- Semantic binding of `Spec.GoModel.Kernels.HQCCTDupCheckStep` and
    `Spec.GoModel.HQC.validateHQCSupportWeightCore` to `Spec.ProbabilisticCT.hqc_dup_rejection_independent`. -/
theorem hqc_ctDupCheck_probabilisticCT_refines (id : UInt8) (wt : Int) (i : Nat)
    (S1 S2 : List Nat)
    (hwt : (Spec.GoModel.HQC.validateHQCSupportWeightCore id wt).2 = true)
    (hnd1 : Spec.ProbabilisticCT.noDupNat S1)
    (hlt1 : Spec.ProbabilisticCT.allLt (Spec.GoModel.HQC.validateHQCSupportWeightCore id wt).1.toNat S1)
    (hlen1 : S1.length = i)
    (hnd2 : Spec.ProbabilisticCT.noDupNat S2)
    (hlt2 : Spec.ProbabilisticCT.allLt (Spec.GoModel.HQC.validateHQCSupportWeightCore id wt).1.toNat S2)
    (hlen2 : S2.length = i)
    (hi : i < (Spec.GoModel.HQC.validateHQCSupportWeightCore id wt).1.toNat) :
    let n := (Spec.GoModel.HQC.validateHQCSupportWeightCore id wt).1.toNat
    Spec.ProbabilisticCT.countRange n (fun c => hqcGoModelDupScan (UInt32.ofNat c) S1 == 0) = n - i ∧
    Spec.ProbabilisticCT.countRange n (fun c => hqcGoModelDupScan (UInt32.ofNat c) S2 == 0) = n - i ∧
    Spec.ProbabilisticCT.countRange n (fun c => hqcGoModelDupScan (UInt32.ofNat c) S1 == 1) = i ∧
    0 < n - i := by
  dsimp only
  let n := (Spec.GoModel.HQC.validateHQCSupportWeightCore id wt).1.toNat
  have hnLt : n < 65536 := by
    have hvalid : id = 1 ∨ id = 2 ∨ id = 3 := by
      unfold Spec.GoModel.HQC.validateHQCSupportWeightCore Spec.GoModel.HQC.lookupHQCParamLayoutCore at hwt
      by_cases h1 : id = 1
      · exact Or.inl h1
      · by_cases h2 : id = 2
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : id = 3
          · exact Or.inr (Or.inr h3)
          · have b1 : (id == 1) = false := beq_false_of_ne h1
            have b2 : (id == 2) = false := beq_false_of_ne h2
            have b3 : (id == 3) = false := beq_false_of_ne h3
            simp only [b1, b2, b3, Bool.false_eq_true, ↓reduceIte] at hwt
            cases hwt
    have hweq : (Spec.GoModel.HQC.validateHQCSupportWeightCore id wt).1 =
        (Spec.GoModel.HQC.lookupHQCParamLayoutCore id).1.N.toInt := by
      unfold Spec.GoModel.HQC.validateHQCSupportWeightCore at hwt ⊢
      dsimp only at hwt ⊢
      split at hwt
      · cases hwt
      · rename_i hnv
        rw [if_neg hnv]
        split at hwt
        · cases hwt
        · rename_i hnw
          rw [if_neg hnw]
          rfl
    change (Spec.GoModel.HQC.validateHQCSupportWeightCore id wt).1.toNat < 65536
    rw [hweq]
    rcases hvalid with rfl | rfl | rfl <;> decide
  have hallLift : ∀ S : List Nat, Spec.ProbabilisticCT.allLt n S → Spec.ProbabilisticCT.allLt 65536 S := by
    intro S
    induction S with
    | nil => intro _; trivial
    | cons x xs ih => intro h; exact ⟨Nat.lt_trans h.1 hnLt, ih h.2⟩
  have hscan1 : ∀ c : Nat, c < n →
      hqcGoModelDupScan (UInt32.ofNat c) S1 =
        if Spec.ProbabilisticCT.memNat c S1 then 1 else 0 := by
    intro c hc
    have hcEq : (UInt32.ofNat c).toNat = c := by
      rw [UInt32.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h := hqcGoModelDupScan_eq_memNat (UInt32.ofNat c) (by rw [hcEq]; omega) S1 (hallLift S1 hlt1)
    rw [hcEq] at h
    exact h
  have hscan2 : ∀ c : Nat, c < n →
      hqcGoModelDupScan (UInt32.ofNat c) S2 =
        if Spec.ProbabilisticCT.memNat c S2 then 1 else 0 := by
    intro c hc
    have hcEq : (UInt32.ofNat c).toNat = c := by
      rw [UInt32.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h := hqcGoModelDupScan_eq_memNat (UInt32.ofNat c) (by rw [hcEq]; omega) S2 (hallLift S2 hlt2)
    rw [hcEq] at h
    exact h
  have hct := Spec.ProbabilisticCT.hqc_dup_rejection_independent n i S1 S2 hnd1 hlt1 hlen1 hnd2 hlt2 hlen2 hi
  refine ⟨?_, ?_, ?_, hct.2.2.2.2⟩
  · rw [countRange_congr_local _ (fun c => !(Spec.ProbabilisticCT.memNat c S1)) n]
    · exact hct.1
    · intro c hc; rw [hscan1 c hc]; cases Spec.ProbabilisticCT.memNat c S1 <;> rfl
  · rw [countRange_congr_local _ (fun c => !(Spec.ProbabilisticCT.memNat c S2)) n]
    · exact hct.2.1
    · intro c hc; rw [hscan2 c hc]; cases Spec.ProbabilisticCT.memNat c S2 <;> rfl
  · rw [countRange_congr_local _ (fun c => Spec.ProbabilisticCT.memNat c S1) n]
    · exact hct.2.2.1
    · intro c hc; rw [hscan1 c hc]; cases Spec.ProbabilisticCT.memNat c S1 <;> rfl

#print axioms Spec.Refinement.Conservative.hqc_ctDupCheck_probabilisticCT_refines

-- =============================================================================
-- 3. FrodoKEM Refinement (Spec.GoModel.Kernels + Spec.GoModel.Frodo <-> Spec.Phase2)
-- =============================================================================

private theorem divInt_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    divInt a b = a / b := by
  unfold divInt
  have hne : (b == (0 : Int)) = false := beq_false_of_ne (by omega)
  rw [hne, if_neg (by decide)]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k => rfl
    | negSucc _ => omega
  | negSucc _ => omega

private theorem remInt_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    remInt a b = a % b := by
  unfold remInt
  have hne : (b == (0 : Int)) = false := beq_false_of_ne (by omega)
  rw [hne, if_neg (by decide)]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k => rfl
    | negSucc _ => omega
  | negSucc _ => omega

private theorem kernels_frodoMAC4x8Lane_bv
    (acc a0 b0 a1 b1 a2 b2 a3 b3 : UInt16) :
    (Spec.GoModel.Kernels.FrodoMAC4x8Lane acc a0 b0 a1 b1 a2 b2 a3 b3).toBitVec =
      Spec.Phase2.frodoMAC4x8Lane acc.toBitVec a0.toBitVec b0.toBitVec
        a1.toBitVec b1.toBitVec a2.toBitVec b2.toBitVec a3.toBitVec b3.toBitVec := by
  unfold Spec.GoModel.Kernels.FrodoMAC4x8Lane Spec.Phase2.frodoMAC4x8Lane
  dsimp only
  simp only [u16_add_toBitVec, u16_mul_toBitVec]

private theorem frodo_mulAddSATile_inner
    (out sp tile : Array (Array UInt16)) (m n row : Nat)
    (hm : m < out.size) (hrowSz : (getArr out (m : Int)).size = n) :
    ∀ k : Nat, k ≤ n →
      let s0 := getArr (getArr sp (m : Int)) (row : Int)
      let s1 := getArr (getArr sp (m : Int)) ((row : Int) + 1)
      let s2 := getArr (getArr sp (m : Int)) ((row : Int) + 2)
      let s3 := getArr (getArr sp (m : Int)) ((row : Int) + 3)
      let res := forRange (0 : Int) (k : Int) out (fun (j : Int) out =>
        setArr out (m : Int) (setArr (getArr out (m : Int)) j
          (Spec.GoModel.Kernels.FrodoMAC4x8Lane (getArr (getArr out (m : Int)) j)
            (getArr (getArr tile 0) j) s0 (getArr (getArr tile 1) j) s1
            (getArr (getArr tile 2) j) s2 (getArr (getArr tile 3) j) s3)))
      res.size = out.size ∧
      (∀ r : Nat, r ≠ m → getArr res (r : Int) = getArr out (r : Int)) ∧
      (getArr res (m : Int)).size = n ∧
      (∀ j : Nat, j < k →
        (getArr (getArr res (m : Int)) (j : Int)).toBitVec =
          Spec.Phase2.frodoMAC4x8Lane (getArr (getArr out (m : Int)) (j : Int)).toBitVec
            (getArr (getArr tile 0) (j : Int)).toBitVec s0.toBitVec
            (getArr (getArr tile 1) (j : Int)).toBitVec s1.toBitVec
            (getArr (getArr tile 2) (j : Int)).toBitVec s2.toBitVec
            (getArr (getArr tile 3) (j : Int)).toBitVec s3.toBitVec) ∧
      (∀ j : Nat, k ≤ j → getArr (getArr res (m : Int)) (j : Int) = getArr (getArr out (m : Int)) (j : Int)) := by
  intro k hk
  induction k with
  | zero =>
    dsimp only
    rw [forRange_zero_nat]
    exact ⟨rfl, fun _ _ => rfl, hrowSz, fun _ hj => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [forRange_succ_nat]
    have hm' : m < (forRange (0 : Int) (k : Int) out (fun (j : Int) out =>
      setArr out (m : Int) (setArr (getArr out (m : Int)) j
        (Spec.GoModel.Kernels.FrodoMAC4x8Lane (getArr (getArr out (m : Int)) j)
          (getArr (getArr tile 0) j) (getArr (getArr sp (m : Int)) (row : Int))
          (getArr (getArr tile 1) j) (getArr (getArr sp (m : Int)) ((row : Int) + 1))
          (getArr (getArr tile 2) j) (getArr (getArr sp (m : Int)) ((row : Int) + 2))
          (getArr (getArr tile 3) j) (getArr (getArr sp (m : Int)) ((row : Int) + 3)))))).size := by
      rw [hprev.1]; exact hm
    refine ⟨by rw [size_setArr, hprev.1], ?_, ?_, ?_, ?_⟩
    · intro r hne
      rw [getArr_setArr_ne_int _ (m : Int) (r : Int) _ (by omega) (by omega) (by omega)]
      exact hprev.2.1 r hne
    · rw [getArr_setArr_same_int _ (m : Int) _ (by omega) (by simp only [Int.toNat_ofNat]; exact hm')]
      rw [size_setArr, hprev.2.2.1]
    · intro j hj
      rw [getArr_setArr_same_int _ (m : Int) _ (by omega) (by simp only [Int.toNat_ofNat]; exact hm')]
      by_cases hjk : j = k
      · subst hjk
        rw [getArr_setArr_same_int _ (j : Int) _ (by omega) (by simp only [Int.toNat_ofNat]; rw [hprev.2.2.1]; omega)]
        rw [hprev.2.2.2.2 j (Nat.le_refl j)]
        exact kernels_frodoMAC4x8Lane_bv _ _ _ _ _ _ _ _ _
      · rw [getArr_setArr_ne_int _ (k : Int) (j : Int) _ (by omega) (by omega) (by omega)]
        exact hprev.2.2.2.1 j (by omega)
    · intro j hj
      rw [getArr_setArr_same_int _ (m : Int) _ (by omega) (by simp only [Int.toNat_ofNat]; exact hm')]
      rw [getArr_setArr_ne_int _ (k : Int) (j : Int) _ (by omega) (by omega) (by omega)]
      exact hprev.2.2.2.2 j (by omega)

private theorem frodo_mulAddSATile_outer
    (out sp tile : Array (Array UInt16)) (n row : Nat)
    (hout : out.size = 8) (hrows : ∀ m : Nat, m < 8 → (getArr out (m : Int)).size = n) :
    ∀ r : Nat, r ≤ 8 →
      let res := forRange (0 : Int) (r : Int) out (fun (m : Int) out =>
        let s0 := getArr (getArr sp m) (row : Int)
        let s1 := getArr (getArr sp m) ((row : Int) + 1)
        let s2 := getArr (getArr sp m) ((row : Int) + 2)
        let s3 := getArr (getArr sp m) ((row : Int) + 3)
        forRange (0 : Int) (n : Int) out (fun (j : Int) out =>
          setArr out m (setArr (getArr out m) j
            (Spec.GoModel.Kernels.FrodoMAC4x8Lane (getArr (getArr out m) j)
              (getArr (getArr tile 0) j) s0 (getArr (getArr tile 1) j) s1
              (getArr (getArr tile 2) j) s2 (getArr (getArr tile 3) j) s3))))
      res.size = 8 ∧
      (∀ m : Nat, m < 8 → (getArr res (m : Int)).size = n) ∧
      (∀ m : Nat, r ≤ m → getArr res (m : Int) = getArr out (m : Int)) ∧
      (∀ m j : Nat, m < r → j < n →
        (getArr (getArr res (m : Int)) (j : Int)).toBitVec =
          Spec.Phase2.frodoMAC4x8Lane (getArr (getArr out (m : Int)) (j : Int)).toBitVec
            (getArr (getArr tile 0) (j : Int)).toBitVec (getArr (getArr sp (m : Int)) (row : Int)).toBitVec
            (getArr (getArr tile 1) (j : Int)).toBitVec (getArr (getArr sp (m : Int)) ((row : Int) + 1)).toBitVec
            (getArr (getArr tile 2) (j : Int)).toBitVec (getArr (getArr sp (m : Int)) ((row : Int) + 2)).toBitVec
            (getArr (getArr tile 3) (j : Int)).toBitVec (getArr (getArr sp (m : Int)) ((row : Int) + 3)).toBitVec) := by
  intro r hr
  induction r with
  | zero =>
    dsimp only
    rw [forRange_zero_nat]
    exact ⟨hout, hrows, fun _ _ => rfl, fun _ _ hm => by omega⟩
  | succ r ih =>
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [forRange_succ_nat]
    have hin := frodo_mulAddSATile_inner (forRange (0 : Int) (r : Int) out _) sp tile r n row
      (by rw [hprev.1]; omega) (hprev.2.1 r (by omega)) n (Nat.le_refl n)
    dsimp only at hin
    refine ⟨by rw [hin.1, hprev.1], ?_, ?_, ?_⟩
    · intro m hm
      by_cases hmr : m = r
      · subst hmr; exact hin.2.2.1
      · rw [hin.2.1 m hmr]; exact hprev.2.1 m hm
    · intro m hm
      rw [hin.2.1 m (by omega)]
      exact hprev.2.2.1 m (by omega)
    · intro m j hm hj
      by_cases hmr : m = r
      · subst hmr
        rw [hin.2.2.2.1 j hj, hprev.2.2.1 m (Nat.le_refl m)]
      · rw [hin.2.1 m hmr]
        exact hprev.2.2.2 m j (by omega) hj

theorem frodo_mac4x8Lane_and_tile_refines
    (acc a0 b0 a1 b1 a2 b2 a3 b3 : UInt16)
    (out sp tile : Array (Array UInt16)) (span : Spec.GoModel.Frodo.tileSpan) :
    (Spec.GoModel.Kernels.FrodoMAC4x8Lane acc a0 b0 a1 b1 a2 b2 a3 b3).toBitVec =
      Spec.Phase2.frodoMAC4x8Lane acc.toBitVec a0.toBitVec b0.toBitVec
        a1.toBitVec b1.toBitVec a2.toBitVec b2.toBitVec a3.toBitVec b3.toBitVec ∧
    (Spec.GoModel.Kernels.FrodoMAC4x8Lane acc a0 b0 a1 b1 a2 b2 a3 b3).toBitVec =
      acc.toBitVec + (a0.toBitVec * b0.toBitVec + a1.toBitVec * b1.toBitVec +
        a2.toBitVec * b2.toBitVec + a3.toBitVec * b3.toBitVec) ∧
    (let row := i32ToInt span.row
     let (n, ok) := Spec.GoModel.Frodo.validateFrodoTileRowBoundsCore span.id row
     (ok = true →
       0 < n ∧ n ≤ 1344 ∧ 0 ≤ row ∧ row ≤ n - 4 ∧ row % 4 = 0 ∧
       (out.size = 8 → (∀ m : Nat, m < 8 → (getArr out (m : Int)).size = n.toNat) →
         let res := Spec.GoModel.Frodo.mulAddSATile out sp tile span
         res.size = 8 ∧
         ∀ m j : Nat, m < 8 → j < n.toNat →
           (getArr (getArr res (m : Int)) (j : Int)).toBitVec =
             Spec.Phase2.frodoMAC4x8Lane (getArr (getArr out (m : Int)) (j : Int)).toBitVec
               (getArr (getArr tile 0) (j : Int)).toBitVec (getArr (getArr sp (m : Int)) row).toBitVec
               (getArr (getArr tile 1) (j : Int)).toBitVec (getArr (getArr sp (m : Int)) (row + 1)).toBitVec
               (getArr (getArr tile 2) (j : Int)).toBitVec (getArr (getArr sp (m : Int)) (row + 2)).toBitVec
               (getArr (getArr tile 3) (j : Int)).toBitVec (getArr (getArr sp (m : Int)) (row + 3)).toBitVec))) := by
  have hmac := kernels_frodoMAC4x8Lane_bv acc a0 b0 a1 b1 a2 b2 a3 b3
  have hsp := Spec.Phase2.frodoMAC4x8Lane_spec acc.toBitVec a0.toBitVec b0.toBitVec
    a1.toBitVec b1.toBitVec a2.toBitVec b2.toBitVec a3.toBitVec b3.toBitVec
  refine ⟨hmac, hmac.trans hsp, ?_⟩
  dsimp only
  intro hok
  unfold Spec.GoModel.Frodo.validateFrodoTileRowBoundsCore at hok
  dsimp only at hok
  split at hok
  · cases hok
  · rename_i hval
    have hlayN : 640 ≤ u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N ∧
        u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N ≤ 1344 := by
      unfold Spec.GoModel.Frodo.lookupFrodoParamLayoutCore at hval ⊢
      split at hval
      · rename_i c1; rw [if_pos c1]; exact show 640 ≤ u16ToInt (640 : UInt16) ∧ u16ToInt (640 : UInt16) ≤ 1344 from by decide
      · rename_i c1; rw [if_neg c1]
        split at hval
        · rename_i c2; rw [if_pos c2]; exact show 640 ≤ u16ToInt (976 : UInt16) ∧ u16ToInt (976 : UInt16) ≤ 1344 from by decide
        · rename_i c2; rw [if_neg c2]
          split at hval
          · rename_i c3; rw [if_pos c3]; exact show 640 ≤ u16ToInt (1344 : UInt16) ∧ u16ToInt (1344 : UInt16) ≤ 1344 from by decide
          · rename_i c3
            have hf : (!false) = true := rfl
            exact absurd hf hval
    split at hok
    · cases hok
    · rename_i hrowCond
      have hrow0 : 0 ≤ i32ToInt span.row := by
        by_cases h : 0 ≤ i32ToInt span.row
        · exact h
        · exfalso
          have h1 : decide (i32ToInt span.row < 0) = true := decide_eq_true (by omega)
          have ht : ((decide (i32ToInt span.row < 0) || decide (u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N - 4 < i32ToInt span.row)) || (remInt (i32ToInt span.row) 4 != 0)) = true := by
            rw [h1]; rfl
          exact hrowCond ht
      have hrowHi : i32ToInt span.row ≤ u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N - 4 := by
        by_cases h : i32ToInt span.row ≤ u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N - 4
        · exact h
        · exfalso
          have h2 : decide (u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N - 4 < i32ToInt span.row) = true := decide_eq_true (by omega)
          have ht : ((decide (i32ToInt span.row < 0) || decide (u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N - 4 < i32ToInt span.row)) || (remInt (i32ToInt span.row) 4 != 0)) = true := by
            rw [h2, Bool.or_true]; rfl
          exact hrowCond ht
      have hrem0 : remInt (i32ToInt span.row) 4 = 0 := by
        by_cases h : remInt (i32ToInt span.row) 4 = 0
        · exact h
        · exfalso
          have hbn : (remInt (i32ToInt span.row) 4 != 0) = true := bne_iff_ne.mpr h
          have ht : ((decide (i32ToInt span.row < 0) || decide (u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N - 4 < i32ToInt span.row)) || (remInt (i32ToInt span.row) 4 != 0)) = true := by
            rw [hbn, Bool.or_true]
          exact hrowCond ht
      rw [remInt_nonneg _ 4 hrow0 (by decide)] at hrem0
      have hvEq : Spec.GoModel.Frodo.validateFrodoTileRowBoundsCore span.id (i32ToInt span.row) =
          (u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N, true) := by
        unfold Spec.GoModel.Frodo.validateFrodoTileRowBoundsCore
        dsimp only
        rw [if_neg hval, if_neg hrowCond]
      rw [hvEq]
      dsimp only
      refine ⟨by omega, by omega, hrow0, hrowHi, hrem0, ?_⟩
      intro hout hrows
      unfold Spec.GoModel.Frodo.mulAddSATile
      dsimp only
      rw [hvEq]
      dsimp only
      have hg : (((((!true) || decide (u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N ≤ 0)) ||
          decide (1344 < u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N)) ||
          decide (i32ToInt span.row < 0)) || decide (1340 < i32ToInt span.row)) = false := by
        rw [decide_eq_false (by omega), decide_eq_false (by omega),
          decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      rw [hg, if_neg (by decide)]
      let nv := (u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N).toNat
      let rv := (i32ToInt span.row).toNat
      have hnv : (nv : Int) = u16ToInt (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore span.id).1.N := by omega
      have hrv : (rv : Int) = i32ToInt span.row := by omega
      have hmain := frodo_mulAddSATile_outer out sp tile nv rv hout hrows 8 (Nat.le_refl 8)
      dsimp only at hmain
      rw [hnv, hrv] at hmain
      exact ⟨hmain.1, fun m j hm hj => hmain.2.2.2 m j hm hj⟩

#print axioms Spec.Refinement.Conservative.frodo_mac4x8Lane_and_tile_refines

/-- Independent pure-math FrodoKEM mod-2^16 inner product specification. -/
def frodoDotSpec (a b : Nat → BitVec 16) : Nat → BitVec 16
  | 0 => 0#16
  | k + 1 => frodoDotSpec a b k + a k * b k

private theorem frodoDotSpec_step4 (a b : Nat → BitVec 16) (k : Nat) :
    frodoDotSpec a b (k + 4) =
      Spec.Phase2.frodoMAC4x8Lane (frodoDotSpec a b k)
        (a k) (b k) (a (k + 1)) (b (k + 1)) (a (k + 2)) (b (k + 2)) (a (k + 3)) (b (k + 3)) := by
  simp only [frodoDotSpec, Spec.Phase2.frodoMAC4x8Lane]

private theorem frodo_dot_loop (a b : Nat → UInt16) :
    ∀ k : Nat,
      (forRange (0 : Int) (k : Int) (0 : UInt16) (fun (idx : Int) acc => acc + a idx.toNat * b idx.toNat)).toBitVec =
      frodoDotSpec (fun idx => (a idx).toBitVec) (fun idx => (b idx).toBitVec) k
  | 0 => by
    rw [forRange_zero_nat]
    rfl
  | k + 1 => by
    rw [forRange_succ_nat]
    simp only [Int.toNat_ofNat, u16_add_toBitVec, u16_mul_toBitVec, frodoDotSpec]
    rw [frodo_dot_loop a b k]

private theorem frodo_mat8x8_inner (out : Array UInt16) (i : Nat) (val : Nat → UInt16)
    (hout : out.size = 64) (hi : i < 8) :
    ∀ r : Nat, r ≤ 8 →
      let res := forRange (0 : Int) (r : Int) out (fun (j : Int) out =>
        setArr out ((i : Int) * 8 + j) (val j.toNat))
      res.size = 64 ∧
      (∀ idx : Nat, idx < 64 →
        getArr res (idx : Int) =
          if idx / 8 = i ∧ idx % 8 < r then val (idx % 8) else getArr out (idx : Int)) := by
  intro r hr
  induction r with
  | zero =>
    dsimp only
    rw [forRange_zero_nat]
    refine ⟨hout, fun idx _ => ?_⟩
    rw [if_neg (by omega)]
  | succ r ih =>
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [forRange_succ_nat]
    refine ⟨by rw [size_setArr, hprev.1], ?_⟩
    intro idx hidx
    by_cases heq : idx = i * 8 + r
    · subst heq
      have hpos : (i : Int) * 8 + (r : Int) = ((i * 8 + r : Nat) : Int) := by omega
      rw [hpos, getArr_setArr_same_int _ ((i * 8 + r : Nat) : Int) _ (by omega) (by simp only [Int.toNat_ofNat]; rw [hprev.1]; omega)]
      simp only [Int.toNat_ofNat]
      have hd : (i * 8 + r) / 8 = i := by omega
      have hm : (i * 8 + r) % 8 = r := by omega
      rw [if_pos ⟨hd, by omega⟩, hm]
    · rw [getArr_setArr_ne_int _ ((i : Int) * 8 + (r : Int)) (idx : Int) _ (by omega) (by omega) (by omega)]
      rw [hprev.2 idx hidx]
      by_cases hc : idx / 8 = i ∧ idx % 8 < r
      · rw [if_pos hc, if_pos ⟨hc.1, by omega⟩]
      · have hnot : ¬ (idx / 8 = i ∧ idx % 8 < r + 1) := by omega
        rw [if_neg hc, if_neg hnot]

private theorem frodo_mat8x8_outer (out : Array UInt16) (val : Nat → Nat → UInt16)
    (hout : out.size = 64) :
    ∀ ri : Nat, ri ≤ 8 →
      let res := forRange (0 : Int) (ri : Int) out (fun (i : Int) out =>
        forRange (0 : Int) ((8 : Nat) : Int) out (fun (j : Int) out =>
          setArr out (i * 8 + j) (val i.toNat j.toNat)))
      res.size = 64 ∧
      (∀ i j : Nat, i < ri → j < 8 → getArr res ((i * 8 + j : Nat) : Int) = val i j) ∧
      (∀ idx : Nat, ri * 8 ≤ idx → idx < 64 → getArr res (idx : Int) = getArr out (idx : Int)) := by
  intro ri hri
  induction ri with
  | zero =>
    dsimp only
    rw [forRange_zero_nat]
    exact ⟨hout, fun _ _ hi => by omega, fun _ _ _ => rfl⟩
  | succ ri ih =>
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [forRange_succ_nat]
    have hin := frodo_mat8x8_inner (forRange (0 : Int) (ri : Int) out (fun (i : Int) out =>
      forRange (0 : Int) ((8 : Nat) : Int) out (fun (j : Int) out =>
        setArr out (i * 8 + j) (val i.toNat j.toNat)))) ri (val ri) hprev.1 (by omega) 8 (Nat.le_refl 8)
    dsimp only at hin
    simp only [Int.toNat_ofNat]
    refine ⟨hin.1, ?_, ?_⟩
    · intro i j hi hj
      rw [hin.2 (i * 8 + j) (by omega)]
      by_cases hir : i = ri
      · subst hir
        have hd : (i * 8 + j) / 8 = i := by omega
        have hm : (i * 8 + j) % 8 = j := by omega
        rw [if_pos ⟨hd, by omega⟩, hm]
      · have hnot : ¬ ((i * 8 + j) / 8 = ri ∧ (i * 8 + j) % 8 < 8) := by omega
        rw [if_neg hnot]
        exact hprev.2.1 i j (by omega) hj
    · intro idx hlo hhi
      rw [hin.2 idx hhi, if_neg (by omega)]
      exact hprev.2.2 idx (by omega) hhi

theorem frodo_mulBS_and_mulSB_refines
    (p : Spec.GoModel.Frodo.Parameters) (out : Array UInt16)
    (bp sT sp : Array (Array UInt16)) (b : Array UInt16)
    (hn1 : 0 < p.n) (hn2 : p.n ≤ 1344) (hout : out.size = 64) :
    let resBS := Spec.GoModel.Frodo.mulBS p out bp sT
    let resSB := Spec.GoModel.Frodo.mulSB p out sp b
    resBS.size = 64 ∧ resSB.size = 64 ∧
    (∀ i j : Nat, i < 8 → j < 8 →
      (getArr resBS ((i * 8 + j : Nat) : Int)).toBitVec =
        (frodoDotSpec (fun k => (getArr (getArr bp (i : Int)) (k : Int)).toBitVec)
          (fun k => (getArr (getArr sT (j : Int)) (k : Int)).toBitVec) p.n.toNat) &&& p.qMask.toBitVec ∧
      (getArr resSB ((i * 8 + j : Nat) : Int)).toBitVec =
        (frodoDotSpec (fun k => (getArr (getArr sp (i : Int)) (k : Int)).toBitVec)
          (fun k => (getArr b ((k * 8 + j : Nat) : Int)).toBitVec) p.n.toNat) &&& p.qMask.toBitVec) ∧
    (∀ (aV bV : Nat → BitVec 16) (k : Nat),
      frodoDotSpec aV bV (k + 4) =
        Spec.Phase2.frodoMAC4x8Lane (frodoDotSpec aV bV k)
          (aV k) (bV k) (aV (k + 1)) (bV (k + 1)) (aV (k + 2)) (bV (k + 2)) (aV (k + 3)) (bV (k + 3))) := by
  have hg : (decide (p.n ≤ 0) || decide (1344 < p.n)) = false := by
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
  have hncast : (p.n.toNat : Int) = p.n := by omega
  have hBS : (Spec.GoModel.Frodo.mulBS p out bp sT).size = 64 ∧
      ∀ i j : Nat, i < 8 → j < 8 →
        (getArr (Spec.GoModel.Frodo.mulBS p out bp sT) ((i * 8 + j : Nat) : Int)).toBitVec =
          (frodoDotSpec (fun k => (getArr (getArr bp (i : Int)) (k : Int)).toBitVec)
            (fun k => (getArr (getArr sT (j : Int)) (k : Int)).toBitVec) p.n.toNat) &&& p.qMask.toBitVec := by
    unfold Spec.GoModel.Frodo.mulBS
    dsimp only
    rw [hg, if_neg (by decide)]
    let vBS : Nat → Nat → UInt16 := fun i j =>
      (forRange (0 : Int) p.n (0 : UInt16) (fun k acc =>
        acc + getArr (getArr bp (i : Int)) k * getArr (getArr sT (j : Int)) k)) &&& p.qMask
    have hmain := frodo_mat8x8_outer out vBS hout 8 (Nat.le_refl 8)
    dsimp only at hmain
    have hloopEq : (forRange (0 : Int) (8 : Int) out (fun (i : Int) out =>
        forRange (0 : Int) (8 : Int) out (fun (j : Int) out =>
          setArr out (i * 8 + j)
            ((forRange (0 : Int) p.n (0 : UInt16) (fun k acc =>
              acc + getArr (getArr bp i) k * getArr (getArr sT j) k)) &&& p.qMask)))) =
        (forRange (0 : Int) ((8 : Nat) : Int) out (fun (i : Int) out =>
          forRange (0 : Int) ((8 : Nat) : Int) out (fun (j : Int) out =>
            setArr out (i * 8 + j) (vBS i.toNat j.toNat)))) := by
      have h8 : (8 : Int) = ((8 : Nat) : Int) := rfl
      rw [h8]
      apply forRange_congr_nat 8 out
      intro r _ st
      apply forRange_congr_nat 8 st
      intro c _ st2
      simp only [Int.toNat_ofNat, vBS]
    rw [hloopEq]
    refine ⟨hmain.1, fun i j hi hj => ?_⟩
    rw [hmain.2.1 i j hi hj]
    dsimp only [vBS]
    rw [UInt16.toBitVec_and]
    have hd := frodo_dot_loop (fun k => getArr (getArr bp (i : Int)) (k : Int))
      (fun k => getArr (getArr sT (j : Int)) (k : Int)) p.n.toNat
    have hkeq : forRange (0 : Int) p.n (0 : UInt16)
        (fun k acc => acc + getArr (getArr bp (i : Int)) k * getArr (getArr sT (j : Int)) k) =
      forRange (0 : Int) (p.n.toNat : Int) (0 : UInt16)
        (fun k acc => acc + getArr (getArr bp (i : Int)) (k.toNat : Int) * getArr (getArr sT (j : Int)) (k.toNat : Int)) := by
      rw [← hncast]
      apply forRange_congr_nat p.n.toNat (0 : UInt16)
      intro k _ acc
      simp only [Int.toNat_ofNat]
    rw [hkeq, hd]
  have hSB : (Spec.GoModel.Frodo.mulSB p out sp b).size = 64 ∧
      ∀ i j : Nat, i < 8 → j < 8 →
        (getArr (Spec.GoModel.Frodo.mulSB p out sp b) ((i * 8 + j : Nat) : Int)).toBitVec =
          (frodoDotSpec (fun k => (getArr (getArr sp (i : Int)) (k : Int)).toBitVec)
            (fun k => (getArr b ((k * 8 + j : Nat) : Int)).toBitVec) p.n.toNat) &&& p.qMask.toBitVec := by
    unfold Spec.GoModel.Frodo.mulSB
    dsimp only
    rw [hg, if_neg (by decide)]
    let vSB : Nat → Nat → UInt16 := fun i j =>
      (forRange (0 : Int) p.n (0 : UInt16) (fun k acc =>
        acc + getArr (getArr sp (i : Int)) k * getArr b (k * 8 + (j : Int)))) &&& p.qMask
    have hmain := frodo_mat8x8_outer out vSB hout 8 (Nat.le_refl 8)
    dsimp only at hmain
    have hloopEq : (forRange (0 : Int) (8 : Int) out (fun (i : Int) out =>
        forRange (0 : Int) (8 : Int) out (fun (j : Int) out =>
          setArr out (i * 8 + j)
            ((forRange (0 : Int) p.n (0 : UInt16) (fun k acc =>
              acc + getArr (getArr sp i) k * getArr b (k * 8 + j))) &&& p.qMask)))) =
        (forRange (0 : Int) ((8 : Nat) : Int) out (fun (i : Int) out =>
          forRange (0 : Int) ((8 : Nat) : Int) out (fun (j : Int) out =>
            setArr out (i * 8 + j) (vSB i.toNat j.toNat)))) := by
      have h8 : @forRange (Array UInt16) (0 : Int) (8 : Int) = @forRange (Array UInt16) (0 : Int) ((8 : Nat) : Int) := rfl
      rw [h8]
      apply forRange_congr_nat 8 out
      intro r _ st
      apply forRange_congr_nat 8 st
      intro c _ st2
      simp only [Int.toNat_ofNat, vSB]
    rw [hloopEq]
    refine ⟨hmain.1, fun i j hi hj => ?_⟩
    rw [hmain.2.1 i j hi hj]
    dsimp only [vSB]
    rw [UInt16.toBitVec_and]
    have hd := frodo_dot_loop (fun k => getArr (getArr sp (i : Int)) (k : Int))
      (fun k => getArr b ((k * 8 + j : Nat) : Int)) p.n.toNat
    have hkeq : forRange (0 : Int) p.n (0 : UInt16)
        (fun k acc => acc + getArr (getArr sp (i : Int)) k * getArr b (k * 8 + (j : Int))) =
      forRange (0 : Int) (p.n.toNat : Int) (0 : UInt16)
        (fun k acc => acc + getArr (getArr sp (i : Int)) (k.toNat : Int) * getArr b ((k.toNat * 8 + j : Nat) : Int)) := by
      rw [← hncast]
      apply forRange_congr_nat p.n.toNat (0 : UInt16)
      intro k _ acc
      have hmul : (k : Int) * 8 + (j : Int) = ((k * 8 + j : Nat) : Int) := by omega
      simp only [Int.toNat_ofNat, hmul]
    rw [hkeq, hd]
  exact ⟨hBS.1, hSB.1, fun i j hi hj => ⟨hBS.2 i j hi hj, hSB.2 i j hi hj⟩, frodoDotSpec_step4⟩

#print axioms Spec.Refinement.Conservative.frodo_mulBS_and_mulSB_refines

/-- Independent pure-math FrodoKEM packed-matrix byte-count specification. -/
def frodoPackBytesSpec (dBits numEntries : Nat) : Option Nat :=
  if 1 ≤ numEntries ∧ numEntries ≤ 10752 then
    if dBits = 16 then
      some (2 * numEntries)
    else if dBits = 15 ∧ numEntries % 8 = 0 then
      some ((numEntries / 8) * 15)
    else
      none
  else
    none

theorem frodo_paramLayout_packBounds_and_foPlan_refines
    (id : UInt8) (dBits numEntries byteLen : Nat) :
    (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore id).2 =
      Spec.GoModel.Frodo.validFrodoParamIDCore id ∧
    (Spec.GoModel.Frodo.validFrodoParamIDCore id = true →
      let (lay, ok) := Spec.GoModel.Frodo.lookupFrodoParamLayoutCore id
      ok = true ∧
      lay.N.toNat % 4 = 0 ∧
      lay.C1Bytes.toNat = lay.N.toNat * lay.DBits.toNat ∧
      lay.C2Bytes.toNat = 8 * lay.DBits.toNat ∧
      lay.PKBytes.toNat = lay.LenZ.toNat + lay.C1Bytes.toNat ∧
      lay.CTBytes.toNat = lay.C1Bytes.toNat + lay.C2Bytes.toNat + lay.LenSalt.toNat ∧
      lay.SKBytes.toNat = lay.LenS.toNat + lay.PKBytes.toNat + 16 * lay.N.toNat + lay.LenPKH.toNat ∧
      lay.SeedBytes.toNat = lay.LenS.toNat + lay.LenSeedSE.toNat + lay.LenZ.toNat ∧
      lay.LenMu.toNat = 8 * lay.ExtBits.toNat ∧
      (Spec.GoModel.Frodo.computeFrodoCTLayoutCore id (u16ToInt lay.CTBytes)).2 = true ∧
      (Spec.GoModel.Frodo.computeFrodoCTLayoutCore id (u16ToInt lay.CTBytes)).1.C2End.toInt =
        u16ToInt lay.C1Bytes + u16ToInt lay.C2Bytes ∧
      (Spec.GoModel.Frodo.computeFrodoSKLayoutCore id (u16ToInt lay.SKBytes)).2 = true ∧
      (Spec.GoModel.Frodo.computeFrodoSKLayoutCore id (u16ToInt lay.SKBytes)).1.PKHEnd.toInt =
        u16ToInt lay.SKBytes ∧
      (let (fo, fok) := Spec.GoModel.Frodo.computeFrodoFOPlanCore id
       fok = true ∧
       Spec.GoModel.Frodo.validFrodoDecapPlan fo (u8ToInt lay.LenSS) = true ∧
       Spec.GoModel.Frodo.validFrodoEncapPlan fo (u8ToInt lay.LenSS) (u16ToInt lay.CTBytes) = true) ∧
      (Spec.GoModel.Frodo.validateFrodoSeedSplitCore id (u16ToInt lay.SeedBytes)).2.2.2 = true ∧
      (Spec.GoModel.Frodo.validateFrodoPKLenCore id (u16ToInt lay.PKBytes)).2.2.2 = true ∧
      (Spec.GoModel.Frodo.validateFrodoEncapLensCore id (u8ToInt lay.LenSS) (u16ToInt lay.CTBytes)).2.2 = true ∧
      (Spec.GoModel.Frodo.validateFrodoDecapLensCore id (u8ToInt lay.LenSS) (u16ToInt lay.CTBytes)).1 = true ∧
      (Spec.GoModel.Frodo.validateFrodoDecapLensCore id (u8ToInt lay.LenSS) (u16ToInt lay.CTBytes)).2.1 = true ∧
      Spec.Phase2.frodoMAC4x8Lane 0#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 1#16 = 4#16) ∧
    (let (need, ok) := Spec.GoModel.Frodo.validateFrodoPackBoundsCore (dBits : Int) (numEntries : Int) (byteLen : Int)
     match frodoPackBytesSpec dBits numEntries with
     | none => ok = false ∧ need = 0
     | some specNeed =>
       specNeed * 8 = numEntries * dBits ∧
       (ok = true ↔ specNeed ≤ byteLen) ∧
       (ok = true → need = (specNeed : Int))) := by
  have hvalidEq : (Spec.GoModel.Frodo.lookupFrodoParamLayoutCore id).2 =
      Spec.GoModel.Frodo.validFrodoParamIDCore id := by
    unfold Spec.GoModel.Frodo.lookupFrodoParamLayoutCore Spec.GoModel.Frodo.validFrodoParamIDCore
    by_cases h1 : id = 1
    · subst h1; decide
    · by_cases h2 : id = 2
      · subst h2; decide
      · by_cases h3 : id = 3
        · subst h3; decide
        · by_cases h4 : id = 4
          · subst h4; decide
          · by_cases h5 : id = 5
            · subst h5; decide
            · by_cases h6 : id = 6
              · subst h6; decide
              · have b1 : (id == 1) = false := beq_false_of_ne h1
                have b2 : (id == 2) = false := beq_false_of_ne h2
                have b3 : (id == 3) = false := beq_false_of_ne h3
                have b4 : (id == 4) = false := beq_false_of_ne h4
                have b5 : (id == 5) = false := beq_false_of_ne h5
                have b6 : (id == 6) = false := beq_false_of_ne h6
                have hle : ¬ ((1 : UInt8) ≤ id ∧ id ≤ 6) := by
                  intro ⟨ha, hb⟩
                  have hn : 1 ≤ id.toNat ∧ id.toNat ≤ 6 := ⟨ha, hb⟩
                  have hcase : id.toNat = 1 ∨ id.toNat = 2 ∨ id.toNat = 3 ∨ id.toNat = 4 ∨ id.toNat = 5 ∨ id.toNat = 6 := by omega
                  rcases hcase with c | c | c | c | c | c
                  · exact h1 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))
                  · exact h2 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))
                  · exact h3 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))
                  · exact h4 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))
                  · exact h5 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))
                  · exact h6 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))
                simp only [b1, b2, b3, b4, b5, b6, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                cases hc : (decide ((1 : UInt8) ≤ id) && decide (id ≤ 6))
                · rfl
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  exact absurd hc hle
  refine ⟨hvalidEq, ?_, ?_⟩
  · intro hv
    unfold Spec.GoModel.Frodo.validFrodoParamIDCore at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have hn : 1 ≤ id.toNat ∧ id.toNat ≤ 6 := hv
    have hcase : id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 := by
      have h6 : id.toNat = 1 ∨ id.toNat = 2 ∨ id.toNat = 3 ∨ id.toNat = 4 ∨ id.toNat = 5 ∨ id.toNat = 6 := by omega
      rcases h6 with c | c | c | c | c | c
      · exact Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))
      · exact Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))
      · exact Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))))
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · unfold Spec.GoModel.Frodo.validateFrodoPackBoundsCore frodoPackBytesSpec
    dsimp only
    by_cases hnum : 1 ≤ numEntries ∧ numEntries ≤ 10752
    · rw [if_pos hnum]
      have hg : (decide ((numEntries : Int) < 1) || decide (10752 < (numEntries : Int))) = false := by
        rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      rw [hg]
      have hft : (false = true) → False := by decide
      rw [if_neg hft]
      by_cases hd16 : dBits = 16
      · subst hd16
        have h16eq : (((16 : Nat) : Int) == 16) = true := rfl
        rw [if_pos rfl, h16eq, if_pos rfl]
        dsimp only
        refine ⟨by omega, ?_, ?_⟩
        · by_cases hbl : (byteLen : Int) < 2 * (numEntries : Int)
          · rw [decide_eq_true hbl, if_pos rfl]; exact ⟨fun hc => (by cases hc), fun h => (by omega)⟩
          · rw [decide_eq_false hbl, if_neg hft]; exact ⟨fun _ => (by omega), fun _ => rfl⟩
        · intro hok
          by_cases hbl : (byteLen : Int) < 2 * (numEntries : Int)
          · rw [decide_eq_true hbl, if_pos rfl] at hok; cases hok
          · rw [decide_eq_false hbl, if_neg hft]; omega
      · have hne16 : ((dBits : Int) == 16) = false := beq_false_of_ne (by omega)
        rw [if_neg hd16, hne16, if_neg hft]
        by_cases hd15 : dBits = 15
        · subst hd15
          have h15eq : (((15 : Nat) : Int) == 15) = true := rfl
          rw [h15eq, if_pos rfl]
          rw [remInt_nonneg (numEntries : Int) 8 (by omega) (by decide)]
          by_cases hmod : numEntries % 8 = 0
          · rw [if_pos ⟨rfl, hmod⟩]
            have hrem0 : ((numEntries : Int) % 8 != 0) = false := by
              have h0 : (numEntries : Int) % 8 = 0 := by omega
              rw [h0]; rfl
            rw [hrem0, if_neg hft]
            rw [divInt_nonneg (numEntries : Int) 8 (by omega) (by decide)]
            dsimp only
            have hdivEq : ((numEntries : Int) / 8) * 15 = (((numEntries / 8) * 15 : Nat) : Int) := by omega
            rw [hdivEq]
            refine ⟨by omega, ?_, ?_⟩
            · by_cases hbl : (byteLen : Int) < (((numEntries / 8) * 15 : Nat) : Int)
              · rw [decide_eq_true hbl, if_pos rfl]; exact ⟨fun hc => (by cases hc), fun h => (by omega)⟩
              · rw [decide_eq_false hbl, if_neg hft]; exact ⟨fun _ => (by omega), fun _ => rfl⟩
            · intro hok
              by_cases hbl : (byteLen : Int) < (((numEntries / 8) * 15 : Nat) : Int)
              · rw [decide_eq_true hbl, if_pos rfl] at hok; cases hok
              · rw [decide_eq_false hbl, if_neg hft]
          · rw [if_neg (fun h => hmod h.2)]
            have hrem1 : ((numEntries : Int) % 8 != 0) = true := bne_iff_ne.mpr (by omega)
            rw [hrem1, if_pos rfl]
            exact ⟨rfl, rfl⟩
        · have hne15 : ((dBits : Int) == 15) = false := beq_false_of_ne (by omega)
          rw [if_neg (fun h => hd15 h.1), hne15, if_neg hft]
          exact ⟨rfl, rfl⟩
    · rw [if_neg hnum]
      have hg : (decide ((numEntries : Int) < 1) || decide (10752 < (numEntries : Int))) = true := by
        by_cases h1 : numEntries < 1
        · rw [decide_eq_true (by omega)]; rfl
        · have hgt : 10752 < (numEntries : Int) := by omega
          rw [decide_eq_true hgt, Bool.or_true]
      rw [hg, if_pos rfl]
      exact ⟨rfl, rfl⟩

#print axioms Spec.Refinement.Conservative.frodo_paramLayout_packBounds_and_foPlan_refines

/-- Independent pure-math FrodoKEM single-cell message bit encoder and noisy decoder. -/
def frodoEncodeCellSpec (bits : BitVec 16) (extB dBits : Nat) : BitVec 16 :=
  (bits &&& ((1#16 <<< extB) - 1#16)) <<< (dBits - extB)

def frodoDecodeCellSpec (cell : BitVec 16) (extB dBits : Nat) : BitVec 16 :=
  let sh := dBits - extB
  ((cell + (1#16 <<< (sh - 1))) >>> sh) &&& ((1#16 <<< extB) - 1#16)

private theorem frodo_cell_codec_noise_tolerant (bits noise : BitVec 16) :
    (BitVec.ult bits 4#16 = true →
      BitVec.sle (BitVec.ofInt 16 (-4095)) noise = true →
      BitVec.sle noise 4095#16 = true →
      frodoDecodeCellSpec (frodoEncodeCellSpec bits 2 15 + noise) 2 15 = bits) ∧
    (BitVec.ult bits 8#16 = true →
      BitVec.sle (BitVec.ofInt 16 (-4095)) noise = true →
      BitVec.sle noise 4095#16 = true →
      frodoDecodeCellSpec (frodoEncodeCellSpec bits 3 16 + noise) 3 16 = bits) ∧
    (BitVec.ult bits 16#16 = true →
      BitVec.sle (BitVec.ofInt 16 (-2047)) noise = true →
      BitVec.sle noise 2047#16 = true →
      frodoDecodeCellSpec (frodoEncodeCellSpec bits 4 16 + noise) 4 16 = bits) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hb hlo hhi; simp only [frodoDecodeCellSpec, frodoEncodeCellSpec]; bv_decide
  · intro hb hlo hhi; simp only [frodoDecodeCellSpec, frodoEncodeCellSpec]; bv_decide
  · intro hb hlo hhi; simp only [frodoDecodeCellSpec, frodoEncodeCellSpec]; bv_decide

private theorem frodo_cell_codec_2047 (raw noise : BitVec 16)
    (hlo : BitVec.sle (BitVec.ofInt 16 (-2047)) noise = true)
    (hhi : BitVec.sle noise 2047#16 = true) :
    frodoDecodeCellSpec (frodoEncodeCellSpec raw 2 15 + noise) 2 15 = raw &&& ((1#16 <<< 2) - 1#16) ∧
    frodoDecodeCellSpec (frodoEncodeCellSpec raw 3 16 + noise) 3 16 = raw &&& ((1#16 <<< 3) - 1#16) ∧
    frodoDecodeCellSpec (frodoEncodeCellSpec raw 4 16 + noise) 4 16 = raw &&& ((1#16 <<< 4) - 1#16) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [frodoDecodeCellSpec, frodoEncodeCellSpec]; bv_decide
  · simp only [frodoDecodeCellSpec, frodoEncodeCellSpec]; bv_decide
  · simp only [frodoDecodeCellSpec, frodoEncodeCellSpec]; bv_decide

private theorem ctEqualU16_loop (a b : GoSlice UInt16) :
    ∀ k : Nat,
      (forRange (0 : Int) (k : Int) (0 : UInt16) (fun i diff => diff ||| (sGet a i ^^^ sGet b i)) = 0) ↔
      (∀ i : Nat, i < k → sGet a (i : Int) = sGet b (i : Int)) := by
  intro k
  induction k with
  | zero =>
    rw [forRange_zero_nat]
    exact ⟨fun _ _ hi => by omega, fun _ => rfl⟩
  | succ k ih =>
    rw [forRange_succ_nat]
    let acc := forRange (0 : Int) (k : Int) (0 : UInt16) (fun i diff => diff ||| (sGet a i ^^^ sGet b i))
    have hor0 : ∀ x y : UInt16, (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
      intro x y
      constructor
      · intro h
        have hbv : x.toBitVec ||| y.toBitVec = 0#16 := congrArg UInt16.toBitVec h
        have hx : x.toBitVec = 0#16 := by bv_decide
        have hy : y.toBitVec = 0#16 := by bv_decide
        exact ⟨UInt16.toBitVec_inj.mp hx, UInt16.toBitVec_inj.mp hy⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hxor0 : ∀ x y : UInt16, (x ^^^ y) = 0 ↔ x = y := by
      intro x y
      constructor
      · intro h
        have hbv : x.toBitVec ^^^ y.toBitVec = 0#16 := congrArg UInt16.toBitVec h
        have heq : x.toBitVec = y.toBitVec := by bv_decide
        exact UInt16.toBitVec_inj.mp heq
      · rintro rfl; apply UInt16.toBitVec_inj.mp; change x.toBitVec ^^^ x.toBitVec = 0#16; bv_decide
    constructor
    · intro h i hi
      have ⟨ha, hb⟩ := (hor0 acc (sGet a (k : Int) ^^^ sGet b (k : Int))).mp h
      by_cases hik : i = k
      · subst hik; exact (hxor0 _ _).mp hb
      · exact ih.mp ha i (by omega)
    · intro hall
      apply (hor0 _ _).mpr
      exact ⟨ih.mpr (fun i hi => hall i (by omega)), (hxor0 _ _).mpr (hall k (by omega))⟩

private theorem frodo_encodeMu_loop (mu : GoSlice UInt8) (extB : Int) (mask : UInt16) (shift : UInt8)
    (out : Array UInt16) (hout : out.size = 64) :
    ∀ k : Nat, k ≤ 64 →
      let res := forRange (0 : Int) (k : Int) out (fun (i : Int) out =>
        setArr out i (shlU16 (Spec.GoModel.Frodo.readMuBits mu (i * extB) extB &&& mask) shift.toNat))
      res.size = 64 ∧
      (∀ i : Nat, i < k →
        getArr res (i : Int) = shlU16 (Spec.GoModel.Frodo.readMuBits mu ((i : Int) * extB) extB &&& mask) shift.toNat) := by
  intro k hk
  induction k with
  | zero =>
    dsimp only
    rw [forRange_zero_nat]
    exact ⟨hout, fun _ hi => by omega⟩
  | succ k ih =>
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [forRange_succ_nat]
    refine ⟨by rw [size_setArr, hprev.1], ?_⟩
    intro i hi
    by_cases hik : i = k
    · subst hik
      rw [getArr_setArr_same_int _ (i : Int) _ (by omega) (by simp only [Int.toNat_ofNat]; rw [hprev.1]; omega)]
    · rw [getArr_setArr_ne_int _ (k : Int) (i : Int) _ (by omega) (by omega) (by omega)]
      exact hprev.2 i (by omega)

theorem frodo_muCodec_and_ctEqual_refines
    (p : Spec.GoModel.Frodo.Parameters) (out : Array UInt16) (mu : GoSlice UInt8)
    (a b : GoSlice UInt16) (noise : BitVec 16)
    (hout : out.size = 64) (hmu : (Spec.GoModel.Frodo.validateFrodoMuEncodeBoundsCore p.id (sLen mu)).2.2 = true) :
    let (extB, sh, ok) := Spec.GoModel.Frodo.validateFrodoMuEncodeBoundsCore p.id (sLen mu)
    let enc := Spec.GoModel.Frodo.encodeMu p out mu
    ok = true ∧
    ((extB = 2 ∧ sh = 13) ∨ (extB = 3 ∧ sh = 13) ∨ (extB = 4 ∧ sh = 12)) ∧
    enc.size = 64 ∧
    (∀ i : Nat, i < 64 →
      (getArr enc (i : Int)).toBitVec =
        frodoEncodeCellSpec (Spec.GoModel.Frodo.readMuBits mu ((i : Int) * extB) extB).toBitVec extB.toNat (extB.toNat + sh.toNat)) ∧
    (BitVec.sle (BitVec.ofInt 16 (-2047)) noise = true → BitVec.sle noise 2047#16 = true →
      ∀ i : Nat, i < 64 →
        frodoDecodeCellSpec ((getArr enc (i : Int)).toBitVec + noise) extB.toNat (extB.toNat + sh.toNat) =
          (Spec.GoModel.Frodo.readMuBits mu ((i : Int) * extB) extB).toBitVec &&&
            ((1#16 <<< extB.toNat) - 1#16)) ∧
    (Spec.GoModel.Frodo.ctEqualU16 a b = 1 ↔
      sLen a = sLen b ∧ (0 ≤ sLen a → ∀ i : Nat, i < (sLen a).toNat → sGet a (i : Int) = sGet b (i : Int))) ∧
    Spec.GoModel.Frodo.ctEqualU16
      (sliceOf #[Spec.GoModel.Kernels.FrodoMAC4x8Lane 0 1 2 3 4 5 6 7 8])
      (sliceOf #[UInt16.mk (Spec.Phase2.frodoMAC4x8Lane 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16 8#16)]) = 1 := by
  have hid : p.id = 1 ∨ p.id = 2 ∨ p.id = 3 ∨ p.id = 4 ∨ p.id = 5 ∨ p.id = 6 := by
    unfold Spec.GoModel.Frodo.validateFrodoMuEncodeBoundsCore Spec.GoModel.Frodo.lookupFrodoParamLayoutCore at hmu
    by_cases h1 : p.id = 1
    · exact Or.inl h1
    · by_cases h2 : p.id = 2
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : p.id = 3
        · exact Or.inr (Or.inr (Or.inl h3))
        · by_cases h4 : p.id = 4
          · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          · by_cases h5 : p.id = 5
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
            · by_cases h6 : p.id = 6
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
              · have b1 : (p.id == 1) = false := beq_false_of_ne h1
                have b2 : (p.id == 2) = false := beq_false_of_ne h2
                have b3 : (p.id == 3) = false := beq_false_of_ne h3
                have b4 : (p.id == 4) = false := beq_false_of_ne h4
                have b5 : (p.id == 5) = false := beq_false_of_ne h5
                have b6 : (p.id == 6) = false := beq_false_of_ne h6
                simp only [b1, b2, b3, b4, b5, b6, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                  Bool.not_false, Bool.true_or] at hmu
  have hbnd : let (extB, sh, ok) := Spec.GoModel.Frodo.validateFrodoMuEncodeBoundsCore p.id (sLen mu)
      ok = true ∧ ((extB = 2 ∧ sh = 13) ∨ (extB = 3 ∧ sh = 13) ∨ (extB = 4 ∧ sh = 12)) := by
    unfold Spec.GoModel.Frodo.validateFrodoMuEncodeBoundsCore at hmu ⊢
    dsimp only at hmu ⊢
    split at hmu
    · cases hmu
    · rename_i hcond
      rw [if_neg hcond]
      refine ⟨rfl, ?_⟩
      rcases hid with h | h | h | h | h | h <;> rw [h]
      · exact Or.inl ⟨by decide, by decide⟩
      · exact Or.inl ⟨by decide, by decide⟩
      · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
      · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
      · exact Or.inr (Or.inr ⟨by decide, by decide⟩)
      · exact Or.inr (Or.inr ⟨by decide, by decide⟩)
  have hct : Spec.GoModel.Frodo.ctEqualU16 a b = 1 ↔
      sLen a = sLen b ∧ (0 ≤ sLen a → ∀ i : Nat, i < (sLen a).toNat → sGet a (i : Int) = sGet b (i : Int)) := by
    unfold Spec.GoModel.Frodo.ctEqualU16
    by_cases hlen : sLen a = sLen b
    · have hbn : (sLen a != sLen b) = false := by rw [hlen]; simp only [bne_self_eq_false]
      rw [hbn, if_neg (by decide)]
      dsimp only
      rw [subtle_isNonZeroU32_eq]
      have hu32 : ∀ x : UInt16, (u16ToU32 x = 0) ↔ x = 0 := by
        intro x
        constructor
        · intro h
          apply UInt16.toBitVec_inj.mp
          have hbv : x.toBitVec.zeroExtend 32 = 0#32 := by rw [← u16ToU32_toBitVec]; exact congrArg UInt32.toBitVec h
          rw [u16_zero_toBitVec]
          bv_decide
        · rintro rfl; rfl
      by_cases hnn : 0 ≤ sLen a
      · have hloop := ctEqualU16_loop a b (sLen a).toNat
        have hcast : ((sLen a).toNat : Int) = sLen a := by omega
        rw [hcast] at hloop
        by_cases hdiff : u16ToU32 (forRange (0 : Int) (sLen a) (0 : UInt16) (fun i diff => diff ||| (sGet a i ^^^ sGet b i))) = 0
        · rw [if_pos hdiff]
          exact ⟨fun _ => ⟨hlen, fun _ => hloop.mp ((hu32 _).mp hdiff)⟩, fun _ => rfl⟩
        · rw [if_neg hdiff]
          refine ⟨fun hc => (by cases hc), fun ⟨_, hall⟩ => ?_⟩
          exact absurd ((hu32 _).mpr (hloop.mpr (hall hnn))) hdiff
      · have hemp : forRange (0 : Int) (sLen a) (0 : UInt16) (fun i diff => diff ||| (sGet a i ^^^ sGet b i)) = 0 :=
          forRange_empty (0 : Int) (sLen a) (0 : UInt16) _ (by omega)
        rw [hemp, if_pos (show u16ToU32 0 = 0 from rfl)]
        exact ⟨fun _ => ⟨hlen, fun h => absurd h hnn⟩, fun _ => rfl⟩
    · have hbn : (sLen a != sLen b) = true := bne_iff_ne.mpr hlen
      rw [hbn, if_pos rfl]
      exact ⟨fun hc => (by cases hc), fun ⟨heq, _⟩ => absurd heq hlen⟩
  have hmacEq : Spec.GoModel.Frodo.ctEqualU16
      (sliceOf #[Spec.GoModel.Kernels.FrodoMAC4x8Lane 0 1 2 3 4 5 6 7 8])
      (sliceOf #[UInt16.mk (Spec.Phase2.frodoMAC4x8Lane 0#16 1#16 2#16 3#16 4#16 5#16 6#16 7#16 8#16)]) = 1 := by
    decide
  let bnd := Spec.GoModel.Frodo.validateFrodoMuEncodeBoundsCore p.id (sLen mu)
  have hok : bnd.2.2 = true := hbnd.1
  have hcases : (bnd.1 = 2 ∧ bnd.2.1 = 13) ∨ (bnd.1 = 3 ∧ bnd.2.1 = 13) ∨ (bnd.1 = 4 ∧ bnd.2.1 = 12) := hbnd.2
  have henc : (Spec.GoModel.Frodo.encodeMu p out mu).size = 64 ∧
      ∀ i : Nat, i < 64 →
        (getArr (Spec.GoModel.Frodo.encodeMu p out mu) (i : Int)).toBitVec =
          frodoEncodeCellSpec (Spec.GoModel.Frodo.readMuBits mu ((i : Int) * bnd.1) bnd.1).toBitVec
            bnd.1.toNat (bnd.1.toNat + bnd.2.1.toNat) := by
    unfold Spec.GoModel.Frodo.encodeMu
    dsimp only
    change (if ((((!bnd.2.2 || decide (bnd.1 ≤ 0)) || decide (8 < bnd.1)) || decide (bnd.2.1 ≤ 0)) || decide (16 ≤ bnd.2.1)) = true
      then out
      else forRange (0 : Int) ((64 : Nat) : Int) out (fun i out =>
        setArr out i (shlU16 (Spec.GoModel.Frodo.readMuBits mu (i * bnd.1) bnd.1 &&&
          (shlU16 1 (u8 (i64ToInt (i64 bnd.1 &&& i64 15))).toNat - 1))
          (u8 (i64ToInt (i64 bnd.2.1 &&& i64 15))).toNat))).size = 64 ∧
      ∀ i : Nat, i < 64 →
        (getArr (if ((((!bnd.2.2 || decide (bnd.1 ≤ 0)) || decide (8 < bnd.1)) || decide (bnd.2.1 ≤ 0)) || decide (16 ≤ bnd.2.1)) = true
          then out
          else forRange (0 : Int) ((64 : Nat) : Int) out (fun i out =>
            setArr out i (shlU16 (Spec.GoModel.Frodo.readMuBits mu (i * bnd.1) bnd.1 &&&
              (shlU16 1 (u8 (i64ToInt (i64 bnd.1 &&& i64 15))).toNat - 1))
              (u8 (i64ToInt (i64 bnd.2.1 &&& i64 15))).toNat))) (i : Int)).toBitVec =
          frodoEncodeCellSpec (Spec.GoModel.Frodo.readMuBits mu ((i : Int) * bnd.1) bnd.1).toBitVec
            bnd.1.toNat (bnd.1.toNat + bnd.2.1.toNat)
    have hg : ((((!bnd.2.2 || decide (bnd.1 ≤ 0)) || decide (8 < bnd.1)) || decide (bnd.2.1 ≤ 0)) || decide (16 ≤ bnd.2.1)) = false := by
      rw [hok]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rfl
    rw [hg, if_neg (by decide)]
    have hloop := frodo_encodeMu_loop mu bnd.1
      (shlU16 1 (u8 (i64ToInt (i64 bnd.1 &&& i64 15))).toNat - 1)
      (u8 (i64ToInt (i64 bnd.2.1 &&& i64 15))) out hout 64 (Nat.le_refl 64)
    dsimp only at hloop
    refine ⟨hloop.1, fun i hi => ?_⟩
    rw [hloop.2 i hi]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      unfold frodoEncodeCellSpec
      have hsh : (u8 (i64ToInt (i64 (13 : Int) &&& i64 15))).toNat = 13 := by decide
      have hm : (shlU16 1 (u8 (i64ToInt (i64 (2 : Int) &&& i64 15))).toNat - 1).toBitVec = (1#16 <<< 2) - 1#16 := by decide
      rw [hsh, shlU16_toBitVec _ 13 (by decide), UInt16.toBitVec_and, hm]; rfl
    · rw [h1, h2]
      unfold frodoEncodeCellSpec
      have hsh : (u8 (i64ToInt (i64 (13 : Int) &&& i64 15))).toNat = 13 := by decide
      have hm : (shlU16 1 (u8 (i64ToInt (i64 (3 : Int) &&& i64 15))).toNat - 1).toBitVec = (1#16 <<< 3) - 1#16 := by decide
      rw [hsh, shlU16_toBitVec _ 13 (by decide), UInt16.toBitVec_and, hm]; rfl
    · rw [h1, h2]
      unfold frodoEncodeCellSpec
      have hsh : (u8 (i64ToInt (i64 (12 : Int) &&& i64 15))).toNat = 12 := by decide
      have hm : (shlU16 1 (u8 (i64ToInt (i64 (4 : Int) &&& i64 15))).toNat - 1).toBitVec = (1#16 <<< 4) - 1#16 := by decide
      rw [hsh, shlU16_toBitVec _ 12 (by decide), UInt16.toBitVec_and, hm]; rfl
  refine ⟨hok, hcases, henc.1, henc.2, ?_, hct, hmacEq⟩
  intro hlo hhi i hi
  change frodoDecodeCellSpec ((getArr (Spec.GoModel.Frodo.encodeMu p out mu) (i : Int)).toBitVec + noise)
      bnd.1.toNat (bnd.1.toNat + bnd.2.1.toNat) =
    (Spec.GoModel.Frodo.readMuBits mu ((i : Int) * bnd.1) bnd.1).toBitVec &&& ((1#16 <<< bnd.1.toNat) - 1#16)
  rw [henc.2 i hi]
  let raw := (Spec.GoModel.Frodo.readMuBits mu ((i : Int) * bnd.1) bnd.1).toBitVec
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h15n : bnd.1.toNat + bnd.2.1.toNat = 15 := by rw [h1, h2]; rfl
    have h2n : bnd.1.toNat = 2 := by rw [h1]; rfl
    rw [h15n, h2n]
    exact (frodo_cell_codec_2047 raw noise hlo hhi).1
  · have h16n : bnd.1.toNat + bnd.2.1.toNat = 16 := by rw [h1, h2]; rfl
    have h3n : bnd.1.toNat = 3 := by rw [h1]; rfl
    rw [h16n, h3n]
    exact (frodo_cell_codec_2047 raw noise hlo hhi).2.1
  · have h16n : bnd.1.toNat + bnd.2.1.toNat = 16 := by rw [h1, h2]; rfl
    have h4n : bnd.1.toNat = 4 := by rw [h1]; rfl
    rw [h16n, h4n]
    exact (frodo_cell_codec_2047 raw noise hlo hhi).2.2

#print axioms Spec.Refinement.Conservative.frodo_muCodec_and_ctEqual_refines

-- =============================================================================
-- 4. Classic McEliece Refinement (Kernels + McEliece <-> Spec.McEliece)
-- =============================================================================

private theorem bv32_shl0 (x : BitVec 32) : x <<< (0 : Nat) = x := by bv_decide
private theorem bv32_shr0 (x : BitVec 32) : x >>> (0 : Nat) = x := by bv_decide

private theorem mcRedStep_go (poly x : UInt32) (m deg : Nat) (h1 : m ≤ deg) (h2 : deg < 32) :
    (x ^^^ (shlU32 poly (deg - m) &&& ((0 : UInt32) - shrU32 x deg))).toBitVec =
      Spec.McEliece.mcRedStep poly.toBitVec m deg x.toBitVec := by
  unfold Spec.McEliece.mcRedStep
  rw [UInt32.toBitVec_xor, UInt32.toBitVec_and, u32_sub_toBitVec,
    shlU32_toBitVec _ (deg - m) (by omega), shrU32_toBitVec _ deg h2]
  rfl

private theorem mcRedStep_go0 (poly x : UInt32) (m : Nat) (h2 : m < 32) :
    (x ^^^ (poly &&& ((0 : UInt32) - shrU32 x m))).toBitVec =
      Spec.McEliece.mcRedStep poly.toBitVec m m x.toBitVec := by
  unfold Spec.McEliece.mcRedStep
  rw [UInt32.toBitVec_xor, UInt32.toBitVec_and, u32_sub_toBitVec,
    shrU32_toBitVec _ m h2, Nat.sub_self, bv32_shl0]
  rfl

private theorem mcPolyStep_go (acc a32 b32 : UInt32) (k : Nat) (hk : k < 32) :
    (acc ^^^ (shlU32 a32 k &&& ((0 : UInt32) - (shrU32 b32 k &&& (1 : UInt32))))).toBitVec =
      acc.toBitVec ^^^ Spec.McEliece.mcPolyTerm a32.toBitVec b32.toBitVec k := by
  unfold Spec.McEliece.mcPolyTerm
  rw [UInt32.toBitVec_xor, UInt32.toBitVec_and, u32_sub_toBitVec, UInt32.toBitVec_and,
    shlU32_toBitVec _ k hk, shrU32_toBitVec _ k hk]
  rfl

private theorem mcPolyStep_go0 (acc a32 b32 : UInt32) :
    (acc ^^^ (a32 &&& ((0 : UInt32) - (b32 &&& (1 : UInt32))))).toBitVec =
      acc.toBitVec ^^^ Spec.McEliece.mcPolyTerm a32.toBitVec b32.toBitVec 0 := by
  unfold Spec.McEliece.mcPolyTerm
  rw [UInt32.toBitVec_xor, UInt32.toBitVec_and, u32_sub_toBitVec, UInt32.toBitVec_and,
    bv32_shl0, bv32_shr0]
  rfl

private theorem kernels_mcGFMul12_bv (a b : UInt16) :
    (Spec.GoModel.Kernels.McElieceGFMul12 a b).toBitVec =
      Spec.McEliece.mcelieceGFMul12 a.toBitVec b.toBitVec := by
  unfold Spec.GoModel.Kernels.McElieceGFMul12 Spec.McEliece.mcelieceGFMul12
    Spec.McEliece.mcReduce12 Spec.McEliece.mcPolyProd12
  rw [u32ToU16_toBitVec]
  congr 1
  change _ =
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 12 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 13 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 14 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 15 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 16 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 17 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 18 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 19 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 20 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 21 (
    Spec.McEliece.mcRedStep (4105 : UInt32).toBitVec 12 22
      (Spec.McEliece.mcPolyFold (a.toBitVec.zeroExtend 32) (b.toBitVec.zeroExtend 32) 12)))))))))))
  rw [mcRedStep_go0 (4105 : UInt32) _ 12 (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 13 (by decide) (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 14 (by decide) (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 15 (by decide) (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 16 (by decide) (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 17 (by decide) (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 18 (by decide) (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 19 (by decide) (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 20 (by decide) (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 21 (by decide) (by decide),
    mcRedStep_go (4105 : UInt32) _ 12 22 (by decide) (by decide)]
  iterate 11 (apply congrArg (Spec.McEliece.mcRedStep _ _ _))
  rw [mcPolyStep_go _ _ _ 11 (by decide), mcPolyStep_go _ _ _ 10 (by decide),
    mcPolyStep_go _ _ _ 9 (by decide), mcPolyStep_go _ _ _ 8 (by decide),
    mcPolyStep_go _ _ _ 7 (by decide), mcPolyStep_go _ _ _ 6 (by decide),
    mcPolyStep_go _ _ _ 5 (by decide), mcPolyStep_go _ _ _ 4 (by decide),
    mcPolyStep_go _ _ _ 3 (by decide), mcPolyStep_go _ _ _ 2 (by decide),
    mcPolyStep_go _ _ _ 1 (by decide), mcPolyStep_go0,
    u16ToU32_toBitVec, u16ToU32_toBitVec]
  rfl

private theorem kernels_mcGFMul13_bv (a b : UInt16) :
    (Spec.GoModel.Kernels.McElieceGFMul13 a b).toBitVec =
      Spec.McEliece.mcelieceGFMul13 a.toBitVec b.toBitVec := by
  unfold Spec.GoModel.Kernels.McElieceGFMul13 Spec.McEliece.mcelieceGFMul13
    Spec.McEliece.mcReduce13 Spec.McEliece.mcPolyProd13
  rw [u32ToU16_toBitVec]
  congr 1
  change _ =
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 13 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 14 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 15 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 16 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 17 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 18 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 19 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 20 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 21 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 22 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 23 (
    Spec.McEliece.mcRedStep (8219 : UInt32).toBitVec 13 24
      (Spec.McEliece.mcPolyFold (a.toBitVec.zeroExtend 32) (b.toBitVec.zeroExtend 32) 13))))))))))))
  rw [mcRedStep_go0 (8219 : UInt32) _ 13 (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 14 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 15 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 16 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 17 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 18 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 19 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 20 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 21 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 22 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 23 (by decide) (by decide),
    mcRedStep_go (8219 : UInt32) _ 13 24 (by decide) (by decide)]
  iterate 12 (apply congrArg (Spec.McEliece.mcRedStep _ _ _))
  rw [mcPolyStep_go _ _ _ 12 (by decide), mcPolyStep_go _ _ _ 11 (by decide),
    mcPolyStep_go _ _ _ 10 (by decide), mcPolyStep_go _ _ _ 9 (by decide),
    mcPolyStep_go _ _ _ 8 (by decide), mcPolyStep_go _ _ _ 7 (by decide),
    mcPolyStep_go _ _ _ 6 (by decide), mcPolyStep_go _ _ _ 5 (by decide),
    mcPolyStep_go _ _ _ 4 (by decide), mcPolyStep_go _ _ _ 3 (by decide),
    mcPolyStep_go _ _ _ 2 (by decide), mcPolyStep_go _ _ _ 1 (by decide),
    mcPolyStep_go0, u16ToU32_toBitVec, u16ToU32_toBitVec]
  rfl

/-- Pure-math `GF(2^m)` Itoh-Tsujii / square-and-multiply inversion chain `a^(2^m - 2)`
    parameterized by a field multiplication operator `mul`. -/
def mcGFInvChain (mul : BitVec 16 → BitVec 16 → BitVec 16) (a : BitVec 16) : Nat → BitVec 16 × BitVec 16
  | 0 => (1#16, mul a a)
  | k + 1 =>
    let (res, sq) := mcGFInvChain mul a k
    (mul res sq, mul sq sq)

private theorem mcGFInv12_loop (a : UInt16) :
    ∀ k : Nat,
      let p := forRange (0 : Int) (k : Int) ((1 : UInt16), Spec.GoModel.McEliece.gfMul12 a a)
        (fun _ (res, sq) => (Spec.GoModel.McEliece.gfMul12 res sq, Spec.GoModel.McEliece.gfMul12 sq sq))
      p.1.toBitVec = (mcGFInvChain Spec.McEliece.mcelieceGFMul12 a.toBitVec k).1 ∧
      p.2.toBitVec = (mcGFInvChain Spec.McEliece.mcelieceGFMul12 a.toBitVec k).2 := by
  have hg12 : ∀ x y : UInt16, (Spec.GoModel.McEliece.gfMul12 x y).toBitVec =
      Spec.McEliece.mcelieceGFMul12 x.toBitVec y.toBitVec := kernels_mcGFMul12_bv
  intro k
  induction k with
  | zero =>
    dsimp only
    rw [forRange_zero_nat]
    exact ⟨rfl, hg12 a a⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [forRange_succ_nat]
    unfold mcGFInvChain
    dsimp only
    rw [hg12, hg12, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem mcGFInv13_loop (a : UInt16) :
    ∀ k : Nat,
      let p := forRange (0 : Int) (k : Int) ((1 : UInt16), Spec.GoModel.McEliece.gfMul13 a a)
        (fun _ (res, sq) => (Spec.GoModel.McEliece.gfMul13 res sq, Spec.GoModel.McEliece.gfMul13 sq sq))
      p.1.toBitVec = (mcGFInvChain Spec.McEliece.mcelieceGFMul13 a.toBitVec k).1 ∧
      p.2.toBitVec = (mcGFInvChain Spec.McEliece.mcelieceGFMul13 a.toBitVec k).2 := by
  have hg13 : ∀ x y : UInt16, (Spec.GoModel.McEliece.gfMul13 x y).toBitVec =
      Spec.McEliece.mcelieceGFMul13 x.toBitVec y.toBitVec := kernels_mcGFMul13_bv
  intro k
  induction k with
  | zero =>
    dsimp only
    rw [forRange_zero_nat]
    exact ⟨rfl, hg13 a a⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [forRange_succ_nat]
    unfold mcGFInvChain
    dsimp only
    rw [hg13, hg13, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

private theorem mcGFInvChain12_bound (a : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 4096) = true) :
    ∀ k : Nat,
      BitVec.ult (mcGFInvChain Spec.McEliece.mcelieceGFMul12 a k).1 (BitVec.ofNat 16 4096) = true ∧
      BitVec.ult (mcGFInvChain Spec.McEliece.mcelieceGFMul12 a k).2 (BitVec.ofNat 16 4096) = true
  | 0 => ⟨show BitVec.ult 1#16 (BitVec.ofNat 16 4096) = true from by decide,
          Spec.McEliece.mcelieceGFMul12_bound a a ha⟩
  | k + 1 =>
    let ih := mcGFInvChain12_bound a ha k
    ⟨Spec.McEliece.mcelieceGFMul12_bound _ _ ih.1, Spec.McEliece.mcelieceGFMul12_bound _ _ ih.2⟩

private theorem mcGFInvChain13_bound (a : BitVec 16)
    (ha : BitVec.ult a (BitVec.ofNat 16 8192) = true) :
    ∀ k : Nat,
      BitVec.ult (mcGFInvChain Spec.McEliece.mcelieceGFMul13 a k).1 (BitVec.ofNat 16 8192) = true ∧
      BitVec.ult (mcGFInvChain Spec.McEliece.mcelieceGFMul13 a k).2 (BitVec.ofNat 16 8192) = true
  | 0 => ⟨show BitVec.ult 1#16 (BitVec.ofNat 16 8192) = true from by decide,
          Spec.McEliece.mcelieceGFMul13_bound a a ha⟩
  | k + 1 =>
    let ih := mcGFInvChain13_bound a ha k
    ⟨Spec.McEliece.mcelieceGFMul13_bound _ _ ih.1, Spec.McEliece.mcelieceGFMul13_bound _ _ ih.2⟩

theorem mceliece_gfMul12_and_gfInv12_refines (a b : UInt16)
    (ha : BitVec.ult a.toBitVec (BitVec.ofNat 16 4096) = true)
    (hb : BitVec.ult b.toBitVec (BitVec.ofNat 16 4096) = true) :
    (Spec.GoModel.Kernels.McElieceGFMul12 a b).toBitVec =
      Spec.McEliece.mcelieceGFMul12Ref a.toBitVec b.toBitVec ∧
    Spec.GoModel.McEliece.gfMul12 a b = Spec.GoModel.McEliece.gfMul12 b a ∧
    BitVec.ult (Spec.GoModel.McEliece.gfMul12 a b).toBitVec (BitVec.ofNat 16 4096) = true ∧
    Spec.GoModel.McEliece.gfMul12 a 0 = 0 ∧
    Spec.GoModel.McEliece.gfMul12 a 1 = a ∧
    Spec.GoModel.McEliece.gfMul12 0x0800 0x0002 = 0x0009 ∧
    (Spec.GoModel.McEliece.gfInv12 a).toBitVec =
      (mcGFInvChain Spec.McEliece.mcelieceGFMul12 a.toBitVec 11).1 ∧
    BitVec.ult (Spec.GoModel.McEliece.gfInv12 a).toBitVec (BitVec.ofNat 16 4096) = true ∧
    Spec.GoModel.McEliece.gfInv12 0 = 0 ∧
    Spec.GoModel.McEliece.gfInv12 1 = 1 := by
  have hm := kernels_mcGFMul12_bv a b
  have href := Spec.McEliece.mcelieceGFMul12_eq_ref a.toBitVec b.toBitVec ha
  have hcomm : Spec.GoModel.McEliece.gfMul12 a b = Spec.GoModel.McEliece.gfMul12 b a := by
    apply UInt16.toBitVec_inj.mp
    unfold Spec.GoModel.McEliece.gfMul12
    rw [kernels_mcGFMul12_bv, kernels_mcGFMul12_bv]
    exact Spec.McEliece.mcelieceGFMul12_comm a.toBitVec b.toBitVec ha hb
  have hbd : BitVec.ult (Spec.GoModel.McEliece.gfMul12 a b).toBitVec (BitVec.ofNat 16 4096) = true := by
    unfold Spec.GoModel.McEliece.gfMul12
    rw [kernels_mcGFMul12_bv]
    exact Spec.McEliece.mcelieceGFMul12_bound a.toBitVec b.toBitVec ha
  have h0 : Spec.GoModel.McEliece.gfMul12 a 0 = 0 := by
    apply UInt16.toBitVec_inj.mp
    unfold Spec.GoModel.McEliece.gfMul12
    rw [kernels_mcGFMul12_bv]
    exact Spec.McEliece.mcelieceGFMul12_zero_right a.toBitVec
  have h1 : Spec.GoModel.McEliece.gfMul12 a 1 = a := by
    apply UInt16.toBitVec_inj.mp
    unfold Spec.GoModel.McEliece.gfMul12
    rw [kernels_mcGFMul12_bv]
    exact Spec.McEliece.mcelieceGFMul12_one_right a.toBitVec ha
  have hpoly : Spec.GoModel.McEliece.gfMul12 0x0800 0x0002 = 0x0009 := by
    apply UInt16.toBitVec_inj.mp
    unfold Spec.GoModel.McEliece.gfMul12
    rw [kernels_mcGFMul12_bv]
    exact Spec.McEliece.mcelieceGFMul12_mod_poly
  have hinv : (Spec.GoModel.McEliece.gfInv12 a).toBitVec =
      (mcGFInvChain Spec.McEliece.mcelieceGFMul12 a.toBitVec 11).1 := by
    unfold Spec.GoModel.McEliece.gfInv12
    exact (mcGFInv12_loop a 11).1
  have hinvBd : BitVec.ult (Spec.GoModel.McEliece.gfInv12 a).toBitVec (BitVec.ofNat 16 4096) = true := by
    rw [hinv]; exact (mcGFInvChain12_bound a.toBitVec ha 11).1
  have hinv0 : Spec.GoModel.McEliece.gfInv12 0 = 0 := by
    apply UInt16.toBitVec_inj.mp
    have hloop := (mcGFInv12_loop 0 11).1
    change (Spec.GoModel.McEliece.gfInv12 0).toBitVec = _ at hloop
    rw [hloop]
    have hstep0 : ∀ k : Nat, 1 ≤ k → mcGFInvChain Spec.McEliece.mcelieceGFMul12 0#16 k = (0#16, 0#16) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        unfold mcGFInvChain
        cases k with
        | zero =>
          unfold mcGFInvChain
          simp only [show (0#16 : BitVec 16) = BitVec.ofNat 16 0 from rfl, Spec.McEliece.mcelieceGFMul12_zero_right]
        | succ m =>
          rw [ih (by omega)]
          simp only [show (0#16 : BitVec 16) = BitVec.ofNat 16 0 from rfl, Spec.McEliece.mcelieceGFMul12_zero_right]
    rw [u16_zero_toBitVec, hstep0 11 (by decide)]
  have hinv1 : Spec.GoModel.McEliece.gfInv12 1 = 1 := by
    apply UInt16.toBitVec_inj.mp
    have hloop := (mcGFInv12_loop 1 11).1
    change (Spec.GoModel.McEliece.gfInv12 1).toBitVec = _ at hloop
    rw [hloop]
    have hstep1 : ∀ k : Nat, mcGFInvChain Spec.McEliece.mcelieceGFMul12 1#16 k = (1#16, 1#16) := by
      intro k
      induction k with
      | zero =>
        unfold mcGFInvChain
        have h11 := Spec.McEliece.mcelieceGFMul12_one_right (BitVec.ofNat 16 1) (by decide)
        change (1#16, Spec.McEliece.mcelieceGFMul12 (BitVec.ofNat 16 1) (BitVec.ofNat 16 1)) = (1#16, 1#16)
        rw [h11]
      | succ k ih =>
        unfold mcGFInvChain
        rw [ih]
        have h11 := Spec.McEliece.mcelieceGFMul12_one_right (BitVec.ofNat 16 1) (by decide)
        change (Spec.McEliece.mcelieceGFMul12 (BitVec.ofNat 16 1) (BitVec.ofNat 16 1),
          Spec.McEliece.mcelieceGFMul12 (BitVec.ofNat 16 1) (BitVec.ofNat 16 1)) = (1#16, 1#16)
        rw [h11]
    have h1bv : (1 : UInt16).toBitVec = 1#16 := rfl
    rw [h1bv, hstep1 11]
  exact ⟨hm.trans href, hcomm, hbd, h0, h1, hpoly, hinv, hinvBd, hinv0, hinv1⟩

#print axioms Spec.Refinement.Conservative.mceliece_gfMul12_and_gfInv12_refines

theorem mceliece_gfMul13_and_gfInv13_refines (p : Spec.GoModel.McEliece.Parameters) (a b : UInt16)
    (ha : BitVec.ult a.toBitVec (BitVec.ofNat 16 8192) = true)
    (hb : BitVec.ult b.toBitVec (BitVec.ofNat 16 8192) = true) :
    (Spec.GoModel.Kernels.McElieceGFMul13 a b).toBitVec =
      Spec.McEliece.mcelieceGFMul13Ref a.toBitVec b.toBitVec ∧
    Spec.GoModel.McEliece.gfMul13 a b = Spec.GoModel.McEliece.gfMul13 b a ∧
    BitVec.ult (Spec.GoModel.McEliece.gfMul13 a b).toBitVec (BitVec.ofNat 16 8192) = true ∧
    Spec.GoModel.McEliece.gfMul13 a 0 = 0 ∧
    Spec.GoModel.McEliece.gfMul13 a 1 = a ∧
    Spec.GoModel.McEliece.gfMul13 0x1000 0x0002 = 0x001B ∧
    (Spec.GoModel.McEliece.gfInv13 a).toBitVec =
      (mcGFInvChain Spec.McEliece.mcelieceGFMul13 a.toBitVec 12).1 ∧
    BitVec.ult (Spec.GoModel.McEliece.gfInv13 a).toBitVec (BitVec.ofNat 16 8192) = true ∧
    Spec.GoModel.McEliece.gfInv13 0 = 0 ∧
    Spec.GoModel.McEliece.gfInv13 1 = 1 ∧
    (Spec.GoModel.McEliece.gfMul p a b).toBitVec =
      (if p.m == 12 then Spec.McEliece.mcelieceGFMul12 a.toBitVec b.toBitVec
       else Spec.McEliece.mcelieceGFMul13 a.toBitVec b.toBitVec) ∧
    (Spec.GoModel.McEliece.gfInv p a).toBitVec =
      (if p.m == 12 then (mcGFInvChain Spec.McEliece.mcelieceGFMul12 a.toBitVec 11).1
       else (mcGFInvChain Spec.McEliece.mcelieceGFMul13 a.toBitVec 12).1) := by
  have hm := kernels_mcGFMul13_bv a b
  have href := Spec.McEliece.mcelieceGFMul13_eq_ref a.toBitVec b.toBitVec ha
  have hcomm : Spec.GoModel.McEliece.gfMul13 a b = Spec.GoModel.McEliece.gfMul13 b a := by
    apply UInt16.toBitVec_inj.mp
    unfold Spec.GoModel.McEliece.gfMul13
    rw [kernels_mcGFMul13_bv, kernels_mcGFMul13_bv]
    exact Spec.McEliece.mcelieceGFMul13_comm a.toBitVec b.toBitVec ha hb
  have hbd : BitVec.ult (Spec.GoModel.McEliece.gfMul13 a b).toBitVec (BitVec.ofNat 16 8192) = true := by
    unfold Spec.GoModel.McEliece.gfMul13
    rw [kernels_mcGFMul13_bv]
    exact Spec.McEliece.mcelieceGFMul13_bound a.toBitVec b.toBitVec ha
  have h0 : Spec.GoModel.McEliece.gfMul13 a 0 = 0 := by
    apply UInt16.toBitVec_inj.mp
    unfold Spec.GoModel.McEliece.gfMul13
    rw [kernels_mcGFMul13_bv]
    exact Spec.McEliece.mcelieceGFMul13_zero_right a.toBitVec
  have h1 : Spec.GoModel.McEliece.gfMul13 a 1 = a := by
    apply UInt16.toBitVec_inj.mp
    unfold Spec.GoModel.McEliece.gfMul13
    rw [kernels_mcGFMul13_bv]
    exact Spec.McEliece.mcelieceGFMul13_one_right a.toBitVec ha
  have hpoly : Spec.GoModel.McEliece.gfMul13 0x1000 0x0002 = 0x001B := by
    apply UInt16.toBitVec_inj.mp
    unfold Spec.GoModel.McEliece.gfMul13
    rw [kernels_mcGFMul13_bv]
    exact Spec.McEliece.mcelieceGFMul13_mod_poly
  have hinv : (Spec.GoModel.McEliece.gfInv13 a).toBitVec =
      (mcGFInvChain Spec.McEliece.mcelieceGFMul13 a.toBitVec 12).1 := by
    unfold Spec.GoModel.McEliece.gfInv13
    exact (mcGFInv13_loop a 12).1
  have hinvBd : BitVec.ult (Spec.GoModel.McEliece.gfInv13 a).toBitVec (BitVec.ofNat 16 8192) = true := by
    rw [hinv]; exact (mcGFInvChain13_bound a.toBitVec ha 12).1
  have hinv0 : Spec.GoModel.McEliece.gfInv13 0 = 0 := by
    apply UInt16.toBitVec_inj.mp
    have hloop := (mcGFInv13_loop 0 12).1
    change (Spec.GoModel.McEliece.gfInv13 0).toBitVec = _ at hloop
    rw [hloop]
    have hstep0 : ∀ k : Nat, 1 ≤ k → mcGFInvChain Spec.McEliece.mcelieceGFMul13 0#16 k = (0#16, 0#16) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        unfold mcGFInvChain
        cases k with
        | zero =>
          unfold mcGFInvChain
          simp only [show (0#16 : BitVec 16) = BitVec.ofNat 16 0 from rfl, Spec.McEliece.mcelieceGFMul13_zero_right]
        | succ m =>
          rw [ih (by omega)]
          simp only [show (0#16 : BitVec 16) = BitVec.ofNat 16 0 from rfl, Spec.McEliece.mcelieceGFMul13_zero_right]
    rw [u16_zero_toBitVec, hstep0 12 (by decide)]
  have hinv1 : Spec.GoModel.McEliece.gfInv13 1 = 1 := by
    apply UInt16.toBitVec_inj.mp
    have hloop := (mcGFInv13_loop 1 12).1
    change (Spec.GoModel.McEliece.gfInv13 1).toBitVec = _ at hloop
    rw [hloop]
    have hstep1 : ∀ k : Nat, mcGFInvChain Spec.McEliece.mcelieceGFMul13 1#16 k = (1#16, 1#16) := by
      intro k
      induction k with
      | zero =>
        unfold mcGFInvChain
        have h11 := Spec.McEliece.mcelieceGFMul13_one_right (BitVec.ofNat 16 1) (by decide)
        change (1#16, Spec.McEliece.mcelieceGFMul13 (BitVec.ofNat 16 1) (BitVec.ofNat 16 1)) = (1#16, 1#16)
        rw [h11]
      | succ k ih =>
        unfold mcGFInvChain
        rw [ih]
        have h11 := Spec.McEliece.mcelieceGFMul13_one_right (BitVec.ofNat 16 1) (by decide)
        change (Spec.McEliece.mcelieceGFMul13 (BitVec.ofNat 16 1) (BitVec.ofNat 16 1),
          Spec.McEliece.mcelieceGFMul13 (BitVec.ofNat 16 1) (BitVec.ofNat 16 1)) = (1#16, 1#16)
        rw [h11]
    have h1bv : (1 : UInt16).toBitVec = 1#16 := rfl
    rw [h1bv, hstep1 12]
  have hdispMul : (Spec.GoModel.McEliece.gfMul p a b).toBitVec =
      (if p.m == 12 then Spec.McEliece.mcelieceGFMul12 a.toBitVec b.toBitVec
       else Spec.McEliece.mcelieceGFMul13 a.toBitVec b.toBitVec) := by
    unfold Spec.GoModel.McEliece.gfMul Spec.GoModel.McEliece.gfMul12 Spec.GoModel.McEliece.gfMul13
    cases hpm : (p.m == 12)
    · rw [if_neg (by decide)]; exact kernels_mcGFMul13_bv a b
    · rw [if_pos rfl]; exact kernels_mcGFMul12_bv a b
  have hdispInv : (Spec.GoModel.McEliece.gfInv p a).toBitVec =
      (if p.m == 12 then (mcGFInvChain Spec.McEliece.mcelieceGFMul12 a.toBitVec 11).1
       else (mcGFInvChain Spec.McEliece.mcelieceGFMul13 a.toBitVec 12).1) := by
    unfold Spec.GoModel.McEliece.gfInv
    cases hpm : (p.m == 12)
    · rw [if_neg (by decide)]; exact (mcGFInv13_loop a 12).1
    · rw [if_pos rfl]; exact (mcGFInv12_loop a 11).1
  exact ⟨hm.trans href, hcomm, hbd, h0, h1, hpoly, hinv, hinvBd, hinv0, hinv1, hdispMul, hdispInv⟩

#print axioms Spec.Refinement.Conservative.mceliece_gfMul13_and_gfInv13_refines

private theorem pow2_forRange (k : Nat) :
    forRange (0 : Int) (k : Int) (1 : Int) (fun _ s => s * 2) = ((2 ^ k : Nat) : Int) := by
  induction k with
  | zero => rw [forRange_zero_nat]; rfl
  | succ k ih =>
    rw [forRange_succ_nat, ih, Nat.pow_succ]
    omega

theorem mceliece_benes_and_bm_refines
    (a64 b64 cond64 : UInt64) (a16 b16 d16 bSc16 : UInt16) (cond8 : UInt8)
    (lVal step : UInt32) (m layer arrLen cbitsLen : Int)
    (hc64 : BitVec.ule cond64.toBitVec 1#64 = true)
    (hl : BitVec.ule (2 * lVal).toBitVec 65535#32 = true)
    (hs : BitVec.ule step.toBitVec 65535#32 = true) :
    (Spec.GoModel.Kernels.McElieceBenesSwapStep a64 b64 cond64).toBitVec =
      Spec.McEliece.mcelieceBenesSwapStep a64.toBitVec b64.toBitVec cond64.toBitVec ∧
    Spec.GoModel.Kernels.McElieceBenesSwapStep
      (Spec.GoModel.Kernels.McElieceBenesSwapStep a64 b64 cond64)
      (Spec.GoModel.Kernels.McElieceBenesSwapStep b64 a64 cond64) cond64 = a64 ∧
    Spec.GoModel.McEliece.mcelieceBenesSwapPair a16 b16 cond8 =
      (if (cond8 &&& 1) == 1 then (b16, a16) else (a16, b16)) ∧
    (let p1 := Spec.GoModel.McEliece.mcelieceBenesSwapPair a16 b16 cond8
     Spec.GoModel.McEliece.mcelieceBenesSwapPair p1.1 p1.2 cond8 = (a16, b16)) ∧
    (Spec.GoModel.Kernels.McElieceBMSelectMask (u16ToU32 d16) (2 * lVal) step).toBitVec =
      Spec.McEliece.mcelieceBMSelectMask (u16ToU32 d16).toBitVec (2 * lVal).toBitVec step.toBitVec ∧
    Spec.GoModel.McEliece.mcelieceBMUpdateStep d16 bSc16 lVal step =
      (if (u16ToU32 d16).toBitVec != 0#32 && BitVec.ule (2 * lVal).toBitVec step.toBitVec then
        (65535, step + 1 - lVal, d16)
      else
        (0, lVal, bSc16)) ∧
    ((m = 12 ∨ m = 13) → 0 ≤ layer → layer < 2 * m - 1 → 2 ^ m.toNat ≤ arrLen →
      ((2 * m - 1) * (2 ^ (m.toNat - 1))) / 8 ≤ cbitsLen →
      let (st, ok) := Spec.GoModel.McEliece.computeMcElieceBenesLayerStepCore m layer arrLen cbitsLen
      let stage := if m ≤ layer then 2 * m - 2 - layer else layer
      ok = true ∧ st.Stage.toInt = stage ∧
      st.Stride.toInt = ((2 ^ stage.toNat : Nat) : Int) ∧
      st.BitBase.toInt = layer * ((2 ^ (m.toNat - 1) : Nat) : Int)) := by
  have hswap : ∀ x y c : UInt64, (Spec.GoModel.Kernels.McElieceBenesSwapStep x y c).toBitVec =
      Spec.McEliece.mcelieceBenesSwapStep x.toBitVec y.toBitVec c.toBitVec := by
    intro x y c
    unfold Spec.GoModel.Kernels.McElieceBenesSwapStep Spec.McEliece.mcelieceBenesSwapStep
    dsimp only
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, u64_sub_toBitVec]
    rfl
  have hinv64 : Spec.GoModel.Kernels.McElieceBenesSwapStep
      (Spec.GoModel.Kernels.McElieceBenesSwapStep a64 b64 cond64)
      (Spec.GoModel.Kernels.McElieceBenesSwapStep b64 a64 cond64) cond64 = a64 := by
    apply UInt64.toBitVec_inj.mp
    rw [hswap, hswap, hswap]
    exact Spec.McEliece.mcelieceBenesSwapStep_involution a64.toBitVec b64.toBitVec cond64.toBitVec hc64
  have hpair : ∀ x y : UInt16, Spec.GoModel.McEliece.mcelieceBenesSwapPair x y cond8 =
      (if (cond8 &&& 1) == 1 then (y, x) else (x, y)) := by
    intro x y
    unfold Spec.GoModel.McEliece.mcelieceBenesSwapPair
    dsimp only
    have hcvLe : BitVec.ule (u8ToU64 (cond8 &&& 1)).toBitVec 1#64 = true := by
      rw [u8ToU64_toBitVec, UInt8.toBitVec_and]; change BitVec.ule ((cond8.toBitVec &&& 1#8).zeroExtend 64) 1#64 = true; bv_decide
    have h1 : (u64ToU16 (Spec.GoModel.Kernels.McElieceBenesSwapStep (u16ToU64 x) (u16ToU64 y) (u8ToU64 (cond8 &&& 1)) &&& 65535)).toBitVec =
        (if (cond8 &&& 1) == 1 then y else x).toBitVec := by
      rw [u64ToU16_toBitVec, UInt64.toBitVec_and, hswap,
        Spec.McEliece.mcelieceBenesSwapStep_spec _ _ _ hcvLe]
      by_cases hc : (cond8 &&& 1) = 1
      · have hb : ((cond8 &&& 1) == 1) = true := beq_iff_eq.mpr hc
        have hbv : ((u8ToU64 (cond8 &&& 1)).toBitVec == 1#64) = true := by rw [hc]; decide
        rw [hb, hbv]; simp only [↓reduceIte, u16ToU64_toBitVec]
        change ((y.toBitVec.zeroExtend 64 &&& 65535#64).truncate 16) = y.toBitVec; bv_decide
      · have hb : ((cond8 &&& 1) == 1) = false := beq_false_of_ne hc
        have hbv : ((u8ToU64 (cond8 &&& 1)).toBitVec == 1#64) = false := by
          apply beq_false_of_ne
          intro heq
          apply hc
          apply UInt8.toBitVec_inj.mp
          rw [u8ToU64_toBitVec] at heq
          change (cond8 &&& 1).toBitVec = 1#8; bv_decide
        rw [hb, hbv]; simp only [Bool.false_eq_true, ↓reduceIte, u16ToU64_toBitVec]
        change ((x.toBitVec.zeroExtend 64 &&& 65535#64).truncate 16) = x.toBitVec; bv_decide
    have h2 : (u64ToU16 (Spec.GoModel.Kernels.McElieceBenesSwapStep (u16ToU64 y) (u16ToU64 x) (u8ToU64 (cond8 &&& 1)) &&& 65535)).toBitVec =
        (if (cond8 &&& 1) == 1 then x else y).toBitVec := by
      rw [u64ToU16_toBitVec, UInt64.toBitVec_and, hswap,
        Spec.McEliece.mcelieceBenesSwapStep_spec _ _ _ hcvLe]
      by_cases hc : (cond8 &&& 1) = 1
      · have hb : ((cond8 &&& 1) == 1) = true := beq_iff_eq.mpr hc
        have hbv : ((u8ToU64 (cond8 &&& 1)).toBitVec == 1#64) = true := by rw [hc]; decide
        rw [hb, hbv]; simp only [↓reduceIte, u16ToU64_toBitVec]
        change ((x.toBitVec.zeroExtend 64 &&& 65535#64).truncate 16) = x.toBitVec; bv_decide
      · have hb : ((cond8 &&& 1) == 1) = false := beq_false_of_ne hc
        have hbv : ((u8ToU64 (cond8 &&& 1)).toBitVec == 1#64) = false := by
          apply beq_false_of_ne
          intro heq
          apply hc
          apply UInt8.toBitVec_inj.mp
          rw [u8ToU64_toBitVec] at heq
          change (cond8 &&& 1).toBitVec = 1#8; bv_decide
        rw [hb, hbv]; simp only [Bool.false_eq_true, ↓reduceIte, u16ToU64_toBitVec]
        change ((y.toBitVec.zeroExtend 64 &&& 65535#64).truncate 16) = y.toBitVec; bv_decide
    cases hb : ((cond8 &&& 1) == 1)
    · rw [hb] at h1 h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact Prod.ext (UInt16.toBitVec_inj.mp h1) (UInt16.toBitVec_inj.mp h2)
    · rw [hb] at h1 h2; simp only [↓reduceIte] at h1 h2 ⊢
      exact Prod.ext (UInt16.toBitVec_inj.mp h1) (UInt16.toBitVec_inj.mp h2)
  have hpairInv : (let p1 := Spec.GoModel.McEliece.mcelieceBenesSwapPair a16 b16 cond8
      Spec.GoModel.McEliece.mcelieceBenesSwapPair p1.1 p1.2 cond8 = (a16, b16)) := by
    dsimp only
    rw [hpair a16 b16]
    cases hb : ((cond8 &&& 1) == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hpair, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]; rw [hpair, hb]; simp only [↓reduceIte]
  have hbmMask : (Spec.GoModel.Kernels.McElieceBMSelectMask (u16ToU32 d16) (2 * lVal) step).toBitVec =
      Spec.McEliece.mcelieceBMSelectMask (u16ToU32 d16).toBitVec (2 * lVal).toBitVec step.toBitVec := by
    unfold Spec.GoModel.Kernels.McElieceBMSelectMask Spec.McEliece.mcelieceBMSelectMask
    dsimp only
    simp only [u32_sub_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_xor, UInt32.toBitVec_or,
      shrU32_toBitVec _ 31 (by decide)]
    rfl
  have hbmUpd : Spec.GoModel.McEliece.mcelieceBMUpdateStep d16 bSc16 lVal step =
      (if (u16ToU32 d16).toBitVec != 0#32 && BitVec.ule (2 * lVal).toBitVec step.toBitVec then
        (65535, step + 1 - lVal, d16)
      else
        (0, lVal, bSc16)) := by
    unfold Spec.GoModel.McEliece.mcelieceBMUpdateStep
    dsimp only
    have hsp := Spec.McEliece.mcelieceBMSelectMask_spec (u16ToU32 d16).toBitVec (2 * lVal).toBitVec step.toBitVec hl hs
    rw [← hbmMask] at hsp
    cases hcond : ((u16ToU32 d16).toBitVec != 0#32 && BitVec.ule (2 * lVal).toBitVec step.toBitVec)
    · rw [hcond] at hsp
      simp only [Bool.false_eq_true, ↓reduceIte] at hsp ⊢
      have hm0 : Spec.GoModel.Kernels.McElieceBMSelectMask (u16ToU32 d16) (2 * lVal) step = 0 :=
        UInt32.toBitVec_inj.mp hsp
      rw [hm0]
      have c1 : u32ToU16 ((0 : UInt32) &&& 65535) = 0 := by decide
      have c2 : (((step + 1 - lVal) &&& 0) ||| (lVal &&& bitNotU32 0)) = lVal := by
        apply UInt32.toBitVec_inj.mp
        simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, bitNotU32_toBitVec, u32_zero_toBitVec]
        bv_decide
      have c3 : ((d16 &&& 0) ||| (bSc16 &&& bitNotU16 0)) = bSc16 := by
        apply UInt16.toBitVec_inj.mp
        simp only [UInt16.toBitVec_or, UInt16.toBitVec_and, bitNotU16_toBitVec, u16_zero_toBitVec]
        bv_decide
      rw [c1, c2, c3]
    · rw [hcond] at hsp
      simp only [↓reduceIte] at hsp ⊢
      have hm1 : Spec.GoModel.Kernels.McElieceBMSelectMask (u16ToU32 d16) (2 * lVal) step = 0xFFFFFFFF :=
        UInt32.toBitVec_inj.mp hsp
      rw [hm1]
      have c1 : u32ToU16 ((0xFFFFFFFF : UInt32) &&& 65535) = 65535 := by decide
      have c2 : (((step + 1 - lVal) &&& 0xFFFFFFFF) ||| (lVal &&& bitNotU32 0xFFFFFFFF)) = step + 1 - lVal := by
        apply UInt32.toBitVec_inj.mp
        simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, bitNotU32_toBitVec]
        change (((step + 1 - lVal).toBitVec &&& 0xFFFFFFFF#32) ||| (lVal.toBitVec &&& ~~~0xFFFFFFFF#32)) =
          (step + 1 - lVal).toBitVec
        bv_decide
      have c3 : ((d16 &&& 65535) ||| (bSc16 &&& bitNotU16 65535)) = d16 := by
        apply UInt16.toBitVec_inj.mp
        simp only [UInt16.toBitVec_or, UInt16.toBitVec_and, bitNotU16_toBitVec]
        change ((d16.toBitVec &&& 65535#16) ||| (bSc16.toBitVec &&& ~~~65535#16)) = d16.toBitVec
        bv_decide
      rw [c1, c2, c3]
  refine ⟨hswap a64 b64 cond64, hinv64, hpair a16 b16, hpairInv, hbmMask, hbmUpd, ?_⟩
  intro hm hlay0 hlayHi harr hcb
  unfold Spec.GoModel.McEliece.computeMcElieceBenesLayerStepCore Spec.GoModel.McEliece.computeMcElieceBenesPlanCore
  dsimp only
  have hi32 : ∀ x : Int, 0 ≤ x → x ≤ 200000 → (i32 x).toInt = x := by
    intro x hx1 hx2
    change (BitVec.ofInt 32 x).toInt = x
    rw [BitVec.toInt_ofInt]
    unfold Int.bmod
    have hp32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
    have hmod : x % (2 ^ 32 : Nat) = x := Int.emod_eq_of_lt hx1 (by omega)
    rw [hmod]; dsimp only; rw [if_pos (by omega)]
  rcases hm with rfl | rfl
  · have ha12 : (2 ^ (12 : Int).toNat : Int) = 4096 := by decide
    have hc12 : ((2 * (12 : Int) - 1) * 2 ^ ((12 : Int).toNat - 1)) / 8 = 5888 := by decide
    rw [ha12] at harr
    rw [hc12] at hcb
    rw [if_pos (show ((12 : Int) == 12) = true from rfl)]
    dsimp only
    have hg : ((((!true || decide (layer < 0)) || decide (i32ToInt 23 ≤ layer)) ||
        decide (arrLen < i32ToInt 4096)) || decide (cbitsLen < i32ToInt 5888)) = false := by
      have c23 : i32ToInt (23 : Int32) = 23 := by decide
      have c4096 : i32ToInt (4096 : Int32) = 4096 := by decide
      have c5888 : i32ToInt (5888 : Int32) = 5888 := by decide
      rw [c23, c4096, c5888, decide_eq_false (by omega), decide_eq_false (by omega),
        decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    rw [hg, if_neg (by decide)]
    let stage := if 12 ≤ layer then 22 - layer else layer
    have hstEq : (if decide ((12 : Int) ≤ layer) = true then 2 * 12 - 2 - layer else layer) = stage := by
      by_cases h12 : 12 ≤ layer
      · rw [decide_eq_true h12, if_pos rfl]; dsimp only [stage]; rw [if_pos h12]; omega
      · rw [decide_eq_false h12, if_neg (by decide)]; dsimp only [stage]; rw [if_neg h12]
    have hstBd : 0 ≤ stage ∧ stage ≤ 11 := by
      dsimp only [stage]; split <;> omega
    have hstCast : (stage.toNat : Int) = stage := by omega
    have h2st : (2 ^ stage.toNat : Nat) ≤ 2048 := by
      have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show stage.toNat ≤ 11 by omega)
      exact Nat.le_trans hle (by decide)
    have c2048 : i32ToInt (2048 : Int32) = 2048 := by decide
    have hst2048 : 0 ≤ layer * 2048 ∧ layer * 2048 ≤ 200000 := by omega
    have hp2Bd : 0 ≤ ((2 ^ stage.toNat : Nat) : Int) ∧ ((2 ^ stage.toNat : Nat) : Int) ≤ 200000 :=
      ⟨Int.ofNat_nonneg _, by omega⟩
    rw [hstEq, ← hstCast, pow2_forRange stage.toNat, c2048, hstCast]
    have heq2 : (if 12 ≤ layer then 2 * 12 - 2 - layer else layer) = stage := by
      dsimp only [stage]; split <;> omega
    dsimp only
    rw [heq2, hi32 stage hstBd.1 (by omega), hi32 _ hp2Bd.1 hp2Bd.2, hi32 _ hst2048.1 hst2048.2]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have ha13 : (2 ^ (13 : Int).toNat : Int) = 8192 := by decide
    have hc13 : ((2 * (13 : Int) - 1) * 2 ^ ((13 : Int).toNat - 1)) / 8 = 12800 := by decide
    rw [ha13] at harr
    rw [hc13] at hcb
    rw [if_neg (show ((13 : Int) == 12) ≠ true from by decide),
      if_pos (show ((13 : Int) == 13) = true from rfl)]
    dsimp only
    have hg : ((((!true || decide (layer < 0)) || decide (i32ToInt 25 ≤ layer)) ||
        decide (arrLen < i32ToInt 8192)) || decide (cbitsLen < i32ToInt 12800)) = false := by
      have c25 : i32ToInt (25 : Int32) = 25 := by decide
      have c8192 : i32ToInt (8192 : Int32) = 8192 := by decide
      have c12800 : i32ToInt (12800 : Int32) = 12800 := by decide
      rw [c25, c8192, c12800, decide_eq_false (by omega), decide_eq_false (by omega),
        decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    rw [hg, if_neg (by decide)]
    let stage := if 13 ≤ layer then 24 - layer else layer
    have hstEq : (if decide ((13 : Int) ≤ layer) = true then 2 * 13 - 2 - layer else layer) = stage := by
      by_cases h13 : 13 ≤ layer
      · rw [decide_eq_true h13, if_pos rfl]; dsimp only [stage]; rw [if_pos h13]; omega
      · rw [decide_eq_false h13, if_neg (by decide)]; dsimp only [stage]; rw [if_neg h13]
    have hstBd : 0 ≤ stage ∧ stage ≤ 12 := by
      dsimp only [stage]; split <;> omega
    have hstCast : (stage.toNat : Int) = stage := by omega
    have h2st : (2 ^ stage.toNat : Nat) ≤ 4096 := by
      have hle := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show stage.toNat ≤ 12 by omega)
      exact Nat.le_trans hle (by decide)
    have c4096 : i32ToInt (4096 : Int32) = 4096 := by decide
    have hst4096 : 0 ≤ layer * 4096 ∧ layer * 4096 ≤ 200000 := by omega
    have hp2Bd : 0 ≤ ((2 ^ stage.toNat : Nat) : Int) ∧ ((2 ^ stage.toNat : Nat) : Int) ≤ 200000 :=
      ⟨Int.ofNat_nonneg _, by omega⟩
    rw [hstEq, ← hstCast, pow2_forRange stage.toNat, c4096, hstCast]
    have heq2 : (if 13 ≤ layer then 2 * 13 - 2 - layer else layer) = stage := by
      dsimp only [stage]; split <;> omega
    dsimp only
    rw [heq2, hi32 stage hstBd.1 (by omega), hi32 _ hp2Bd.1 hp2Bd.2, hi32 _ hst4096.1 hst4096.2]
    exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms Spec.Refinement.Conservative.mceliece_benes_and_bm_refines

private def bitRevBV (v : BitVec 16) : Nat → BitVec 16
  | 0 => 0#16
  | k + 1 => (bitRevBV v k <<< 1) ||| ((v >>> k) &&& 1#16)

private theorem bitReverseM_eq_bv (v : UInt16) :
    ∀ k : Nat, k ≤ 15 →
      (forRange (0 : Int) (k : Int) (0 : UInt16) (fun i r =>
        shlU16 r 1 ||| (shrU16 v (u8 (i64ToInt (i64 i &&& i64 15))).toNat &&& 1))).toBitVec =
      bitRevBV v.toBitVec k := by
  intro k hk
  induction k with
  | zero =>
    rw [forRange_zero_nat]
    rfl
  | succ k ih =>
    rw [forRange_succ_nat]
    have hkSh : (u8 (i64ToInt (i64 (k : Int) &&& i64 15))).toNat = k := by
      have h15 : k < 15 := by omega
      match k, h15 with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
      | 5, _ => decide | 6, _ => decide | 7, _ => decide | 8, _ => decide | 9, _ => decide
      | 10, _ => decide | 11, _ => decide | 12, _ => decide | 13, _ => decide | 14, _ => decide
    rw [hkSh, UInt16.toBitVec_or, shlU16_toBitVec _ 1 (by decide), UInt16.toBitVec_and,
      shrU16_toBitVec _ k (by omega), ih (by omega)]
    rfl

private theorem verifySyndrome_loop (s0 s1 : GoSlice UInt16) (init : UInt32) :
    ∀ k : Nat,
      (forRange (0 : Int) (k : Int) init (fun j diff => diff ||| u16ToU32 (sGet s0 j ^^^ sGet s1 j)) = 0) ↔
      (init = 0 ∧ ∀ j : Nat, j < k → sGet s0 (j : Int) = sGet s1 (j : Int)) := by
  intro k
  induction k with
  | zero =>
    rw [forRange_zero_nat]
    exact ⟨fun h => ⟨h, fun _ hj => by omega⟩, fun h => h.1⟩
  | succ k ih =>
    rw [forRange_succ_nat]
    have hor0 : ∀ x y : UInt32, (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
      intro x y
      constructor
      · intro h
        have hbv : x.toBitVec ||| y.toBitVec = 0#32 := congrArg UInt32.toBitVec h
        have hx : x.toBitVec = 0#32 := by bv_decide
        have hy : y.toBitVec = 0#32 := by bv_decide
        exact ⟨UInt32.toBitVec_inj.mp hx, UInt32.toBitVec_inj.mp hy⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hu0 : ∀ x y : UInt16, u16ToU32 (x ^^^ y) = 0 ↔ x = y := by
      intro x y
      constructor
      · intro h
        apply UInt16.toBitVec_inj.mp
        have hbv : (x.toBitVec ^^^ y.toBitVec).zeroExtend 32 = 0#32 := by
          rw [← UInt16.toBitVec_xor, ← u16ToU32_toBitVec]; exact congrArg UInt32.toBitVec h
        bv_decide
      · rintro rfl
        apply UInt32.toBitVec_inj.mp
        rw [u16ToU32_toBitVec, UInt16.toBitVec_xor]
        change (x.toBitVec ^^^ x.toBitVec).zeroExtend 32 = 0#32
        bv_decide
    constructor
    · intro h
      have ⟨ha, hb⟩ := (hor0 _ _).mp h
      have ⟨hinit, hall⟩ := ih.mp ha
      refine ⟨hinit, fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact (hu0 _ _).mp hb
      · exact hall j (by omega)
    · rintro ⟨hinit, hall⟩
      apply (hor0 _ _).mpr
      exact ⟨ih.mpr ⟨hinit, fun j hj => hall j (by omega)⟩, (hu0 _ _).mpr (hall k (by omega))⟩

theorem mceliece_bitReverseM_minmax_and_syndrome_refines
    (v : UInt16) (a b : UInt64)
    (p : Spec.GoModel.McEliece.Parameters) (synds : Array (GoSlice UInt16))
    (ct : GoSlice UInt8) (wt : UInt32)
    (ht : 0 ≤ p.t ∧ p.t < 65536) (hmt : 0 ≤ p.mt) (hctb : 0 < p.ctBytes ∧ p.ctBytes ≤ sLen ct)
    (hs0 : 0 ≤ sLen (getArr synds 0)) (hs1 : 0 ≤ sLen (getArr synds 1)) :
    BitVec.ult (Spec.GoModel.McEliece.bitReverseM v 12).toBitVec 4096#16 = true ∧
    Spec.GoModel.McEliece.bitReverseM (Spec.GoModel.McEliece.bitReverseM v 12) 12 = (v &&& 4095) ∧
    BitVec.ult (Spec.GoModel.McEliece.bitReverseM v 13).toBitVec 8192#16 = true ∧
    Spec.GoModel.McEliece.bitReverseM (Spec.GoModel.McEliece.bitReverseM v 13) 13 = (v &&& 8191) ∧
    BitVec.ult (Spec.McEliece.mcelieceGFMul12 (Spec.GoModel.McEliece.bitReverseM v 12).toBitVec 1#16) 4096#16 = true ∧
    Spec.GoModel.McEliece.minmaxU64 a b = (if a ≤ b then (a, b) else (b, a)) ∧
    (Spec.GoModel.McEliece.verifyDecodedSyndrome p synds ct wt = 1 ↔
      wt.toNat = p.t.toNat ∧
      (p.mt % 8 ≠ 0 →
        (sGet ct (p.ctBytes - 1) &&& shlU8 255 (u8 (p.mt % 8)).toNat) = 0) ∧
      ∀ j : Nat, j < (if sLen (getArr synds 0) < sLen (getArr synds 1)
          then sLen (getArr synds 0) else sLen (getArr synds 1)).toNat →
        sGet (getArr synds 0) (j : Int) = sGet (getArr synds 1) (j : Int)) := by
  have hbr12All : ∀ x : UInt16, (Spec.GoModel.McEliece.bitReverseM x 12).toBitVec = bitRevBV x.toBitVec 12 := by
    intro x; unfold Spec.GoModel.McEliece.bitReverseM; exact bitReverseM_eq_bv x 12 (by decide)
  have hbr13All : ∀ x : UInt16, (Spec.GoModel.McEliece.bitReverseM x 13).toBitVec = bitRevBV x.toBitVec 13 := by
    intro x; unfold Spec.GoModel.McEliece.bitReverseM; exact bitReverseM_eq_bv x 13 (by decide)
  have hlt12 : BitVec.ult (Spec.GoModel.McEliece.bitReverseM v 12).toBitVec 4096#16 = true := by
    rw [hbr12All]; simp only [bitRevBV]; bv_decide
  have hinv12 : Spec.GoModel.McEliece.bitReverseM (Spec.GoModel.McEliece.bitReverseM v 12) 12 = (v &&& 4095) := by
    apply UInt16.toBitVec_inj.mp
    rw [hbr12All, hbr12All, UInt16.toBitVec_and]
    change bitRevBV (bitRevBV v.toBitVec 12) 12 = v.toBitVec &&& 4095#16
    have hts : ∀ w : BitVec 16, w = bitRevBV v.toBitVec 12 → bitRevBV w 12 = v.toBitVec &&& 4095#16 := by
      intro w hw; simp only [bitRevBV] at hw ⊢; bv_decide
    exact hts _ rfl
  have hlt13 : BitVec.ult (Spec.GoModel.McEliece.bitReverseM v 13).toBitVec 8192#16 = true := by
    rw [hbr13All]; simp only [bitRevBV]; bv_decide
  have hinv13 : Spec.GoModel.McEliece.bitReverseM (Spec.GoModel.McEliece.bitReverseM v 13) 13 = (v &&& 8191) := by
    apply UInt16.toBitVec_inj.mp
    rw [hbr13All, hbr13All, UInt16.toBitVec_and]
    change bitRevBV (bitRevBV v.toBitVec 13) 13 = v.toBitVec &&& 8191#16
    have hts : ∀ w : BitVec 16, w = bitRevBV v.toBitVec 13 → bitRevBV w 13 = v.toBitVec &&& 8191#16 := by
      intro w hw; simp only [bitRevBV] at hw ⊢; bv_decide
    exact hts _ rfl
  have hgfBd : BitVec.ult (Spec.McEliece.mcelieceGFMul12 (Spec.GoModel.McEliece.bitReverseM v 12).toBitVec 1#16) 4096#16 = true :=
    Spec.McEliece.mcelieceGFMul12_bound _ _ hlt12
  have hmm : Spec.GoModel.McEliece.minmaxU64 a b = (if a ≤ b then (a, b) else (b, a)) := by
    unfold Spec.GoModel.McEliece.minmaxU64
    dsimp only
    by_cases hle : a ≤ b
    · rw [if_pos hle]
      have hbv : BitVec.ule a.toBitVec b.toBitVec = true := by
        simp only [BitVec.ule, decide_eq_true_eq]; exact hle
      have h1 : (a ^^^ ((a ^^^ b) &&& (0 - shrU64 ((bitNotU64 b &&& a) ||| (bitNotU64 (b ^^^ a) &&& (b - a))) 63))).toBitVec = a.toBitVec := by
        simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or, u64_sub_toBitVec,
          bitNotU64_toBitVec, shrU64_toBitVec _ 63 (by decide), u64_zero_toBitVec]
        bv_decide
      have h2 : (b ^^^ ((a ^^^ b) &&& (0 - shrU64 ((bitNotU64 b &&& a) ||| (bitNotU64 (b ^^^ a) &&& (b - a))) 63))).toBitVec = b.toBitVec := by
        simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or, u64_sub_toBitVec,
          bitNotU64_toBitVec, shrU64_toBitVec _ 63 (by decide), u64_zero_toBitVec]
        bv_decide
      exact Prod.ext (UInt64.toBitVec_inj.mp h1) (UInt64.toBitVec_inj.mp h2)
    · rw [if_neg hle]
      have hbv : BitVec.ult b.toBitVec a.toBitVec = true := by
        simp only [BitVec.ult, decide_eq_true_eq]; exact Nat.lt_of_not_ge hle
      have h1 : (a ^^^ ((a ^^^ b) &&& (0 - shrU64 ((bitNotU64 b &&& a) ||| (bitNotU64 (b ^^^ a) &&& (b - a))) 63))).toBitVec = b.toBitVec := by
        simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or, u64_sub_toBitVec,
          bitNotU64_toBitVec, shrU64_toBitVec _ 63 (by decide), u64_zero_toBitVec]
        bv_decide
      have h2 : (b ^^^ ((a ^^^ b) &&& (0 - shrU64 ((bitNotU64 b &&& a) ||| (bitNotU64 (b ^^^ a) &&& (b - a))) 63))).toBitVec = a.toBitVec := by
        simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or, u64_sub_toBitVec,
          bitNotU64_toBitVec, shrU64_toBitVec _ 63 (by decide), u64_zero_toBitVec]
        bv_decide
      exact Prod.ext (UInt64.toBitVec_inj.mp h1) (UInt64.toBitVec_inj.mp h2)
  have hsyn : Spec.GoModel.McEliece.verifyDecodedSyndrome p synds ct wt = 1 ↔
      wt.toNat = p.t.toNat ∧
      (p.mt % 8 ≠ 0 →
        (sGet ct (p.ctBytes - 1) &&& shlU8 255 (u8 (p.mt % 8)).toNat) = 0) ∧
      ∀ j : Nat, j < (if sLen (getArr synds 0) < sLen (getArr synds 1)
          then sLen (getArr synds 0) else sLen (getArr synds 1)).toNat →
        sGet (getArr synds 0) (j : Int) = sGet (getArr synds 1) (j : Int) := by
    unfold Spec.GoModel.McEliece.verifyDecodedSyndrome
    dsimp only
    rw [subtle_isNonZeroU32_eq]
    have hremEq : i64ToInt (i64 p.mt &&& i64 7) = p.mt % 8 := by
      have hbvMod : ∀ x : BitVec 64, (x &&& 7#64) = x % 8#64 := by intro x; bv_decide
      have hlt8 : ((BitVec.ofInt 64 p.mt) &&& 7#64).toNat = (p.mt % 8).toNat := by
        rw [hbvMod, BitVec.toNat_umod, BitVec.toNat_ofInt]
        have h8nat : (8#64 : BitVec 64).toNat = 8 := rfl
        rw [h8nat]
        cases hpm : p.mt with
        | ofNat m =>
          change (m % 2 ^ 64) % 8 = m % 8
          have h8 : (2 ^ 64 : Nat) = (2 ^ 61) * 8 := by decide
          rw [h8, Nat.mod_mul_left_mod]
        | negSucc _ => rw [hpm] at hmt; omega
      change ((BitVec.ofInt 64 p.mt) &&& 7#64).toInt = p.mt % 8
      rw [BitVec.toInt_eq_toNat_cond]
      have hbound : ((BitVec.ofInt 64 p.mt) &&& 7#64).toNat < 8 := by rw [hlt8]; omega
      rw [if_pos (by omega), hlt8]
      omega
    have htEq : (u32 (i64ToInt (i64 p.t &&& i64 65535))).toNat = p.t.toNat := by
      have hbvMod : ∀ x : BitVec 64, (x &&& 65535#64) = x % 65536#64 := by intro x; bv_decide
      have hnat : (BitVec.ofInt 64 p.t &&& 65535#64).toNat = p.t.toNat := by
        rw [hbvMod, BitVec.toNat_umod, BitVec.toNat_ofInt]
        have h6 : (65536#64 : BitVec 64).toNat = 65536 := rfl
        rw [h6]
        cases hpt : p.t with
        | ofNat m =>
          have hm : m < 65536 := by
            have hlt := ht.2
            rw [hpt] at hlt
            exact Int.ofNat_lt.mp hlt
          have h16 : (2 ^ 64 : Nat) = (2 ^ 48) * 65536 := by decide
          change (m % 2 ^ 64) % 65536 = m
          rw [h16, Nat.mod_mul_left_mod, Nat.mod_eq_of_lt hm]
        | negSucc _ => rw [hpt] at ht; omega
      have hint : i64ToInt (i64 p.t &&& i64 65535) = p.t := by
        change (BitVec.ofInt 64 p.t &&& 65535#64).toInt = p.t
        rw [BitVec.toInt_eq_toNat_cond, if_pos (by rw [hnat]; omega), hnat]
        omega
      rw [hint]
      change (BitVec.ofInt 32 p.t).toNat = p.t.toNat
      rw [BitVec.toNat_ofInt]
      have hp32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
      rw [Int.emod_eq_of_lt ht.1 (by omega)]
    rw [hremEq]
    let nMin := if decide (sLen (getArr synds 0) < sLen (getArr synds 1)) = true
        then sLen (getArr synds 0) else sLen (getArr synds 1)
    have hnBounds : 0 ≤ nMin ∧ nMin ≤ sLen (getArr synds 0) ∧ nMin ≤ sLen (getArr synds 1) := by
      dsimp only [nMin]
      by_cases hlt : sLen (getArr synds 0) < sLen (getArr synds 1)
      · rw [decide_eq_true hlt, if_pos rfl]; omega
      · rw [decide_eq_false hlt, if_neg (by decide)]; omega
    have hn0 : 0 ≤ nMin := hnBounds.1
    have hnLe0 : nMin ≤ sLen (getArr synds 0) := hnBounds.2.1
    have hnLe1 : nMin ≤ sLen (getArr synds 1) := hnBounds.2.2
    have hsl0 : sLen (subSlice (getArr synds 0) 0 nMin) = nMin := by
      have h := sLen_subSlice (getArr synds 0) 0 nMin (by omega) hn0
      omega
    have hgetSub : ∀ (s : GoSlice UInt16) (j : Nat), nMin ≤ sLen s → j < nMin.toNat →
        sGet (subSlice s 0 nMin) (j : Int) = sGet s (j : Int) := by
      intro s j hle hj
      have hle' : nMin ≤ (s.len : Int) := hle
      unfold subSlice sGet
      dsimp only
      have hj0 : ¬ ((j : Int) < 0) := by omega
      have hjs : j < s.len := by omega
      simp only [Int.toNat_ofNat, Int.toNat_zero, Nat.sub_zero, Nat.add_zero]
      rw [if_neg hj0, if_pos hj, if_neg hj0, if_pos hjs]
    rw [hsl0]
    let initDiff := if ((p.mt % 8 != 0) && decide (0 < p.ctBytes) && decide (p.ctBytes ≤ sLen ct)) = true then
        (0 ||| (wt ^^^ u32 (i64ToInt (i64 p.t &&& i64 65535)))) |||
          u8ToU32 (sGet ct (p.ctBytes - 1) &&& shlU8 255 (u8 (p.mt % 8)).toNat)
      else 0 ||| (wt ^^^ u32 (i64ToInt (i64 p.t &&& i64 65535)))
    have hloop := verifySyndrome_loop (subSlice (getArr synds 0) 0 nMin) (subSlice (getArr synds 1) 0 nMin) initDiff nMin.toNat
    have hncast : (nMin.toNat : Int) = nMin := by omega
    rw [hncast] at hloop
    have hinitIff : initDiff = 0 ↔
        wt.toNat = p.t.toNat ∧
        (p.mt % 8 ≠ 0 → (sGet ct (p.ctBytes - 1) &&& shlU8 255 (u8 (p.mt % 8)).toNat) = 0) := by
      dsimp only [initDiff]
      have hctG : (decide (0 < p.ctBytes) && decide (p.ctBytes ≤ sLen ct)) = true := by
        rw [decide_eq_true hctb.1, decide_eq_true hctb.2]; rfl
      have hor0 : ∀ x y : UInt32, (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
        intro x y; constructor
        · intro h
          have hbv : x.toBitVec ||| y.toBitVec = 0#32 := congrArg UInt32.toBitVec h
          have hx : x.toBitVec = 0#32 := by bv_decide
          have hy : y.toBitVec = 0#32 := by bv_decide
          exact ⟨UInt32.toBitVec_inj.mp hx, UInt32.toBitVec_inj.mp hy⟩
        · rintro ⟨rfl, rfl⟩; rfl
      have h0or : ∀ x : UInt32, (0 ||| x) = x := by
        intro x; apply UInt32.toBitVec_inj.mp; rw [UInt32.toBitVec_or, u32_zero_toBitVec]; bv_decide
      have hwtEq : (wt ^^^ u32 (i64ToInt (i64 p.t &&& i64 65535))) = 0 ↔ wt.toNat = p.t.toNat := by
        constructor
        · intro h
          have hbv : wt.toBitVec ^^^ (u32 (i64ToInt (i64 p.t &&& i64 65535))).toBitVec = 0#32 := congrArg UInt32.toBitVec h
          have heq : wt.toBitVec = (u32 (i64ToInt (i64 p.t &&& i64 65535))).toBitVec := by bv_decide
          have hnat := congrArg BitVec.toNat heq
          rw [← htEq]; exact hnat
        · intro hnat
          apply UInt32.toBitVec_inj.mp
          rw [UInt32.toBitVec_xor]
          have heq : wt.toBitVec = (u32 (i64ToInt (i64 p.t &&& i64 65535))).toBitVec :=
            BitVec.eq_of_toNat_eq (by change wt.toNat = (u32 (i64ToInt (i64 p.t &&& i64 65535))).toNat; rw [htEq]; exact hnat)
          rw [heq]; change _ ^^^ _ = 0#32; bv_decide
      have hu80 : ∀ x : UInt8, u8ToU32 x = 0 ↔ x = 0 := by
        intro x; constructor
        · intro h; apply UInt8.toBitVec_inj.mp
          have hbv : x.toBitVec.zeroExtend 32 = 0#32 := by rw [← u8ToU32_toBitVec]; exact congrArg UInt32.toBitVec h
          change x.toBitVec = 0#8; bv_decide
        · rintro rfl; rfl
      by_cases hrm : p.mt % 8 = 0
      · have hb : ((p.mt % 8 != 0) && decide (0 < p.ctBytes) && decide (p.ctBytes ≤ sLen ct)) = false := by
          rw [hrm]; rfl
        rw [hb, if_neg (by decide), h0or, hwtEq]
        exact ⟨fun h => ⟨h, fun hc => absurd hrm hc⟩, fun h => h.1⟩
      · have hb : ((p.mt % 8 != 0) && decide (0 < p.ctBytes) && decide (p.ctBytes ≤ sLen ct)) = true := by
          rw [bne_iff_ne.mpr hrm, Bool.true_and, decide_eq_true hctb.1, decide_eq_true hctb.2]; rfl
        rw [hb, if_pos rfl, h0or, hor0, hwtEq, hu80]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 hrm⟩⟩
    have hnEq : (if sLen (getArr synds 0) < sLen (getArr synds 1)
        then sLen (getArr synds 0) else sLen (getArr synds 1)) = nMin := by
      dsimp only [nMin]
      by_cases hlt : sLen (getArr synds 0) < sLen (getArr synds 1)
      · rw [if_pos hlt, decide_eq_true hlt, if_pos rfl]
      · rw [if_neg hlt, decide_eq_false hlt, if_neg (by decide)]
    rw [hnEq]
    by_cases hz : forRange (0 : Int) nMin initDiff
        (fun j diff => diff ||| u16ToU32 (sGet (subSlice (getArr synds 0) 0 nMin) j ^^^ sGet (subSlice (getArr synds 1) 0 nMin) j)) = 0
    · rw [if_pos hz]
      have ⟨hi0, hall⟩ := hloop.mp hz
      have ⟨hwt0, hpad0⟩ := hinitIff.mp hi0
      refine ⟨fun _ => ⟨hwt0, hpad0, fun j hj => ?_⟩, fun _ => rfl⟩
      have hsub := hall j hj
      rw [hgetSub _ j hnLe0 hj, hgetSub _ j hnLe1 hj] at hsub
      exact hsub
    · rw [if_neg hz]
      refine ⟨fun hc => (by cases hc), fun ⟨hwt0, hpad0, hall⟩ => ?_⟩
      apply absurd _ hz
      apply hloop.mpr
      refine ⟨hinitIff.mpr ⟨hwt0, hpad0⟩, fun j hj => ?_⟩
      rw [hgetSub _ j hnLe0 hj, hgetSub _ j hnLe1 hj]
      exact hall j hj
  exact ⟨hlt12, hinv12, hlt13, hinv13, hgfBd, hmm, hsyn⟩

#print axioms Spec.Refinement.Conservative.mceliece_bitReverseM_minmax_and_syndrome_refines

/-- Semantic binding of all 10 Round-4 Classic McEliece parameter layouts, buffer sizes,
    masked GF(2^m) closure, and Berlekamp-Massey iteration-bound safety against `Spec.McEliece`.
    Note: Full-pass singular-matrix keygen retry uniformity is proved in `Spec/ProbabilisticCT.lean`
    (`mceliece_keygen_singular_retry_independent`), while `kem/mceliece/workspace.go` matrix
    elimination is not extracted into `Spec.GoModel.McEliece`. -/
theorem mceliece_paramLayout_and_sizes_refines (id : UInt8) (a b d : UInt16)
    (lVal step : UInt32) :
    (Spec.GoModel.McEliece.lookupMcElieceParamLayoutCore id).2 =
      Spec.GoModel.McEliece.validMcElieceParamIDCore id ∧
    (Spec.GoModel.McEliece.validMcElieceParamIDCore id = true →
      let (lay, ok) := Spec.GoModel.McEliece.lookupMcElieceParamLayoutCore id
      let (gfMask, gfT, gfOK) := Spec.GoModel.McEliece.validateMcElieceGFParamsCore id
      let (bmT, bmIters, bmOK) :=
        Spec.GoModel.McEliece.validateMcElieceBMBoundsCore id (u16ToInt lay.T + 1) (2 * u16ToInt lay.T)
      ok = true ∧
      (lay.M = 12 ∨ lay.M = 13) ∧
      lay.Q.toNat = 2 ^ lay.M.toNat ∧
      lay.MT.toNat = lay.M.toNat * lay.T.toNat ∧
      lay.K.toNat = lay.N.toNat - lay.MT.toNat ∧
      lay.PKBytes.toInt = (lay.MT.toNat : Int) * (lay.PKRowBytes.toNat : Int) ∧
      lay.SKBytes.toNat = 40 + 2 * lay.T.toNat + lay.CBitsBytes.toNat + lay.NBytes.toNat ∧
      (Spec.GoModel.McEliece.computeMcElieceSKLayoutCore id (u16ToInt lay.SKBytes)).2 = true ∧
      (Spec.GoModel.McEliece.computeMcElieceSKLayoutCore id (u16ToInt lay.SKBytes)).1.SEnd.toInt =
        u16ToInt lay.SKBytes ∧
      (Spec.GoModel.McEliece.computeMcElieceSyndromeLayoutCore id (u16ToInt lay.CTBytes)
        (i32ToInt lay.PKBytes) (u16ToInt lay.NBytes)).2 = true ∧
      bmOK = true ∧ bmT = u16ToInt lay.T ∧ bmIters = 2 * u16ToInt lay.T ∧
      (Spec.GoModel.McEliece.validateMcElieceEncapLensCore id 32 (u16ToInt lay.CTBytes)).2.2 = true ∧
      (Spec.GoModel.McEliece.validateMcElieceDecapLensCore id 32 (u16ToInt lay.CTBytes)).1 = true ∧
      (Spec.GoModel.McEliece.validateMcElieceDecapLensCore id 32 (u16ToInt lay.CTBytes)).2.1 = true ∧
      gfOK = true ∧ gfMask = lay.Q - 1 ∧ gfT = u16ToInt lay.T ∧
      (Spec.GoModel.McEliece.validateMcEliecePKLenCore id (i32ToInt lay.PKBytes)).2.2.2 = true ∧
      (Spec.GoModel.McEliece.validateMcElieceSupportBoundsCore id (u16ToInt lay.Q) (u16ToInt lay.CBitsBytes)).2.2 = true ∧
      (lay.SemiSys = true →
        (Spec.GoModel.McEliece.validateMcElieceSemiSysSplitCore id (u16ToInt lay.RowWords)
          (u16ToInt lay.MT * u16ToInt lay.RowWords)).2 = true) ∧
      (lay.M = 12 →
        (Spec.GoModel.McEliece.gfMul12 (a &&& gfMask) (b &&& gfMask)).toBitVec =
          Spec.McEliece.mcelieceGFMul12 (a &&& gfMask).toBitVec (b &&& gfMask).toBitVec ∧
        BitVec.ult (Spec.McEliece.mcelieceGFMul12 (a &&& gfMask).toBitVec (b &&& gfMask).toBitVec)
          lay.Q.toBitVec = true) ∧
      (lay.M = 13 →
        (Spec.GoModel.McEliece.gfMul13 (a &&& gfMask) (b &&& gfMask)).toBitVec =
          Spec.McEliece.mcelieceGFMul13 (a &&& gfMask).toBitVec (b &&& gfMask).toBitVec ∧
        BitVec.ult (Spec.McEliece.mcelieceGFMul13 (a &&& gfMask).toBitVec (b &&& gfMask).toBitVec)
          lay.Q.toBitVec = true) ∧
      ((lVal.toNat : Int) ≤ bmT → (step.toNat : Int) < bmIters →
        (Spec.GoModel.Kernels.McElieceBMSelectMask (u16ToU32 d) (2 * lVal) step).toBitVec =
          Spec.McEliece.mcelieceBMSelectMask (u16ToU32 d).toBitVec (2 * lVal).toBitVec step.toBitVec ∧
        Spec.McEliece.mcelieceBMSelectMask (u16ToU32 d).toBitVec (2 * lVal).toBitVec step.toBitVec =
          if (u16ToU32 d).toBitVec != 0#32 && BitVec.ule (2 * lVal).toBitVec step.toBitVec then
            0xFFFFFFFF#32
          else
            0#32)) := by
  have hvalidEq : (Spec.GoModel.McEliece.lookupMcElieceParamLayoutCore id).2 =
      Spec.GoModel.McEliece.validMcElieceParamIDCore id := by
    by_cases h1 : id.toNat ≤ 10
    · have h11 : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨
          id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨ id = 10 := by
        have hc : id.toNat = 0 ∨ id.toNat = 1 ∨ id.toNat = 2 ∨ id.toNat = 3 ∨ id.toNat = 4 ∨
            id.toNat = 5 ∨ id.toNat = 6 ∨ id.toNat = 7 ∨ id.toNat = 8 ∨ id.toNat = 9 ∨ id.toNat = 10 := by omega
        rcases hc with c | c | c | c | c | c | c | c | c | c | c
        · exact Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))
        · exact Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))
        · exact Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))))))))))
      rcases h11 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · unfold Spec.GoModel.McEliece.lookupMcElieceParamLayoutCore Spec.GoModel.McEliece.lookupMcElieceHighLayoutCore
        Spec.GoModel.McEliece.validMcElieceParamIDCore
      have hgt6 : decide (id ≤ 6) = false := decide_eq_false (by intro h; change id.toNat ≤ 6 at h; omega)
      have hgt10 : decide (id ≤ 10) = false := decide_eq_false (by intro h; change id.toNat ≤ 10 at h; omega)
      have b7 : (id == 7) = false := beq_false_of_ne (by intro h; rw [h] at h1; exact h1 (by decide))
      have b8 : (id == 8) = false := beq_false_of_ne (by intro h; rw [h] at h1; exact h1 (by decide))
      have b9 : (id == 9) = false := beq_false_of_ne (by intro h; rw [h] at h1; exact h1 (by decide))
      have b10 : (id == 10) = false := beq_false_of_ne (by intro h; rw [h] at h1; exact h1 (by decide))
      simp only [hgt6, hgt10, b7, b8, b9, b10, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hvalidEq, ?_⟩
  intro hv
  unfold Spec.GoModel.McEliece.validMcElieceParamIDCore at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have h10 : id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨ id = 10 := by
    have hn : 1 ≤ id.toNat ∧ id.toNat ≤ 10 := hv
    have hc : id.toNat = 1 ∨ id.toNat = 2 ∨ id.toNat = 3 ∨ id.toNat = 4 ∨ id.toNat = 5 ∨
        id.toNat = 6 ∨ id.toNat = 7 ∨ id.toNat = 8 ∨ id.toNat = 9 ∨ id.toNat = 10 := by omega
    rcases hc with c | c | c | c | c | c | c | c | c | c
    · exact Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))
    · exact Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))
    · exact Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq c))))))))))
  have hgf12 : (Spec.GoModel.McEliece.gfMul12 (a &&& 4095) (b &&& 4095)).toBitVec =
      Spec.McEliece.mcelieceGFMul12 (a &&& 4095).toBitVec (b &&& 4095).toBitVec ∧
      BitVec.ult (Spec.McEliece.mcelieceGFMul12 (a &&& 4095).toBitVec (b &&& 4095).toBitVec)
        (4096 : UInt16).toBitVec = true := by
    have ha12 : BitVec.ult (a &&& 4095).toBitVec (BitVec.ofNat 16 4096) = true := by
      rw [UInt16.toBitVec_and]; change BitVec.ult (a.toBitVec &&& 4095#16) 4096#16 = true; bv_decide
    exact ⟨by unfold Spec.GoModel.McEliece.gfMul12; exact kernels_mcGFMul12_bv _ _,
      Spec.McEliece.mcelieceGFMul12_bound _ _ ha12⟩
  have hgf13 : (Spec.GoModel.McEliece.gfMul13 (a &&& 8191) (b &&& 8191)).toBitVec =
      Spec.McEliece.mcelieceGFMul13 (a &&& 8191).toBitVec (b &&& 8191).toBitVec ∧
      BitVec.ult (Spec.McEliece.mcelieceGFMul13 (a &&& 8191).toBitVec (b &&& 8191).toBitVec)
        (8192 : UInt16).toBitVec = true := by
    have ha13 : BitVec.ult (a &&& 8191).toBitVec (BitVec.ofNat 16 8192) = true := by
      rw [UInt16.toBitVec_and]; change BitVec.ult (a.toBitVec &&& 8191#16) 8192#16 = true; bv_decide
    exact ⟨by unfold Spec.GoModel.McEliece.gfMul13; exact kernels_mcGFMul13_bv _ _,
      Spec.McEliece.mcelieceGFMul13_bound _ _ ha13⟩
  have hbm : ∀ bmT bmIters : Int, bmT ≤ 128 → bmIters ≤ 256 →
      (lVal.toNat : Int) ≤ bmT → (step.toNat : Int) < bmIters →
      (Spec.GoModel.Kernels.McElieceBMSelectMask (u16ToU32 d) (2 * lVal) step).toBitVec =
        Spec.McEliece.mcelieceBMSelectMask (u16ToU32 d).toBitVec (2 * lVal).toBitVec step.toBitVec ∧
      Spec.McEliece.mcelieceBMSelectMask (u16ToU32 d).toBitVec (2 * lVal).toBitVec step.toBitVec =
        if (u16ToU32 d).toBitVec != 0#32 && BitVec.ule (2 * lVal).toBitVec step.toBitVec then
          0xFFFFFFFF#32
        else
          0#32 := by
    intro bmT bmIters hT hI hl hs
    have hmaskEq : (Spec.GoModel.Kernels.McElieceBMSelectMask (u16ToU32 d) (2 * lVal) step).toBitVec =
        Spec.McEliece.mcelieceBMSelectMask (u16ToU32 d).toBitVec (2 * lVal).toBitVec step.toBitVec := by
      unfold Spec.GoModel.Kernels.McElieceBMSelectMask Spec.McEliece.mcelieceBMSelectMask
      dsimp only
      simp only [u32_sub_toBitVec, UInt32.toBitVec_and, UInt32.toBitVec_xor, UInt32.toBitVec_or,
        shrU32_toBitVec _ 31 (by decide)]
      rfl
    have hlBv : BitVec.ule (2 * lVal).toBitVec (BitVec.ofNat 32 65535) = true := by
      simp only [BitVec.ule, decide_eq_true_eq]
      change (2 * lVal).toNat ≤ 65535
      rw [UInt32.toNat_mul]
      have h2 : (2 : UInt32).toNat = 2 := rfl
      rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
    have hsBv : BitVec.ule step.toBitVec (BitVec.ofNat 32 65535) = true := by
      simp only [BitVec.ule, decide_eq_true_eq]
      change step.toNat ≤ 65535
      omega
    exact ⟨hmaskEq, Spec.McEliece.mcelieceBMSelectMask_spec _ _ _ hlBv hsBv⟩
  rcases h10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun _ => hgf12, fun hc => absurd hc (by decide), hbm 64 128 (by omega) (by omega)⟩
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun _ => hgf12, fun hc => absurd hc (by decide), hbm 64 128 (by omega) (by omega)⟩
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun hc => absurd hc (by decide), fun _ => hgf13, hbm 96 192 (by omega) (by omega)⟩
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun hc => absurd hc (by decide), fun _ => hgf13, hbm 96 192 (by omega) (by omega)⟩
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun hc => absurd hc (by decide), fun _ => hgf13, hbm 128 256 (by omega) (by omega)⟩
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun hc => absurd hc (by decide), fun _ => hgf13, hbm 128 256 (by omega) (by omega)⟩
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun hc => absurd hc (by decide), fun _ => hgf13, hbm 119 238 (by omega) (by omega)⟩
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun hc => absurd hc (by decide), fun _ => hgf13, hbm 119 238 (by omega) (by omega)⟩
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun hc => absurd hc (by decide), fun _ => hgf13, hbm 128 256 (by omega) (by omega)⟩
  · refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, fun hc => absurd hc (by decide), fun _ => hgf13, hbm 128 256 (by omega) (by omega)⟩

#print axioms Spec.Refinement.Conservative.mceliece_paramLayout_and_sizes_refines

-- =============================================================================
-- 5. StateCore Refinement (Spec.GoModel.StateCore <-> Spec.StatefulHBS)
-- =============================================================================

/-- Abstraction map from extracted GoModel `RangeState` to `Spec.StatefulHBS.RangeStateSpec`. -/
def stateCoreToSpec (st : Spec.GoModel.StateCore.RangeState) : Spec.StatefulHBS.RangeStateSpec :=
  { nextIndex := st.NextIndex.toNat,
    maxIndex := st.MaxIndex.toNat,
    leaseEpoch := st.LeaseEpoch.toNat,
    leaseLo := st.LeaseLo.toNat,
    leaseHi := st.LeaseHi.toNat,
    hasLease := st.HasLease,
    initialized := st.Initialized }

private theorem u64_add_toNat_no_overflow (a b : UInt64)
    (h : a.toNat + b.toNat < 18446744073709551616) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  change (a.toBitVec + b.toBitVec).toNat = a.toNat + b.toNat
  rw [BitVec.toNat_add, hp64]
  exact Nat.mod_eq_of_lt h

private theorem u64_sub_toNat_of_le (a b : UInt64) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have ha : a.toBitVec.toNat < 18446744073709551616 := by
    have hl := a.toBitVec.isLt; rw [hp64] at hl; exact hl
  have hb : b.toBitVec.toNat < 18446744073709551616 := by
    have hl := b.toBitVec.isLt; rw [hp64] at hl; exact hl
  have hle : b.toBitVec.toNat ≤ a.toBitVec.toNat := h
  change (a.toBitVec - b.toBitVec).toNat = a.toBitVec.toNat - b.toBitVec.toNat
  rw [BitVec.toNat_sub, hp64]
  omega

private theorem stateCore_leaseMatches_eq (st : Spec.GoModel.StateCore.RangeState)
    (reqLo reqHi : UInt64) :
    Spec.GoModel.StateCore.LeaseMatches st reqLo reqHi =
      Spec.StatefulHBS.leaseMatches (stateCoreToSpec st) reqLo.toNat reqHi.toNat := by
  unfold Spec.GoModel.StateCore.LeaseMatches Spec.StatefulHBS.leaseMatches stateCoreToSpec
  dsimp only
  have h1 : (st.LeaseLo == reqLo) = (st.LeaseLo.toNat == reqLo.toNat) := by
    by_cases h : st.LeaseLo = reqLo
    · subst h; simp only [beq_self_eq_true]
    · have hne : st.LeaseLo.toNat ≠ reqLo.toNat := fun he =>
        h (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq he))
      rw [beq_false_of_ne h, beq_false_of_ne hne]
  have h2 : (st.LeaseHi == reqHi) = (st.LeaseHi.toNat == reqHi.toNat) := by
    by_cases h : st.LeaseHi = reqHi
    · subst h; simp only [beq_self_eq_true]
    · have hne : st.LeaseHi.toNat ≠ reqHi.toNat := fun he =>
        h (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq he))
      rw [beq_false_of_ne h, beq_false_of_ne hne]
  rw [h1, h2]

theorem statecore_rangeState_init_lease_refines
    (st : Spec.GoModel.StateCore.RangeState) (startIndex maxIndex newLo newHi reqLo reqHi : UInt64) :
    Spec.GoModel.StateCore.ValidRangeState st = Spec.StatefulHBS.validRangeState (stateCoreToSpec st) ∧
    (let (n, m, ok) := Spec.GoModel.StateCore.CurrentRangeState st
     (n.toNat, m.toNat, ok) = Spec.StatefulHBS.currentRangeState (stateCoreToSpec st)) ∧
    Spec.GoModel.StateCore.LeaseMatches st reqLo reqHi =
      Spec.StatefulHBS.leaseMatches (stateCoreToSpec st) reqLo.toNat reqHi.toNat ∧
    (let (ist, iok) := Spec.GoModel.StateCore.InitRangeState startIndex maxIndex
     (stateCoreToSpec ist, iok) = Spec.StatefulHBS.initRangeState startIndex.toNat maxIndex.toNat ∧
     (iok = true ↔ startIndex.toNat ≤ maxIndex.toNat) ∧
     (iok = true → Spec.GoModel.StateCore.ValidRangeState ist = true)) ∧
    (let (next, ep, ok) := Spec.GoModel.StateCore.AcquireLeaseState st newLo newHi
     (stateCoreToSpec next, ep.toNat, ok) =
       Spec.StatefulHBS.acquireLeaseState (stateCoreToSpec st) newLo.toNat newHi.toNat ∧
     (ok = true →
       st.Initialized = true ∧ st.LeaseEpoch.toNat < Spec.StatefulHBS.u64MaxNat ∧
       ep.toNat = st.LeaseEpoch.toNat + 1 ∧ st.LeaseEpoch.toNat < next.LeaseEpoch.toNat ∧
       next.NextIndex = st.NextIndex ∧ next.MaxIndex = st.MaxIndex ∧
       Spec.GoModel.StateCore.LeaseMatches next newLo newHi = true)) := by
  have hval : ∀ s : Spec.GoModel.StateCore.RangeState,
      Spec.GoModel.StateCore.ValidRangeState s = Spec.StatefulHBS.validRangeState (stateCoreToSpec s) := by
    intro s
    unfold Spec.GoModel.StateCore.ValidRangeState Spec.StatefulHBS.validRangeState stateCoreToSpec
    dsimp only
    rfl
  have hcur : (let (n, m, ok) := Spec.GoModel.StateCore.CurrentRangeState st
      (n.toNat, m.toNat, ok) = Spec.StatefulHBS.currentRangeState (stateCoreToSpec st)) := by
    unfold Spec.GoModel.StateCore.CurrentRangeState Spec.StatefulHBS.currentRangeState stateCoreToSpec
    dsimp only
    cases st.Initialized <;> rfl
  have hinitEq : (let (ist, iok) := Spec.GoModel.StateCore.InitRangeState startIndex maxIndex
      (stateCoreToSpec ist, iok) = Spec.StatefulHBS.initRangeState startIndex.toNat maxIndex.toNat) := by
    unfold Spec.GoModel.StateCore.InitRangeState Spec.StatefulHBS.initRangeState stateCoreToSpec
      Spec.StatefulHBS.emptyRangeState
    dsimp only
    by_cases h : maxIndex < startIndex
    · have hnat : maxIndex.toNat < startIndex.toNat := h
      rw [decide_eq_true h, if_pos rfl, if_pos hnat]
      rfl
    · have hnat : ¬ (maxIndex.toNat < startIndex.toNat) := h
      rw [decide_eq_false h, if_neg (by decide), if_neg hnat]
      rfl
  have hinitSpec := Spec.StatefulHBS.initRangeState_valid startIndex.toNat maxIndex.toNat
  dsimp only at hinitSpec
  have hacqEq : (let (next, ep, ok) := Spec.GoModel.StateCore.AcquireLeaseState st newLo newHi
      (stateCoreToSpec next, ep.toNat, ok) =
        Spec.StatefulHBS.acquireLeaseState (stateCoreToSpec st) newLo.toNat newHi.toNat) := by
    unfold Spec.GoModel.StateCore.AcquireLeaseState Spec.StatefulHBS.acquireLeaseState
      stateCoreToSpec Spec.StatefulHBS.u64MaxNat
    dsimp only
    cases hinit : st.Initialized
    · simp only [Bool.not_false, ↓reduceIte]
      rw [hinit]; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
      have hlt64 : st.LeaseEpoch.toNat < 18446744073709551616 := by
        have hl := st.LeaseEpoch.toBitVec.isLt; rw [hp64] at hl; exact hl
      by_cases hmax : st.LeaseEpoch = (18446744073709551615 : UInt64)
      · have hge : 18446744073709551615 ≤ st.LeaseEpoch.toNat := by rw [hmax]; decide
        have hbeq : (st.LeaseEpoch == (18446744073709551615 : UInt64)) = true := by rw [hmax]; decide
        rw [hbeq, if_pos rfl, if_pos hge, hinit]
        rfl
      · have hne : (st.LeaseEpoch == (18446744073709551615 : UInt64)) = false := beq_false_of_ne hmax
        have hltMax : st.LeaseEpoch.toNat < 18446744073709551615 := by
          have hneN : st.LeaseEpoch.toNat ≠ 18446744073709551615 := fun he =>
            hmax (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq he))
          omega
        rw [hne, if_neg (by decide), if_neg (by omega)]
        dsimp only
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hadd := u64_add_toNat_no_overflow st.LeaseEpoch 1 (by rw [h1]; omega)
        rw [hadd, h1]
  refine ⟨hval st, hcur, stateCore_leaseMatches_eq st reqLo reqHi, ?_, ?_⟩
  · dsimp only at hinitEq ⊢
    cases h : Spec.GoModel.StateCore.InitRangeState startIndex maxIndex with
    | mk ist iok =>
      rw [h] at hinitEq
      rw [← hinitEq] at hinitSpec
      dsimp only at hinitSpec
      exact ⟨hinitEq, hinitSpec.1, fun hok => by rw [hval ist]; exact (hinitSpec.2 hok).1⟩
  · dsimp only at hacqEq ⊢
    cases h : Spec.GoModel.StateCore.AcquireLeaseState st newLo newHi with
    | mk next rest =>
      cases rest with
      | mk ep ok =>
        rw [h] at hacqEq
        refine ⟨hacqEq, fun hok => ?_⟩
        subst hok
        have hsp := Spec.StatefulHBS.acquireLeaseState_epoch_strict_mono
          (stateCoreToSpec st) (stateCoreToSpec next) newLo.toNat newHi.toNat ep.toNat hacqEq.symm
        refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.1,
          UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hsp.2.2.2.2.2.2.1),
          UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hsp.2.2.2.2.2.2.2.1), ?_⟩
        rw [stateCore_leaseMatches_eq]
        exact hsp.2.2.2.2.2.2.2.2.2.2.1

#print axioms Spec.Refinement.Conservative.statecore_rangeState_init_lease_refines

private theorem stateCore_reserve_eq (st : Spec.GoModel.StateCore.RangeState)
    (reqLo reqHi count : UInt64) :
    let (next, start, ep, ok) := Spec.GoModel.StateCore.ReserveRangeState st reqLo reqHi count
    (stateCoreToSpec next, start.toNat, ep.toNat, ok) =
      Spec.StatefulHBS.reserveRangeState (stateCoreToSpec st) reqLo.toNat reqHi.toNat count.toNat := by
  unfold Spec.GoModel.StateCore.ReserveRangeState Spec.StatefulHBS.reserveRangeState
  dsimp only
  rw [stateCore_leaseMatches_eq]
  cases hlm : Spec.StatefulHBS.leaseMatches (stateCoreToSpec st) reqLo.toNat reqHi.toNat
  · simp only [Bool.not_false, ↓reduceIte]; rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hinit : st.Initialized = true := by
      unfold Spec.StatefulHBS.leaseMatches stateCoreToSpec at hlm
      simp only [Bool.and_eq_true] at hlm; exact hlm.1.1.1
    have hhas : st.HasLease = true := by
      unfold Spec.StatefulHBS.leaseMatches stateCoreToSpec at hlm
      simp only [Bool.and_eq_true] at hlm; exact hlm.1.1.2
    have hp64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    have hmaxLt : st.MaxIndex.toNat < 18446744073709551616 := by
      have hl := st.MaxIndex.toBitVec.isLt; rw [hp64] at hl; exact hl
    by_cases hbad : count.toNat = 0 ∨ st.MaxIndex.toNat < st.NextIndex.toNat ∨
        st.MaxIndex.toNat - st.NextIndex.toNat < count.toNat
    · have hcond : (((count == (0 : UInt64)) || decide (st.MaxIndex < st.NextIndex)) ||
          decide (st.MaxIndex - st.NextIndex < count)) = true := by
        rcases hbad with hc0 | hlt | hrem
        · have hc : count = 0 := UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hc0)
          rw [hc, beq_self_eq_true]; rfl
        · have h1 : decide (st.MaxIndex < st.NextIndex) = true := decide_eq_true hlt
          rw [h1, Bool.or_true]; rfl
        · by_cases hlt2 : st.MaxIndex.toNat < st.NextIndex.toNat
          · have h1 : decide (st.MaxIndex < st.NextIndex) = true := decide_eq_true hlt2
            rw [h1, Bool.or_true]; rfl
          · have hsub := u64_sub_toNat_of_le st.MaxIndex st.NextIndex (by omega)
            have h2 : decide (st.MaxIndex - st.NextIndex < count) = true :=
              decide_eq_true (show (st.MaxIndex - st.NextIndex).toNat < count.toNat by rw [hsub]; exact hrem)
            rw [h2, Bool.or_true]
      rw [hcond, if_pos rfl]
      unfold stateCoreToSpec; dsimp only
      rw [if_pos hbad]
      rfl
    · have hsub := u64_sub_toNat_of_le st.MaxIndex st.NextIndex (by omega)
      have hne0 : (count == (0 : UInt64)) = false :=
        beq_false_of_ne (fun hc => hbad (Or.inl (by rw [hc]; rfl)))
      have h1 : decide (st.MaxIndex < st.NextIndex) = false :=
        decide_eq_false (show ¬ (st.MaxIndex.toNat < st.NextIndex.toNat) by omega)
      have h2 : decide (st.MaxIndex - st.NextIndex < count) = false :=
        decide_eq_false (show ¬ ((st.MaxIndex - st.NextIndex).toNat < count.toNat) by rw [hsub]; omega)
      have hcond : (((count == (0 : UInt64)) || decide (st.MaxIndex < st.NextIndex)) ||
          decide (st.MaxIndex - st.NextIndex < count)) = false := by
        rw [hne0, h1, h2]; rfl
      rw [hcond, if_neg (by decide)]
      unfold stateCoreToSpec; dsimp only
      rw [if_neg hbad]
      have hadd := u64_add_toNat_no_overflow st.NextIndex count (by omega)
      rw [hadd, hinit, hhas]

private theorem stateCore_split_eq (parent : Spec.GoModel.StateCore.RangeState)
    (reqLo reqHi splitCount : UInt64) :
    let (np, ch, ok) := Spec.GoModel.StateCore.SplitRangeState parent reqLo reqHi splitCount
    (stateCoreToSpec np, stateCoreToSpec ch, ok) =
      Spec.StatefulHBS.splitRangeState (stateCoreToSpec parent) reqLo.toNat reqHi.toNat splitCount.toNat := by
  unfold Spec.GoModel.StateCore.SplitRangeState Spec.StatefulHBS.splitRangeState
  dsimp only
  rw [stateCore_leaseMatches_eq]
  cases hlm : Spec.StatefulHBS.leaseMatches (stateCoreToSpec parent) reqLo.toNat reqHi.toNat
  · simp only [Bool.not_false, ↓reduceIte]; rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hinit : parent.Initialized = true := by
      unfold Spec.StatefulHBS.leaseMatches stateCoreToSpec at hlm
      simp only [Bool.and_eq_true] at hlm; exact hlm.1.1.1
    have hhas : parent.HasLease = true := by
      unfold Spec.StatefulHBS.leaseMatches stateCoreToSpec at hlm
      simp only [Bool.and_eq_true] at hlm; exact hlm.1.1.2
    by_cases hbad : splitCount.toNat = 0 ∨ parent.MaxIndex.toNat < parent.NextIndex.toNat ∨
        parent.MaxIndex.toNat - parent.NextIndex.toNat < splitCount.toNat
    · have hcond : (((splitCount == (0 : UInt64)) || decide (parent.MaxIndex < parent.NextIndex)) ||
          decide (parent.MaxIndex - parent.NextIndex < splitCount)) = true := by
        rcases hbad with hc0 | hlt | hrem
        · have hc : splitCount = 0 := UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hc0)
          rw [hc, beq_self_eq_true]; rfl
        · have h1 : decide (parent.MaxIndex < parent.NextIndex) = true := decide_eq_true hlt
          rw [h1, Bool.or_true]; rfl
        · by_cases hlt2 : parent.MaxIndex.toNat < parent.NextIndex.toNat
          · have h1 : decide (parent.MaxIndex < parent.NextIndex) = true := decide_eq_true hlt2
            rw [h1, Bool.or_true]; rfl
          · have hsub := u64_sub_toNat_of_le parent.MaxIndex parent.NextIndex (by omega)
            have h2 : decide (parent.MaxIndex - parent.NextIndex < splitCount) = true :=
              decide_eq_true (show (parent.MaxIndex - parent.NextIndex).toNat < splitCount.toNat by rw [hsub]; exact hrem)
            rw [h2, Bool.or_true]
      rw [hcond, if_pos rfl]
      unfold stateCoreToSpec; dsimp only
      rw [if_pos hbad]
      rfl
    · have hsub := u64_sub_toNat_of_le parent.MaxIndex parent.NextIndex (by omega)
      have hne0 : (splitCount == (0 : UInt64)) = false :=
        beq_false_of_ne (fun hc => hbad (Or.inl (by rw [hc]; rfl)))
      have h1 : decide (parent.MaxIndex < parent.NextIndex) = false :=
        decide_eq_false (show ¬ (parent.MaxIndex.toNat < parent.NextIndex.toNat) by omega)
      have h2 : decide (parent.MaxIndex - parent.NextIndex < splitCount) = false :=
        decide_eq_false (show ¬ ((parent.MaxIndex - parent.NextIndex).toNat < splitCount.toNat) by rw [hsub]; omega)
      have hcond : (((splitCount == (0 : UInt64)) || decide (parent.MaxIndex < parent.NextIndex)) ||
          decide (parent.MaxIndex - parent.NextIndex < splitCount)) = false := by
        rw [hne0, h1, h2]; rfl
      rw [hcond, if_neg (by decide)]
      unfold stateCoreToSpec; dsimp only
      rw [if_neg hbad]
      have hsub2 := u64_sub_toNat_of_le parent.MaxIndex splitCount (by omega)
      rw [hsub2, hinit, hhas]
      rfl

theorem statecore_reserve_and_split_safety_refines
    (s0 s1 s1' s2 parent newParent child : Spec.GoModel.StateCore.RangeState)
    (lo1 hi1 c1 start1 ep1 lo2 hi2 c2 start2 ep2 slo shi sc : UInt64) :
    (let (next, start, ep, ok) := Spec.GoModel.StateCore.ReserveRangeState s0 lo1 hi1 c1
     (stateCoreToSpec next, start.toNat, ep.toNat, ok) =
       Spec.StatefulHBS.reserveRangeState (stateCoreToSpec s0) lo1.toNat hi1.toNat c1.toNat) ∧
    ((s0.NextIndex = s0.MaxIndex ∨ c1 = 0) →
      Spec.GoModel.StateCore.ReserveRangeState s0 lo1 hi1 c1 = (s0, 0, 0, false)) ∧
    (Spec.GoModel.StateCore.ReserveRangeState s0 lo1 hi1 c1 = (s1, start1, ep1, true) →
     s1'.NextIndex = s1.NextIndex →
     Spec.GoModel.StateCore.ReserveRangeState s1' lo2 hi2 c2 = (s2, start2, ep2, true) →
     start1.toNat + c1.toNat ≤ start2.toNat ∧
     ∀ i j : Nat, start1.toNat ≤ i ∧ i < start1.toNat + c1.toNat →
       start2.toNat ≤ j ∧ j < start2.toNat + c2.toNat → i < j) ∧
    (Spec.GoModel.StateCore.SplitRangeState parent slo shi sc = (newParent, child, true) →
      Spec.GoModel.StateCore.ValidRangeState newParent = true ∧
      Spec.GoModel.StateCore.ValidRangeState child = true ∧
      child.HasLease = false ∧ child.LeaseEpoch = 0 ∧
      newParent.MaxIndex.toNat = parent.MaxIndex.toNat - sc.toNat ∧
      child.NextIndex = newParent.MaxIndex ∧ child.MaxIndex = parent.MaxIndex ∧
      Spec.StatefulHBS.remainingCapacity (stateCoreToSpec newParent) +
        Spec.StatefulHBS.remainingCapacity (stateCoreToSpec child) =
        Spec.StatefulHBS.remainingCapacity (stateCoreToSpec parent) ∧
      ∀ i j : Nat,
        newParent.NextIndex.toNat ≤ i ∧ i < newParent.MaxIndex.toNat →
        child.NextIndex.toNat ≤ j ∧ j < child.MaxIndex.toNat → i < j) := by
  refine ⟨stateCore_reserve_eq s0 lo1 hi1 c1, ?_, ?_, ?_⟩
  · intro hexh
    have hexhSpec : (stateCoreToSpec s0).nextIndex = (stateCoreToSpec s0).maxIndex ∨ c1.toNat = 0 := by
      rcases hexh with h | h
      · exact Or.inl (congrArg UInt64.toNat h)
      · exact Or.inr (by rw [h]; rfl)
    have hsp := (Spec.StatefulHBS.reserveRangeState_mono_and_exhaustion
      (stateCoreToSpec s0) (stateCoreToSpec s0) lo1.toNat hi1.toNat c1.toNat 0 0).2 hexhSpec
    unfold Spec.GoModel.StateCore.ReserveRangeState
    dsimp only
    cases hlm : Spec.GoModel.StateCore.LeaseMatches s0 lo1 hi1
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcond : (((c1 == (0 : UInt64)) || decide (s0.MaxIndex < s0.NextIndex)) ||
          decide (s0.MaxIndex - s0.NextIndex < c1)) = true := by
        rcases hexh with heq | hc0
        · by_cases hz : c1 = 0
          · rw [hz, beq_self_eq_true]; rfl
          · have hsub := u64_sub_toNat_of_le s0.MaxIndex s0.NextIndex (by rw [heq]; exact Nat.le_refl _)
            have hlt : s0.MaxIndex - s0.NextIndex < c1 := by
              change (s0.MaxIndex - s0.NextIndex).toNat < c1.toNat
              rw [hsub, heq, Nat.sub_self]
              have hne : c1.toNat ≠ 0 := fun h0 => hz (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h0))
              omega
            rw [decide_eq_true hlt, Bool.or_true]
        · rw [hc0, beq_self_eq_true]; rfl
      rw [hcond, if_pos rfl]
  · intro hr1 hstep hr2
    have he1 := stateCore_reserve_eq s0 lo1 hi1 c1
    rw [hr1] at he1
    have he2 := stateCore_reserve_eq s1' lo2 hi2 c2
    rw [hr2] at he2
    exact Spec.StatefulHBS.reserveRangeState_sequential_disjoint
      (stateCoreToSpec s0) (stateCoreToSpec s1) (stateCoreToSpec s1') (stateCoreToSpec s2)
      lo1.toNat hi1.toNat c1.toNat start1.toNat ep1.toNat
      lo2.toNat hi2.toNat c2.toNat start2.toNat ep2.toNat
      he1.symm (congrArg UInt64.toNat hstep) he2.symm
  · intro hsp
    have he := stateCore_split_eq parent slo shi sc
    rw [hsp] at he
    have hpart := Spec.StatefulHBS.splitRangeState_disjoint_partition
      (stateCoreToSpec parent) (stateCoreToSpec newParent) (stateCoreToSpec child)
      slo.toNat shi.toNat sc.toNat he.symm
    have hv1 : Spec.GoModel.StateCore.ValidRangeState newParent = true := hpart.2.2.1
    have hv2 : Spec.GoModel.StateCore.ValidRangeState child = true := hpart.2.2.2.1
    exact ⟨hv1, hv2, hpart.2.2.2.2.2.2.2.2.2.2.1,
      UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hpart.2.2.2.2.2.2.2.2.2.2.2.1),
      hpart.2.2.2.2.2.2.2.1,
      UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hpart.2.2.2.2.2.2.2.2.1),
      UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hpart.2.2.2.2.2.2.2.2.2.1),
      hpart.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpart.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

#print axioms Spec.Refinement.Conservative.statecore_reserve_and_split_safety_refines

/-- Successful cursor operations, with the epoch returned by each operation. -/
inductive ReservationEvent where
  | acquire (lo hi epoch : UInt64)
  | reserve (lo hi count epoch : UInt64)

/-- Successful extracted transitions, recording each issued half-open interval in order.
    Failed operations, splits, and file I/O are not part of this trace. -/
inductive StateCoreReservationTrace : Spec.GoModel.StateCore.RangeState →
    List ReservationEvent → Spec.GoModel.StateCore.RangeState → List (Nat × Nat) → Prop where
  | nil (st : Spec.GoModel.StateCore.RangeState) : StateCoreReservationTrace st [] st []
  | acquire {st next final : Spec.GoModel.StateCore.RangeState} {lo hi epoch : UInt64}
      {events : List ReservationEvent} {ranges : List (Nat × Nat)} :
      Spec.GoModel.StateCore.AcquireLeaseState st lo hi = (next, epoch, true) →
      StateCoreReservationTrace next events final ranges →
      StateCoreReservationTrace st (.acquire lo hi epoch :: events) final ranges
  | reserve {st next final : Spec.GoModel.StateCore.RangeState} {lo hi count start epoch : UInt64}
      {events : List ReservationEvent} {ranges : List (Nat × Nat)} :
      Spec.GoModel.StateCore.ReserveRangeState st lo hi count = (next, start, epoch, true) →
      StateCoreReservationTrace next events final ranges →
      StateCoreReservationTrace st (.reserve lo hi count epoch :: events) final
        ((start.toNat, start.toNat + count.toNat) :: ranges)

/-- Interpret the same event log using only the independent reservation operations. -/
def specReservationTrace (st : Spec.StatefulHBS.RangeStateSpec) :
    List ReservationEvent → Spec.StatefulHBS.RangeStateSpec → List (Nat × Nat) → Prop
  | [], final, ranges => st = final ∧ ranges = []
  | .acquire lo hi epoch :: events, final, ranges =>
      ∃ next, Spec.StatefulHBS.acquireLeaseState st lo.toNat hi.toNat =
        (next, epoch.toNat, true) ∧ specReservationTrace next events final ranges
  | .reserve lo hi count epoch :: events, final, ranges =>
      ∃ next start, Spec.StatefulHBS.reserveRangeState st lo.toNat hi.toNat count.toNat =
        (next, start, epoch.toNat, true) ∧
        ∃ rest, ranges = (start, start + count.toNat) :: rest ∧
          specReservationTrace next events final rest

/-- Lease replacement preserves the cursor; a reservation advances it strictly.
    The resulting ordered half-open ranges are pairwise disjoint. -/
theorem statecore_reservation_trace_refines
    (st final : Spec.GoModel.StateCore.RangeState)
    (events : List ReservationEvent) (ranges : List (Nat × Nat))
    (h : StateCoreReservationTrace st events final ranges) :
    specReservationTrace (stateCoreToSpec st) events (stateCoreToSpec final) ranges ∧
    st.NextIndex.toNat ≤ final.NextIndex.toNat ∧
    (ranges = [] → final.NextIndex = st.NextIndex) ∧
    (ranges ≠ [] → st.NextIndex.toNat < final.NextIndex.toNat) ∧
    (∀ r ∈ ranges, st.NextIndex.toNat ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ final.NextIndex.toNat) ∧
    ranges.Pairwise (fun earlier later => earlier.2 ≤ later.1) ∧
    (Spec.GoModel.StateCore.ValidRangeState st = true →
      Spec.StatefulHBS.validRangeState (stateCoreToSpec final) = true) := by
  induction h with
  | nil st =>
    have hvalid := (statecore_rangeState_init_lease_refines st 0 0 0 0 0 0).1
    simp [specReservationTrace, ← hvalid]
  | @acquire st next final lo hi epoch events ranges step _ ih =>
    have href := (statecore_rangeState_init_lease_refines st 0 0 lo hi lo hi).2.2.2.2
    rw [step] at href
    have hcursor : next.NextIndex = st.NextIndex := (href.2 rfl).2.2.2.2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hleaseValid⟩ :=
      Spec.StatefulHBS.acquireLeaseState_epoch_strict_mono
        (stateCoreToSpec st) (stateCoreToSpec next) lo.toNat hi.toNat epoch.toNat href.1.symm
    obtain ⟨hreplay, hmono, hunchanged, hstrict, hbounds, hpair, hvalid⟩ := ih
    refine ⟨⟨stateCoreToSpec next, href.1.symm, hreplay⟩, ?_, ?_, ?_, ?_, hpair, ?_⟩
    · simpa only [hcursor] using hmono
    · simpa only [hcursor] using hunchanged
    · simpa only [hcursor] using hstrict
    · simpa only [hcursor] using hbounds
    · exact fun hv => hvalid (hleaseValid hv)
  | @reserve st next final lo hi count start epoch events ranges step _ ih =>
    have href := stateCore_reserve_eq st lo hi count
    rw [step] at href
    obtain ⟨_, hcount, hstart, hnext, hstep, _, _, _, hnextValid, _⟩ :=
      (Spec.StatefulHBS.reserveRangeState_mono_and_exhaustion
        (stateCoreToSpec st) (stateCoreToSpec next) lo.toNat hi.toNat count.toNat
        start.toNat epoch.toNat).1 href.symm
    change start.toNat = st.NextIndex.toNat at hstart
    change next.NextIndex.toNat = st.NextIndex.toNat + count.toNat at hnext
    change st.NextIndex.toNat < next.NextIndex.toNat at hstep
    obtain ⟨hreplay, hfinal, _, _, hbounds, hpair, hvalid⟩ := ih
    refine ⟨⟨stateCoreToSpec next, start.toNat, href.symm, ranges, rfl, hreplay⟩,
      by omega, by simp, fun _ => by omega, ?_, List.pairwise_cons.mpr ⟨?_, hpair⟩,
      fun _ => hvalid hnextValid⟩
    · intro r hr
      rcases List.mem_cons.mp hr with hr | hr
      · subst r
        change st.NextIndex.toNat ≤ start.toNat ∧ start.toNat < start.toNat + count.toNat ∧
          start.toNat + count.toNat ≤ final.NextIndex.toNat
        exact ⟨by omega, by omega, by omega⟩
      · obtain ⟨hlo, hnonempty, hhi⟩ := hbounds r hr
        exact ⟨by omega, hnonempty, hhi⟩
    · intro r hr
      have hlo := (hbounds r hr).1
      change start.toNat + count.toNat ≤ r.1
      omega

#print axioms Spec.Refinement.Conservative.statecore_reservation_trace_refines

private theorem blob_write_loop (dst : GoSlice UInt8) (base : Nat) (src : Array UInt8)
    (hbase : (base : Int) + (src.size : Int) ≤ sLen dst)
    (hdata : dst.off + base + src.size ≤ dst.data.size) :
    ∀ k : Nat, k ≤ src.size →
      let res := forRange (0 : Int) (k : Int) dst (fun i s => sSet s ((base : Int) + i) (getArr src i))
      sLen res = sLen dst ∧ res.off = dst.off ∧ res.data.size = dst.data.size ∧
      (∀ idx : Nat, idx < (sLen dst).toNat →
        sGet res (idx : Int) =
          if base ≤ idx ∧ idx < base + k then getArr src ((idx - base : Nat) : Int) else sGet dst (idx : Int)) := by
  intro k hk
  induction k with
  | zero =>
    dsimp only
    rw [forRange_zero_nat]
    refine ⟨rfl, rfl, rfl, fun idx _ => ?_⟩
    rw [if_neg (by omega)]
  | succ k ih =>
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [forRange_succ_nat]
    have hlen1 : sLen (sSet (forRange (0 : Int) (k : Int) dst (fun i s => sSet s ((base : Int) + i) (getArr src i)))
        ((base : Int) + (k : Int)) (getArr src (k : Int))) = sLen dst := by
      rw [sSet_sLen]; exact hprev.1
    refine ⟨hlen1, by rw [sSet_off, hprev.2.1], by rw [sSet_data_size, hprev.2.2.1], ?_⟩
    intro idx hidx
    by_cases heq : idx = base + k
    · subst heq
      have hpos : ((base + k : Nat) : Int) = (base : Int) + (k : Int) := by omega
      rw [hpos, sGet_sSet_same _ _ _ (by omega) (by rw [hprev.1]; omega) (by rw [hprev.2.1, hprev.2.2.1]; simp only [← hpos, Int.toNat_ofNat]; omega)]
      rw [if_pos (by omega)]
      have hsub : base + k - base = k := by omega
      rw [hsub]
    · rw [sGet_sSet_other _ _ _ _ (by omega), hprev.2.2.2 idx hidx]
      by_cases hc : base ≤ idx ∧ idx < base + k
      · rw [if_pos hc, if_pos ⟨hc.1, by omega⟩]
      · have hnot : ¬ (base ≤ idx ∧ idx < base + (k + 1)) := by omega
        rw [if_neg hc, if_neg hnot]

private theorem blob_copy_to_arr (dst : Array UInt8) (src : GoSlice UInt8) (base : Nat)
    (hdst : dst.size = 32) :
    ∀ k : Nat, k ≤ 32 →
      let res := forRange (0 : Int) (k : Int) dst (fun i a => setArr a i (sGet src ((base : Int) + i)))
      res.size = 32 ∧
      (∀ i : Nat, i < k → getArr res (i : Int) = sGet src ((base + i : Nat) : Int)) := by
  intro k hk
  induction k with
  | zero =>
    dsimp only
    rw [forRange_zero_nat]
    exact ⟨hdst, fun _ hi => by omega⟩
  | succ k ih =>
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [forRange_succ_nat]
    refine ⟨by rw [size_setArr, hprev.1], ?_⟩
    intro i hi
    by_cases hik : i = k
    · subst hik
      rw [getArr_setArr_same_int _ (i : Int) _ (by omega) (by simp only [Int.toNat_ofNat]; rw [hprev.1]; omega)]
      have hadd : (base : Int) + (i : Int) = ((base + i : Nat) : Int) := by omega
      rw [hadd]
    · rw [getArr_setArr_ne_int _ (k : Int) (i : Int) _ (by omega) (by omega) (by omega)]
      exact hprev.2 i (by omega)

private theorem sGet_sSet11 (dst : GoSlice UInt8)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : UInt8)
    (hlen : 11 ≤ sLen dst) (hdata : dst.off + 11 ≤ dst.data.size) :
    let d := sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet dst 0 v0) 1 v1) 2 v2) 3 v3) 4 v4)
      5 v5) 6 v6) 7 v7) 8 v8) 9 v9) 10 v10
    sLen d = sLen dst ∧ d.off = dst.off ∧ d.data.size = dst.data.size ∧
    sGet d 0 = v0 ∧ sGet d 1 = v1 ∧ sGet d 2 = v2 ∧ sGet d 3 = v3 ∧ sGet d 4 = v4 ∧
    sGet d 5 = v5 ∧ sGet d 6 = v6 ∧ sGet d 7 = v7 ∧ sGet d 8 = v8 ∧ sGet d 9 = v9 ∧ sGet d 10 = v10 := by
  dsimp only
  have hl : ∀ (s : GoSlice UInt8) (k : Int) (v : UInt8), sLen s = sLen dst → s.off = dst.off → s.data.size = dst.data.size →
      0 ≤ k → k < 11 → sGet (sSet s k v) k = v := by
    intro s k v h1 h2 h3 hk0 hk11
    exact sGet_sSet_same s k v hk0 (by omega) (by omega)
  refine ⟨by simp only [sSet_sLen], by simp only [sSet_off], by simp only [sSet_data_size], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sGet_sSet_other _ 10 0 _ (by decide), sGet_sSet_other _ 9 0 _ (by decide), sGet_sSet_other _ 8 0 _ (by decide),
      sGet_sSet_other _ 7 0 _ (by decide), sGet_sSet_other _ 6 0 _ (by decide), sGet_sSet_other _ 5 0 _ (by decide),
      sGet_sSet_other _ 4 0 _ (by decide), sGet_sSet_other _ 3 0 _ (by decide), sGet_sSet_other _ 2 0 _ (by decide),
      sGet_sSet_other _ 1 0 _ (by decide)]
    exact hl dst 0 v0 rfl rfl rfl (by omega) (by omega)
  · rw [sGet_sSet_other _ 10 1 _ (by decide), sGet_sSet_other _ 9 1 _ (by decide), sGet_sSet_other _ 8 1 _ (by decide),
      sGet_sSet_other _ 7 1 _ (by decide), sGet_sSet_other _ 6 1 _ (by decide), sGet_sSet_other _ 5 1 _ (by decide),
      sGet_sSet_other _ 4 1 _ (by decide), sGet_sSet_other _ 3 1 _ (by decide), sGet_sSet_other _ 2 1 _ (by decide)]
    exact hl _ 1 v1 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)
  · rw [sGet_sSet_other _ 10 2 _ (by decide), sGet_sSet_other _ 9 2 _ (by decide), sGet_sSet_other _ 8 2 _ (by decide),
      sGet_sSet_other _ 7 2 _ (by decide), sGet_sSet_other _ 6 2 _ (by decide), sGet_sSet_other _ 5 2 _ (by decide),
      sGet_sSet_other _ 4 2 _ (by decide), sGet_sSet_other _ 3 2 _ (by decide)]
    exact hl _ 2 v2 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)
  · rw [sGet_sSet_other _ 10 3 _ (by decide), sGet_sSet_other _ 9 3 _ (by decide), sGet_sSet_other _ 8 3 _ (by decide),
      sGet_sSet_other _ 7 3 _ (by decide), sGet_sSet_other _ 6 3 _ (by decide), sGet_sSet_other _ 5 3 _ (by decide),
      sGet_sSet_other _ 4 3 _ (by decide)]
    exact hl _ 3 v3 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)
  · rw [sGet_sSet_other _ 10 4 _ (by decide), sGet_sSet_other _ 9 4 _ (by decide), sGet_sSet_other _ 8 4 _ (by decide),
      sGet_sSet_other _ 7 4 _ (by decide), sGet_sSet_other _ 6 4 _ (by decide), sGet_sSet_other _ 5 4 _ (by decide)]
    exact hl _ 4 v4 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)
  · rw [sGet_sSet_other _ 10 5 _ (by decide), sGet_sSet_other _ 9 5 _ (by decide), sGet_sSet_other _ 8 5 _ (by decide),
      sGet_sSet_other _ 7 5 _ (by decide), sGet_sSet_other _ 6 5 _ (by decide)]
    exact hl _ 5 v5 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)
  · rw [sGet_sSet_other _ 10 6 _ (by decide), sGet_sSet_other _ 9 6 _ (by decide), sGet_sSet_other _ 8 6 _ (by decide),
      sGet_sSet_other _ 7 6 _ (by decide)]
    exact hl _ 6 v6 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)
  · rw [sGet_sSet_other _ 10 7 _ (by decide), sGet_sSet_other _ 9 7 _ (by decide), sGet_sSet_other _ 8 7 _ (by decide)]
    exact hl _ 7 v7 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)
  · rw [sGet_sSet_other _ 10 8 _ (by decide), sGet_sSet_other _ 9 8 _ (by decide)]
    exact hl _ 8 v8 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)
  · rw [sGet_sSet_other _ 10 9 _ (by decide)]
    exact hl _ 9 v9 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)
  · exact hl _ 10 v10 (by simp only [sSet_sLen]) (by simp only [sSet_off]) (by simp only [sSet_data_size]) (by omega) (by omega)

theorem statecore_blobHeader_and_sealLayout_refines
    (wrapKeyLen ptLen : Nat) (schemeID : UInt16)
    (hdr : Spec.GoModel.StateCore.BlobHeader) (nonce keyIDOut : Array UInt8)
    (dst wrapSrc : GoSlice UInt8) (otherScheme : UInt16)
    (hdstLen : 72 ≤ sLen dst) (hdstData : dst.off + 72 ≤ dst.data.size)
    (hkey : hdr.KeyID.size = 32) (hnonce : nonce.size = 12) (hout : keyIDOut.size = 32) :
    Spec.GoModel.StateCore.validBlobSchemeCore schemeID = Spec.StatefulHBS.validBlobScheme schemeID.toNat ∧
    Spec.GoModel.StateCore.validWrapKeyLenCore (wrapKeyLen : Int) = Spec.StatefulHBS.validWrapKeyLen wrapKeyLen ∧
    (let (wkOut, wkOk) := Spec.GoModel.StateCore.copyWrapKeyCore keyIDOut wrapSrc
     wkOk = Spec.StatefulHBS.validWrapKeyLen (sLen wrapSrc).toNat ∧
     (wkOk = true → wkOut.size = 32 ∧ ∀ i : Nat, i < 32 → getArr wkOut (i : Int) = sGet wrapSrc (i : Int))) ∧
    (let (tot, aad, ctOff, ctLen, err) := Spec.GoModel.StateCore.computeBlobSealLayoutCore (wrapKeyLen : Int) (ptLen : Int) schemeID
     (tot.toNat, aad.toNat, ctOff.toNat, ctLen.toNat, err.toNat) =
       Spec.StatefulHBS.computeBlobSealLayout wrapKeyLen ptLen schemeID.toNat) ∧
    (let encSch := Spec.GoModel.StateCore.encodeSchemeIDBECore schemeID
     ((getArr encSch 0).toNat, (getArr encSch 1).toNat) = Spec.StatefulHBS.encodeBE16 schemeID.toNat ∧
     Spec.StatefulHBS.decodeBE16 (getArr encSch 0).toNat (getArr encSch 1).toNat = schemeID.toNat) ∧
    (let (enc, ok) := Spec.GoModel.StateCore.encodeBlobHeaderCore dst hdr nonce
     ok = true ∧
     (∀ i : Nat, i < 55 →
       (sGet enc (i : Int)).toNat =
         Spec.StatefulHBS.encodeBlobHeaderByte hdr.SchemeID.toNat hdr.ParamID.toNat
           (fun k => (getArr hdr.KeyID (k : Int)).toNat) (fun k => (getArr nonce (k : Int)).toNat) i) ∧
     Spec.GoModel.StateCore.hasBlobMagicAndVersionCore enc = true ∧
     (let (parsedKey, parsedParam, aadEnd, nOff, nEnd, ctOff, err) :=
        Spec.GoModel.StateCore.parseBlobHeaderCore enc 32 hdr.SchemeID keyIDOut
      err = 0 ∧ parsedParam = hdr.ParamID ∧
      aadEnd = 43 ∧ nOff = 43 ∧ nEnd = 55 ∧ ctOff = 55 ∧
      (∀ i : Nat, i < 32 → getArr parsedKey (i : Int) = getArr hdr.KeyID (i : Int))) ∧
     (otherScheme ≠ hdr.SchemeID →
       (Spec.GoModel.StateCore.parseBlobHeaderCore enc 32 otherScheme keyIDOut).2.2.2.2.2.2 = 4) ∧
     (wrapKeyLen ≠ 32 →
       (Spec.GoModel.StateCore.parseBlobHeaderCore enc (wrapKeyLen : Int) hdr.SchemeID keyIDOut).2.2.2.2.2.2 = 2)) := by
  have hsch : Spec.GoModel.StateCore.validBlobSchemeCore schemeID = Spec.StatefulHBS.validBlobScheme schemeID.toNat := by
    unfold Spec.GoModel.StateCore.validBlobSchemeCore Spec.StatefulHBS.validBlobScheme
      Spec.StatefulHBS.schemeLMSNat Spec.StatefulHBS.schemeXMSSNat
    have h49 : (schemeID == 49) = (schemeID.toNat == 49) := by
      by_cases h : schemeID = 49
      · subst h; decide
      · have hne : schemeID.toNat ≠ 49 := fun hn => h (UInt16.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hn))
        rw [beq_false_of_ne h, beq_false_of_ne hne]
    have h50 : (schemeID == 50) = (schemeID.toNat == 50) := by
      by_cases h : schemeID = 50
      · subst h; decide
      · have hne : schemeID.toNat ≠ 50 := fun hn => h (UInt16.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hn))
        rw [beq_false_of_ne h, beq_false_of_ne hne]
    rw [h49, h50]
  have hwk : Spec.GoModel.StateCore.validWrapKeyLenCore (wrapKeyLen : Int) = Spec.StatefulHBS.validWrapKeyLen wrapKeyLen := by
    unfold Spec.GoModel.StateCore.validWrapKeyLenCore Spec.StatefulHBS.validWrapKeyLen Spec.StatefulHBS.wrapKeySizeNat
    by_cases h : wrapKeyLen = 32
    · subst h; decide
    · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
  have hcopyWK : let (wkOut, wkOk) := Spec.GoModel.StateCore.copyWrapKeyCore keyIDOut wrapSrc
      wkOk = Spec.StatefulHBS.validWrapKeyLen (sLen wrapSrc).toNat ∧
      (wkOk = true → wkOut.size = 32 ∧ ∀ i : Nat, i < 32 → getArr wkOut (i : Int) = sGet wrapSrc (i : Int)) := by
    unfold Spec.GoModel.StateCore.copyWrapKeyCore Spec.GoModel.StateCore.validWrapKeyLenCore
      Spec.StatefulHBS.validWrapKeyLen Spec.StatefulHBS.wrapKeySizeNat
    dsimp only
    have hsl : 0 ≤ sLen wrapSrc := Int.ofNat_nonneg wrapSrc.len
    by_cases h32 : (sLen wrapSrc).toNat = 32
    · have hb : (sLen wrapSrc == 32) = true := beq_iff_eq.mpr (by omega)
      rw [hb, h32]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by decide, fun _ => ?_⟩
      have hcp := blob_copy_to_arr keyIDOut wrapSrc 0 hout 32 (Nat.le_refl 32)
      dsimp only at hcp
      have hcongr : forRange (0 : Int) (32 : Int) keyIDOut (fun i dst => setArr dst i (sGet wrapSrc i)) =
          forRange (0 : Int) ((32 : Nat) : Int) keyIDOut (fun i dst => setArr dst i (sGet wrapSrc (((0 : Nat) : Int) + i))) := by
        have h32 : (32 : Int) = ((32 : Nat) : Int) := rfl
        rw [h32]
        apply forRange_congr_nat 32 keyIDOut
        intro k _ st
        rw [show (((0 : Nat) : Int) + (k : Int)) = (k : Int) by omega]
      rw [hcongr]
      refine ⟨hcp.1, fun i hi => ?_⟩
      have gi := hcp.2 i hi
      rw [Nat.zero_add] at gi
      exact gi
    · have hb : (sLen wrapSrc == 32) = false := beq_false_of_ne (by omega)
      rw [hb]
      simp only [Bool.not_false, ↓reduceIte]
      refine ⟨(beq_false_of_ne h32).symm, fun h => by cases h⟩
  have hseal : (let (tot, aad, ctOff, ctLen, err) := Spec.GoModel.StateCore.computeBlobSealLayoutCore (wrapKeyLen : Int) (ptLen : Int) schemeID
      (tot.toNat, aad.toNat, ctOff.toNat, ctLen.toNat, err.toNat) =
        Spec.StatefulHBS.computeBlobSealLayout wrapKeyLen ptLen schemeID.toNat) := by
    unfold Spec.GoModel.StateCore.computeBlobSealLayoutCore Spec.StatefulHBS.computeBlobSealLayout
      Spec.StatefulHBS.blobMaxPTSizeNat Spec.StatefulHBS.blobTagSizeNat Spec.StatefulHBS.blobHeaderSizeNat
      Spec.StatefulHBS.blobAADSizeNat Spec.StatefulHBS.blobErrOKNat Spec.StatefulHBS.blobErrInvalidInputNat
    rw [hwk, hsch]
    dsimp only
    cases h1 : (!Spec.StatefulHBS.validWrapKeyLen wrapKeyLen || !Spec.StatefulHBS.validBlobScheme schemeID.toNat)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hpt : ptLen = 0 ∨ 1048576 < ptLen
      · have hg : (decide ((ptLen : Int) ≤ 0) || decide (1048576 < (ptLen : Int))) = true := by
          rcases hpt with h0 | hhi
          · rw [decide_eq_true (show (ptLen : Int) ≤ 0 by omega)]; rfl
          · rw [decide_eq_true (show (1048576 : Int) < (ptLen : Int) by omega), Bool.or_true]
        rw [hg, if_pos rfl, if_pos hpt]; rfl
      · have hg : (decide ((ptLen : Int) ≤ 0) || decide (1048576 < (ptLen : Int))) = false := by
          rw [decide_eq_false (show ¬ ((ptLen : Int) ≤ 0) by omega),
            decide_eq_false (show ¬ ((1048576 : Int) < (ptLen : Int)) by omega)]; rfl
        rw [hg, if_neg (by decide), if_neg hpt]
        dsimp only
        have hc1 : ((ptLen : Int) + 16).toNat = ptLen + 16 := by omega
        have hc2 : (55 + ((ptLen : Int) + 16)).toNat = 55 + (ptLen + 16) := by omega
        rw [hc1, hc2]; rfl
    · simp only [↓reduceIte]; rfl
  have hbe16 : ∀ x : UInt16,
      ((u16ToU8 (divU16 x 256)).toNat, (u16ToU8 (remU16 x 256)).toNat) = Spec.StatefulHBS.encodeBE16 x.toNat := by
    intro x
    unfold u16ToU8 divU16 remU16 Spec.StatefulHBS.encodeBE16
    have hx : x.toNat < 65536 := x.toBitVec.isLt
    have hdiv : (x / (256 : UInt16)).toNat = x.toNat / 256 := rfl
    have hrem : (x % (256 : UInt16)).toNat = x.toNat % 256 := rfl
    have h1 : (x / (256 : UInt16)).toUInt8.toNat = (x.toNat / 256) % 256 := by
      change ((x / (256 : UInt16)).toNat) % 256 = _; rw [hdiv]
    have h2 : (x % (256 : UInt16)).toUInt8.toNat = x.toNat % 256 := by
      change ((x % (256 : UInt16)).toNat) % 256 = _; rw [hrem]; omega
    rw [if_neg (by decide), if_neg (by decide), h1, h2]
  have hschEnc : let encSch := Spec.GoModel.StateCore.encodeSchemeIDBECore schemeID
      ((getArr encSch 0).toNat, (getArr encSch 1).toNat) = Spec.StatefulHBS.encodeBE16 schemeID.toNat ∧
      Spec.StatefulHBS.decodeBE16 (getArr encSch 0).toNat (getArr encSch 1).toNat = schemeID.toNat := by
    unfold Spec.GoModel.StateCore.encodeSchemeIDBECore
    dsimp only
    have hmk : (mkArr 2 (0 : UInt8)).size = 2 := by decide
    have g0 : getArr (setArr (setArr (mkArr 2 0) 0 (u16ToU8 (divU16 schemeID 256))) 1 (u16ToU8 (remU16 schemeID 256))) 0 =
        u16ToU8 (divU16 schemeID 256) := by
      rw [getArr_setArr_ne_int _ 1 0 _ (by omega) (by omega) (by omega),
        getArr_setArr_same_int _ 0 _ (by omega) (by rw [hmk]; decide)]
    have g1 : getArr (setArr (setArr (mkArr 2 0) 0 (u16ToU8 (divU16 schemeID 256))) 1 (u16ToU8 (remU16 schemeID 256))) 1 =
        u16ToU8 (remU16 schemeID 256) := by
      rw [getArr_setArr_same_int _ 1 _ (by omega) (by rw [size_setArr, hmk]; decide)]
    rw [g0, g1]
    have he := hbe16 schemeID
    have hrt := Spec.StatefulHBS.decodeBE16_encodeBE16 schemeID.toNat schemeID.toBitVec.isLt
    dsimp only at hrt
    refine ⟨he, ?_⟩
    have hp1 : (u16ToU8 (divU16 schemeID 256)).toNat = (Spec.StatefulHBS.encodeBE16 schemeID.toNat).1 := congrArg Prod.fst he
    have hp2 : (u16ToU8 (remU16 schemeID 256)).toNat = (Spec.StatefulHBS.encodeBE16 schemeID.toNat).2 := congrArg Prod.snd he
    rw [hp1, hp2]
    exact hrt.2.2
  have hbe32 : ∀ v : UInt32,
      let p0 := u32ToU8 (divU32 v 16777216)
      let r1 := remU32 v 16777216
      let p1 := u32ToU8 (divU32 r1 65536)
      let r2 := remU32 r1 65536
      let p2 := u32ToU8 (divU32 r2 256)
      let p3 := u32ToU8 (remU32 r2 256)
      (p0.toNat, p1.toNat, p2.toNat, p3.toNat) = Spec.StatefulHBS.encodeBE32 v.toNat := by
    intro v
    unfold u32ToU8 divU32 remU32 Spec.StatefulHBS.encodeBE32
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_neg (by decide)]
    have hv : v.toNat < 4294967296 := v.toBitVec.isLt
    change (v.toNat / 16777216 % 256, v.toNat % 16777216 / 65536 % 256,
      v.toNat % 16777216 % 65536 / 256 % 256, v.toNat % 16777216 % 65536 % 256 % 256) =
      (v.toNat / 16777216 % 256, v.toNat / 65536 % 256, v.toNat / 256 % 256, v.toNat % 256)
    have h1 : v.toNat % 16777216 / 65536 % 256 = v.toNat / 65536 % 256 := by omega
    have h2 : v.toNat % 16777216 % 65536 / 256 % 256 = v.toNat / 256 % 256 := by omega
    have h3 : v.toNat % 16777216 % 65536 % 256 % 256 = v.toNat % 256 := by omega
    rw [h1, h2, h3]
  refine ⟨hsch, hwk, hcopyWK, hseal, hschEnc, ?_⟩
  unfold Spec.GoModel.StateCore.encodeBlobHeaderCore
  dsimp only
  rw [decide_eq_false (by omega), if_neg (by decide)]
  dsimp only
  have hd0 := sGet_sSet11 dst 71 80 81 83 1
    (u16ToU8 (divU16 hdr.SchemeID 256)) (u16ToU8 (remU16 hdr.SchemeID 256))
    (u32ToU8 (divU32 hdr.ParamID 16777216))
    (u32ToU8 (divU32 (remU32 hdr.ParamID 16777216) 65536))
    (u32ToU8 (divU32 (remU32 (remU32 hdr.ParamID 16777216) 65536) 256))
    (u32ToU8 (remU32 (remU32 (remU32 hdr.ParamID 16777216) 65536) 256))
    (by omega) (by omega)
  dsimp only at hd0
  generalize hd0Def : sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet (sSet dst 0 71) 1 80) 2 81) 3 83) 4 1)
    5 (u16ToU8 (divU16 hdr.SchemeID 256))) 6 (u16ToU8 (remU16 hdr.SchemeID 256)))
    7 (u32ToU8 (divU32 hdr.ParamID 16777216)))
    8 (u32ToU8 (divU32 (remU32 hdr.ParamID 16777216) 65536)))
    9 (u32ToU8 (divU32 (remU32 (remU32 hdr.ParamID 16777216) 65536) 256)))
    10 (u32ToU8 (remU32 (remU32 (remU32 hdr.ParamID 16777216) 65536) 256)) = d0 at hd0 ⊢
  have hd0Len : sLen d0 = sLen dst := hd0.1
  have hd0Off : d0.off = dst.off := hd0.2.1
  have hd0Sz : d0.data.size = dst.data.size := hd0.2.2.1
  have hloop1 := blob_write_loop d0 11 hdr.KeyID (by rw [hd0Len, hkey]; omega) (by rw [hd0Off, hd0Sz, hkey]; omega) 32 (by omega)
  dsimp only at hloop1
  generalize hd1Def : forRange (0 : Int) ((32 : Nat) : Int) d0 (fun i s => sSet s (((11 : Nat) : Int) + i) (getArr hdr.KeyID i)) = d1 at hloop1 ⊢
  have hloop2 := blob_write_loop d1 43 nonce (by rw [hloop1.1, hd0Len, hnonce]; omega) (by rw [hloop1.2.1, hloop1.2.2.1, hd0Off, hd0Sz, hnonce]; omega) 12 (by omega)
  dsimp only at hloop2
  generalize hencDef : forRange (0 : Int) ((12 : Nat) : Int) d1 (fun i s => sSet s (((43 : Nat) : Int) + i) (getArr nonce i)) = enc at hloop2 ⊢
  have hencLen : sLen enc = sLen dst := by rw [hloop2.1, hloop1.1, hd0Len]
  have hencBytes : ∀ i : Nat, i < 55 →
      (sGet enc (i : Int)).toNat =
        Spec.StatefulHBS.encodeBlobHeaderByte hdr.SchemeID.toNat hdr.ParamID.toNat
          (fun k => (getArr hdr.KeyID (k : Int)).toNat) (fun k => (getArr nonce (k : Int)).toNat) i := by
    intro i hi
    have he2 := hloop2.2.2.2 i (by rw [hloop1.1, hd0Len]; omega)
    rw [he2]
    by_cases h43 : 43 ≤ i
    · rw [if_pos ⟨h43, by omega⟩]
      unfold Spec.StatefulHBS.encodeBlobHeaderByte
      have hn : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ ¬ (11 ≤ i ∧ i < 43) := by omega
      simp only [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1,
        hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.2.1,
        hn.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, h43, hi, and_self]
    · rw [if_neg (by omega)]
      have he1 := hloop1.2.2.2 i (by rw [hd0Len]; omega)
      rw [he1]
      by_cases h11 : 11 ≤ i
      · rw [if_pos ⟨h11, by omega⟩]
        unfold Spec.StatefulHBS.encodeBlobHeaderByte
        have hn : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 := by omega
        have hlt43 : i < 43 := by omega
        simp only [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1,
          hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.2,
          ↓reduceIte, h11, hlt43, and_self]
      · rw [if_neg (by omega)]
        have h11lt : i < 11 := by omega
        have hs16 := hbe16 hdr.SchemeID
        have hs32 := hbe32 hdr.ParamID
        dsimp only at hs32
        match i, h11lt with
        | 0, _ => change (sGet d0 0).toNat = _; rw [hd0.2.2.2.1]; rfl
        | 1, _ => change (sGet d0 1).toNat = _; rw [hd0.2.2.2.2.1]; rfl
        | 2, _ => change (sGet d0 2).toNat = _; rw [hd0.2.2.2.2.2.1]; rfl
        | 3, _ => change (sGet d0 3).toNat = _; rw [hd0.2.2.2.2.2.2.1]; rfl
        | 4, _ => change (sGet d0 4).toNat = _; rw [hd0.2.2.2.2.2.2.2.1]; rfl
        | 5, _ => change (sGet d0 5).toNat = _; rw [hd0.2.2.2.2.2.2.2.2.1]; exact congrArg Prod.fst hs16
        | 6, _ => change (sGet d0 6).toNat = _; rw [hd0.2.2.2.2.2.2.2.2.2.1]; exact congrArg Prod.snd hs16
        | 7, _ => change (sGet d0 7).toNat = _; rw [hd0.2.2.2.2.2.2.2.2.2.2.1]; exact congrArg Prod.fst hs32
        | 8, _ => change (sGet d0 8).toNat = _; rw [hd0.2.2.2.2.2.2.2.2.2.2.2.1]; exact congrArg (fun x => x.2.1) hs32
        | 9, _ => change (sGet d0 9).toNat = _; rw [hd0.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact congrArg (fun x => x.2.2.1) hs32
        | 10, _ => change (sGet d0 10).toNat = _; rw [hd0.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact congrArg (fun x => x.2.2.2) hs32
  have hmagic : Spec.GoModel.StateCore.hasBlobMagicAndVersionCore enc = true := by
    unfold Spec.GoModel.StateCore.hasBlobMagicAndVersionCore
    dsimp only
    rw [hencLen, decide_eq_false (by omega), if_neg (by decide)]
    have b0 : sGet enc (0 : Int) = 71 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (hencBytes 0 (by decide)))
    have b1 : sGet enc (1 : Int) = 80 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (hencBytes 1 (by decide)))
    have b2 : sGet enc (2 : Int) = 81 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (hencBytes 2 (by decide)))
    have b3 : sGet enc (3 : Int) = 83 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (hencBytes 3 (by decide)))
    have b4 : sGet enc (4 : Int) = 1 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (hencBytes 4 (by decide)))
    rw [b0, b1, b2, b3, b4]; decide
  have hgotSch : (u8ToU16 (sGet enc 5) * 256 + u8ToU16 (sGet enc 6)) = hdr.SchemeID := by
    have h5 := hencBytes 5 (by decide)
    have h6 := hencBytes 6 (by decide)
    have hrt := Spec.StatefulHBS.decodeBE16_encodeBE16 hdr.SchemeID.toNat hdr.SchemeID.toBitVec.isLt
    dsimp only at hrt
    apply UInt16.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    change ((u8ToU16 (sGet enc 5) * 256).toNat + (u8ToU16 (sGet enc 6)).toNat) % 65536 = hdr.SchemeID.toNat
    have h6n : (u8ToU16 (sGet enc 6)).toNat = (Spec.StatefulHBS.encodeBE16 hdr.SchemeID.toNat).2 := h6
    have hm : (u8ToU16 (sGet enc 5) * 256).toNat = (sGet enc 5).toNat * 256 := by
      have hb : (sGet enc 5).toNat < 256 := (sGet enc 5).toBitVec.isLt
      have hu : (u8ToU16 (sGet enc 5)).toNat = (sGet enc 5).toNat := by
        unfold u8ToU16
        change ((sGet enc 5).toBitVec.setWidth 16).toNat = (sGet enc 5).toBitVec.toNat
        rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by omega)
      change ((u8ToU16 (sGet enc 5)).toNat * 256) % 65536 = _
      rw [hu]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm, show (sGet enc 5).toNat = (Spec.StatefulHBS.encodeBE16 hdr.SchemeID.toNat).1 from h5, h6n]
    have hdec := hrt.2.2
    unfold Spec.StatefulHBS.decodeBE16 at hdec
    rw [hdec]
    exact Nat.mod_eq_of_lt hdr.SchemeID.toBitVec.isLt
  have hgotPar : (((u8ToU32 (sGet enc 7) * 16777216 + u8ToU32 (sGet enc 8) * 65536) +
      u8ToU32 (sGet enc 9) * 256) + u8ToU32 (sGet enc 10)) = hdr.ParamID := by
    have h7 := hencBytes 7 (by decide)
    have h8 := hencBytes 8 (by decide)
    have h9 := hencBytes 9 (by decide)
    have h10 := hencBytes 10 (by decide)
    have hrt := Spec.StatefulHBS.decodeBE32_encodeBE32 hdr.ParamID.toNat hdr.ParamID.toBitVec.isLt
    dsimp only at hrt
    have hdec := hrt.2.2.2.2
    unfold Spec.StatefulHBS.decodeBE32 at hdec
    have h7n : (sGet enc 7).toNat = (Spec.StatefulHBS.encodeBE32 hdr.ParamID.toNat).1 := h7
    have h8n : (sGet enc 8).toNat = (Spec.StatefulHBS.encodeBE32 hdr.ParamID.toNat).2.1 := h8
    have h9n : (sGet enc 9).toNat = (Spec.StatefulHBS.encodeBE32 hdr.ParamID.toNat).2.2.1 := h9
    have h10n : (sGet enc 10).toNat = (Spec.StatefulHBS.encodeBE32 hdr.ParamID.toNat).2.2.2 := h10
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    have hb7 : (sGet enc 7).toNat < 256 := (sGet enc 7).toBitVec.isLt
    have hb8 : (sGet enc 8).toNat < 256 := (sGet enc 8).toBitVec.isLt
    have hb9 : (sGet enc 9).toNat < 256 := (sGet enc 9).toBitVec.isLt
    have hb10 : (sGet enc 10).toNat < 256 := (sGet enc 10).toBitVec.isLt
    have m7 : (u8ToU32 (sGet enc 7) * 16777216).toNat = (sGet enc 7).toNat * 16777216 := u32_mul_const_toNat _ 16777216 (by decide)
    have m8 : (u8ToU32 (sGet enc 8) * 65536).toNat = (sGet enc 8).toNat * 65536 := u32_mul_const_toNat _ 65536 (by decide)
    have m9 : (u8ToU32 (sGet enc 9) * 256).toNat = (sGet enc 9).toNat * 256 := u32_mul_const_toNat _ 256 (by decide)
    have m10 : (u8ToU32 (sGet enc 10)).toNat = (sGet enc 10).toNat := u8ToU32_toNat _
    have s1 := u32_add_toNat_no_overflow (u8ToU32 (sGet enc 7) * 16777216) (u8ToU32 (sGet enc 8) * 65536) (by rw [m7, m8]; omega)
    have s2 := u32_add_toNat_no_overflow (u8ToU32 (sGet enc 7) * 16777216 + u8ToU32 (sGet enc 8) * 65536) (u8ToU32 (sGet enc 9) * 256) (by rw [s1, m7, m8, m9]; omega)
    have s3 := u32_add_toNat_no_overflow ((u8ToU32 (sGet enc 7) * 16777216 + u8ToU32 (sGet enc 8) * 65536) + u8ToU32 (sGet enc 9) * 256) (u8ToU32 (sGet enc 10)) (by rw [s2, s1, m7, m8, m9, m10]; omega)
    change (((u8ToU32 (sGet enc 7) * 16777216 + u8ToU32 (sGet enc 8) * 65536) +
        u8ToU32 (sGet enc 9) * 256) + u8ToU32 (sGet enc 10)).toNat = hdr.ParamID.toNat
    rw [s3, s2, s1, m7, m8, m9, m10, h7n, h8n, h9n, h10n, hdec]
  have hcp := blob_copy_to_arr keyIDOut enc 11 hout 32 (Nat.le_refl 32)
  dsimp only at hcp
  refine ⟨rfl, hencBytes, hmagic, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.StateCore.parseBlobHeaderCore
    dsimp only
    have hg0 : (!Spec.GoModel.StateCore.validWrapKeyLenCore 32) = false := by decide
    have hg1 : (decide (sLen enc < 72) || !Spec.GoModel.StateCore.hasBlobMagicAndVersionCore enc) = false := by
      rw [hencLen, decide_eq_false (by omega), hmagic]; rfl
    rw [hg0, if_neg (by decide), hg1, if_neg (by decide), hgotSch, bne_self_eq_false, if_neg (by decide), hgotPar]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun i hi => ?_⟩
    have hgi := hcp.2 i hi
    have h32 : (32 : Int) = ((32 : Nat) : Int) := rfl
    have h11 : (11 : Int) = ((11 : Nat) : Int) := rfl
    rw [h32, h11, hgi]
    have hbi := hencBytes (11 + i) (by omega)
    unfold Spec.StatefulHBS.encodeBlobHeaderByte at hbi
    have hn : 11 + i ≠ 0 ∧ 11 + i ≠ 1 ∧ 11 + i ≠ 2 ∧ 11 + i ≠ 3 ∧ 11 + i ≠ 4 ∧ 11 + i ≠ 5 ∧
        11 + i ≠ 6 ∧ 11 + i ≠ 7 ∧ 11 + i ≠ 8 ∧ 11 + i ≠ 9 ∧ 11 + i ≠ 10 ∧ (11 ≤ 11 + i ∧ 11 + i < 43) := by omega
    simp only [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, hn.2.2.2.2.2.2.1,
      hn.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.2.2.2.1,
      hn.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte] at hbi
    have hsub : 11 + i - 11 = i := by omega
    rw [hsub] at hbi
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hbi)
  · intro hne
    unfold Spec.GoModel.StateCore.parseBlobHeaderCore
    dsimp only
    have hg0 : (!Spec.GoModel.StateCore.validWrapKeyLenCore 32) = false := by decide
    have hg1 : (decide (sLen enc < 72) || !Spec.GoModel.StateCore.hasBlobMagicAndVersionCore enc) = false := by
      rw [hencLen, decide_eq_false (by omega), hmagic]; rfl
    rw [hg0, if_neg (by decide), hg1, if_neg (by decide), hgotSch, bne_iff_ne.mpr (Ne.symm hne), if_pos rfl]
  · intro hbad
    unfold Spec.GoModel.StateCore.parseBlobHeaderCore Spec.GoModel.StateCore.validWrapKeyLenCore
    dsimp only
    have hb : ((wrapKeyLen : Int) == 32) = false := beq_false_of_ne (by omega)
    rw [hb, if_pos (by decide)]

#print axioms Spec.Refinement.Conservative.statecore_blobHeader_and_sealLayout_refines

-- =============================================================================
-- 6. RFC 8554 LMS / HSS Refinement (Spec.GoModel.LMS <-> Spec.StatefulHBS)
-- =============================================================================

/-- Abstraction map from extracted GoModel `lmsParamDims` to `Spec.StatefulHBS.LMSDimsSpec`. -/
def lmsDimsToSpec (d : Spec.GoModel.LMS.lmsParamDims) : Spec.StatefulHBS.LMSDimsSpec :=
  { lmsType := d.lmsType.toNat,
    otsType := d.otsType.toNat,
    levels := d.levels.toInt.toNat,
    m := d.m.toInt.toNat,
    h := d.h.toInt.toNat,
    w := d.w.toInt.toNat,
    p := d.p.toInt.toNat,
    ls := d.ls.toInt.toNat }

private theorem lms_validW_eq (w : Nat) :
    Spec.GoModel.LMS.validLMSWinternitzWCore (w : Int) = Spec.StatefulHBS.validLMSW w := by
  unfold Spec.GoModel.LMS.validLMSWinternitzWCore Spec.StatefulHBS.validLMSW
  have eqN : ∀ (ci : Int) (cn : Nat), ci = (cn : Int) → ((w : Int) == ci) = (w == cn) := by
    intro ci cn hci
    subst hci
    by_cases h : w = cn
    · subst h; simp only [beq_self_eq_true]
    · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
  rw [eqN 1 1 rfl, eqN 2 2 rfl, eqN 4 4 rfl, eqN 8 8 rfl]

private theorem lms_validM_eq (m : Nat) :
    Spec.GoModel.LMS.validLMSHashMCore (m : Int) = Spec.StatefulHBS.validLMSHashM m := by
  unfold Spec.GoModel.LMS.validLMSHashMCore Spec.StatefulHBS.validLMSHashM
  have eqN : ∀ (ci : Int) (cn : Nat), ci = (cn : Int) → ((m : Int) == ci) = (m == cn) := by
    intro ci cn hci
    subst hci
    by_cases h : m = cn
    · subst h; simp only [beq_self_eq_true]
    · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
  rw [eqN 24 24 rfl, eqN 32 32 rfl]

private theorem lms_div_loop (b base : Nat) (hbase : 0 < base) :
    ∀ k : Nat,
      forRange (0 : Int) (k : Int) (b : Int) (fun _ v => divInt v (base : Int)) =
        ((b / base ^ k : Nat) : Int) := by
  intro k
  induction k with
  | zero => rw [forRange_zero_nat, Nat.pow_zero, Nat.div_one]
  | succ k ih =>
    rw [forRange_succ_nat, ih, divInt_nonneg _ _ (Int.ofNat_nonneg _) (by omega)]
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rfl

private theorem lms_extractByteDigit_eq (b lane w : Nat)
    (hb : b < 256) (hw : Spec.StatefulHBS.validLMSW w = true) (hlane : lane < 8 / w) :
    (Spec.GoModel.LMS.lmsExtractByteDigitCore (b : Int) (lane : Int) (w : Int)).toNat =
      Spec.StatefulHBS.lmsByteDigit b lane w := by
  unfold Spec.StatefulHBS.validLMSW at hw
  simp only [Bool.or_eq_true, beq_iff_eq] at hw
  have hu32Nat : ∀ n : Nat, n < 256 → (u32 (n : Int)).toNat = n := by
    intro n hn
    change (BitVec.ofInt 32 (n : Int)).toNat = n
    rw [BitVec.toNat_ofInt]
    have hp32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    rfl
  rcases hw with ((rfl | rfl) | rfl) | rfl
  · unfold Spec.GoModel.LMS.lmsExtractByteDigitCore Spec.GoModel.LMS.lmsExtractW1DigitCore
      Spec.StatefulHBS.lmsByteDigit
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    have hsh : (7 : Int) - (lane : Int) = ((7 - lane : Nat) : Int) := by omega
    have h2 : (2 : Int) = ((2 : Nat) : Int) := rfl
    rw [hsh, show (fun (_ : Int) (v : Int) => divInt v 2) = (fun (_ : Int) (v : Int) => divInt v ((2 : Nat) : Int)) from rfl,
      lms_div_loop b 2 (by decide) (7 - lane), remInt_nonneg _ 2 (Int.ofNat_nonneg _) (by decide)]
    have hmod : (((b / 2 ^ (7 - lane) : Nat) : Int) % 2) = (((b / 2 ^ (7 - lane)) % 2 : Nat) : Int) := rfl
    rw [hmod, hu32Nat _ (by omega)]
    have hsub : 8 - 1 * (lane + 1) = 7 - lane := by omega
    rw [hsub]
  · unfold Spec.GoModel.LMS.lmsExtractByteDigitCore Spec.GoModel.LMS.lmsExtractW2DigitCore
      Spec.StatefulHBS.lmsByteDigit
    dsimp only
    rw [if_neg (by decide), if_neg (by decide), if_pos (show (((2 : Nat) : Int) == 2) = true from rfl)]
    have hsh : (3 : Int) - (lane : Int) = ((3 - lane : Nat) : Int) := by omega
    rw [hsh, show (fun (_ : Int) (v : Int) => divInt v 4) = (fun (_ : Int) (v : Int) => divInt v ((4 : Nat) : Int)) from rfl,
      lms_div_loop b 4 (by decide) (3 - lane), remInt_nonneg _ 4 (Int.ofNat_nonneg _) (by decide)]
    have hmod : (((b / 4 ^ (3 - lane) : Nat) : Int) % 4) = (((b / 4 ^ (3 - lane)) % 4 : Nat) : Int) := rfl
    rw [hmod, hu32Nat _ (by omega)]
    have hpow : 4 ^ (3 - lane) = 2 ^ (8 - 2 * (lane + 1)) := by
      have h4 : lane < 4 := hlane
      match lane, h4 with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
    rw [hpow]
  · unfold Spec.GoModel.LMS.lmsExtractByteDigitCore Spec.StatefulHBS.lmsByteDigit
    dsimp only
    rw [if_neg (by decide), if_pos (show (((4 : Nat) : Int) == 4) = true from rfl)]
    have h2 : lane < 2 := hlane
    match lane, h2 with
    | 0, _ =>
      rw [if_pos (show (((0 : Nat) : Int) == 0) = true from rfl), divInt_nonneg _ 16 (by omega) (by decide)]
      have hdiv : ((b : Int) / 16) = ((b / 16 : Nat) : Int) := rfl
      rw [hdiv, hu32Nat _ (by omega)]
      have hlt16 : b / 16 < 16 := by omega
      change b / 16 = (b / 16) % 16
      exact (Nat.mod_eq_of_lt hlt16).symm
    | 1, _ =>
      rw [if_neg (by decide), remInt_nonneg _ 16 (by omega) (by decide)]
      have hrem : ((b : Int) % 16) = ((b % 16 : Nat) : Int) := rfl
      rw [hrem, hu32Nat _ (by omega)]
      change b % 16 = (b / 1) % 16
      rw [Nat.div_one]
  · unfold Spec.GoModel.LMS.lmsExtractByteDigitCore Spec.StatefulHBS.lmsByteDigit
    dsimp only
    rw [if_pos (show (((8 : Nat) : Int) == 8) = true from rfl), hu32Nat b hb]
    have h1 : lane = 0 := by omega
    subst h1
    change b = (b / 1) % 256
    rw [Nat.div_one, Nat.mod_eq_of_lt hb]

private theorem lms_indexSplit_eq (idx w : Nat) :
    let (byteIdx, lane, ok) := Spec.GoModel.LMS.lmsIndexSplitCore (idx : Int) (w : Int)
    match Spec.StatefulHBS.lmsIndexSplit idx w with
    | none => ok = false ∧ byteIdx = 0 ∧ lane = 0
    | some (sb, sl) => ok = true ∧ byteIdx = (sb : Int) ∧ lane = (sl : Int) := by
  unfold Spec.GoModel.LMS.lmsIndexSplitCore Spec.StatefulHBS.lmsIndexSplit
  dsimp only
  have hnn : decide ((idx : Int) < 0) = false := decide_eq_false (by omega)
  by_cases hw8 : w = 8
  · subst hw8
    rw [hnn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hv : Spec.StatefulHBS.validLMSW 8 = true := by decide
    have h8 : (((8 : Nat) : Int) == 8) = true := by decide
    rw [hv, h8]
    simp only [↓reduceIte]
    exact ⟨trivial, by omega, by omega⟩
  · by_cases hw4 : w = 4
    · subst hw4
      rw [hnn]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hv : Spec.StatefulHBS.validLMSW 4 = true := by decide
      have h8 : (((4 : Nat) : Int) == 8) = false := by decide
      have h4 : (((4 : Nat) : Int) == 4) = true := by decide
      rw [hv, h8, h4]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [divInt_nonneg _ 2 (by omega) (by decide), remInt_nonneg _ 2 (by omega) (by decide)]
      exact ⟨trivial, rfl, rfl⟩
    · by_cases hw2 : w = 2
      · subst hw2
        rw [hnn]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hv : Spec.StatefulHBS.validLMSW 2 = true := by decide
        have h8 : (((2 : Nat) : Int) == 8) = false := by decide
        have h4 : (((2 : Nat) : Int) == 4) = false := by decide
        have h2 : (((2 : Nat) : Int) == 2) = true := by decide
        rw [hv, h8, h4, h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [divInt_nonneg _ 4 (by omega) (by decide), remInt_nonneg _ 4 (by omega) (by decide)]
        exact ⟨trivial, rfl, rfl⟩
      · by_cases hw1 : w = 1
        · subst hw1
          rw [hnn]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hv : Spec.StatefulHBS.validLMSW 1 = true := by decide
          have h8 : (((1 : Nat) : Int) == 8) = false := by decide
          have h4 : (((1 : Nat) : Int) == 4) = false := by decide
          have h2 : (((1 : Nat) : Int) == 2) = false := by decide
          have h1 : (((1 : Nat) : Int) == 1) = true := by decide
          rw [hv, h8, h4, h2, h1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [divInt_nonneg _ 8 (by omega) (by decide), remInt_nonneg _ 8 (by omega) (by decide)]
          exact ⟨trivial, rfl, rfl⟩
        · have hv : Spec.StatefulHBS.validLMSW w = false := by
            unfold Spec.StatefulHBS.validLMSW
            rw [beq_false_of_ne hw1, beq_false_of_ne hw2, beq_false_of_ne hw4, beq_false_of_ne hw8]; rfl
          have h8 : ((w : Int) == 8) = false := beq_false_of_ne (by omega)
          have h4 : ((w : Int) == 4) = false := beq_false_of_ne (by omega)
          have h2 : ((w : Int) == 2) = false := beq_false_of_ne (by omega)
          have h1 : ((w : Int) == 1) = false := beq_false_of_ne (by omega)
          rw [hnn, hv, h8, h4, h2, h1]
          simp only [Bool.false_eq_true, ↓reduceIte, and_self]

private theorem lms_coef_eq (s : GoSlice UInt8) (idx w : Nat) (hs : 0 ≤ sLen s) :
    let (d, ok) := Spec.GoModel.LMS.lmsCoefCore s (idx : Int) (w : Int)
    match Spec.StatefulHBS.lmsCoef (fun i => (sGet s (i : Int)).toNat) (sLen s).toNat idx w with
    | none => ok = false ∧ d = 0
    | some sd => ok = true ∧ d.toNat = sd := by
  unfold Spec.GoModel.LMS.lmsCoefCore Spec.StatefulHBS.lmsCoef
  dsimp only
  have hsp := lms_indexSplit_eq idx w
  rcases hspEq : Spec.GoModel.LMS.lmsIndexSplitCore (idx : Int) (w : Int) with ⟨r1, r2, r3⟩
  rw [hspEq] at hsp
  dsimp only at hsp ⊢
  cases hspec : Spec.StatefulHBS.lmsIndexSplit idx w with
  | none =>
    rw [hspec] at hsp
    dsimp only at hsp ⊢
    rw [hsp.1]
    simp only [Bool.not_false, Bool.true_or, ↓reduceIte, and_self]
  | some p =>
    rcases p with ⟨sb, sl⟩
    rw [hspec] at hsp
    dsimp only at hsp ⊢
    have hwValid : Spec.StatefulHBS.validLMSW w = true ∧ sl < 8 / w := by
      unfold Spec.StatefulHBS.lmsIndexSplit at hspec
      split at hspec
      · rename_i hw
        injection hspec with hpair
        have hsl : sl = idx % (8 / w) := (congrArg Prod.snd hpair).symm
        have hepb : 0 < 8 / w := by
          unfold Spec.StatefulHBS.validLMSW at hw
          simp only [Bool.or_eq_true, beq_iff_eq] at hw
          rcases hw with ((rfl | rfl) | rfl) | rfl <;> decide
        exact ⟨hw, by rw [hsl]; exact Nat.mod_lt idx hepb⟩
      · cases hspec
    rw [hsp.1, hsp.2.1, hsp.2.2]
    have hlt256 : (sGet s (sb : Int)).toNat < 256 := (sGet s (sb : Int)).toBitVec.isLt
    by_cases hbd : sb < (sLen s).toNat
    · have hg1 : ((!true || decide ((sb : Int) < 0)) || decide (sLen s ≤ (sb : Int))) = false := by
        rw [decide_eq_false (show ¬ ((sb : Int) < 0) by omega),
          decide_eq_false (show ¬ (sLen s ≤ (sb : Int)) by omega)]; rfl
      have hg2 : (decide (u8ToInt (sGet s (sb : Int)) < 0) || decide (255 < u8ToInt (sGet s (sb : Int)))) = false := by
        change (decide (((sGet s (sb : Int)).toNat : Int) < 0) || decide (255 < ((sGet s (sb : Int)).toNat : Int))) = false
        rw [decide_eq_false (show ¬ (((sGet s (sb : Int)).toNat : Int) < 0) by omega),
          decide_eq_false (show ¬ ((255 : Int) < ((sGet s (sb : Int)).toNat : Int)) by omega)]; rfl
      rw [if_pos ⟨hbd, hlt256⟩, hg1, if_neg (by decide), hg2, if_neg (by decide)]
      exact ⟨rfl, lms_extractByteDigit_eq (sGet s (sb : Int)).toNat sl w hlt256 hwValid.1 hwValid.2⟩
    · have hg1 : ((!true || decide ((sb : Int) < 0)) || decide (sLen s ≤ (sb : Int))) = true := by
        rw [decide_eq_true (show sLen s ≤ (sb : Int) by omega), Bool.or_true]
      rw [if_neg (fun h => hbd h.1), hg1, if_pos rfl]
      exact ⟨rfl, rfl⟩

theorem lms_winternitz_coef_and_span_refines
    (s : GoSlice UInt8) (digit idx w : Nat) (hs : 0 ≤ sLen s) :
    Spec.GoModel.LMS.validLMSWinternitzWCore (w : Int) = Spec.StatefulHBS.validLMSW w ∧
    Spec.GoModel.LMS.lmsMaxDigitCore (w : Int) = (Spec.StatefulHBS.lmsMaxDigit w : Int) ∧
    Spec.GoModel.LMS.lmsElemsPerByteCore (w : Int) = (Spec.StatefulHBS.lmsElemsPerByte w : Int) ∧
    (let (st, rem, ok) := Spec.GoModel.LMS.lmsChainVerifySpanCore (digit : Int) (w : Int)
     match Spec.StatefulHBS.lmsChainVerifySpan digit w with
     | none => ok = false ∧ st = 0 ∧ rem = 0
     | some (ss, sr) => ok = true ∧ st = (ss : Int) ∧ rem = (sr : Int) ∧ ss + sr = 2 ^ w - 1) ∧
    (let (d, ok) := Spec.GoModel.LMS.lmsCoefCore s (idx : Int) (w : Int)
     match Spec.StatefulHBS.lmsCoef (fun i => (sGet s (i : Int)).toNat) (sLen s).toNat idx w with
     | none => ok = false ∧ d = 0
     | some sd => ok = true ∧ d.toNat = sd ∧ sd < 2 ^ w) := by
  have hmax : Spec.GoModel.LMS.lmsMaxDigitCore (w : Int) = (Spec.StatefulHBS.lmsMaxDigit w : Int) := by
    unfold Spec.GoModel.LMS.lmsMaxDigitCore Spec.StatefulHBS.lmsMaxDigit Spec.StatefulHBS.validLMSW
    by_cases h1 : w = 1; · subst h1; decide
    by_cases h2 : w = 2; · subst h2; decide
    by_cases h4 : w = 4; · subst h4; decide
    by_cases h8 : w = 8; · subst h8; decide
    rw [if_neg (by intro h; simp only [beq_iff_eq] at h; exact h1 (by omega)),
      if_neg (by intro h; simp only [beq_iff_eq] at h; exact h2 (by omega)),
      if_neg (by intro h; simp only [beq_iff_eq] at h; exact h4 (by omega)),
      if_neg (by intro h; simp only [beq_iff_eq] at h; exact h8 (by omega)),
      beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h4, beq_false_of_ne h8]
    rfl
  have hepb : Spec.GoModel.LMS.lmsElemsPerByteCore (w : Int) = (Spec.StatefulHBS.lmsElemsPerByte w : Int) := by
    unfold Spec.GoModel.LMS.lmsElemsPerByteCore Spec.StatefulHBS.lmsElemsPerByte Spec.StatefulHBS.validLMSW
    by_cases h1 : w = 1; · subst h1; decide
    by_cases h2 : w = 2; · subst h2; decide
    by_cases h4 : w = 4; · subst h4; decide
    by_cases h8 : w = 8; · subst h8; decide
    rw [if_neg (by intro h; simp only [beq_iff_eq] at h; exact h1 (by omega)),
      if_neg (by intro h; simp only [beq_iff_eq] at h; exact h2 (by omega)),
      if_neg (by intro h; simp only [beq_iff_eq] at h; exact h4 (by omega)),
      if_neg (by intro h; simp only [beq_iff_eq] at h; exact h8 (by omega)),
      beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h4, beq_false_of_ne h8]
    rfl
  refine ⟨lms_validW_eq w, hmax, hepb, ?_, ?_⟩
  · unfold Spec.GoModel.LMS.lmsChainVerifySpanCore
    dsimp only
    rw [lms_validW_eq, hmax]
    cases hspec : Spec.StatefulHBS.lmsChainVerifySpan digit w with
    | none =>
      unfold Spec.StatefulHBS.lmsChainVerifySpan at hspec
      cases hw : Spec.StatefulHBS.validLMSW w
      · rw [if_pos (by decide)]; exact ⟨rfl, rfl, rfl⟩
      · rw [hw, Bool.true_and] at hspec
        split at hspec
        · cases hspec
        · rename_i hgt
          rw [if_neg (by decide)]
          have hgtN : Spec.StatefulHBS.lmsMaxDigit w < digit := by
            by_cases hle : digit ≤ Spec.StatefulHBS.lmsMaxDigit w
            · exact absurd (decide_eq_true hle) hgt
            · omega
          have hg : (decide ((digit : Int) < 0) || decide ((Spec.StatefulHBS.lmsMaxDigit w : Int) < (digit : Int))) = true := by
            rw [decide_eq_true (show (Spec.StatefulHBS.lmsMaxDigit w : Int) < (digit : Int) by omega), Bool.or_true]
          rw [hg, if_pos rfl]; exact ⟨rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨ss, sr⟩
      have htot := Spec.StatefulHBS.lmsChainVerifySpan_total digit w ss sr hspec
      have hmd : Spec.StatefulHBS.lmsMaxDigit w = 2 ^ w - 1 := by
        unfold Spec.StatefulHBS.lmsMaxDigit; rw [if_pos htot.1]
      rw [htot.1, if_neg (by decide)]
      have hdigLe : digit ≤ Spec.StatefulHBS.lmsMaxDigit w := by
        rw [hmd, ← htot.2.1]; exact htot.2.2.2
      have hg : (decide ((digit : Int) < 0) || decide ((Spec.StatefulHBS.lmsMaxDigit w : Int) < (digit : Int))) = false := by
        rw [decide_eq_false (show ¬ ((digit : Int) < 0) by omega),
          decide_eq_false (show ¬ ((Spec.StatefulHBS.lmsMaxDigit w : Int) < (digit : Int)) by omega)]; rfl
      rw [hg, if_neg (by decide)]
      dsimp only
      exact ⟨rfl, by omega, by omega, htot.2.2.1⟩
  · have hc := lms_coef_eq s idx w hs
    dsimp only at hc ⊢
    cases hspec : Spec.StatefulHBS.lmsCoef (fun i => (sGet s (i : Int)).toNat) (sLen s).toNat idx w with
    | none => rw [hspec] at hc; exact hc
    | some sd =>
      rw [hspec] at hc
      have hlt : sd < 2 ^ w := by
        unfold Spec.StatefulHBS.lmsCoef at hspec
        cases hsp : Spec.StatefulHBS.lmsIndexSplit idx w with
        | none => rw [hsp] at hspec; cases hspec
        | some p =>
          rw [hsp] at hspec; dsimp only at hspec
          split at hspec
          · injection hspec with heq; rw [← heq]; exact Spec.StatefulHBS.lmsByteDigit_lt _ _ w
          · cases hspec
      exact ⟨hc.1, hc.2, hlt⟩

#print axioms Spec.Refinement.Conservative.lms_winternitz_coef_and_span_refines

private theorem lms_scale_loop (sum : Nat) :
    ∀ ls : Nat,
      forRange (0 : Int) (ls : Int) (remInt (sum : Int) 65536) (fun _ res => remInt (res * 2) 65536) =
        (((sum * 2 ^ ls) % 65536 : Nat) : Int) := by
  intro ls
  induction ls with
  | zero =>
    rw [forRange_zero_nat, remInt_nonneg _ 65536 (by omega) (by decide), Nat.pow_zero, Nat.mul_one]
    rfl
  | succ ls ih =>
    rw [forRange_succ_nat, ih, remInt_nonneg _ 65536 (by omega) (by decide)]
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hmod : (((sum * 2 ^ ls) % 65536) * 2) % 65536 = (sum * 2 ^ ls * 2) % 65536 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    change ((((sum * 2 ^ ls) % 65536 * 2) % 65536 : Nat) : Int) = _
    rw [hmod]

private theorem lms_checksum_loop (q : GoSlice UInt8) (m w : Nat)
    (_ : Spec.StatefulHBS.validLMSHashM m = true) (hw : Spec.StatefulHBS.validLMSW w = true)
    (hq : (m : Int) ≤ sLen q) :
    ∀ u : Nat, u ≤ m * (8 / w) →
      forRange (0 : Int) (u : Int) (0 : Int) (fun i sum =>
        let (d, dok) := Spec.GoModel.LMS.lmsCoefCore q i (w : Int)
        if (dok && decide (u32ToInt d ≤ Spec.GoModel.LMS.lmsMaxDigitCore (w : Int))) then
          sum + (Spec.GoModel.LMS.lmsMaxDigitCore (w : Int) - u32ToInt d)
        else sum) =
      (Spec.StatefulHBS.rawChecksumSum
        (fun i => Spec.StatefulHBS.lmsByteDigit (sGet q ((i / (8 / w) : Nat) : Int)).toNat (i % (8 / w)) w)
        (2 ^ w - 1) u : Int) := by
  have hmd : Spec.GoModel.LMS.lmsMaxDigitCore (w : Int) = ((2 ^ w - 1 : Nat) : Int) := by
    have h1 := (lms_winternitz_coef_and_span_refines q 0 0 w (by omega)).2.1
    rw [h1]; unfold Spec.StatefulHBS.lmsMaxDigit; rw [if_pos hw]
  intro u hu
  induction u with
  | zero =>
    rw [forRange_zero_nat]; rfl
  | succ u ih =>
    rw [forRange_succ_nat, ih (by omega)]
    unfold Spec.StatefulHBS.rawChecksumSum
    have hc := lms_coef_eq q u w (by omega)
    dsimp only at hc
    have hbyteLt : u / (8 / w) < m := by
      have hepb : 0 < 8 / w := by
        unfold Spec.StatefulHBS.validLMSW at hw
        simp only [Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with ((rfl | rfl) | rfl) | rfl <;> decide
      have hdm := Nat.div_add_mod u (8 / w)
      by_cases hlt : u / (8 / w) < m
      · exact hlt
      · have hle : m * (8 / w) ≤ (u / (8 / w)) * (8 / w) := Nat.mul_le_mul (by omega) (Nat.le_refl _)
        rw [Nat.mul_comm (8 / w) (u / (8 / w))] at hdm
        omega
    have hspec : Spec.StatefulHBS.lmsCoef (fun i => (sGet q (i : Int)).toNat) (sLen q).toNat u w =
        some (Spec.StatefulHBS.lmsByteDigit (sGet q ((u / (8 / w) : Nat) : Int)).toNat (u % (8 / w)) w) := by
      unfold Spec.StatefulHBS.lmsCoef Spec.StatefulHBS.lmsIndexSplit
      rw [if_pos hw]
      dsimp only
      have h1 : u / (8 / w) < (sLen q).toNat := by omega
      have h2 : (sGet q ((u / (8 / w) : Nat) : Int)).toNat < 256 := (sGet q _).toBitVec.isLt
      rw [if_pos ⟨h1, h2⟩]
    rw [hspec] at hc
    rcases hce : Spec.GoModel.LMS.lmsCoefCore q (u : Int) (w : Int) with ⟨d, dok⟩
    rw [hce] at hc
    dsimp only at hc ⊢
    have hlt2w := Spec.StatefulHBS.lmsByteDigit_lt (sGet q ((u / (8 / w) : Nat) : Int)).toNat (u % (8 / w)) w
    rw [hmd]
    have hcond : (dok && decide (u32ToInt d ≤ ((2 ^ w - 1 : Nat) : Int))) = true := by
      rw [hc.1, Bool.true_and]
      change decide ((d.toNat : Int) ≤ ((2 ^ w - 1 : Nat) : Int)) = true
      rw [hc.2]
      exact decide_eq_true (by omega)
    rw [hcond, if_pos rfl]
    change _ + (((2 ^ w - 1 : Nat) : Int) - (d.toNat : Int)) = _
    rw [hc.2]
    have hdLe : Spec.StatefulHBS.lmsByteDigit (sGet q ((u / (8 / w) : Nat) : Int)).toNat (u % (8 / w)) w ≤ 2 ^ w - 1 := by omega
    rw [Int.ofNat_add, Int.ofNat_sub hdLe]
    cases u <;> rfl

theorem lms_checksum_and_antiforgery_refines
    (q q1 q2 : GoSlice UInt8) (m w ls : Nat)
    (hq : 0 ≤ sLen q) (hq1 : (m : Int) ≤ sLen q1) (hq2 : (m : Int) ≤ sLen q2) :
    Spec.GoModel.LMS.validLMSHashMCore (m : Int) = Spec.StatefulHBS.validLMSHashM m ∧
    (let (csum, ok) := Spec.GoModel.LMS.lmsChecksumCore q (m : Int) (w : Int) (ls : Int)
     match Spec.StatefulHBS.lmsChecksum (fun i => (sGet q (i : Int)).toNat) (sLen q).toNat m w ls with
     | none => ok = false ∧ csum = 0
     | some sc => ok = true ∧ csum.toNat = sc) ∧
    (Spec.StatefulHBS.validLMSHashM m = true → Spec.StatefulHBS.validLMSW w = true →
      (∀ i : Nat, i < m * (8 / w) →
        (Spec.GoModel.LMS.lmsCoefCore q1 (i : Int) (w : Int)).1.toNat ≤
        (Spec.GoModel.LMS.lmsCoefCore q2 (i : Int) (w : Int)).1.toNat) →
      (∃ j : Nat, j < m * (8 / w) ∧
        (Spec.GoModel.LMS.lmsCoefCore q1 (j : Int) (w : Int)).1.toNat <
        (Spec.GoModel.LMS.lmsCoefCore q2 (j : Int) (w : Int)).1.toNat) →
      (Spec.GoModel.LMS.lmsChecksumCore q2 (m : Int) (w : Int) 0).1.toNat <
      (Spec.GoModel.LMS.lmsChecksumCore q1 (m : Int) (w : Int) 0).1.toNat ∧
      ∃ pos : Nat, pos < 16 / w ∧
        ((Spec.GoModel.LMS.lmsChecksumCore q2 (m : Int) (w : Int) 0).1.toNat / (2 ^ w) ^ pos) % (2 ^ w) <
        ((Spec.GoModel.LMS.lmsChecksumCore q1 (m : Int) (w : Int) 0).1.toNat / (2 ^ w) ^ pos) % (2 ^ w)) := by
  have hcsumEq : ∀ (buf : GoSlice UInt8) (lsv : Nat), 0 ≤ sLen buf →
      let (csum, ok) := Spec.GoModel.LMS.lmsChecksumCore buf (m : Int) (w : Int) (lsv : Int)
      match Spec.StatefulHBS.lmsChecksum (fun i => (sGet buf (i : Int)).toNat) (sLen buf).toNat m w lsv with
      | none => ok = false ∧ csum = 0
      | some sc => ok = true ∧ csum.toNat = sc := by
    intro buf lsv hbuf
    unfold Spec.GoModel.LMS.lmsChecksumCore Spec.GoModel.LMS.validLMSChecksumInputsCore
      Spec.StatefulHBS.lmsChecksum
    dsimp only
    rw [lms_validM_eq, lms_validW_eq]
    have hls0 : decide ((0 : Int) ≤ (lsv : Int)) = true := decide_eq_true (by omega)
    have hls15 : decide ((lsv : Int) ≤ 15) = decide (lsv ≤ 15) := by
      by_cases h : lsv ≤ 15
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    have hmq : decide ((m : Int) ≤ sLen buf) = decide (m ≤ (sLen buf).toNat) := by
      by_cases h : m ≤ (sLen buf).toNat
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    rw [hls0, Bool.and_true, hls15, hmq]
    cases hok : (((Spec.StatefulHBS.validLMSHashM m && Spec.StatefulHBS.validLMSW w) &&
        decide (lsv ≤ 15)) && decide (m ≤ (sLen buf).toNat))
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, and_self]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hmV := hok.1.1.1
      have hwV := hok.1.1.2
      have hmqI : (m : Int) ≤ sLen buf := by omega
      have hepb : Spec.GoModel.LMS.lmsElemsPerByteCore (w : Int) = ((8 / w : Nat) : Int) := by
        have h1 := (lms_winternitz_coef_and_span_refines buf 0 0 w hbuf).2.2.1
        rw [h1]; unfold Spec.StatefulHBS.lmsElemsPerByte; rw [if_pos hwV]
      rw [hepb]
      have hmul : (m : Int) * ((8 / w : Nat) : Int) = ((m * (8 / w) : Nat) : Int) := by omega
      rw [hmul, lms_checksum_loop buf m w hmV hwV hmqI (m * (8 / w)) (Nat.le_refl _)]
      unfold Spec.GoModel.LMS.lmsScaleChecksumCore Spec.StatefulHBS.lmsScaleChecksum Spec.StatefulHBS.lmsRawChecksum
      dsimp only
      rw [lms_scale_loop _ lsv]
      refine ⟨trivial, ?_⟩
      change (BitVec.ofInt 16 (((Spec.StatefulHBS.rawChecksumSum _ (2 ^ w - 1) (m * (8 / w)) * 2 ^ lsv) % 65536 : Nat) : Int)).toNat = _
      rw [BitVec.toNat_ofInt]
      have hp16 : ((2 ^ 16 : Nat) : Int) = 65536 := by decide
      have hlt : (Spec.StatefulHBS.rawChecksumSum
          (fun i => Spec.StatefulHBS.lmsByteDigit (sGet buf ((i / (8 / w) : Nat) : Int)).toNat (i % (8 / w)) w)
          (2 ^ w - 1) (m * (8 / w)) * 2 ^ lsv) % 65536 < 65536 := Nat.mod_lt _ (by decide)
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      rfl
  refine ⟨lms_validM_eq m, hcsumEq q ls hq, ?_⟩
  intro hmV hwV hle hstrict
  have hcoefEq : ∀ (buf : GoSlice UInt8) (i : Nat), (m : Int) ≤ sLen buf → i < m * (8 / w) →
      (Spec.GoModel.LMS.lmsCoefCore buf (i : Int) (w : Int)).1.toNat =
        Spec.StatefulHBS.lmsByteDigit (sGet buf ((i / (8 / w) : Nat) : Int)).toNat (i % (8 / w)) w := by
    intro buf i hbl hi
    have hc := lms_coef_eq buf i w (by omega)
    dsimp only at hc
    have hbyteLt : i / (8 / w) < m := by
      have hepb : 0 < 8 / w := by
        unfold Spec.StatefulHBS.validLMSW at hwV
        simp only [Bool.or_eq_true, beq_iff_eq] at hwV
        rcases hwV with ((rfl | rfl) | rfl) | rfl <;> decide
      have hdm := Nat.div_add_mod i (8 / w)
      by_cases hlt : i / (8 / w) < m
      · exact hlt
      · have hle2 : m * (8 / w) ≤ (i / (8 / w)) * (8 / w) := Nat.mul_le_mul (by omega) (Nat.le_refl _)
        rw [Nat.mul_comm (8 / w) (i / (8 / w))] at hdm; omega
    have hsp : Spec.StatefulHBS.lmsCoef (fun k => (sGet buf (k : Int)).toNat) (sLen buf).toNat i w =
        some (Spec.StatefulHBS.lmsByteDigit (sGet buf ((i / (8 / w) : Nat) : Int)).toNat (i % (8 / w)) w) := by
      unfold Spec.StatefulHBS.lmsCoef Spec.StatefulHBS.lmsIndexSplit
      rw [if_pos hwV]; dsimp only
      rw [if_pos ⟨by omega, (sGet buf _).toBitVec.isLt⟩]
    rw [hsp] at hc
    exact hc.2
  have hleSpec : ∀ i : Nat, i < m * (8 / w) →
      Spec.StatefulHBS.lmsByteDigit (sGet q1 ((i / (8 / w) : Nat) : Int)).toNat (i % (8 / w)) w ≤
      Spec.StatefulHBS.lmsByteDigit (sGet q2 ((i / (8 / w) : Nat) : Int)).toNat (i % (8 / w)) w := by
    intro i hi
    rw [← hcoefEq q1 i hq1 hi, ← hcoefEq q2 i hq2 hi]
    exact hle i hi
  have hstrSpec : ∃ j : Nat, j < m * (8 / w) ∧
      Spec.StatefulHBS.lmsByteDigit (sGet q1 ((j / (8 / w) : Nat) : Int)).toNat (j % (8 / w)) w <
      Spec.StatefulHBS.lmsByteDigit (sGet q2 ((j / (8 / w) : Nat) : Int)).toNat (j % (8 / w)) w := by
    rcases hstrict with ⟨j, hj, hlt⟩
    refine ⟨j, hj, ?_⟩
    rw [← hcoefEq q1 j hq1 hj, ← hcoefEq q2 j hq2 hj]
    exact hlt
  have haf := Spec.StatefulHBS.lmsRawChecksum_antiforgery
    (fun i => (sGet q1 (i : Int)).toNat) (fun i => (sGet q2 (i : Int)).toNat) m w hmV hwV hleSpec hstrSpec
  have hlt1 := (Spec.StatefulHBS.lmsRawChecksum_lt_u16 (fun i => (sGet q1 (i : Int)).toNat) m w hmV hwV).2
  have hlt2 := (Spec.StatefulHBS.lmsRawChecksum_lt_u16 (fun i => (sGet q2 (i : Int)).toNat) m w hmV hwV).2
  have hc1 := hcsumEq q1 0 (by omega)
  have hc2 := hcsumEq q2 0 (by omega)
  dsimp only at hc1 hc2
  have hsp1 : Spec.StatefulHBS.lmsChecksum (fun i => (sGet q1 (i : Int)).toNat) (sLen q1).toNat m w 0 =
      some (Spec.StatefulHBS.lmsRawChecksum (fun i => (sGet q1 (i : Int)).toNat) m w) := by
    unfold Spec.StatefulHBS.lmsChecksum Spec.StatefulHBS.lmsScaleChecksum
    rw [hmV, hwV, decide_eq_true (by decide), decide_eq_true (by omega)]
    simp only [Bool.and_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hlt1]
  have hsp2 : Spec.StatefulHBS.lmsChecksum (fun i => (sGet q2 (i : Int)).toNat) (sLen q2).toNat m w 0 =
      some (Spec.StatefulHBS.lmsRawChecksum (fun i => (sGet q2 (i : Int)).toNat) m w) := by
    unfold Spec.StatefulHBS.lmsChecksum Spec.StatefulHBS.lmsScaleChecksum
    rw [hmV, hwV, decide_eq_true (by decide), decide_eq_true (by omega)]
    simp only [Bool.and_true, ↓reduceIte, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hlt2]
  rw [hsp1] at hc1; rw [hsp2] at hc2
  have h0 : (0 : Int) = ((0 : Nat) : Int) := rfl
  rw [h0, hc1.2, hc2.2]
  exact haf

#print axioms Spec.Refinement.Conservative.lms_checksum_and_antiforgery_refines

private theorem forRangeCtl_step {σ ρ : Type} (start stop : Int) (st : σ)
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
      change (match body start st with | LoopCtl.cont next => _ | LoopCtl.brk next => LoopCtl.brk next | LoopCtl.ret r => LoopCtl.ret r) = _
      rw [hstep]; rfl
    | brk next =>
      dsimp only
      change (match body start st with | LoopCtl.cont next => _ | LoopCtl.brk next => LoopCtl.brk next | LoopCtl.ret r => LoopCtl.ret r) = _
      rw [hstep]
    | ret r =>
      dsimp only
      change (match body start st with | LoopCtl.cont next => _ | LoopCtl.brk next => LoopCtl.brk next | LoopCtl.ret r => LoopCtl.ret r) = _
      rw [hstep]

private theorem forRangeCtl_empty {σ ρ : Type} (start stop : Int) (st : σ)
    (body : Int → σ → LoopCtl σ ρ) (h : ¬ (start < stop)) :
    forRangeCtl start stop st body = .cont st := by
  unfold forRangeCtl; rw [if_neg h]

private theorem lms_treeBuffer_loop (stop : Int) :
    ∀ k b : Nat, b + k ≤ 25 → stop = (b : Int) + (k : Int) →
      forRangeCtl (b : Int) stop ((2 ^ b : Nat) : Int) (fun _ leaves =>
        if decide (16777216 < leaves) then LoopCtl.ret ((0 : Int), (0 : Int), false)
        else LoopCtl.cont (leaves * 2)) =
      LoopCtl.cont ((2 ^ (b + k) : Nat) : Int) := by
  intro k
  induction k with
  | zero => intro b _ hst; rw [forRangeCtl_empty _ _ _ _ (by omega), Nat.add_zero]
  | succ k ih =>
    intro b hbk hst
    rw [forRangeCtl_step _ _ _ _ (by omega)]
    have h2le : 2 ^ b ≤ 16777216 :=
      Nat.le_trans (Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (show b ≤ 24 by omega)) (by decide)
    rw [decide_eq_false (show ¬ ((16777216 : Int) < ((2 ^ b : Nat) : Int)) by omega), if_neg (by decide)]
    dsimp only
    have hmul : ((2 ^ b : Nat) : Int) * 2 = ((2 ^ (b + 1) : Nat) : Int) := by
      rw [Nat.pow_succ]; simp only [Int.ofNat_mul]; rfl
    have hb1 : (b : Int) + 1 = ((b + 1 : Nat) : Int) := by omega
    rw [hmul, hb1, ih (b + 1) (by omega) (by omega)]
    have hadd : b + 1 + k = b + (k + 1) := by omega
    rw [hadd]

private theorem lms_treeBuffer_valid (h m : Nat)
    (hok : 1 ≤ h ∧ h ≤ 25 ∧ Spec.StatefulHBS.validLMSHashM m = true) :
    let (leaves, tot, ok) := Spec.GoModel.LMS.lmsTreeBufferBytesCore (h : Int) (m : Int)
    match Spec.StatefulHBS.lmsTreeBufferBytes h m with
    | none => ok = false ∧ leaves = 0 ∧ tot = 0
    | some (sl, st) => ok = true ∧ leaves = (sl : Int) ∧ tot = (st : Int) := by
  unfold Spec.GoModel.LMS.lmsTreeBufferBytesCore Spec.StatefulHBS.lmsTreeBufferBytes
  dsimp only
  have hmV : Spec.GoModel.LMS.validLMSHashMCore (m : Int) = true := by
    rw [lms_validM_eq]; exact hok.2.2
  have hg : ((decide ((h : Int) < 1) || decide (25 < (h : Int))) || !Spec.GoModel.LMS.validLMSHashMCore (m : Int)) = false := by
    rw [decide_eq_false (show ¬ ((h : Int) < 1) by omega),
      decide_eq_false (show ¬ ((25 : Int) < (h : Int)) by omega), hmV]; rfl
  rw [if_pos hok, hg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hl : forRangeCtl (0 : Int) (h : Int) (1 : Int) (fun _ leaves =>
      if decide (16777216 < leaves) then LoopCtl.ret ((0 : Int), (0 : Int), false)
      else LoopCtl.cont (leaves * 2)) = LoopCtl.cont ((2 ^ h : Nat) : Int) := by
    have hloop := lms_treeBuffer_loop (h : Int) h 0 (by omega) (by omega)
    simp only [Nat.pow_zero, Nat.zero_add] at hloop
    exact hloop
  rw [hl]; dsimp only
  have hcond : (((m : Int) == 32) && decide (33554431 < ((2 ^ h : Nat) : Int))) = decide (m = 32 ∧ 33554431 < 2 ^ h) := by
    by_cases hc : m = 32 ∧ 33554431 < 2 ^ h
    · rw [decide_eq_true hc, hc.1, show (((32 : Nat) : Int) == 32) = true by decide,
        decide_eq_true (show (33554431 : Int) < ((2 ^ h : Nat) : Int) by omega)]; rfl
    · rw [decide_eq_false hc]
      by_cases hm32 : m = 32
      · subst hm32
        rw [show (((32 : Nat) : Int) == 32) = true by decide,
          decide_eq_false (show ¬ ((33554431 : Int) < ((2 ^ h : Nat) : Int)) by omega)]; rfl
      · rw [beq_false_of_ne (show (m : Int) ≠ 32 by omega)]; rfl
  by_cases hc : m = 32 ∧ 33554431 < 2 ^ h
  · rw [if_pos hc, hcond, decide_eq_true hc, if_pos rfl]
    exact ⟨rfl, rfl, rfl⟩
  · rw [if_neg hc, hcond, decide_eq_false hc, if_neg (by decide)]
    exact ⟨rfl, rfl, by simp only [Int.ofNat_mul]; rfl⟩

theorem lms_authStep_and_treeBuffer_refines
    (nodeIdx : UInt32) (leaves h m nodeLen idx off : Nat) (b : GoSlice UInt8)
    (hb : 0 ≤ sLen b) :
    (let (sib, par, isR, ok) := Spec.GoModel.LMS.lmsAuthStepCore nodeIdx (leaves : Int)
     match Spec.StatefulHBS.lmsAuthStep nodeIdx.toNat leaves with
     | none => ok = false ∧ sib = 0 ∧ par = 0 ∧ isR = false
     | some (ss, sp, sr) =>
       ok = true ∧ sib.toNat = ss ∧ par.toNat = sp ∧ isR = sr ∧
       Spec.GoModel.LMS.lmsAuthStepCore sib (leaves : Int) = (nodeIdx, par, !isR, true)) ∧
    (let (lv, tot, ok) := Spec.GoModel.LMS.lmsTreeBufferBytesCore (h : Int) (m : Int)
     match Spec.StatefulHBS.lmsTreeBufferBytes h m with
     | none => ok = false ∧ lv = 0 ∧ tot = 0
     | some (sl, st) => ok = true ∧ lv = (sl : Int) ∧ tot = (st : Int) ∧ st ≤ 2147483647) ∧
    (let (lo, hi, ok) := Spec.GoModel.LMS.lmsNodeSliceBoundsCore (nodeLen : Int) (idx : Int) (m : Int)
     match Spec.StatefulHBS.lmsNodeSliceBounds nodeLen idx m with
     | none => ok = false ∧ lo = 0 ∧ hi = 0
     | some (slo, shi) => ok = true ∧ lo = (slo : Int) ∧ hi = (shi : Int) ∧ shi ≤ nodeLen) ∧
    (off + 4 ≤ (sLen b).toNat →
      let (val, ok) := Spec.GoModel.LMS.lmsReadU32BECore b (off : Int)
      ok = true ∧
      val.toNat = Spec.StatefulHBS.decodeBE32
        (sGet b (off : Int)).toNat (sGet b ((off : Int) + 1)).toNat
        (sGet b ((off : Int) + 2)).toNat (sGet b ((off : Int) + 3)).toNat) := by
  have hauth : ∀ (ni : UInt32),
      let (sib, par, isR, ok) := Spec.GoModel.LMS.lmsAuthStepCore ni (leaves : Int)
      match Spec.StatefulHBS.lmsAuthStep ni.toNat leaves with
      | none => ok = false ∧ sib = 0 ∧ par = 0 ∧ isR = false
      | some (ss, sp, sr) => ok = true ∧ sib.toNat = ss ∧ par.toNat = sp ∧ isR = sr := by
    intro ni
    unfold Spec.GoModel.LMS.lmsAuthStepCore Spec.StatefulHBS.lmsAuthStep
    dsimp only
    by_cases hcond : 2 ≤ leaves ∧ leaves ≤ 33554432 ∧ 2 ≤ ni.toNat ∧ ni.toNat < 2 * leaves
    · rw [if_pos hcond]
      have hu2l : (u32 (2 * (leaves : Int))).toNat = 2 * leaves := by
        change (BitVec.ofInt 32 (2 * (leaves : Int))).toNat = 2 * leaves
        rw [BitVec.toNat_ofInt]
        have hp32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      have hg : (((decide ((leaves : Int) < 2) || decide (33554432 < (leaves : Int))) ||
          decide (ni < 2)) || decide (u32 (2 * (leaves : Int)) ≤ ni)) = false := by
        have h1 : decide ((leaves : Int) < 2) = false := decide_eq_false (by omega)
        have h2 : decide (33554432 < (leaves : Int)) = false := decide_eq_false (by omega)
        have h3 : decide (ni < 2) = false := decide_eq_false (show ¬ (ni.toNat < 2) by omega)
        have h4 : decide (u32 (2 * (leaves : Int)) ≤ ni) = false :=
          decide_eq_false (show ¬ ((u32 (2 * (leaves : Int))).toNat ≤ ni.toNat) by rw [hu2l]; omega)
        rw [h1, h2, h3, h4]; rfl
      rw [hg]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hdiv : (divU32 ni 2).toNat = ni.toNat / 2 := by
        unfold divU32; rw [if_neg (by decide)]; rfl
      have hrem : (remU32 ni 2).toNat = ni.toNat % 2 := by
        unfold remU32; rw [if_neg (by decide)]; rfl
      by_cases hodd : ni.toNat % 2 = 1
      · have hbeq : (remU32 ni 2 == 1) = true := beq_iff_eq.mpr
          (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (show (remU32 ni 2).toNat = 1 by rw [hrem]; exact hodd)))
        rw [if_pos hodd, hbeq]
        simp only [↓reduceIte]
        have hsub : (ni - 1).toNat = ni.toNat - 1 :=
          u32_sub_toNat_of_le ni 1 (by change 1 ≤ ni.toNat; omega)
        exact ⟨trivial, hsub, hdiv, trivial⟩
      · have hbeq : (remU32 ni 2 == 1) = false := beq_false_of_ne (fun h => hodd (by rw [← hrem, h]; rfl))
        rw [if_neg hodd, hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hadd : (ni + 1).toNat = ni.toNat + 1 :=
          u32_add_toNat_no_overflow ni 1 (by change ni.toNat + 1 < 4294967296; omega)
        exact ⟨trivial, hadd, hdiv, trivial⟩
    · rw [if_neg hcond]
      have hg : (((decide ((leaves : Int) < 2) || decide (33554432 < (leaves : Int))) ||
          decide (ni < 2)) || decide (u32 (2 * (leaves : Int)) ≤ ni)) = true := by
        by_cases h1 : leaves < 2
        · rw [decide_eq_true (show (leaves : Int) < 2 by omega)]; rfl
        · by_cases h2 : 33554432 < leaves
          · rw [decide_eq_true (show (33554432 : Int) < (leaves : Int) by omega), Bool.or_true]; rfl
          · by_cases h3 : ni.toNat < 2
            · have h3' : decide (ni < 2) = true := decide_eq_true h3
              rw [h3', Bool.or_true]; rfl
            · have hu2l : (u32 (2 * (leaves : Int))).toNat = 2 * leaves := by
                change (BitVec.ofInt 32 (2 * (leaves : Int))).toNat = 2 * leaves
                rw [BitVec.toNat_ofInt]
                have hp32 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
                rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
              have h4 : decide (u32 (2 * (leaves : Int)) ≤ ni) = true :=
                decide_eq_true (show (u32 (2 * (leaves : Int))).toNat ≤ ni.toNat by rw [hu2l]; omega)
              rw [h4, Bool.or_true]
      rw [hg, if_pos rfl]
      exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ha1 := hauth nodeIdx
    dsimp only at ha1 ⊢
    cases hspec : Spec.StatefulHBS.lmsAuthStep nodeIdx.toNat leaves with
    | none => rw [hspec] at ha1; exact ha1
    | some p =>
      rcases p with ⟨ss, sp, sr⟩
      rw [hspec] at ha1
      have hinv := Spec.StatefulHBS.lmsAuthStep_invariants nodeIdx.toNat leaves ss sp sr hspec
      have ha2 := hauth (Spec.GoModel.LMS.lmsAuthStepCore nodeIdx (leaves : Int)).1
      dsimp only at ha2
      rw [ha1.2.1, hinv.2.2.2.2.2.2] at ha2
      refine ⟨ha1.1, ha1.2.1, ha1.2.2.1, ha1.2.2.2, ?_⟩
      cases hst2 : Spec.GoModel.LMS.lmsAuthStepCore (Spec.GoModel.LMS.lmsAuthStepCore nodeIdx (leaves : Int)).1 (leaves : Int) with
      | mk s2 r2 =>
        rcases r2 with ⟨p2, ir2, ok2⟩
        rw [hst2] at ha2
        dsimp only at ha2
        have hs2 : s2 = nodeIdx := UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ha2.2.1)
        have hp2 : p2 = (Spec.GoModel.LMS.lmsAuthStepCore nodeIdx (leaves : Int)).2.1 :=
          UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (ha2.2.2.1.trans ha1.2.2.1.symm))
        have hir2 : ir2 = !(Spec.GoModel.LMS.lmsAuthStepCore nodeIdx (leaves : Int)).2.2.1 := by
          rw [ha2.2.2.2, ha1.2.2.2]
        rw [hs2, hp2, hir2, ha2.1]
  · by_cases hok : 1 ≤ h ∧ h ≤ 25 ∧ Spec.StatefulHBS.validLMSHashM m = true
    · have hgrid := lms_treeBuffer_valid h m hok
      dsimp only at hgrid
      cases hspec : Spec.StatefulHBS.lmsTreeBufferBytes h m with
      | none => rw [hspec] at hgrid; exact hgrid
      | some p =>
        rcases p with ⟨sl, st⟩
        rw [hspec] at hgrid
        have hsafe := Spec.StatefulHBS.lmsTreeBufferBytes_safe_i32 h m sl st hspec
        exact ⟨hgrid.1, hgrid.2.1, hgrid.2.2, hsafe.2.2.2.2.2.2.2⟩
    · unfold Spec.GoModel.LMS.lmsTreeBufferBytesCore Spec.StatefulHBS.lmsTreeBufferBytes
      dsimp only
      rw [lms_validM_eq, if_neg hok]
      have hg : ((decide ((h : Int) < 1) || decide (25 < (h : Int))) || !Spec.StatefulHBS.validLMSHashM m) = true := by
        by_cases h1 : h < 1
        · rw [decide_eq_true (show (h : Int) < 1 by omega)]; rfl
        · by_cases h2 : 25 < h
          · rw [decide_eq_true (show (25 : Int) < (h : Int) by omega), Bool.or_true]; rfl
          · cases hm : Spec.StatefulHBS.validLMSHashM m
            · rw [Bool.not_false, Bool.or_true]
            · exact absurd ⟨by omega, by omega, hm⟩ hok
      rw [hg, if_pos rfl]
      exact ⟨rfl, rfl, rfl⟩
  · unfold Spec.GoModel.LMS.lmsNodeSliceBoundsCore Spec.StatefulHBS.lmsNodeSliceBounds
    dsimp only
    rw [lms_validM_eq]
    by_cases hvalid : Spec.StatefulHBS.validLMSHashM m = true ∧ m ≤ nodeLen ∧ idx ≤ (nodeLen - m) / m
    · have hmCase : m = 24 ∨ m = 32 := by
        have hm := hvalid.1; unfold Spec.StatefulHBS.validLMSHashM at hm
        simp only [Bool.or_eq_true, beq_iff_eq] at hm; exact hm
      have hcondS : ((Spec.StatefulHBS.validLMSHashM m && decide (m ≤ nodeLen)) && decide (idx ≤ (nodeLen - m) / m)) = true := by
        rw [hvalid.1, decide_eq_true hvalid.2.1, decide_eq_true hvalid.2.2]; rfl
      rw [hcondS, if_pos rfl]
      have hg1 : ((!Spec.StatefulHBS.validLMSHashM m || decide ((idx : Int) < 0)) || decide ((nodeLen : Int) < (m : Int))) = false := by
        rw [hvalid.1, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      rw [hg1, if_neg (by decide)]
      have hlim : Spec.GoModel.LMS.lmsNodeLimitCore (nodeLen : Int) (m : Int) = (((nodeLen - m) / m : Nat) : Int) := by
        unfold Spec.GoModel.LMS.lmsNodeLimitCore
        rcases hmCase with rfl | rfl
        · rw [if_neg (by decide), divInt_nonneg _ 24 (by omega) (by decide)]; omega
        · rw [if_pos (show (((32 : Nat) : Int) == 32) = true from rfl), divInt_nonneg _ 32 (by omega) (by decide)]; omega
      rw [hlim, decide_eq_false (by omega), if_neg (by decide)]
      have hbound : idx * m + m ≤ nodeLen := by
        have hdm := Nat.div_add_mod (nodeLen - m) m
        have hmul := Nat.mul_le_mul hvalid.2.2 (Nat.le_refl m)
        rw [Nat.mul_comm m ((nodeLen - m) / m)] at hdm
        omega
      have hg2 : ((decide ((idx : Int) * (m : Int) < 0) || decide ((idx : Int) * (m : Int) + (m : Int) < (idx : Int) * (m : Int))) ||
          decide ((nodeLen : Int) < (idx : Int) * (m : Int) + (m : Int))) = false := by
        have h0 : 0 ≤ (idx : Int) * (m : Int) := Int.mul_nonneg (by omega) (by omega)
        have hleN : (idx : Int) * (m : Int) + (m : Int) ≤ (nodeLen : Int) := by
          have hcast : ((idx * m + m : Nat) : Int) = (idx : Int) * (m : Int) + (m : Int) := by
            rw [Int.ofNat_add, Int.ofNat_mul]
          omega
        rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      rw [hg2, if_neg (by decide)]
      exact ⟨rfl, by rw [Int.ofNat_mul], by rw [Int.ofNat_add, Int.ofNat_mul], hbound⟩
    · have hcondS : ((Spec.StatefulHBS.validLMSHashM m && decide (m ≤ nodeLen)) && decide (idx ≤ (nodeLen - m) / m)) = false := by
        by_cases h1 : Spec.StatefulHBS.validLMSHashM m = true
        · by_cases h2 : m ≤ nodeLen
          · rw [h1, decide_eq_true h2, decide_eq_false (fun h3 => hvalid ⟨h1, h2, h3⟩)]; rfl
          · rw [h1, decide_eq_false h2]; rfl
        · cases hm : Spec.StatefulHBS.validLMSHashM m
          · rfl
          · exact absurd hm h1
      rw [hcondS, if_neg (by decide)]
      by_cases h1 : Spec.StatefulHBS.validLMSHashM m = true
      · by_cases h2 : m ≤ nodeLen
        · have h3 : (nodeLen - m) / m < idx := by
            by_cases hle : idx ≤ (nodeLen - m) / m
            · exact absurd ⟨h1, h2, hle⟩ hvalid
            · omega
          have hmCase : m = 24 ∨ m = 32 := by
            unfold Spec.StatefulHBS.validLMSHashM at h1
            simp only [Bool.or_eq_true, beq_iff_eq] at h1; exact h1
          have hg1 : ((!Spec.StatefulHBS.validLMSHashM m || decide ((idx : Int) < 0)) || decide ((nodeLen : Int) < (m : Int))) = false := by
            rw [h1, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
          have hlim : Spec.GoModel.LMS.lmsNodeLimitCore (nodeLen : Int) (m : Int) = (((nodeLen - m) / m : Nat) : Int) := by
            unfold Spec.GoModel.LMS.lmsNodeLimitCore
            rcases hmCase with rfl | rfl
            · rw [if_neg (by decide), divInt_nonneg _ 24 (by omega) (by decide)]; omega
            · rw [if_pos (show (((32 : Nat) : Int) == 32) = true from rfl), divInt_nonneg _ 32 (by omega) (by decide)]; omega
          rw [hg1, if_neg (by decide), hlim, decide_eq_true (by omega), if_pos rfl]
          exact ⟨rfl, rfl, rfl⟩
        · have hg1 : ((!Spec.StatefulHBS.validLMSHashM m || decide ((idx : Int) < 0)) || decide ((nodeLen : Int) < (m : Int))) = true := by
            rw [decide_eq_true (show (nodeLen : Int) < (m : Int) by omega), Bool.or_true]
          rw [hg1, if_pos rfl]; exact ⟨rfl, rfl, rfl⟩
      · cases hm : Spec.StatefulHBS.validLMSHashM m
        · simp only [Bool.not_false, Bool.true_or, ↓reduceIte, and_self]
        · exact absurd hm h1
  · intro hoff
    unfold Spec.GoModel.LMS.lmsReadU32BECore Spec.GoModel.LMS.lmsReadByteCore Spec.StatefulHBS.decodeBE32
    dsimp only
    have hg0 : (decide ((off : Int) < 0) || decide (sLen b - 4 < (off : Int))) = false := by
      rw [decide_eq_false (show ¬ ((off : Int) < 0) by omega),
        decide_eq_false (show ¬ (sLen b - 4 < (off : Int)) by omega)]; rfl
    have hgi : ∀ k : Int, 0 ≤ k → k < 4 → (decide ((off : Int) + k < 0) || decide (sLen b ≤ (off : Int) + k)) = false := by
      intro k hk0 hk4
      rw [decide_eq_false (show ¬ ((off : Int) + k < 0) by omega),
        decide_eq_false (show ¬ (sLen b ≤ (off : Int) + k) by omega)]; rfl
    rw [hg0, if_neg (by decide),
      decide_eq_false (show ¬ ((off : Int) < 0) by omega),
      decide_eq_false (show ¬ (sLen b ≤ (off : Int)) by omega),
      hgi 1 (by omega) (by omega), hgi 2 (by omega) (by omega), hgi 3 (by omega) (by omega)]
    simp only [Bool.or_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    have b0 : (sGet b (off : Int)).toNat < 256 := (sGet b (off : Int)).toBitVec.isLt
    have b1 : (sGet b ((off : Int) + 1)).toNat < 256 := (sGet b ((off : Int) + 1)).toBitVec.isLt
    have b2 : (sGet b ((off : Int) + 2)).toNat < 256 := (sGet b ((off : Int) + 2)).toBitVec.isLt
    have b3 : (sGet b ((off : Int) + 3)).toNat < 256 := (sGet b ((off : Int) + 3)).toBitVec.isLt
    have m0 : (u8ToU32 (sGet b (off : Int)) * 16777216).toNat = (sGet b (off : Int)).toNat * 16777216 :=
      u32_mul_const_toNat _ 16777216 (by decide)
    have m1 : (u8ToU32 (sGet b ((off : Int) + 1)) * 65536).toNat = (sGet b ((off : Int) + 1)).toNat * 65536 :=
      u32_mul_const_toNat _ 65536 (by decide)
    have m2 : (u8ToU32 (sGet b ((off : Int) + 2)) * 256).toNat = (sGet b ((off : Int) + 2)).toNat * 256 :=
      u32_mul_const_toNat _ 256 (by decide)
    have m3 : (u8ToU32 (sGet b ((off : Int) + 3))).toNat = (sGet b ((off : Int) + 3)).toNat :=
      u8ToU32_toNat _
    have s1 := u32_add_toNat_no_overflow (u8ToU32 (sGet b (off : Int)) * 16777216) (u8ToU32 (sGet b ((off : Int) + 1)) * 65536) (by rw [m0, m1]; omega)
    have s2 := u32_add_toNat_no_overflow (u8ToU32 (sGet b (off : Int)) * 16777216 + u8ToU32 (sGet b ((off : Int) + 1)) * 65536) (u8ToU32 (sGet b ((off : Int) + 2)) * 256) (by rw [s1, m0, m1, m2]; omega)
    have s3 := u32_add_toNat_no_overflow ((u8ToU32 (sGet b (off : Int)) * 16777216 + u8ToU32 (sGet b ((off : Int) + 1)) * 65536) + u8ToU32 (sGet b ((off : Int) + 2)) * 256) (u8ToU32 (sGet b ((off : Int) + 3))) (by rw [s2, s1, m0, m1, m2, m3]; omega)
    rw [s3, s2, s1, m0, m1, m2, m3]

#print axioms Spec.Refinement.Conservative.lms_authStep_and_treeBuffer_refines

private theorem lms_validDims_eq (d : Spec.GoModel.LMS.lmsParamDims)
    (hnn : 0 ≤ d.levels.toInt ∧ 0 ≤ d.m.toInt ∧ 0 ≤ d.h.toInt ∧ 0 ≤ d.w.toInt ∧ 0 ≤ d.p.toInt ∧ 0 ≤ d.ls.toInt) :
    Spec.GoModel.LMS.validLMSDimsCore d = Spec.StatefulHBS.validLMSDims (lmsDimsToSpec d) := by
  unfold Spec.GoModel.LMS.validLMSDimsCore Spec.GoModel.LMS.validLMSHashAndTreeCore
    Spec.GoModel.LMS.validLMSOTSDimsCore Spec.StatefulHBS.validLMSDims lmsDimsToSpec
  dsimp only
  have hmCast : (d.m.toInt.toNat : Int) = d.m.toInt := by omega
  have hwCast : (d.w.toInt.toNat : Int) = d.w.toInt := by omega
  have hmEq : Spec.GoModel.LMS.validLMSHashMCore (i32ToInt d.m) = Spec.StatefulHBS.validLMSHashM d.m.toInt.toNat := by
    change Spec.GoModel.LMS.validLMSHashMCore d.m.toInt = _; rw [← hmCast]; exact lms_validM_eq _
  have hwEq : Spec.GoModel.LMS.validLMSWinternitzWCore (i32ToInt d.w) = Spec.StatefulHBS.validLMSW d.w.toInt.toNat := by
    change Spec.GoModel.LMS.validLMSWinternitzWCore d.w.toInt = _; rw [← hwCast]; exact lms_validW_eq _
  have decEq : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) → decide P = decide Q := by
    intro P Q _ _ h
    by_cases hp : P
    · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
    · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.mpr hq))]
  have i32le : ∀ (a b : Int32), (a ≤ b) ↔ a.toInt ≤ b.toInt := i32_le_iff
  have c1 : decide ((1 : Int32) ≤ d.h) = decide (1 ≤ d.h.toInt.toNat) := decEq _ _ (by rw [i32le]; change (1 : Int) ≤ d.h.toInt ↔ _; omega)
  have c2 : decide (d.h ≤ (25 : Int32)) = decide (d.h.toInt.toNat ≤ 25) := decEq _ _ (by rw [i32le]; change d.h.toInt ≤ 25 ↔ _; omega)
  have c3 : decide ((1 : Int32) ≤ d.levels) = decide (1 ≤ d.levels.toInt.toNat) := decEq _ _ (by rw [i32le]; change (1 : Int) ≤ d.levels.toInt ↔ _; omega)
  have c4 : decide (d.levels ≤ (8 : Int32)) = decide (d.levels.toInt.toNat ≤ 8) := decEq _ _ (by rw [i32le]; change d.levels.toInt ≤ 8 ↔ _; omega)
  have c5 : decide (i32ToInt d.h * i32ToInt d.levels ≤ 63) = decide (d.h.toInt.toNat * d.levels.toInt.toNat ≤ 63) := by
    apply decEq
    have hmul : ((d.h.toInt.toNat * d.levels.toInt.toNat : Nat) : Int) = d.h.toInt * d.levels.toInt := by
      rw [Int.ofNat_mul]; have hh : (d.h.toInt.toNat : Int) = d.h.toInt := by omega
      have hl : (d.levels.toInt.toNat : Int) = d.levels.toInt := by omega
      rw [hh, hl]
    change d.h.toInt * d.levels.toInt ≤ 63 ↔ _; omega
  have c6 : decide ((0 : UInt32) < d.lmsType) = decide (0 < d.lmsType.toNat) := Iff.rfl |> decEq _ _
  have c7 : decide ((0 : UInt32) < d.otsType) = decide (0 < d.otsType.toNat) := Iff.rfl |> decEq _ _
  have c8 : decide ((1 : Int32) ≤ d.p) = decide (1 ≤ d.p.toInt.toNat) := decEq _ _ (by rw [i32le]; change (1 : Int) ≤ d.p.toInt ↔ _; omega)
  have c9 : decide (d.p ≤ (67 : Int32)) = decide (d.p.toInt.toNat ≤ 67) := decEq _ _ (by rw [i32le]; change d.p.toInt ≤ 67 ↔ _; omega)
  have c10 : decide ((0 : Int32) ≤ d.ls) = true := decide_eq_true ((i32le 0 d.ls).mpr (show (0 : Int) ≤ d.ls.toInt by exact hnn.2.2.2.2.2))
  have c11 : decide (d.ls ≤ (15 : Int32)) = decide (d.ls.toInt.toNat ≤ 15) := decEq _ _ (by rw [i32le]; change d.ls.toInt ≤ 15 ↔ _; omega)
  rw [hmEq, hwEq, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  simp only [Bool.and_true, Bool.and_assoc]

theorem lms_dims_sizes_and_hssLayout_refines
    (d : Spec.GoModel.LMS.lmsParamDims) (level : Nat) (qry : Spec.GoModel.LMS.lmsSigLayoutQuery)
    (hnn : 0 ≤ d.levels.toInt ∧ 0 ≤ d.m.toInt ∧ 0 ≤ d.h.toInt ∧ 0 ≤ d.w.toInt ∧ 0 ≤ d.p.toInt ∧ 0 ≤ d.ls.toInt)
    (hqnn : 0 ≤ qry.sigLen.toInt ∧ 0 ≤ qry.pkLen.toInt ∧ 0 ≤ qry.leaves.toInt) :
    Spec.GoModel.LMS.validLMSDimsCore d = Spec.StatefulHBS.validLMSDims (lmsDimsToSpec d) ∧
    (let (pk, spk, ssig, fsig, ok) := Spec.GoModel.LMS.lmsSizesCore d
     match Spec.StatefulHBS.lmsSizes (lmsDimsToSpec d) with
     | none => ok = false ∧ pk = 0 ∧ spk = 0 ∧ ssig = 0 ∧ fsig = 0
     | some (a, b, c, e) => ok = true ∧ pk = (a : Int) ∧ spk = (b : Int) ∧ ssig = (c : Int) ∧ fsig = (e : Int)) ∧
    (let (sLo, sHi, pLo, pHi, ok) := Spec.GoModel.LMS.lmsHSSLevelBoundsCore d (level : Int)
     match Spec.StatefulHBS.lmsHSSLevelBounds (lmsDimsToSpec d) level with
     | none => ok = false ∧ sLo = 0 ∧ sHi = 0 ∧ pLo = 0 ∧ pHi = 0
     | some (a, b, c, e) =>
       ok = true ∧ sLo = (a : Int) ∧ sHi = (b : Int) ∧ pLo = (c : Int) ∧ pHi = (e : Int) ∧
       4 ≤ a ∧ a < b ∧ b = c ∧ c < e) ∧
    (let (cO, oO, oE, ltO, aO, aE, ok) := Spec.GoModel.LMS.lmsSingleTreeSigLayoutCore d qry
     match Spec.StatefulHBS.lmsSingleTreeSigLayout (lmsDimsToSpec d)
         qry.sigLen.toInt.toNat qry.pkLen.toInt.toNat qry.q.toNat qry.leaves.toInt.toNat with
     | none => ok = false ∧ cO = 0 ∧ oO = 0 ∧ oE = 0 ∧ ltO = 0 ∧ aO = 0 ∧ aE = 0
     | some (c1, o1, o2, lt1, a1, a2) =>
       ok = true ∧ cO = (c1 : Int) ∧ oO = (o1 : Int) ∧ oE = (o2 : Int) ∧
       ltO = (lt1 : Int) ∧ aO = (a1 : Int) ∧ aE = (a2 : Int) ∧
       c1 = 8 ∧ c1 < o1 ∧ o1 < o2 ∧ o2 = lt1 ∧ lt1 + 4 = a1 ∧ a1 < a2 ∧ a2 = qry.sigLen.toInt.toNat) := by
  have hvd := lms_validDims_eq d hnn
  have hsiz : let (pk, spk, ssig, fsig, ok) := Spec.GoModel.LMS.lmsSizesCore d
      match Spec.StatefulHBS.lmsSizes (lmsDimsToSpec d) with
      | none => ok = false ∧ pk = 0 ∧ spk = 0 ∧ ssig = 0 ∧ fsig = 0
      | some (a, b, c, e) => ok = true ∧ pk = (a : Int) ∧ spk = (b : Int) ∧ ssig = (c : Int) ∧ fsig = (e : Int) := by
    unfold Spec.GoModel.LMS.lmsSizesCore Spec.StatefulHBS.lmsSizes Spec.StatefulHBS.lmsSinglePKSize
      Spec.StatefulHBS.lmsSingleSigSize
    dsimp only
    rw [hvd]
    cases hv : Spec.StatefulHBS.validLMSDims (lmsDimsToSpec d)
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, and_self]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold lmsDimsToSpec
      dsimp only
      have hmC : d.m.toInt = (d.m.toInt.toNat : Int) := by omega
      have hhC : d.h.toInt = (d.h.toInt.toNat : Int) := by omega
      have hpC : d.p.toInt = (d.p.toInt.toNat : Int) := by omega
      have hlC : d.levels.toInt = (d.levels.toInt.toNat : Int) := by omega
      have hlPos : 1 ≤ d.levels.toInt.toNat := by
        unfold Spec.StatefulHBS.validLMSDims lmsDimsToSpec at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.1.1.1.1.1.1.2
      have hssigEq : 4 + (4 + i32ToInt d.m + i32ToInt d.p * i32ToInt d.m) + 4 + i32ToInt d.h * i32ToInt d.m =
          ((12 + d.m.toInt.toNat + d.p.toInt.toNat * d.m.toInt.toNat + d.h.toInt.toNat * d.m.toInt.toNat : Nat) : Int) := by
        simp only [Int.ofNat_add, Int.ofNat_mul]
        rw [← hmC, ← hhC, ← hpC]
        change 4 + (4 + d.m.toInt + d.p.toInt * d.m.toInt) + 4 + d.h.toInt * d.m.toInt = _
        omega
      by_cases hl1 : d.levels.toInt.toNat = 1
      · have hb1 : (i32ToInt d.levels == 1) = true := beq_iff_eq.mpr (by change d.levels.toInt = 1; omega)
        have hb2 : (d.levels.toInt.toNat == 1) = true := beq_iff_eq.mpr hl1
        rw [hb1, hb2]
        simp only [↓reduceIte]
        exact ⟨trivial, by change 24 + d.m.toInt = _; omega, by change 24 + d.m.toInt = _; omega, hssigEq, hssigEq⟩
      · have hb1 : (i32ToInt d.levels == 1) = false := beq_false_of_ne (by change d.levels.toInt ≠ 1; omega)
        have hb2 : (d.levels.toInt.toNat == 1) = false := beq_false_of_ne hl1
        rw [hb1, hb2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, by change 4 + (24 + d.m.toInt) = _; omega, by change 24 + d.m.toInt = _; omega, hssigEq, ?_⟩
        rw [hssigEq]
        have hspk : 24 + i32ToInt d.m = ((24 + d.m.toInt.toNat : Nat) : Int) := by change 24 + d.m.toInt = _; omega
        have hlsub : i32ToInt d.levels - 1 = ((d.levels.toInt.toNat - 1 : Nat) : Int) := by change d.levels.toInt - 1 = _; omega
        rw [hspk, hlsub]
        simp only [Int.ofNat_add, Int.ofNat_mul]
        rfl
  refine ⟨hvd, hsiz, ?_, ?_⟩
  · unfold Spec.GoModel.LMS.lmsHSSLevelBoundsCore
    dsimp only
    cases hspec : Spec.StatefulHBS.lmsHSSLevelBounds (lmsDimsToSpec d) level with
    | none =>
      unfold Spec.StatefulHBS.lmsHSSLevelBounds at hspec
      cases hv : Spec.StatefulHBS.validLMSDims (lmsDimsToSpec d)
      · rw [hvd, hv]; simp only [Bool.not_false, Bool.true_or, ↓reduceIte, and_self]
      · rw [hv, Bool.true_and] at hspec
        unfold lmsDimsToSpec at hspec
        dsimp only at hspec
        have hnot : ¬ (1 < d.levels.toInt.toNat ∧ level < d.levels.toInt.toNat - 1) := by
          intro ⟨h1, h2⟩
          rw [decide_eq_true h1, decide_eq_true h2] at hspec; cases hspec
        rw [hvd, hv]
        have hg : (((!true || decide (d.levels ≤ (1 : Int32))) || decide ((level : Int) < 0)) ||
            decide (i32ToInt d.levels - 1 ≤ (level : Int))) = true := by
          by_cases h1 : d.levels.toInt ≤ 1
          · have hd : decide (d.levels ≤ (1 : Int32)) = true :=
              decide_eq_true ((i32_le_iff d.levels 1).mpr (show d.levels.toInt ≤ (1 : Int32).toInt from h1))
            rw [hd, Bool.or_true]; rfl
          · have hd : decide (i32ToInt d.levels - 1 ≤ (level : Int)) = true :=
              decide_eq_true (by change d.levels.toInt - 1 ≤ (level : Int); omega)
            rw [hd, Bool.or_true]
        rw [hg, if_pos rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨a, b, c, e⟩
      have hinv := Spec.StatefulHBS.lmsHSSLevelBounds_invariants (lmsDimsToSpec d) level a b c e hspec
      rcases hinv with ⟨pkS, spkS, ssigS, fsigS, hszS, ha4, hab, hbc, hce, hfit⟩
      rw [hszS] at hsiz
      dsimp only at hsiz
      unfold Spec.StatefulHBS.lmsHSSLevelBounds at hspec
      split at hspec
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hlv1 : 1 < d.levels.toInt.toNat := hc.1.2
        have hlv2 : level < d.levels.toInt.toNat - 1 := hc.2
        have hg : (((!Spec.GoModel.LMS.validLMSDimsCore d || decide (d.levels ≤ (1 : Int32))) ||
            decide ((level : Int) < 0)) || decide (i32ToInt d.levels - 1 ≤ (level : Int))) = false := by
          rw [hvd, hc.1.1,
            decide_eq_false (mt (i32_le_iff d.levels 1).mp (show ¬ (d.levels.toInt ≤ (1 : Int32).toInt) by change ¬ (d.levels.toInt ≤ 1); omega)),
            decide_eq_false (show ¬ ((level : Int) < 0) by omega),
            decide_eq_false (by change ¬ (d.levels.toInt - 1 ≤ (level : Int)); omega)]; rfl
        rw [hg, if_neg (by decide), hsiz.1, if_neg (by decide)]
        rw [hsiz.2.2.1, hsiz.2.2.2.1, hsiz.2.2.2.2]
        unfold lmsDimsToSpec at hspec
        dsimp only at hspec
        injection hspec with hp
        have haE : a = 4 + level * (ssigS + spkS) := by
          have hsz2 := hszS; unfold Spec.StatefulHBS.lmsSizes at hsz2
          rw [if_pos hc.1.1] at hsz2
          unfold lmsDimsToSpec at hsz2; dsimp only at hsz2
          rw [if_neg (by simp only [beq_iff_eq]; omega)] at hsz2
          injection hsz2 with hp2
          have hss : ssigS = Spec.StatefulHBS.lmsSingleSigSize d.m.toInt.toNat d.h.toInt.toNat d.p.toInt.toNat :=
            (congrArg (fun x => x.2.2.1) hp2).symm
          have hsp : spkS = Spec.StatefulHBS.lmsSinglePKSize d.m.toInt.toNat :=
            (congrArg (fun x => x.2.1) hp2).symm
          rw [hss, hsp]; exact (congrArg Prod.fst hp).symm
        have hbE : b = a + ssigS := by
          have hsz2 := hszS; unfold Spec.StatefulHBS.lmsSizes at hsz2
          rw [if_pos hc.1.1] at hsz2
          unfold lmsDimsToSpec at hsz2; dsimp only at hsz2
          rw [if_neg (by simp only [beq_iff_eq]; omega)] at hsz2
          injection hsz2 with hp2
          have hss : ssigS = Spec.StatefulHBS.lmsSingleSigSize d.m.toInt.toNat d.h.toInt.toNat d.p.toInt.toNat :=
            (congrArg (fun x => x.2.2.1) hp2).symm
          have hsp : spkS = Spec.StatefulHBS.lmsSinglePKSize d.m.toInt.toNat :=
            (congrArg (fun x => x.2.1) hp2).symm
          rw [haE, hss, hsp]; exact (congrArg (fun x => x.2.1) hp).symm
        have heE : e = c + spkS := by
          have hsz2 := hszS; unfold Spec.StatefulHBS.lmsSizes at hsz2
          rw [if_pos hc.1.1] at hsz2
          unfold lmsDimsToSpec at hsz2; dsimp only at hsz2
          rw [if_neg (by simp only [beq_iff_eq]; omega)] at hsz2
          injection hsz2 with hp2
          have hss : ssigS = Spec.StatefulHBS.lmsSingleSigSize d.m.toInt.toNat d.h.toInt.toNat d.p.toInt.toNat :=
            (congrArg (fun x => x.2.2.1) hp2).symm
          have hsp : spkS = Spec.StatefulHBS.lmsSinglePKSize d.m.toInt.toNat :=
            (congrArg (fun x => x.2.1) hp2).symm
          rw [← hbc, hbE, haE, hss, hsp]; exact (congrArg (fun x => x.2.2.2) hp).symm
        have hloEq : 4 + (level : Int) * ((ssigS : Int) + (spkS : Int)) = (a : Int) := by
          rw [haE]; simp only [Int.ofNat_add, Int.ofNat_mul]; rfl
        have hhiEq : (a : Int) + (ssigS : Int) = (b : Int) := by rw [hbE]; omega
        have hpHiEq : (b : Int) + (spkS : Int) = (e : Int) := by rw [hbc, heE]; omega
        rw [hloEq, hhiEq, hpHiEq]
        have hg2 : (decide ((a : Int) < 4) || decide ((fsigS : Int) < (e : Int) + (ssigS : Int))) = false := by
          rw [decide_eq_false (show ¬ ((a : Int) < 4) by omega),
            decide_eq_false (show ¬ ((fsigS : Int) < (e : Int) + (ssigS : Int)) by omega)]; rfl
        rw [hg2, if_neg (by decide)]
        dsimp only
        exact ⟨rfl, rfl, rfl, by rw [hbc], rfl, ha4, hab, hbc, hce⟩
      · cases hspec
  · unfold Spec.GoModel.LMS.lmsSingleTreeSigLayoutCore
    dsimp only
    have hi32U : 0 ≤ qry.leaves.toInt → qry.leaves.toInt ≤ 33554432 →
        (i32ToU32 qry.leaves).toNat = qry.leaves.toInt.toNat := by
      intro hl0 hlhi
      unfold i32ToU32
      have hbv : (qry.leaves.toUInt32).toNat = qry.leaves.toBitVec.toNat := rfl
      have hint : qry.leaves.toInt = qry.leaves.toBitVec.toInt := rfl
      rw [hbv, hint]
      rw [hint] at hl0 hlhi
      have heq := BitVec.toInt_eq_toNat_cond qry.leaves.toBitVec
      have hlt : qry.leaves.toBitVec.toNat < 4294967296 := qry.leaves.toBitVec.isLt
      have hpow : (2 : Nat) ^ 32 = 4294967296 := by decide
      rw [hpow] at heq
      split at heq <;> omega
    cases hspec : Spec.StatefulHBS.lmsSingleTreeSigLayout (lmsDimsToSpec d)
        qry.sigLen.toInt.toNat qry.pkLen.toInt.toNat qry.q.toNat qry.leaves.toInt.toNat with
    | none =>
      unfold Spec.StatefulHBS.lmsSingleTreeSigLayout at hspec
      dsimp only at hspec
      by_cases hc1 : Spec.StatefulHBS.validLMSDims (lmsDimsToSpec d) = true ∧
          2 ≤ qry.leaves.toInt.toNat ∧ qry.leaves.toInt.toNat ≤ 33554432 ∧
          qry.q.toNat < qry.leaves.toInt.toNat
      · have hcond1 : (((Spec.StatefulHBS.validLMSDims (lmsDimsToSpec d) && decide (2 ≤ qry.leaves.toInt.toNat)) &&
            decide (qry.leaves.toInt.toNat ≤ 33554432)) && decide (qry.q.toNat < qry.leaves.toInt.toNat)) = true := by
          rw [hc1.1, decide_eq_true hc1.2.1, decide_eq_true hc1.2.2.1, decide_eq_true hc1.2.2.2]; rfl
        rw [if_pos hcond1] at hspec
        unfold lmsDimsToSpec at hspec; dsimp only at hspec
        split at hspec
        · cases hspec
        · rename_i hneLen
          have hszS : ∃ pk spk ssig fsig, Spec.StatefulHBS.lmsSizes (lmsDimsToSpec d) = some (pk, spk, ssig, fsig) ∧
              spk = Spec.StatefulHBS.lmsSinglePKSize d.m.toInt.toNat ∧
              ssig = Spec.StatefulHBS.lmsSingleSigSize d.m.toInt.toNat d.h.toInt.toNat d.p.toInt.toNat := by
            unfold Spec.StatefulHBS.lmsSizes
            rw [if_pos hc1.1]
            unfold lmsDimsToSpec; dsimp only
            split <;> exact ⟨_, _, _, _, rfl, rfl, rfl⟩
          rcases hszS with ⟨pkS, spkS, ssigS, fsigS, hszEq, hspkEq, hssigEq⟩
          rw [hszEq] at hsiz; dsimp only at hsiz
          have hg1 : (((!Spec.GoModel.LMS.validLMSDimsCore d || decide (qry.leaves < (2 : Int32))) ||
              decide ((33554432 : Int32) < qry.leaves)) || decide (i32ToU32 qry.leaves ≤ qry.q)) = false := by
            rw [hvd, hc1.1,
              decide_eq_false (mt (i32_lt_iff qry.leaves 2).mp (show ¬ (qry.leaves.toInt < (2 : Int32).toInt) by change ¬ (qry.leaves.toInt < 2); omega)),
              decide_eq_false (mt (i32_lt_iff 33554432 qry.leaves).mp (show ¬ ((33554432 : Int32).toInt < qry.leaves.toInt) by change ¬ (33554432 < qry.leaves.toInt); omega)),
              decide_eq_false (show ¬ (i32ToU32 qry.leaves ≤ qry.q) by
                change ¬ ((i32ToU32 qry.leaves).toNat ≤ qry.q.toNat); rw [hi32U hqnn.2.2 (by omega)]; omega)]; rfl
          rw [hg1, if_neg (by decide), hsiz.1, hsiz.2.2.1, hsiz.2.2.2.1]
          have hg2 : ((!true || (i32ToInt qry.pkLen != (spkS : Int))) || (i32ToInt qry.sigLen != (ssigS : Int))) = true := by
            by_cases hp : qry.pkLen.toInt.toNat = spkS
            · have hs : qry.sigLen.toInt.toNat ≠ ssigS := fun h =>
                hneLen (by rw [← hspkEq, ← hssigEq, hp, h]; simp only [beq_self_eq_true, Bool.and_true])
              have hb : (i32ToInt qry.sigLen != (ssigS : Int)) = true := bne_iff_ne.mpr (by change qry.sigLen.toInt ≠ _; omega)
              rw [hb, Bool.or_true]
            · have hb : (i32ToInt qry.pkLen != (spkS : Int)) = true := bne_iff_ne.mpr (by change qry.pkLen.toInt ≠ _; omega)
              rw [hb, Bool.or_true]; rfl
          rw [hg2, if_pos rfl]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have hg1 : (((!Spec.GoModel.LMS.validLMSDimsCore d || decide (qry.leaves < (2 : Int32))) ||
            decide ((33554432 : Int32) < qry.leaves)) || decide (i32ToU32 qry.leaves ≤ qry.q)) = true := by
          by_cases hv : Spec.StatefulHBS.validLMSDims (lmsDimsToSpec d) = true
          · by_cases h2 : 2 ≤ qry.leaves.toInt.toNat
            · by_cases h3 : qry.leaves.toInt.toNat ≤ 33554432
              · have h4 : qry.leaves.toInt.toNat ≤ qry.q.toNat := by
                  by_cases hlt : qry.q.toNat < qry.leaves.toInt.toNat
                  · exact absurd ⟨hv, h2, h3, hlt⟩ hc1
                  · omega
                have hd : decide (i32ToU32 qry.leaves ≤ qry.q) = true :=
                  decide_eq_true (show i32ToU32 qry.leaves ≤ qry.q by
                    change (i32ToU32 qry.leaves).toNat ≤ qry.q.toNat; rw [hi32U hqnn.2.2 (by omega)]; exact h4)
                rw [hd, Bool.or_true]
              · have hd : decide ((33554432 : Int32) < qry.leaves) = true :=
                  decide_eq_true ((i32_lt_iff 33554432 qry.leaves).mpr (show (33554432 : Int32).toInt < qry.leaves.toInt by change 33554432 < qry.leaves.toInt; omega))
                rw [hd, Bool.or_true]; rfl
            · have hd : decide (qry.leaves < (2 : Int32)) = true :=
                decide_eq_true ((i32_lt_iff qry.leaves 2).mpr (show qry.leaves.toInt < (2 : Int32).toInt by change qry.leaves.toInt < 2; omega))
              rw [hd, Bool.or_true]; rfl
          · cases hvv : Spec.StatefulHBS.validLMSDims (lmsDimsToSpec d)
            · rw [hvd, hvv]; rfl
            · exact absurd hvv hv
        rw [hg1, if_pos rfl]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨c1, o1, o2, lt1, a1, a2⟩
      have hinv := Spec.StatefulHBS.lmsSingleTreeSigLayout_invariants (lmsDimsToSpec d)
        qry.sigLen.toInt.toNat qry.pkLen.toInt.toNat qry.q.toNat qry.leaves.toInt.toNat
        c1 o1 o2 lt1 a1 a2 hspec
      unfold Spec.StatefulHBS.lmsSingleTreeSigLayout at hspec
      dsimp only at hspec
      split at hspec
      · rename_i hc1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
        unfold lmsDimsToSpec at hspec; dsimp only at hspec
        split at hspec
        · rename_i hc2
          simp only [Bool.and_eq_true, beq_iff_eq] at hc2
          injection hspec with hp
          have hszS : ∃ pk spk ssig fsig, Spec.StatefulHBS.lmsSizes (lmsDimsToSpec d) = some (pk, spk, ssig, fsig) ∧
              spk = Spec.StatefulHBS.lmsSinglePKSize d.m.toInt.toNat ∧
              ssig = Spec.StatefulHBS.lmsSingleSigSize d.m.toInt.toNat d.h.toInt.toNat d.p.toInt.toNat := by
            unfold Spec.StatefulHBS.lmsSizes
            rw [if_pos hc1.1.1.1]
            unfold lmsDimsToSpec; dsimp only
            split <;> exact ⟨_, _, _, _, rfl, rfl, rfl⟩
          rcases hszS with ⟨pkS, spkS, ssigS, fsigS, hszEq, hspkEq, hssigEq⟩
          rw [hszEq] at hsiz; dsimp only at hsiz
          have hg1 : (((!Spec.GoModel.LMS.validLMSDimsCore d || decide (qry.leaves < (2 : Int32))) ||
              decide ((33554432 : Int32) < qry.leaves)) || decide (i32ToU32 qry.leaves ≤ qry.q)) = false := by
            rw [hvd, hc1.1.1.1,
              decide_eq_false (mt (i32_lt_iff qry.leaves 2).mp (show ¬ (qry.leaves.toInt < (2 : Int32).toInt) by change ¬ (qry.leaves.toInt < 2); omega)),
              decide_eq_false (mt (i32_lt_iff 33554432 qry.leaves).mp (show ¬ ((33554432 : Int32).toInt < qry.leaves.toInt) by change ¬ (33554432 < qry.leaves.toInt); omega)),
              decide_eq_false (show ¬ (i32ToU32 qry.leaves ≤ qry.q) by
                change ¬ ((i32ToU32 qry.leaves).toNat ≤ qry.q.toNat); rw [hi32U hqnn.2.2 (by omega)]; omega)]; rfl
          rw [hg1, if_neg (by decide), hsiz.1, hsiz.2.2.1, hsiz.2.2.2.1]
          have hg2 : ((!true || (i32ToInt qry.pkLen != (spkS : Int))) || (i32ToInt qry.sigLen != (ssigS : Int))) = false := by
            have hpEq : i32ToInt qry.pkLen = (spkS : Int) := by change qry.pkLen.toInt = _; rw [hspkEq, ← hc2.1]; omega
            have hsEq : i32ToInt qry.sigLen = (ssigS : Int) := by change qry.sigLen.toInt = _; rw [hssigEq, ← hc2.2]; omega
            rw [hpEq, hsEq, bne_self_eq_false, bne_self_eq_false]; rfl
          rw [hg2, if_neg (by decide)]
          have hcE : c1 = 8 := (congrArg Prod.fst hp).symm
          have ho1E : o1 = 8 + d.m.toInt.toNat := (congrArg (fun x => x.2.1) hp).symm
          have ho2E : o2 = 8 + d.m.toInt.toNat + d.p.toInt.toNat * d.m.toInt.toNat := (congrArg (fun x => x.2.2.1) hp).symm
          have hltE : lt1 = 8 + d.m.toInt.toNat + d.p.toInt.toNat * d.m.toInt.toNat := (congrArg (fun x => x.2.2.2.1) hp).symm
          have ha1E : a1 = 8 + d.m.toInt.toNat + d.p.toInt.toNat * d.m.toInt.toNat + 4 := (congrArg (fun x => x.2.2.2.2.1) hp).symm
          have ha2E : a2 = 8 + d.m.toInt.toNat + d.p.toInt.toNat * d.m.toInt.toNat + 4 + d.h.toInt.toNat * d.m.toInt.toNat :=
            (congrArg (fun x => x.2.2.2.2.2) hp).symm
          have hmC : i32ToInt d.m = (d.m.toInt.toNat : Int) := by change d.m.toInt = _; omega
          have hpC : i32ToInt d.p = (d.p.toInt.toNat : Int) := by change d.p.toInt = _; omega
          have hhC : i32ToInt d.h = (d.h.toInt.toNat : Int) := by change d.h.toInt = _; omega
          rw [hmC, hpC, hhC]
          dsimp only
          refine ⟨rfl, by rw [hcE]; rfl, by rw [ho1E]; omega,
            by rw [ho2E]; simp only [Int.ofNat_add, Int.ofNat_mul]; rfl,
            by rw [hltE]; simp only [Int.ofNat_add, Int.ofNat_mul]; rfl,
            by rw [ha1E]; simp only [Int.ofNat_add, Int.ofNat_mul]; rfl,
            by rw [ha2E]; simp only [Int.ofNat_add, Int.ofNat_mul]; rfl,
            hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2⟩
        · cases hspec
      · cases hspec

#print axioms Spec.Refinement.Conservative.lms_dims_sizes_and_hssLayout_refines

-- =============================================================================
-- 7. RFC 8391 XMSS / XMSS^MT Refinement (Spec.GoModel.XMSS <-> Spec.StatefulHBS)
-- =============================================================================

/-- Abstraction map from extracted GoModel `xmssParamDims` to `Spec.StatefulHBS.XMSSDimsSpec`. -/
def xmssDimsToSpec (d : Spec.GoModel.XMSS.xmssParamDims) : Spec.StatefulHBS.XMSSDimsSpec :=
  { oid := d.oid.toNat,
    isMT := d.isMT,
    n := d.n.toInt.toNat,
    w := d.w.toInt.toNat,
    otsLen := d.otsLen.toInt.toNat,
    fullH := d.fullH.toInt.toNat,
    layers := d.layers.toInt.toNat,
    treeH := d.treeH.toInt.toNat,
    idxBytes := d.idxBytes.toInt.toNat }

private theorem forDown_step {σ : Type} (start stop : Int) (st : σ)
    (body : Int → σ → σ) (h : stop < start) :
    forDown start stop st body = forDown (start - 1) stop (body start st) body := by
  unfold forDown
  rw [if_pos (by omega), if_pos (by omega)]
  have hdiff : (start - stop).toNat + 1 = ((start - 1 - stop).toNat + 1) + 1 := by omega
  rw [hdiff]
  have hstep : start + (-1 : Int) = start - 1 := by omega
  rw [← hstep]
  rfl

private theorem forDown_eq {σ : Type} (stop : Int) (st : σ) (body : Int → σ → σ) :
    forDown stop stop st body = body stop st := by
  unfold forDown
  rw [if_pos (by omega)]
  have h0 : (stop - stop).toNat = 0 := by omega
  rw [h0]
  rfl

private theorem i32_toInt_inj {a b : Int32} (h : a.toInt = b.toInt) : a = b := by
  apply int32_toBitVec_inj
  apply BitVec.eq_of_toNat_eq
  have ha := BitVec.toInt_eq_toNat_cond a.toBitVec
  have hb := BitVec.toInt_eq_toNat_cond b.toBitVec
  have haLt : a.toBitVec.toNat < 4294967296 := a.toBitVec.isLt
  have hbLt : b.toBitVec.toNat < 4294967296 := b.toBitVec.isLt
  have hpow : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [hpow] at ha hb
  have hab : a.toBitVec.toInt = b.toBitVec.toInt := h
  split at ha <;> split at hb <;> omega

private theorem i32_beq_nat_eq (a c : Int32) (cn : Nat) (ha : 0 ≤ a.toInt) (hc : c.toInt = (cn : Int)) :
    (a == c) = (a.toInt.toNat == cn) := by
  by_cases h : a = c
  · subst h; rw [hc]; simp only [beq_self_eq_true, Int.toNat_ofNat]
  · have hne : a.toInt.toNat ≠ cn := fun hn => h (i32_toInt_inj (by omega))
    rw [beq_false_of_ne h, beq_false_of_ne hne]

private theorem u8_ofNat_toNat (n : Nat) (hn : n < 256) : (u8 (n : Int)).toNat = n := by
  unfold u8
  change (BitVec.ofInt 8 (n : Int)).toNat = n
  rw [BitVec.toNat_ofInt]
  have hp8 : ((2 ^ 8 : Nat) : Int) = 256 := by decide
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

private theorem xmss_validBaseDims_eq (d : Spec.GoModel.XMSS.xmssParamDims)
    (hnn : 0 ≤ d.n.toInt ∧ 0 ≤ d.w.toInt ∧ 0 ≤ d.otsLen.toInt) :
    Spec.GoModel.XMSS.validXMSSBaseDimsCore d = Spec.StatefulHBS.validXMSSBaseDims (xmssDimsToSpec d) := by
  unfold Spec.GoModel.XMSS.validXMSSBaseDimsCore Spec.StatefulHBS.validXMSSBaseDims xmssDimsToSpec
  dsimp only
  have hoid : (d.oid != (0 : UInt32)) = decide (0 < d.oid.toNat) := by
    by_cases h0 : d.oid = 0
    · rw [h0]; decide
    · have hpos : 0 < d.oid.toNat := by
        by_cases hz : d.oid.toNat = 0
        · exact absurd (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (show d.oid.toBitVec.toNat = (0 : UInt32).toBitVec.toNat from hz))) h0
        · omega
      rw [bne_iff_ne.mpr h0, decide_eq_true hpos]
  rw [hoid,
    i32_beq_nat_eq d.n 32 32 hnn.1 (by decide),
    i32_beq_nat_eq d.w 16 16 hnn.2.1 (by decide),
    i32_beq_nat_eq d.otsLen 67 67 hnn.2.2 (by decide)]

private theorem xmss_validTreeDims_eq (d : Spec.GoModel.XMSS.xmssParamDims)
    (hnn : 0 ≤ d.fullH.toInt ∧ 0 ≤ d.layers.toInt ∧ 0 ≤ d.treeH.toInt) :
    Spec.GoModel.XMSS.validXMSSTreeDimsCore d = Spec.StatefulHBS.validXMSSTreeDims (xmssDimsToSpec d) := by
  unfold Spec.GoModel.XMSS.validXMSSTreeDimsCore Spec.StatefulHBS.validXMSSTreeDims xmssDimsToSpec
  dsimp only
  have decEq : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) → decide P = decide Q := by
    intro P Q _ _ h
    by_cases hp : P
    · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
    · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.mpr hq))]
  have c1 : decide ((1 : Int32) ≤ d.treeH) = decide (1 ≤ d.treeH.toInt.toNat) :=
    decEq _ _ (by rw [i32_le_iff]; change (1 : Int) ≤ d.treeH.toInt ↔ _; omega)
  have c2 : decide (d.treeH ≤ (20 : Int32)) = decide (d.treeH.toInt.toNat ≤ 20) :=
    decEq _ _ (by rw [i32_le_iff]; change d.treeH.toInt ≤ 20 ↔ _; omega)
  have c3 : decide ((1 : Int32) ≤ d.layers) = decide (1 ≤ d.layers.toInt.toNat) :=
    decEq _ _ (by rw [i32_le_iff]; change (1 : Int) ≤ d.layers.toInt ↔ _; omega)
  have c4 : decide (d.layers ≤ (12 : Int32)) = decide (d.layers.toInt.toNat ≤ 12) :=
    decEq _ _ (by rw [i32_le_iff]; change d.layers.toInt ≤ 12 ↔ _; omega)
  have c5 : (i32ToInt d.fullH == i32ToInt d.treeH * i32ToInt d.layers) =
      (d.fullH.toInt.toNat == d.treeH.toInt.toNat * d.layers.toInt.toNat) := by
    have hmul : i32ToInt d.treeH * i32ToInt d.layers = ((d.treeH.toInt.toNat * d.layers.toInt.toNat : Nat) : Int) := by
      rw [Int.ofNat_mul]
      have ht : i32ToInt d.treeH = (d.treeH.toInt.toNat : Int) := by change d.treeH.toInt = _; omega
      have hl : i32ToInt d.layers = (d.layers.toInt.toNat : Int) := by change d.layers.toInt = _; omega
      rw [ht, hl]
    have hf : i32ToInt d.fullH = (d.fullH.toInt.toNat : Int) := by change d.fullH.toInt = _; omega
    rw [hf, hmul]
    by_cases h : d.fullH.toInt.toNat = d.treeH.toInt.toNat * d.layers.toInt.toNat
    · rw [h]; simp only [beq_self_eq_true]
    · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
  have c6 : decide (d.fullH ≤ (60 : Int32)) = decide (d.fullH.toInt.toNat ≤ 60) :=
    decEq _ _ (by rw [i32_le_iff]; change d.fullH.toInt ≤ 60 ↔ _; omega)
  rw [c1, c2, c3, c4, c5, c6]

private theorem xmss_validDims_eq (d : Spec.GoModel.XMSS.xmssParamDims)
    (hnn : 0 ≤ d.n.toInt ∧ 0 ≤ d.w.toInt ∧ 0 ≤ d.otsLen.toInt ∧ 0 ≤ d.fullH.toInt ∧
           0 ≤ d.layers.toInt ∧ 0 ≤ d.treeH.toInt ∧ 0 ≤ d.idxBytes.toInt) :
    Spec.GoModel.XMSS.validXMSSDimsCore d = Spec.StatefulHBS.validXMSSDims (xmssDimsToSpec d) := by
  unfold Spec.GoModel.XMSS.validXMSSDimsCore Spec.StatefulHBS.validXMSSDims
  rw [xmss_validBaseDims_eq d ⟨hnn.1, hnn.2.1, hnn.2.2.1⟩,
      xmss_validTreeDims_eq d ⟨hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2.1⟩]
  unfold xmssDimsToSpec; dsimp only
  have decEq : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) → decide P = decide Q := by
    intro P Q _ _ h
    by_cases hp : P
    · rw [decide_eq_true hp, decide_eq_true (h.mp hp)]
    · rw [decide_eq_false hp, decide_eq_false (fun hq => hp (h.mpr hq))]
  have c1 : decide ((1 : Int32) ≤ d.idxBytes) = decide (1 ≤ d.idxBytes.toInt.toNat) :=
    decEq _ _ (by rw [i32_le_iff]; change (1 : Int) ≤ d.idxBytes.toInt ↔ _; omega)
  have c2 : decide (d.idxBytes ≤ (8 : Int32)) = decide (d.idxBytes.toInt.toNat ≤ 8) :=
    decEq _ _ (by rw [i32_le_iff]; change d.idxBytes.toInt ≤ 8 ↔ _; omega)
  have c3 : (d.layers == (1 : Int32)) = (d.layers.toInt.toNat == 1) :=
    i32_beq_nat_eq d.layers 1 1 hnn.2.2.2.2.1 (by decide)
  have c4 : decide ((2 : Int32) ≤ d.layers) = decide (2 ≤ d.layers.toInt.toNat) :=
    decEq _ _ (by rw [i32_le_iff]; change (2 : Int) ≤ d.layers.toInt ↔ _; omega)
  rw [c1, c2, c3, c4]

theorem xmss_dims_sizes_and_layerBounds_refines
    (d : Spec.GoModel.XMSS.xmssParamDims) (layer : Nat)
    (hnn : 0 ≤ d.n.toInt ∧ 0 ≤ d.w.toInt ∧ 0 ≤ d.otsLen.toInt ∧ 0 ≤ d.fullH.toInt ∧
           0 ≤ d.layers.toInt ∧ 0 ≤ d.treeH.toInt ∧ 0 ≤ d.idxBytes.toInt) :
    Spec.GoModel.XMSS.validXMSSBaseDimsCore d = Spec.StatefulHBS.validXMSSBaseDims (xmssDimsToSpec d) ∧
    Spec.GoModel.XMSS.validXMSSTreeDimsCore d = Spec.StatefulHBS.validXMSSTreeDims (xmssDimsToSpec d) ∧
    Spec.GoModel.XMSS.validXMSSDimsCore d = Spec.StatefulHBS.validXMSSDims (xmssDimsToSpec d) ∧
    (let (pk, ots, auth, lay, sig, ok) := Spec.GoModel.XMSS.xmssSizesCore d
     match Spec.StatefulHBS.xmssSizes (xmssDimsToSpec d) with
     | none => ok = false ∧ pk = 0 ∧ ots = 0 ∧ auth = 0 ∧ lay = 0 ∧ sig = 0
     | some (a, b, c, e, f) =>
       ok = true ∧ pk = (a : Int) ∧ ots = (b : Int) ∧ auth = (c : Int) ∧ lay = (e : Int) ∧ sig = (f : Int)) ∧
    (let (oLo, oHi, aLo, aHi, ok) := Spec.GoModel.XMSS.xmssLayerSliceBoundsCore d (layer : Int)
     match Spec.StatefulHBS.xmssLayerSliceBounds (xmssDimsToSpec d) layer with
     | none => ok = false ∧ oLo = 0 ∧ oHi = 0 ∧ aLo = 0 ∧ aHi = 0
     | some (a, b, c, e) =>
       ok = true ∧ oLo = (a : Int) ∧ oHi = (b : Int) ∧ aLo = (c : Int) ∧ aHi = (e : Int) ∧
       d.idxBytes.toInt.toNat + d.n.toInt.toNat ≤ a ∧ a < b ∧ b = c ∧ c < e) := by
  have hvb := xmss_validBaseDims_eq d ⟨hnn.1, hnn.2.1, hnn.2.2.1⟩
  have hvt := xmss_validTreeDims_eq d ⟨hnn.2.2.2.1, hnn.2.2.2.2.1, hnn.2.2.2.2.2.1⟩
  have hvd := xmss_validDims_eq d hnn
  have hsiz : let (pk, ots, auth, lay, sig, ok) := Spec.GoModel.XMSS.xmssSizesCore d
      match Spec.StatefulHBS.xmssSizes (xmssDimsToSpec d) with
      | none => ok = false ∧ pk = 0 ∧ ots = 0 ∧ auth = 0 ∧ lay = 0 ∧ sig = 0
      | some (a, b, c, e, f) =>
        ok = true ∧ pk = (a : Int) ∧ ots = (b : Int) ∧ auth = (c : Int) ∧ lay = (e : Int) ∧ sig = (f : Int) := by
    unfold Spec.GoModel.XMSS.xmssSizesCore Spec.StatefulHBS.xmssSizes
    dsimp only
    rw [hvd]
    cases hv : Spec.StatefulHBS.validXMSSDims (xmssDimsToSpec d)
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, and_self]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold xmssDimsToSpec; dsimp only
      have hnC : i32ToInt d.n = (d.n.toInt.toNat : Int) := by change d.n.toInt = _; omega
      have hoC : i32ToInt d.otsLen = (d.otsLen.toInt.toNat : Int) := by change d.otsLen.toInt = _; omega
      have htC : i32ToInt d.treeH = (d.treeH.toInt.toNat : Int) := by change d.treeH.toInt = _; omega
      have hlC : i32ToInt d.layers = (d.layers.toInt.toNat : Int) := by change d.layers.toInt = _; omega
      have hiC : i32ToInt d.idxBytes = (d.idxBytes.toInt.toNat : Int) := by change d.idxBytes.toInt = _; omega
      rw [hnC, hoC, htC, hlC, hiC]
      refine ⟨trivial,
        by simp only [Int.ofNat_add, Int.ofNat_mul]; rfl,
        by simp only [Int.ofNat_mul],
        by simp only [Int.ofNat_mul],
        by simp only [Int.ofNat_add, Int.ofNat_mul],
        by simp only [Int.ofNat_add, Int.ofNat_mul]⟩
  refine ⟨hvb, hvt, hvd, hsiz, ?_⟩
  unfold Spec.GoModel.XMSS.xmssLayerSliceBoundsCore
  dsimp only
  cases hspec : Spec.StatefulHBS.xmssLayerSliceBounds (xmssDimsToSpec d) layer with
  | none =>
    unfold Spec.StatefulHBS.xmssLayerSliceBounds at hspec
    cases hv : Spec.StatefulHBS.validXMSSDims (xmssDimsToSpec d)
    · rw [hvd, hv]; simp only [Bool.not_false, Bool.true_or, ↓reduceIte, and_self]
    · rw [hv, Bool.true_and] at hspec
      unfold xmssDimsToSpec at hspec; dsimp only at hspec
      have hge : d.layers.toInt.toNat ≤ layer := by
        by_cases hlt : layer < d.layers.toInt.toNat
        · rw [decide_eq_true hlt] at hspec; cases hspec
        · omega
      rw [hvd, hv]
      have hg : ((!true || decide ((layer : Int) < 0)) || decide (i32ToInt d.layers ≤ (layer : Int))) = true := by
        rw [decide_eq_true (show i32ToInt d.layers ≤ (layer : Int) by change d.layers.toInt ≤ _; omega), Bool.or_true]
      rw [hg, if_pos rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some p =>
    rcases p with ⟨a, b, c, e⟩
    have hinv := Spec.StatefulHBS.xmssLayerSliceBounds_invariants (xmssDimsToSpec d) layer a b c e hspec
    rcases hinv with ⟨pkS, otsS, authS, layS, sigS, hszS, _, hba, hab, hbc, hce, hfit⟩
    rw [hszS] at hsiz; dsimp only at hsiz
    unfold Spec.StatefulHBS.xmssLayerSliceBounds at hspec
    split at hspec
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hlt : layer < d.layers.toInt.toNat := hc.2
      have hg : ((!Spec.GoModel.XMSS.validXMSSDimsCore d || decide ((layer : Int) < 0)) ||
          decide (i32ToInt d.layers ≤ (layer : Int))) = false := by
        rw [hvd, hc.1,
          decide_eq_false (show ¬ ((layer : Int) < 0) by omega),
          decide_eq_false (show ¬ (i32ToInt d.layers ≤ (layer : Int)) by change ¬ (d.layers.toInt ≤ _); omega)]; rfl
      rw [hg, if_neg (by decide), hsiz.1, if_neg (by decide)]
      rw [hsiz.2.2.1, hsiz.2.2.2.1, hsiz.2.2.2.2.1, hsiz.2.2.2.2.2]
      unfold Spec.StatefulHBS.xmssSizes at hszS
      rw [if_pos hc.1] at hszS
      unfold xmssDimsToSpec at hspec hszS; dsimp only at hspec hszS
      injection hspec with hp
      injection hszS with hsp
      have hotsE : otsS = d.otsLen.toInt.toNat * d.n.toInt.toNat := (congrArg (fun x => x.2.1) hsp).symm
      have hauthE : authS = d.treeH.toInt.toNat * d.n.toInt.toNat := (congrArg (fun x => x.2.2.1) hsp).symm
      have hlayE : layS = d.otsLen.toInt.toNat * d.n.toInt.toNat + d.treeH.toInt.toNat * d.n.toInt.toNat :=
        (congrArg (fun x => x.2.2.2.1) hsp).symm
      have haE : a = d.idxBytes.toInt.toNat + d.n.toInt.toNat + layer * layS := by
        rw [hlayE]; exact (congrArg Prod.fst hp).symm
      have hbE : b = a + otsS := by rw [haE, hlayE, hotsE]; exact (congrArg (fun x => x.2.1) hp).symm
      have heE : e = c + authS := by rw [← hbc, hbE, haE, hlayE, hotsE, hauthE]; exact (congrArg (fun x => x.2.2.2) hp).symm
      have hiC : i32ToInt d.idxBytes = (d.idxBytes.toInt.toNat : Int) := by change d.idxBytes.toInt = _; omega
      have hnC : i32ToInt d.n = (d.n.toInt.toNat : Int) := by change d.n.toInt = _; omega
      rw [hiC, hnC]
      have hloEq : (d.idxBytes.toInt.toNat : Int) + (d.n.toInt.toNat : Int) + (layer : Int) * (layS : Int) = (a : Int) := by
        rw [haE]; simp only [Int.ofNat_add, Int.ofNat_mul]
      have hhiEq : (a : Int) + (otsS : Int) = (b : Int) := by rw [hbE]; omega
      have haHiEq : (b : Int) + (authS : Int) = (e : Int) := by rw [hbc, heE]; omega
      rw [hloEq, hhiEq, haHiEq]
      have hg2 : (decide ((a : Int) < (d.idxBytes.toInt.toNat : Int) + (d.n.toInt.toNat : Int)) ||
          decide ((sigS : Int) < (e : Int))) = false := by
        rw [decide_eq_false (show ¬ ((a : Int) < (d.idxBytes.toInt.toNat : Int) + (d.n.toInt.toNat : Int)) by omega),
          decide_eq_false (show ¬ ((sigS : Int) < (e : Int)) by omega)]; rfl
      rw [hg2, if_neg (by decide)]
      dsimp only
      exact ⟨rfl, rfl, rfl, by rw [hbc], rfl, hba, hab, hbc, hce⟩
    · cases hspec

private theorem xmss_baseW16_loop (msg lengths : Array UInt8) (hlen : lengths.size = 67) :
    ∀ k : Nat, k ≤ 32 →
      let (csum, out) := forRange (0 : Int) (k : Int) ((0 : Int), lengths) (fun (i : Int) (csum, lengths) =>
        let v : Int := u8ToInt (getArr msg i)
        let v : Int := if (decide (v < 0) || decide (255 < v)) then 0 else v
        let hi : Int := divInt v 16
        let lo : Int := remInt v 16
        let lengths := setArr lengths (2 * i) (u8 hi)
        let lengths := setArr lengths (2 * i + 1) (u8 lo)
        let csum := csum + ((15 - hi) + (15 - lo))
        (csum, lengths))
      out.size = 67 ∧
      csum = (Spec.StatefulHBS.rawChecksumSum
        (Spec.StatefulHBS.xmssMsgDigit (fun i => (getArr msg (i : Int)).toNat)) 15 (2 * k) : Int) ∧
      ∀ j : Nat, j < 2 * k →
        (getArr out (j : Int)).toNat = Spec.StatefulHBS.xmssMsgDigit (fun i => (getArr msg (i : Int)).toNat) j := by
  intro k hk
  induction k with
  | zero =>
    dsimp only; rw [forRange_zero_nat]
    exact ⟨hlen, rfl, fun _ hj => by omega⟩
  | succ k ih =>
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [forRange_succ_nat]
    generalize hst : forRange (0 : Int) (k : Int) ((0 : Int), lengths) _ = st at hprev ⊢
    rcases st with ⟨cs, arr⟩
    dsimp only at hprev ⊢
    have hvlt : (getArr msg (k : Int)).toNat < 256 := (getArr msg (k : Int)).toBitVec.isLt
    have hvguard : (decide (u8ToInt (getArr msg (k : Int)) < 0) || decide (255 < u8ToInt (getArr msg (k : Int)))) = false := by
      change (decide (((getArr msg (k : Int)).toNat : Int) < 0) || decide (255 < ((getArr msg (k : Int)).toNat : Int))) = false
      rw [decide_eq_false (show ¬ (((getArr msg (k : Int)).toNat : Int) < 0) by omega),
        decide_eq_false (show ¬ ((255 : Int) < ((getArr msg (k : Int)).toNat : Int)) by omega)]; rfl
    rw [hvguard, if_neg (by decide)]
    have hdiv : divInt (u8ToInt (getArr msg (k : Int))) 16 = (((getArr msg (k : Int)).toNat / 16 : Nat) : Int) := by
      change divInt ((getArr msg (k : Int)).toNat : Int) 16 = _
      rw [divInt_nonneg _ 16 (by omega) (by decide)]; rfl
    have hrem : remInt (u8ToInt (getArr msg (k : Int))) 16 = (((getArr msg (k : Int)).toNat % 16 : Nat) : Int) := by
      change remInt ((getArr msg (k : Int)).toNat : Int) 16 = _
      rw [remInt_nonneg _ 16 (by omega) (by decide)]; rfl
    rw [hdiv, hrem]
    have hdig0 : Spec.StatefulHBS.xmssMsgDigit (fun i => (getArr msg (i : Int)).toNat) (2 * k) =
        (getArr msg (k : Int)).toNat / 16 := by
      unfold Spec.StatefulHBS.xmssMsgDigit
      have hd : 2 * k / 2 = k := by omega
      have hm : 2 * k % 2 = 0 := by omega
      rw [hd, hm, if_pos rfl, Nat.mod_eq_of_lt hvlt]
    have hdig1 : Spec.StatefulHBS.xmssMsgDigit (fun i => (getArr msg (i : Int)).toNat) (2 * k + 1) =
        (getArr msg (k : Int)).toNat % 16 := by
      unfold Spec.StatefulHBS.xmssMsgDigit
      have hd : (2 * k + 1) / 2 = k := by omega
      have hm : ¬ ((2 * k + 1) % 2 = 0) := by omega
      rw [hd, if_neg hm, Nat.mod_eq_of_lt hvlt]
    refine ⟨by rw [size_setArr, size_setArr, hprev.1], ?_, ?_⟩
    · have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Spec.StatefulHBS.rawChecksumSum, Spec.StatefulHBS.rawChecksumSum, hdig0, hdig1, hprev.2.1]
      have hhiLe : (getArr msg (k : Int)).toNat / 16 ≤ 15 := by omega
      have hloLe : (getArr msg (k : Int)).toNat % 16 ≤ 15 := by omega
      simp only [Int.ofNat_add, Int.ofNat_sub hhiLe, Int.ofNat_sub hloLe]
      omega
    · intro j hj
      by_cases hj1 : j = 2 * k + 1
      · subst hj1
        have hidx : ((2 * k + 1 : Nat) : Int) = 2 * (k : Int) + 1 := by omega
        rw [hidx, getArr_setArr_same_int _ _ _ (by omega) (by rw [size_setArr, hprev.1]; omega),
          u8_ofNat_toNat _ (by omega), hdig1]
      · rw [getArr_setArr_ne_int _ (2 * (k : Int) + 1) (j : Int) _ (by omega) (by omega) (by omega)]
        by_cases hj0 : j = 2 * k
        · subst hj0
          have hidx : ((2 * k : Nat) : Int) = 2 * (k : Int) := by omega
          rw [hidx, getArr_setArr_same_int _ _ _ (by omega) (by rw [hprev.1]; omega),
            u8_ofNat_toNat _ (by omega), hdig0]
        · rw [getArr_setArr_ne_int _ (2 * (k : Int)) (j : Int) _ (by omega) (by omega) (by omega)]
          exact hprev.2.2 j (by omega)

theorem xmss_baseW16_wotsSpans_and_antiforgery_refines
    (msg msg1 msg2 lengths : Array UInt8) (start steps : Nat) (digit : UInt8)
    (hlen : lengths.size = 67) :
    (let out := Spec.GoModel.XMSS.xmssBaseW16Core msg lengths
     out.size = 67 ∧
     (∀ k : Nat, k < 67 →
       (getArr out (k : Int)).toNat = Spec.StatefulHBS.xmssBaseW16Digit (fun i => (getArr msg (i : Int)).toNat) k ∧
       (getArr out (k : Int)).toNat ≤ 15) ∧
     (getArr out 64).toNat * 256 + (getArr out 65).toNat * 16 + (getArr out 66).toNat =
       Spec.StatefulHBS.xmssRawChecksum (fun i => (getArr msg (i : Int)).toNat)) ∧
    ((∀ i : Nat, i < 64 →
        (getArr (Spec.GoModel.XMSS.xmssBaseW16Core msg1 lengths) (i : Int)).toNat ≤
        (getArr (Spec.GoModel.XMSS.xmssBaseW16Core msg2 lengths) (i : Int)).toNat) →
     (∃ j : Nat, j < 64 ∧
        (getArr (Spec.GoModel.XMSS.xmssBaseW16Core msg1 lengths) (j : Int)).toNat <
        (getArr (Spec.GoModel.XMSS.xmssBaseW16Core msg2 lengths) (j : Int)).toNat) →
     ∃ k : Nat, (k = 64 ∨ k = 65 ∨ k = 66) ∧
       (getArr (Spec.GoModel.XMSS.xmssBaseW16Core msg2 lengths) (k : Int)).toNat <
       (getArr (Spec.GoModel.XMSS.xmssBaseW16Core msg1 lengths) (k : Int)).toNat) ∧
    (let (endS, ok) := Spec.GoModel.XMSS.xmssWOTSChainSpanCore (start : Int) (steps : Int)
     match Spec.StatefulHBS.xmssWOTSChainSpan start steps with
     | none => ok = false ∧ endS = 0
     | some e => ok = true ∧ endS = (e : Int)) ∧
    (let (st, sp, ok) := Spec.GoModel.XMSS.xmssWOTSVerifySpanCore digit
     match Spec.StatefulHBS.xmssWOTSVerifySpan digit.toNat with
     | none => ok = false ∧ st = 0 ∧ sp = 0
     | some (ss, sr) =>
       ok = true ∧ st.toNat = ss ∧ sp.toNat = sr ∧ ss + sr = 15 ∧
       Spec.GoModel.XMSS.xmssWOTSChainSpanCore (st.toNat : Int) (sp.toNat : Int) = (15, true)) := by
  have hbw : ∀ (m : Array UInt8),
      (Spec.GoModel.XMSS.xmssBaseW16Core m lengths).size = 67 ∧
      ∀ k : Nat, k < 67 →
        (getArr (Spec.GoModel.XMSS.xmssBaseW16Core m lengths) (k : Int)).toNat =
          Spec.StatefulHBS.xmssBaseW16Digit (fun i => (getArr m (i : Int)).toNat) k := by
    intro m
    unfold Spec.GoModel.XMSS.xmssBaseW16Core
    dsimp only
    have hloop := xmss_baseW16_loop m lengths hlen 32 (Nat.le_refl 32)
    have h32 : (32 : Int) = ((32 : Nat) : Int) := rfl
    rw [h32]
    generalize hst : forRange (0 : Int) ((32 : Nat) : Int) ((0 : Int), lengths) _ = st at hloop ⊢
    rcases st with ⟨cs, arr⟩
    dsimp only at hloop ⊢
    have hcsEq : cs = (Spec.StatefulHBS.xmssRawChecksum (fun i => (getArr m (i : Int)).toNat) : Int) := hloop.2.1
    have h960 := Spec.StatefulHBS.xmssRawChecksum_le_960 (fun i => (getArr m (i : Int)).toNat)
    rw [hcsEq]
    have hc0 : divInt (Spec.StatefulHBS.xmssRawChecksum (fun i => (getArr m (i : Int)).toNat) : Int) 256 =
        ((Spec.StatefulHBS.xmssRawChecksum (fun i => (getArr m (i : Int)).toNat) / 256 : Nat) : Int) := by
      rw [divInt_nonneg _ 256 (by omega) (by decide)]; rfl
    have hc1 : remInt (divInt (Spec.StatefulHBS.xmssRawChecksum (fun i => (getArr m (i : Int)).toNat) : Int) 16) 16 =
        (((Spec.StatefulHBS.xmssRawChecksum (fun i => (getArr m (i : Int)).toNat) / 16) % 16 : Nat) : Int) := by
      rw [divInt_nonneg _ 16 (by omega) (by decide),
        remInt_nonneg _ 16 (Int.ediv_nonneg (by omega) (by decide)) (by decide)]; rfl
    have hc2 : remInt (Spec.StatefulHBS.xmssRawChecksum (fun i => (getArr m (i : Int)).toNat) : Int) 16 =
        ((Spec.StatefulHBS.xmssRawChecksum (fun i => (getArr m (i : Int)).toNat) % 16 : Nat) : Int) := by
      rw [remInt_nonneg _ 16 (by omega) (by decide)]; rfl
    rw [hc0, hc1, hc2]
    refine ⟨by rw [size_setArr, size_setArr, size_setArr, hloop.1], fun k hk => ?_⟩
    by_cases h66 : k = 66
    · subst h66
      rw [show ((66 : Nat) : Int) = 66 from rfl,
        getArr_setArr_same_int _ 66 _ (by omega) (by rw [size_setArr, size_setArr, hloop.1]; decide),
        u8_ofNat_toNat _ (by omega)]; rfl
    · rw [getArr_setArr_ne_int _ 66 (k : Int) _ (by omega) (by omega) (by omega)]
      by_cases h65 : k = 65
      · subst h65
        rw [show ((65 : Nat) : Int) = 65 from rfl,
          getArr_setArr_same_int _ 65 _ (by omega) (by rw [size_setArr, hloop.1]; decide),
          u8_ofNat_toNat _ (by omega)]; rfl
      · rw [getArr_setArr_ne_int _ 65 (k : Int) _ (by omega) (by omega) (by omega)]
        by_cases h64 : k = 64
        · subst h64
          rw [show ((64 : Nat) : Int) = 64 from rfl,
            getArr_setArr_same_int _ 64 _ (by omega) (by rw [hloop.1]; decide),
            u8_ofNat_toNat _ (by omega)]; rfl
        · rw [getArr_setArr_ne_int _ 64 (k : Int) _ (by omega) (by omega) (by omega)]
          have hlt64 : k < 64 := by omega
          rw [hloop.2.2 k hlt64]
          unfold Spec.StatefulHBS.xmssBaseW16Digit; rw [if_pos hlt64]
  have hchain : ∀ (a b : Nat),
      let (endS, ok) := Spec.GoModel.XMSS.xmssWOTSChainSpanCore (a : Int) (b : Int)
      match Spec.StatefulHBS.xmssWOTSChainSpan a b with
      | none => ok = false ∧ endS = 0
      | some e => ok = true ∧ endS = (e : Int) := by
    intro a b
    unfold Spec.GoModel.XMSS.xmssWOTSChainSpanCore Spec.StatefulHBS.xmssWOTSChainSpan
    dsimp only
    by_cases hle : a + b ≤ 15
    · have hg : ((decide ((a : Int) < 0) || decide ((b : Int) < 0)) || decide (15 < (a : Int) + (b : Int))) = false := by
        rw [decide_eq_false (show ¬ ((a : Int) < 0) by omega),
          decide_eq_false (show ¬ ((b : Int) < 0) by omega),
          decide_eq_false (show ¬ ((15 : Int) < (a : Int) + (b : Int)) by omega)]; rfl
      rw [if_pos hle, hg, if_neg (by decide)]
      exact ⟨rfl, by omega⟩
    · have hg : ((decide ((a : Int) < 0) || decide ((b : Int) < 0)) || decide (15 < (a : Int) + (b : Int))) = true := by
        rw [decide_eq_true (show (15 : Int) < (a : Int) + (b : Int) by omega), Bool.or_true]
      rw [if_neg hle, hg, if_pos rfl]
      exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, hchain start steps, ?_⟩
  · have hm := hbw msg
    have hex := Spec.StatefulHBS.xmssBaseW16_bounds_and_checksum_exact (fun i => (getArr msg (i : Int)).toNat)
    refine ⟨hm.1, fun k hk => ⟨hm.2 k hk, by rw [hm.2 k hk]; exact hex.2.2 k hk⟩, ?_⟩
    have h64 : (getArr (Spec.GoModel.XMSS.xmssBaseW16Core msg lengths) 64).toNat =
        Spec.StatefulHBS.xmssBaseW16Digit (fun i => (getArr msg (i : Int)).toNat) 64 := hm.2 64 (by decide)
    have h65 : (getArr (Spec.GoModel.XMSS.xmssBaseW16Core msg lengths) 65).toNat =
        Spec.StatefulHBS.xmssBaseW16Digit (fun i => (getArr msg (i : Int)).toNat) 65 := hm.2 65 (by decide)
    have h66 : (getArr (Spec.GoModel.XMSS.xmssBaseW16Core msg lengths) 66).toNat =
        Spec.StatefulHBS.xmssBaseW16Digit (fun i => (getArr msg (i : Int)).toNat) 66 := hm.2 66 (by decide)
    rw [h64, h65, h66]; exact hex.1
  · intro hle hstr
    have hm1 := hbw msg1
    have hm2 := hbw msg2
    have hleS : ∀ i : Nat, i < 64 →
        Spec.StatefulHBS.xmssMsgDigit (fun k => (getArr msg1 (k : Int)).toNat) i ≤
        Spec.StatefulHBS.xmssMsgDigit (fun k => (getArr msg2 (k : Int)).toNat) i := by
      intro i hi
      have e1 := hm1.2 i (by omega); have e2 := hm2.2 i (by omega)
      unfold Spec.StatefulHBS.xmssBaseW16Digit at e1 e2; rw [if_pos hi] at e1 e2
      rw [← e1, ← e2]; exact hle i hi
    have hstrS : ∃ j : Nat, j < 64 ∧
        Spec.StatefulHBS.xmssMsgDigit (fun k => (getArr msg1 (k : Int)).toNat) j <
        Spec.StatefulHBS.xmssMsgDigit (fun k => (getArr msg2 (k : Int)).toNat) j := by
      rcases hstr with ⟨j, hj, hlt⟩
      refine ⟨j, hj, ?_⟩
      have e1 := hm1.2 j (by omega); have e2 := hm2.2 j (by omega)
      unfold Spec.StatefulHBS.xmssBaseW16Digit at e1 e2; rw [if_pos hj] at e1 e2
      rw [← e1, ← e2]; exact hlt
    have haf := (Spec.StatefulHBS.xmssBaseW16_antiforgery _ _ hleS hstrS).2
    rcases haf with ⟨k, hk, hlt⟩
    have hkLt : k < 67 := by rcases hk with rfl | rfl | rfl <;> decide
    refine ⟨k, hk, ?_⟩
    rw [hm1.2 k hkLt, hm2.2 k hkLt]; exact hlt
  · unfold Spec.GoModel.XMSS.xmssWOTSVerifySpanCore
    dsimp only
    cases hspec : Spec.StatefulHBS.xmssWOTSVerifySpan digit.toNat with
    | none =>
      unfold Spec.StatefulHBS.xmssWOTSVerifySpan at hspec
      have hgt : 15 < digit.toNat := by
        by_cases hle : digit.toNat ≤ 15
        · rw [if_pos hle] at hspec; cases hspec
        · omega
      have hd : decide ((15 : UInt8) < digit) = true := decide_eq_true hgt
      rw [hd, if_pos rfl]; exact ⟨rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨ss, sr⟩
      have hep := Spec.StatefulHBS.xmssWOTSVerifySpan_endpoint digit.toNat ss sr hspec
      have hle : digit.toNat ≤ 15 := by omega
      have hd : decide ((15 : UInt8) < digit) = false := decide_eq_false (show ¬ (15 < digit.toNat) by omega)
      rw [hd, if_neg (by decide)]
      have hsub : ((15 : UInt8) - digit).toNat = 15 - digit.toNat := by
        have hlt : digit.toNat < 256 := digit.toBitVec.isLt
        change ((15#8 - digit.toBitVec).toNat) = 15 - digit.toNat
        rw [BitVec.toNat_sub]; change (256 - digit.toNat + 15) % 256 = 15 - digit.toNat; omega
      have hch := hchain digit.toNat ((15 : UInt8) - digit).toNat
      rw [hsub] at hch
      have hchSpec : Spec.StatefulHBS.xmssWOTSChainSpan digit.toNat (15 - digit.toNat) = some 15 := by
        rw [← hep.1, show 15 - ss = sr by omega]; exact hep.2.2
      rw [hchSpec] at hch
      rcases hce : Spec.GoModel.XMSS.xmssWOTSChainSpanCore (digit.toNat : Int) (((15 : UInt8) - digit).toNat : Int) with ⟨e1, ok1⟩
      rw [hsub] at hce
      rw [hce] at hch
      dsimp only at hch ⊢
      refine ⟨rfl, hep.1.symm, by omega, hep.2.1, ?_⟩
      rw [hch.1, hch.2]; rfl

private theorem xmss_subtree_loop (stop : Int) :
    ∀ k b : Nat, b + k ≤ 20 → stop = (b : Int) + (k : Int) →
      forRangeCtl (b : Int) stop ((2 ^ b : Nat) : Int) (fun _ leaves =>
        if decide (524288 < leaves) then LoopCtl.ret ((0 : Int), (0 : Int), false)
        else LoopCtl.cont (leaves * 2)) =
      LoopCtl.cont ((2 ^ (b + k) : Nat) : Int) := by
  intro k
  induction k with
  | zero =>
    intro b _ hst
    rw [forRangeCtl_empty _ _ _ _ (by omega), Nat.add_zero]
  | succ k ih =>
    intro b hbk hst
    rw [forRangeCtl_step _ _ _ _ (by omega)]
    have h2le : 2 ^ b ≤ 524288 := by
      have h1 : 2 ^ b ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans h1 (by decide)
    rw [decide_eq_false (show ¬ ((524288 : Int) < ((2 ^ b : Nat) : Int)) by omega), if_neg (by decide)]
    dsimp only
    have hmul : ((2 ^ b : Nat) : Int) * 2 = ((2 ^ (b + 1) : Nat) : Int) := by
      rw [Nat.pow_succ]; simp only [Int.ofNat_mul]; rfl
    have hb1 : (b : Int) + 1 = ((b + 1 : Nat) : Int) := by omega
    rw [hmul, hb1, ih (b + 1) (by omega) (by omega)]
    have hadd : b + 1 + k = b + (k + 1) := by omega
    rw [hadd]

private theorem xmss_coord_loop (stop : Int) :
    ∀ k b : Nat, b + k ≤ 20 → stop = (b : Int) + (k : Int) →
      ∀ (leaf : UInt32) (cur : UInt64), leaf.toNat < 2 ^ b →
        forRangeCtl (b : Int) stop (UInt32.ofNat (2 ^ b), leaf, cur) (fun _ (bit, leafIdx, nextTreeIdx) =>
          if decide ((524288 : UInt32) < bit) then LoopCtl.ret ((0 : UInt32), (0 : UInt64), false)
          else
            let leafIdx := if remU64 nextTreeIdx 2 == 1 then leafIdx + bit else leafIdx
            let nextTreeIdx := divU64 nextTreeIdx 2
            let bit := bit * 2
            LoopCtl.cont (bit, leafIdx, nextTreeIdx)) =
        LoopCtl.cont (UInt32.ofNat (2 ^ (b + k)),
          UInt32.ofNat (leaf.toNat + (cur.toNat % 2 ^ k) * 2 ^ b),
          UInt64.ofNat (cur.toNat / 2 ^ k)) := by
  intro k
  induction k with
  | zero =>
    intro b _ hst leaf cur _
    rw [forRangeCtl_empty _ _ _ _ (by omega), Nat.add_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_mul,
      Nat.add_zero, Nat.div_one]
    have hl : UInt32.ofNat leaf.toNat = leaf := UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      change leaf.toNat % 4294967296 = leaf.toNat; exact Nat.mod_eq_of_lt leaf.toBitVec.isLt))
    have hc : UInt64.ofNat cur.toNat = cur := UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      change cur.toNat % 18446744073709551616 = cur.toNat; exact Nat.mod_eq_of_lt cur.toBitVec.isLt))
    rw [hl, hc]
  | succ k ih =>
    intro b hbk hst leaf cur hleaf
    rw [forRangeCtl_step _ _ _ _ (by omega)]
    dsimp only
    have h2le : 2 ^ b ≤ 524288 := Nat.le_trans (Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (show b ≤ 19 by omega)) (by decide)
    have hbitNat : (UInt32.ofNat (2 ^ b)).toNat = 2 ^ b := by
      change (2 ^ b) % 4294967296 = 2 ^ b; exact Nat.mod_eq_of_lt (by omega)
    have hguard : decide ((524288 : UInt32) < UInt32.ofNat (2 ^ b)) = false :=
      decide_eq_false (show ¬ ((524288 : UInt32).toNat < (UInt32.ofNat (2 ^ b)).toNat) by rw [hbitNat]; change ¬ (524288 < 2 ^ b); omega)
    rw [hguard, if_neg (by decide)]
    dsimp only
    have hrem : (remU64 cur 2).toNat = cur.toNat % 2 := by unfold remU64; rw [if_neg (by decide)]; rfl
    have hdiv : (divU64 cur 2).toNat = cur.toNat / 2 := by unfold divU64; rw [if_neg (by decide)]; rfl
    have hbit2 : UInt32.ofNat (2 ^ b) * 2 = UInt32.ofNat (2 ^ (b + 1)) := by
      apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change ((UInt32.ofNat (2 ^ b)).toNat * 2) % 4294967296 = (2 ^ (b + 1)) % 4294967296
      rw [hbitNat, Nat.pow_succ]
    let leaf' := if (remU64 cur 2 == 1) = true then leaf + UInt32.ofNat (2 ^ b) else leaf
    have hleaf' : leaf'.toNat = leaf.toNat + (cur.toNat % 2) * 2 ^ b := by
      dsimp only [leaf']
      by_cases hodd : cur.toNat % 2 = 1
      · have hbeq : (remU64 cur 2 == 1) = true := beq_iff_eq.mpr
          (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (show (remU64 cur 2).toNat = 1 by rw [hrem]; exact hodd)))
        rw [hbeq, if_pos rfl, u32_add_toNat_no_overflow _ _ (by rw [hbitNat]; omega), hbitNat, hodd, Nat.one_mul]
      · have hbeq : (remU64 cur 2 == 1) = false := beq_false_of_ne (fun h => hodd (by rw [← hrem, h]; rfl))
        have hz : cur.toNat % 2 = 0 := by omega
        rw [hbeq, if_neg (by decide), hz, Nat.zero_mul, Nat.add_zero]
    have hleaf'Lt : leaf'.toNat < 2 ^ (b + 1) := by
      rw [hleaf', Nat.pow_succ]; have : cur.toNat % 2 ≤ 1 := by omega
      have hmul : (cur.toNat % 2) * 2 ^ b ≤ 1 * 2 ^ b := Nat.mul_le_mul this (Nat.le_refl _)
      omega
    have hb1 : (b : Int) + 1 = ((b + 1 : Nat) : Int) := by omega
    rw [hbit2, hb1]
    have hrec := ih (b + 1) (by omega) (by omega) leaf' (divU64 cur 2) hleaf'Lt
    rw [hrec, hdiv, hleaf']
    have hadd : b + 1 + k = b + (k + 1) := by omega
    have hdivEq : cur.toNat / 2 / 2 ^ k = cur.toNat / 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
    have hmodEq : (cur.toNat % 2) * 2 ^ b + (cur.toNat / 2 % 2 ^ k) * 2 ^ (b + 1) =
        (cur.toNat % 2 ^ (k + 1)) * 2 ^ b := by
      have hmod2 : cur.toNat % 2 ^ (k + 1) = cur.toNat % 2 + 2 * (cur.toNat / 2 % 2 ^ k) := by
        have hdm1 := Nat.div_add_mod cur.toNat 2
        have hdm2 := Nat.div_add_mod (cur.toNat / 2) (2 ^ k)
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        have hlt2 : cur.toNat / 2 % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
        have hmul2 : (cur.toNat / 2 / 2 ^ k) * 2 ^ (k + 1) = 2 * (2 ^ k * (cur.toNat / 2 / 2 ^ k)) := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (cur.toNat / 2 / 2 ^ k) (2 ^ k), Nat.mul_comm _ 2]
        have h1 : cur.toNat = (cur.toNat / 2 / 2 ^ k) * 2 ^ (k + 1) + (cur.toNat % 2 + 2 * (cur.toNat / 2 % 2 ^ k)) := by
          omega
        have hlt : cur.toNat % 2 + 2 * (cur.toNat / 2 % 2 ^ k) < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        calc cur.toNat % 2 ^ (k + 1)
          _ = ((cur.toNat / 2 / 2 ^ k) * 2 ^ (k + 1) + (cur.toNat % 2 + 2 * (cur.toNat / 2 % 2 ^ k))) % 2 ^ (k + 1) :=
                congrArg (· % 2 ^ (k + 1)) h1
          _ = (cur.toNat % 2 + 2 * (cur.toNat / 2 % 2 ^ k)) % 2 ^ (k + 1) := Nat.mul_add_mod_self_right _ _ _
          _ = cur.toNat % 2 + 2 * (cur.toNat / 2 % 2 ^ k) := Nat.mod_eq_of_lt hlt
      rw [hmod2, Nat.add_mul, Nat.pow_succ]
      have hassoc : 2 * (cur.toNat / 2 % 2 ^ k) * 2 ^ b = (cur.toNat / 2 % 2 ^ k) * (2 ^ b * 2) := by
        rw [Nat.mul_comm (2 ^ b) 2, ← Nat.mul_assoc, Nat.mul_comm 2]
      rw [hassoc]
    rw [hadd, hdivEq, Nat.add_assoc, hmodEq]

theorem xmss_ltree_subtree_auth_and_treeCoord_refines
    (lLen treeH levelSize idx totalNodes nodeIdx : Nat) (curTreeIdx : UInt64) :
    (let (pairs, hasOdd, nextLen, ok) := Spec.GoModel.XMSS.xmssLTreeStepCore (lLen : Int)
     match Spec.StatefulHBS.xmssLTreeStep lLen with
     | none => ok = false ∧ pairs = 0 ∧ hasOdd = false ∧ nextLen = 0
     | some (sp, so, sn) =>
       ok = true ∧ pairs = (sp : Int) ∧ hasOdd = so ∧ nextLen = (sn : Int) ∧
       1 ≤ sn ∧ sn < lLen ∧ 2 * sp + (if so then 1 else 0) = lLen) ∧
    (let (leaves, tot, ok) := Spec.GoModel.XMSS.xmssSubtreeNodeCountCore (treeH : Int)
     match Spec.StatefulHBS.xmssSubtreeNodeCount treeH with
     | none => ok = false ∧ leaves = 0 ∧ tot = 0
     | some (sl, st) => ok = true ∧ leaves = (sl : Int) ∧ tot = (st : Int)) ∧
    (let (par, l, r, ok) := Spec.GoModel.XMSS.xmssSubtreeParentCore (levelSize : Int) (idx : Int) (totalNodes : Int)
     match Spec.StatefulHBS.xmssSubtreeParent levelSize idx totalNodes with
     | none => ok = false ∧ par = 0 ∧ l = 0 ∧ r = 0
     | some (sp, sl, sr) =>
       ok = true ∧ par = (sp : Int) ∧ l = (sl : Int) ∧ r = (sr : Int) ∧
       1 ≤ sp ∧ sl < sr ∧ sr < totalNodes ∧ sl / 2 = sp ∧ sr / 2 = sp) ∧
    (let (sib, par, isR, ok) := Spec.GoModel.XMSS.xmssAuthSiblingCore (nodeIdx : Int) (totalNodes : Int)
     match Spec.StatefulHBS.xmssAuthSibling nodeIdx totalNodes with
     | none => ok = false ∧ sib = 0 ∧ par = 0 ∧ isR = false
     | some (ss, sp, sr) =>
       ok = true ∧ sib = (ss : Int) ∧ par = (sp : Int) ∧ isR = sr ∧
       Spec.GoModel.XMSS.xmssAuthSiblingCore sib (totalNodes : Int) = ((nodeIdx : Int), par, !isR, true)) ∧
    (let (leaf, nextT, ok) := Spec.GoModel.XMSS.xmssStepTreeCoordCore curTreeIdx (treeH : Int)
     match Spec.StatefulHBS.xmssStepTreeCoord curTreeIdx.toNat treeH with
     | none => ok = false ∧ leaf = 0 ∧ nextT = 0
     | some (sl, sn) =>
       ok = true ∧ leaf.toNat = sl ∧ nextT.toNat = sn ∧
       sl < 2 ^ treeH ∧ sn * 2 ^ treeH + sl = curTreeIdx.toNat) := by
  have hauth : ∀ (ni : Nat),
      let (sib, par, isR, ok) := Spec.GoModel.XMSS.xmssAuthSiblingCore (ni : Int) (totalNodes : Int)
      match Spec.StatefulHBS.xmssAuthSibling ni totalNodes with
      | none => ok = false ∧ sib = 0 ∧ par = 0 ∧ isR = false
      | some (ss, sp, sr) => ok = true ∧ sib = (ss : Int) ∧ par = (sp : Int) ∧ isR = sr := by
    intro ni
    unfold Spec.GoModel.XMSS.xmssAuthSiblingCore Spec.StatefulHBS.xmssAuthSibling
    dsimp only
    have hremT : remInt (totalNodes : Int) 2 = ((totalNodes % 2 : Nat) : Int) := by
      rw [remInt_nonneg _ 2 (by omega) (by decide)]; rfl
    rw [hremT]
    by_cases hc : 4 ≤ totalNodes ∧ totalNodes % 2 = 0 ∧ 2 ≤ ni ∧ ni < totalNodes
    · have hg : (((decide ((totalNodes : Int) < 4) || (((totalNodes % 2 : Nat) : Int) != 0)) ||
          decide ((ni : Int) < 2)) || decide ((totalNodes : Int) ≤ (ni : Int))) = false := by
        rw [decide_eq_false (show ¬ ((totalNodes : Int) < 4) by omega),
          hc.2.1, show (((0 : Nat) : Int) != 0) = false by decide,
          decide_eq_false (show ¬ ((ni : Int) < 2) by omega),
          decide_eq_false (show ¬ ((totalNodes : Int) ≤ (ni : Int)) by omega)]; rfl
      rw [if_pos hc, hg]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [divInt_nonneg _ 2 (by omega) (by decide), remInt_nonneg _ 2 (by omega) (by decide)]
      by_cases hodd : ni % 2 = 1
      · have hb : ((ni : Int) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
        rw [if_pos hodd, hb]; simp only [↓reduceIte]
        exact ⟨trivial, by omega, rfl, trivial⟩
      · have hb : ((ni : Int) % 2 == 1) = false := beq_false_of_ne (by omega)
        rw [if_neg hodd, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, by omega, rfl, trivial⟩
    · have hg : (((decide ((totalNodes : Int) < 4) || (((totalNodes % 2 : Nat) : Int) != 0)) ||
          decide ((ni : Int) < 2)) || decide ((totalNodes : Int) ≤ (ni : Int))) = true := by
        by_cases h1 : totalNodes < 4
        · rw [decide_eq_true (show (totalNodes : Int) < 4 by omega)]; rfl
        · by_cases h2 : totalNodes % 2 ≠ 0
          · rw [bne_iff_ne.mpr (show ((totalNodes % 2 : Nat) : Int) ≠ 0 by omega), Bool.or_true]; rfl
          · by_cases h3 : ni < 2
            · rw [decide_eq_true (show (ni : Int) < 2 by omega), Bool.or_true]; rfl
            · rw [decide_eq_true (show (totalNodes : Int) ≤ (ni : Int) by omega), Bool.or_true]
      rw [if_neg hc, hg, if_pos rfl]
      exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.XMSS.xmssLTreeStepCore
    dsimp only
    cases hspec : Spec.StatefulHBS.xmssLTreeStep lLen with
    | none =>
      unfold Spec.StatefulHBS.xmssLTreeStep at hspec
      have hbad : ¬ (2 ≤ lLen ∧ lLen ≤ 67) := fun hc => by rw [if_pos hc] at hspec; cases hspec
      have hg : (decide ((lLen : Int) < 2) || decide (67 < (lLen : Int))) = true := by
        by_cases h1 : lLen < 2
        · rw [decide_eq_true (show (lLen : Int) < 2 by omega)]; rfl
        · rw [decide_eq_true (show (67 : Int) < (lLen : Int) by omega), Bool.or_true]
      rw [hg, if_pos rfl]; exact ⟨rfl, rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨sp, so, sn⟩
      have hdec := Spec.StatefulHBS.xmssLTreeStep_decreases lLen sp sn so hspec
      unfold Spec.StatefulHBS.xmssLTreeStep at hspec
      split at hspec
      · rename_i hc
        dsimp only at hspec; injection hspec with hp
        have hsp : sp = lLen / 2 := (congrArg Prod.fst hp).symm
        have hso : so = (lLen % 2 == 1) := (congrArg (fun x => x.2.1) hp).symm
        have hsn : sn = if (lLen % 2 == 1) then lLen / 2 + 1 else lLen / 2 := (congrArg (fun x => x.2.2) hp).symm
        have hg : (decide ((lLen : Int) < 2) || decide (67 < (lLen : Int))) = false := by
          rw [decide_eq_false (show ¬ ((lLen : Int) < 2) by omega),
            decide_eq_false (show ¬ ((67 : Int) < (lLen : Int)) by omega)]; rfl
        rw [hg, if_neg (by decide), divInt_nonneg _ 2 (by omega) (by decide), remInt_nonneg _ 2 (by omega) (by decide)]
        by_cases hodd : lLen % 2 = 1
        · have hb : ((lLen : Int) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
          have hbN : (lLen % 2 == 1) = true := beq_iff_eq.mpr hodd
          rw [hb, if_pos rfl]
          rw [hbN] at hso hsn
          simp only [↓reduceIte] at hsn
          exact ⟨rfl, by rw [hsp]; rfl, hso.symm, by rw [hsn]; change (lLen : Int) / 2 + 1 = _; omega, hdec.1, hdec.2.1, hdec.2.2⟩
        · have hb : ((lLen : Int) % 2 == 1) = false := beq_false_of_ne (by omega)
          have hbN : (lLen % 2 == 1) = false := beq_false_of_ne hodd
          rw [hb, if_neg (by decide)]
          rw [hbN] at hso hsn
          simp only [Bool.false_eq_true, ↓reduceIte] at hsn
          exact ⟨rfl, by rw [hsp]; rfl, hso.symm, by rw [hsn]; rfl, hdec.1, hdec.2.1, hdec.2.2⟩
      · cases hspec
  · unfold Spec.GoModel.XMSS.xmssSubtreeNodeCountCore Spec.StatefulHBS.xmssSubtreeNodeCount
    dsimp only
    by_cases hc : 1 ≤ treeH ∧ treeH ≤ 20
    · have hg : (decide ((treeH : Int) < 1) || decide (20 < (treeH : Int))) = false := by
        rw [decide_eq_false (show ¬ ((treeH : Int) < 1) by omega),
          decide_eq_false (show ¬ ((20 : Int) < (treeH : Int)) by omega)]; rfl
      rw [if_pos hc, hg, if_neg (by decide)]
      have hl := xmss_subtree_loop (treeH : Int) treeH 0 (by omega) (by omega)
      simp only [Nat.pow_zero, Nat.zero_add] at hl
      change (match forRangeCtl ((0 : Nat) : Int) (treeH : Int) ((1 : Nat) : Int) _ with
        | LoopCtl.ret _r => _r | LoopCtl.brk leaves | LoopCtl.cont leaves => (leaves, 2 * leaves, true)) |> fun p =>
          p.2.2 = true ∧ p.1 = ((2 ^ treeH : Nat) : Int) ∧ p.2.1 = ((2 * 2 ^ treeH : Nat) : Int)
      rw [hl]
      exact ⟨rfl, rfl, by simp only [Int.ofNat_mul]; rfl⟩
    · have hg : (decide ((treeH : Int) < 1) || decide (20 < (treeH : Int))) = true := by
        by_cases h1 : treeH < 1
        · rw [decide_eq_true (show (treeH : Int) < 1 by omega)]; rfl
        · rw [decide_eq_true (show (20 : Int) < (treeH : Int) by omega), Bool.or_true]
      rw [if_neg hc, hg, if_pos rfl]
      exact ⟨rfl, rfl, rfl⟩
  · unfold Spec.GoModel.XMSS.xmssSubtreeParentCore
    dsimp only
    cases hspec : Spec.StatefulHBS.xmssSubtreeParent levelSize idx totalNodes with
    | none =>
      unfold Spec.StatefulHBS.xmssSubtreeParent at hspec
      have hbad : ¬ (1 ≤ levelSize ∧ idx < levelSize ∧ 4 * levelSize ≤ totalNodes) :=
        fun hc => by rw [if_pos hc] at hspec; cases hspec
      have hg : (((decide ((levelSize : Int) < 1) || decide ((idx : Int) < 0)) ||
          decide ((levelSize : Int) ≤ (idx : Int))) || decide ((totalNodes : Int) < 4 * (levelSize : Int))) = true := by
        by_cases h1 : levelSize < 1
        · rw [decide_eq_true (show (levelSize : Int) < 1 by omega)]; rfl
        · by_cases h2 : levelSize ≤ idx
          · rw [decide_eq_true (show (levelSize : Int) ≤ (idx : Int) by omega), Bool.or_true]; rfl
          · rw [decide_eq_true (show (totalNodes : Int) < 4 * (levelSize : Int) by omega), Bool.or_true]
      rw [hg, if_pos rfl]; exact ⟨rfl, rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨sp, sl, sr⟩
      have hinv := Spec.StatefulHBS.xmssSubtreeParent_invariants levelSize idx totalNodes sp sl sr hspec
      unfold Spec.StatefulHBS.xmssSubtreeParent at hspec
      split at hspec
      · rename_i hc
        dsimp only at hspec; injection hspec with hp
        have hsp : sp = levelSize + idx := (congrArg Prod.fst hp).symm
        have hsl : sl = 2 * (levelSize + idx) := (congrArg (fun x => x.2.1) hp).symm
        have hsr : sr = 2 * (levelSize + idx) + 1 := (congrArg (fun x => x.2.2) hp).symm
        have hg : (((decide ((levelSize : Int) < 1) || decide ((idx : Int) < 0)) ||
            decide ((levelSize : Int) ≤ (idx : Int))) || decide ((totalNodes : Int) < 4 * (levelSize : Int))) = false := by
          rw [decide_eq_false (show ¬ ((levelSize : Int) < 1) by omega),
            decide_eq_false (show ¬ ((idx : Int) < 0) by omega),
            decide_eq_false (show ¬ ((levelSize : Int) ≤ (idx : Int)) by omega),
            decide_eq_false (show ¬ ((totalNodes : Int) < 4 * (levelSize : Int)) by omega)]; rfl
        rw [hg, if_neg (by decide)]
        dsimp only
        exact ⟨rfl, by omega, by omega, by omega, hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
      · cases hspec
  · have ha1 := hauth nodeIdx
    dsimp only at ha1 ⊢
    cases hspec : Spec.StatefulHBS.xmssAuthSibling nodeIdx totalNodes with
    | none => rw [hspec] at ha1; exact ha1
    | some p =>
      rcases p with ⟨ss, sp, sr⟩
      rw [hspec] at ha1
      have hinv := Spec.StatefulHBS.xmssAuthSibling_involution nodeIdx totalNodes ss sp sr hspec
      have ha2 := hauth ss
      dsimp only at ha2
      rw [hinv.2.2.2.2.2.2] at ha2
      refine ⟨ha1.1, ha1.2.1, ha1.2.2.1, ha1.2.2.2, ?_⟩
      rw [ha1.2.1]
      rcases hce : Spec.GoModel.XMSS.xmssAuthSiblingCore (ss : Int) (totalNodes : Int) with ⟨s2, p2, ir2, ok2⟩
      rw [hce] at ha2; dsimp only at ha2
      rw [ha2.1, ha2.2.1, ha2.2.2.1, ha2.2.2.2, ha1.2.2.1, ha1.2.2.2]
  · unfold Spec.GoModel.XMSS.xmssStepTreeCoordCore
    dsimp only
    cases hspec : Spec.StatefulHBS.xmssStepTreeCoord curTreeIdx.toNat treeH with
    | none =>
      unfold Spec.StatefulHBS.xmssStepTreeCoord at hspec
      have hbad : ¬ (1 ≤ treeH ∧ treeH ≤ 20) := fun hc => by rw [if_pos hc] at hspec; cases hspec
      have hg : (decide ((treeH : Int) < 1) || decide (20 < (treeH : Int))) = true := by
        by_cases h1 : treeH < 1
        · rw [decide_eq_true (show (treeH : Int) < 1 by omega)]; rfl
        · rw [decide_eq_true (show (20 : Int) < (treeH : Int) by omega), Bool.or_true]
      rw [hg, if_pos rfl]; exact ⟨rfl, rfl, rfl⟩
    | some p =>
      rcases p with ⟨sl, sn⟩
      have hrec := Spec.StatefulHBS.xmssStepTreeCoord_recombine curTreeIdx.toNat treeH sl sn hspec
      unfold Spec.StatefulHBS.xmssStepTreeCoord at hspec
      rw [if_pos ⟨hrec.1, hrec.2.1⟩] at hspec
      injection hspec with hp
      have hsl : sl = curTreeIdx.toNat % 2 ^ treeH := (congrArg Prod.fst hp).symm
      have hsn : sn = curTreeIdx.toNat / 2 ^ treeH := (congrArg Prod.snd hp).symm
      have hg : (decide ((treeH : Int) < 1) || decide (20 < (treeH : Int))) = false := by
        rw [decide_eq_false (show ¬ ((treeH : Int) < 1) by omega),
          decide_eq_false (show ¬ ((20 : Int) < (treeH : Int)) by omega)]; rfl
      rw [hg, if_neg (by decide)]
      have hl := xmss_coord_loop (treeH : Int) treeH 0 (by omega) (by omega) 0 curTreeIdx (by decide)
      simp only [Nat.pow_zero, Nat.zero_add, Nat.mul_one] at hl
      have hl0 : (0 : UInt32).toNat = 0 := rfl
      rw [hl0, Nat.zero_add] at hl
      change (match forRangeCtl ((0 : Nat) : Int) (treeH : Int) (UInt32.ofNat 1, (0 : UInt32), curTreeIdx) _ with
        | LoopCtl.ret _r => _r | LoopCtl.brk (_, leafIdx, nextTreeIdx) | LoopCtl.cont (_, leafIdx, nextTreeIdx) => (leafIdx, nextTreeIdx, true)) |>
        fun r => r.2.2 = true ∧ r.1.toNat = sl ∧ r.2.1.toNat = sn ∧ sl < 2 ^ treeH ∧ sn * 2 ^ treeH + sl = curTreeIdx.toNat
      rw [hl]
      have h2le : 2 ^ treeH ≤ 1048576 := Nat.le_trans (Nat.pow_le_pow_right (by decide) hrec.2.1) (by decide)
      have hcurLt : curTreeIdx.toNat < 18446744073709551616 := curTreeIdx.toBitVec.isLt
      have hleafNat : (UInt32.ofNat (curTreeIdx.toNat % 2 ^ treeH)).toNat = curTreeIdx.toNat % 2 ^ treeH := by
        change (curTreeIdx.toNat % 2 ^ treeH) % 4294967296 = _; exact Nat.mod_eq_of_lt (by omega)
      have hnextNat : (UInt64.ofNat (curTreeIdx.toNat / 2 ^ treeH)).toNat = curTreeIdx.toNat / 2 ^ treeH := by
        have hle : curTreeIdx.toNat / 2 ^ treeH ≤ curTreeIdx.toNat := Nat.div_le_self _ _
        change (curTreeIdx.toNat / 2 ^ treeH) % 18446744073709551616 = _; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨rfl, by rw [hleafNat, hsl], by rw [hnextNat, hsn], hrec.2.2.1, hrec.2.2.2⟩

private theorem xmss_copySigR_loop (sig : GoSlice UInt8) (idxBytes : Nat) (rOut : Array UInt8)
    (hr : rOut.size = 32) (hsig : (idxBytes : Int) + 32 ≤ sLen sig) :
    ∀ k : Nat, k ≤ 32 →
      let res := forRange (0 : Int) (k : Int) rOut (fun i rOut =>
        let pos : Int := (idxBytes : Int) + i
        if decide (0 ≤ pos) && decide (pos < sLen sig) then setArr rOut i (sGet sig pos) else rOut)
      res.size = 32 ∧ ∀ i : Nat, i < k → getArr res (i : Int) = sGet sig ((idxBytes + i : Nat) : Int) := by
  intro k hk
  induction k with
  | zero => dsimp only; rw [forRange_zero_nat]; exact ⟨hr, fun _ hi => by omega⟩
  | succ k ih =>
    have hprev := ih (by omega)
    dsimp only at hprev ⊢
    rw [forRange_succ_nat]
    have hg : (decide ((0 : Int) ≤ (idxBytes : Int) + (k : Int)) && decide ((idxBytes : Int) + (k : Int) < sLen sig)) = true := by
      rw [decide_eq_true (show (0 : Int) ≤ (idxBytes : Int) + (k : Int) by omega),
        decide_eq_true (show (idxBytes : Int) + (k : Int) < sLen sig by omega)]; rfl
    rw [hg, if_pos rfl]
    refine ⟨by rw [size_setArr, hprev.1], fun i hi => ?_⟩
    by_cases hik : i = k
    · subst hik
      rw [getArr_setArr_same_int _ (i : Int) _ (by omega) (by rw [hprev.1]; omega)]
      have hpos : (idxBytes : Int) + (i : Int) = ((idxBytes + i : Nat) : Int) := by omega
      rw [hpos]
    · rw [getArr_setArr_ne_int _ (k : Int) (i : Int) _ (by omega) (by omega) (by omega)]
      exact hprev.2 i (by omega)

private theorem xmss_decodeIdx_loop (sig : GoSlice UInt8) (stop : Int) :
    ∀ k b : Nat, b + k ≤ 8 → stop = (b : Int) + (k : Int) →
      ∀ (acc : UInt64), acc.toNat = Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sig (i : Int)).toNat) b →
        forRangeCtl (b : Int) stop acc (fun i parsed =>
          if decide ((72057594037927935 : UInt64) < parsed) then LoopCtl.ret ((0 : UInt64), false)
          else LoopCtl.cont (parsed * 256 + u8ToU64 (sGet sig i))) =
        LoopCtl.cont (UInt64.ofNat (Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sig (i : Int)).toNat) (b + k))) := by
  intro k
  induction k with
  | zero =>
    intro b _ hst acc hacc
    rw [forRangeCtl_empty _ _ _ _ (by omega), Nat.add_zero, ← hacc]
    have heq : UInt64.ofNat acc.toNat = acc := UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      change acc.toNat % 18446744073709551616 = acc.toNat; exact Nat.mod_eq_of_lt acc.toBitVec.isLt))
    rw [heq]
  | succ k ih =>
    intro b hbk hst acc hacc
    rw [forRangeCtl_step _ _ _ _ (by omega)]
    have hltPow := Spec.StatefulHBS.decodeBEBytes_lt_pow (fun i => (sGet sig (i : Int)).toNat) b
      (fun i _ => (sGet sig (i : Int)).toBitVec.isLt)
    have hpow7 : 256 ^ b ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hcap : 256 ^ 7 = 72057594037927936 := by decide
    have haccLe : acc.toNat ≤ 72057594037927935 := by omega
    have hg : decide ((72057594037927935 : UInt64) < acc) = false :=
      decide_eq_false (show ¬ ((72057594037927935 : UInt64).toNat < acc.toNat) by change ¬ (72057594037927935 < acc.toNat); omega)
    rw [hg, if_neg (by decide)]
    dsimp only
    have hu64 : (u8ToU64 (sGet sig (b : Int))).toNat = (sGet sig (b : Int)).toNat := by
      unfold u8ToU64
      change ((sGet sig (b : Int)).toBitVec.setWidth 64).toNat = (sGet sig (b : Int)).toBitVec.toNat
      rw [BitVec.toNat_setWidth]
      have hbLt := (sGet sig (b : Int)).toBitVec.isLt
      exact Nat.mod_eq_of_lt (by omega)
    have hmul : (acc * 256).toNat = acc.toNat * 256 := by
      change (acc.toNat * 256) % 18446744073709551616 = acc.toNat * 256
      exact Nat.mod_eq_of_lt (by omega)
    have hbLt : (sGet sig (b : Int)).toNat < 256 := (sGet sig (b : Int)).toBitVec.isLt
    have hnext : (acc * 256 + u8ToU64 (sGet sig (b : Int))).toNat =
        Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sig (i : Int)).toNat) (b + 1) := by
      rw [u64_add_toNat_no_overflow _ _ (by rw [hmul, hu64]; omega), hmul, hu64, hacc]
      rfl
    have hb1 : (b : Int) + 1 = ((b + 1 : Nat) : Int) := by omega
    rw [hb1, ih (b + 1) (by omega) (by omega) _ hnext]
    have hadd : b + 1 + k = b + (k + 1) := by omega
    rw [hadd]

private theorem xmss_encodeIdx_down (dst : GoSlice UInt8) (idxBytes : Nat)
    (hlen : (idxBytes : Int) ≤ sLen dst) (hdata : dst.off + idxBytes ≤ dst.data.size) :
    ∀ (k : Nat), k < idxBytes →
      ∀ (s : GoSlice UInt8) (rem : UInt64),
        sLen s = sLen dst → s.off = dst.off → s.data.size = dst.data.size →
        let (s', _) := forDown (k : Int) (0 : Int) (s, rem) (fun i (s, rem) =>
          (sSet s i (u64ToU8 (remU64 rem 256)), divU64 rem 256))
        sLen s' = sLen dst ∧ s'.off = dst.off ∧ s'.data.size = dst.data.size ∧
        (∀ j : Nat, j < (sLen dst).toNat →
          sGet s' (j : Int) =
            if j ≤ k then UInt8.ofNat ((rem.toNat / 256 ^ (k - j)) % 256) else sGet s (j : Int)) := by
  intro k
  induction k with
  | zero =>
    intro hk s rem hsL hsO hsD
    dsimp only
    rw [show ((0 : Nat) : Int) = 0 from rfl, forDown_eq]
    have hrem : (u64ToU8 (remU64 rem 256)) = UInt8.ofNat (rem.toNat % 256) := by
      unfold u64ToU8 remU64; rw [if_neg (by decide)]
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change ((rem.toNat % 256) % 256) = (rem.toNat % 256) % 256; rfl
    refine ⟨by rw [sSet_sLen, hsL], by rw [sSet_off, hsO], by rw [sSet_data_size, hsD], fun j hj => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos (Nat.le_refl 0), Nat.sub_self, Nat.pow_zero, Nat.div_one,
        show ((0 : Nat) : Int) = 0 from rfl,
        sGet_sSet_same _ 0 _ (by omega) (by rw [hsL]; omega) (by rw [hsO, hsD]; omega), hrem]
    · rw [if_neg (by omega), sGet_sSet_other _ 0 (j : Int) _ (by omega)]
  | succ k ih =>
    intro hk s rem hsL hsO hsD
    dsimp only
    rw [forDown_step _ _ _ _ (by omega)]
    have hk1 : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
    rw [hk1]
    have hs1L : sLen (sSet s ((k + 1 : Nat) : Int) (u64ToU8 (remU64 rem 256))) = sLen dst := by
      rw [sSet_sLen, hsL]
    have hs1O : (sSet s ((k + 1 : Nat) : Int) (u64ToU8 (remU64 rem 256))).off = dst.off := by
      rw [sSet_off, hsO]
    have hs1D : (sSet s ((k + 1 : Nat) : Int) (u64ToU8 (remU64 rem 256))).data.size = dst.data.size := by
      rw [sSet_data_size, hsD]
    have hrec := ih (by omega) _ (divU64 rem 256) hs1L hs1O hs1D
    dsimp only at hrec ⊢
    have hdiv : (divU64 rem 256).toNat = rem.toNat / 256 := by unfold divU64; rw [if_neg (by decide)]; rfl
    have hrem : (u64ToU8 (remU64 rem 256)) = UInt8.ofNat (rem.toNat % 256) := by
      unfold u64ToU8 remU64; rw [if_neg (by decide)]
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change ((rem.toNat % 256) % 256) = (rem.toNat % 256) % 256; rfl
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun j hj => ?_⟩
    rw [hrec.2.2.2 j hj]
    by_cases hjk : j ≤ k
    · rw [if_pos hjk, if_pos (by omega), hdiv]
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_comm (256 ^ (k - j)) 256, ← Nat.div_div_eq_div_mul]
    · rw [if_neg hjk]
      by_cases hjeq : j = k + 1
      · subst hjeq
        rw [if_pos (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, Nat.div_one,
          sGet_sSet_same _ _ _ (by omega) (by rw [hsL]; omega) (by rw [hsO, hsD]; simp only [Int.toNat_ofNat]; omega), hrem]
      · rw [if_neg (by omega), sGet_sSet_other _ _ _ _ (by omega)]

theorem xmss_pkHeader_and_sigPrefix_roundtrip_refines
    (enc sig dst : GoSlice UInt8) (expectedOID : UInt32)
    (d : Spec.GoModel.XMSS.xmssParamDims) (maxSigs idx : UInt64) (r rOut : Array UInt8)
    (henc : 0 ≤ sLen enc) (hsig : 0 ≤ sLen sig) (hrOut : rOut.size = 32)
    (hnn : 0 ≤ d.n.toInt ∧ 0 ≤ d.w.toInt ∧ 0 ≤ d.otsLen.toInt ∧ 0 ≤ d.fullH.toInt ∧
           0 ≤ d.layers.toInt ∧ 0 ≤ d.treeH.toInt ∧ 0 ≤ d.idxBytes.toInt) :
    Spec.GoModel.XMSS.xmssValidatePKHeaderCore enc expectedOID =
      Spec.StatefulHBS.xmssValidatePKHeader (fun i => (sGet enc (i : Int)).toNat) (sLen enc).toNat expectedOID.toNat ∧
    (let (rRes, idxRes, offRes, ok) := Spec.GoModel.XMSS.xmssDecodeSigPrefixCore sig d maxSigs rOut
     match Spec.StatefulHBS.xmssDecodeSigPrefix (fun i => (sGet sig (i : Int)).toNat) (sLen sig).toNat (xmssDimsToSpec d) maxSigs.toNat with
     | none => ok = false ∧ idxRes = 0 ∧ offRes = 0
     | some (rSpec, idxSpec, offSpec) =>
       ok = true ∧ idxRes.toNat = idxSpec ∧ offRes = (offSpec : Int) ∧
       rRes.size = 32 ∧ ∀ i : Nat, i < 32 → (getArr rRes (i : Int)).toNat = rSpec i) ∧
    (Spec.GoModel.XMSS.validXMSSDimsCore d = true →
     idx.toNat < maxSigs.toNat →
     idx.toNat < 256 ^ d.idxBytes.toInt.toNat →
     (∃ pkS otsS authS layS sigS, Spec.StatefulHBS.xmssSizes (xmssDimsToSpec d) = some (pkS, otsS, authS, layS, sigS) ∧
       sLen dst = (sigS : Int) ∧ dst.off + sigS ≤ dst.data.size) →
     let (encDst, nextOff, encOk) := Spec.GoModel.XMSS.xmssEncodeIdxPrefixCore dst (i32ToInt d.idxBytes) idx r
     let (decR, decIdx, decOff, decOk) := Spec.GoModel.XMSS.xmssDecodeSigPrefixCore encDst d maxSigs rOut
     encOk = true ∧ nextOff = (d.idxBytes.toInt.toNat + 32 : Int) ∧
     decOk = true ∧ decIdx = idx ∧ decOff = (d.idxBytes.toInt.toNat + 32 : Int) ∧
     ∀ i : Nat, i < 32 → getArr decR (i : Int) = getArr r (i : Int)) := by
  have hpk : Spec.GoModel.XMSS.xmssValidatePKHeaderCore enc expectedOID =
      Spec.StatefulHBS.xmssValidatePKHeader (fun i => (sGet enc (i : Int)).toNat) (sLen enc).toNat expectedOID.toNat := by
    unfold Spec.GoModel.XMSS.xmssValidatePKHeaderCore Spec.StatefulHBS.xmssValidatePKHeader
    dsimp only
    by_cases h68 : (sLen enc).toNat = 68
    · have hb1 : (sLen enc != 68) = false := by
        rw [show sLen enc = 68 by omega]; rfl
      have hb2 : ((sLen enc).toNat == 68) = true := beq_iff_eq.mpr h68
      rw [hb1, if_neg (by decide), hb2, Bool.true_and]
      have b0 : (sGet enc 0).toNat < 256 := (sGet enc 0).toBitVec.isLt
      have b1 : (sGet enc 1).toNat < 256 := (sGet enc 1).toBitVec.isLt
      have b2 : (sGet enc 2).toNat < 256 := (sGet enc 2).toBitVec.isLt
      have b3 : (sGet enc 3).toNat < 256 := (sGet enc 3).toBitVec.isLt
      have m0 : (u8ToU32 (sGet enc 0) * 16777216).toNat = (sGet enc 0).toNat * 16777216 := u32_mul_const_toNat _ 16777216 (by decide)
      have m1 : (u8ToU32 (sGet enc 1) * 65536).toNat = (sGet enc 1).toNat * 65536 := u32_mul_const_toNat _ 65536 (by decide)
      have m2 : (u8ToU32 (sGet enc 2) * 256).toNat = (sGet enc 2).toNat * 256 := u32_mul_const_toNat _ 256 (by decide)
      have m3 : (u8ToU32 (sGet enc 3)).toNat = (sGet enc 3).toNat := u8ToU32_toNat _
      have s1 := u32_add_toNat_no_overflow (u8ToU32 (sGet enc 0) * 16777216) (u8ToU32 (sGet enc 1) * 65536) (by rw [m0, m1]; omega)
      have s2 := u32_add_toNat_no_overflow (u8ToU32 (sGet enc 0) * 16777216 + u8ToU32 (sGet enc 1) * 65536) (u8ToU32 (sGet enc 2) * 256) (by rw [s1, m0, m1, m2]; omega)
      have s3 := u32_add_toNat_no_overflow ((u8ToU32 (sGet enc 0) * 16777216 + u8ToU32 (sGet enc 1) * 65536) + u8ToU32 (sGet enc 2) * 256) (u8ToU32 (sGet enc 3)) (by rw [s2, s1, m0, m1, m2, m3]; omega)
      have hval : (((u8ToU32 (sGet enc 0) * 16777216 + u8ToU32 (sGet enc 1) * 65536) + u8ToU32 (sGet enc 2) * 256) + u8ToU32 (sGet enc 3)).toNat =
          Spec.StatefulHBS.decodeBEBytes (fun i => (sGet enc (i : Int)).toNat) 4 := by
        rw [s3, s2, s1, m0, m1, m2, m3]
        unfold Spec.StatefulHBS.decodeBEBytes Spec.StatefulHBS.decodeBEBytes Spec.StatefulHBS.decodeBEBytes
          Spec.StatefulHBS.decodeBEBytes Spec.StatefulHBS.decodeBEBytes
        change _ = ((((0 * 256 + (sGet enc 0).toNat) * 256 + (sGet enc 1).toNat) * 256 + (sGet enc 2).toNat) * 256 + (sGet enc 3).toNat)
        omega
      generalize hoid : (((u8ToU32 (sGet enc 0) * 16777216 + u8ToU32 (sGet enc 1) * 65536) + u8ToU32 (sGet enc 2) * 256) + u8ToU32 (sGet enc 3)) = got at hval ⊢
      by_cases heq : got = expectedOID
      · subst heq; rw [← hval]; simp only [beq_self_eq_true]
      · have hne : got.toNat ≠ expectedOID.toNat := fun hn => heq (UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hn))
        rw [← hval, beq_false_of_ne heq, beq_false_of_ne hne]
    · have hb1 : (sLen enc != 68) = true := bne_iff_ne.mpr (by omega)
      have hb2 : ((sLen enc).toNat == 68) = false := beq_false_of_ne h68
      rw [hb1, if_pos rfl, hb2]; rfl
  have hdec : ∀ (sBuf : GoSlice UInt8), 0 ≤ sLen sBuf →
      let (rRes, idxRes, offRes, ok) := Spec.GoModel.XMSS.xmssDecodeSigPrefixCore sBuf d maxSigs rOut
      match Spec.StatefulHBS.xmssDecodeSigPrefix (fun i => (sGet sBuf (i : Int)).toNat) (sLen sBuf).toNat (xmssDimsToSpec d) maxSigs.toNat with
      | none => ok = false ∧ idxRes = 0 ∧ offRes = 0
      | some (rSpec, idxSpec, offSpec) =>
        ok = true ∧ idxRes.toNat = idxSpec ∧ offRes = (offSpec : Int) ∧
        rRes.size = 32 ∧ ∀ i : Nat, i < 32 → (getArr rRes (i : Int)).toNat = rSpec i := by
    intro sBuf hsBuf
    have hsiz := (xmss_dims_sizes_and_layerBounds_refines d 0 hnn).2.2.2.1
    unfold Spec.GoModel.XMSS.xmssDecodeSigPrefixCore Spec.StatefulHBS.xmssDecodeSigPrefix
    dsimp only
    rcases hszG : Spec.GoModel.XMSS.xmssSizesCore d with ⟨pkG, otsG, authG, layG, sigG, okG⟩
    rw [hszG] at hsiz; dsimp only at hsiz ⊢
    cases hszS : Spec.StatefulHBS.xmssSizes (xmssDimsToSpec d) with
    | none =>
      rw [hszS] at hsiz; dsimp only at hsiz ⊢
      rw [hsiz.1]; simp only [Bool.not_false, Bool.true_or, ↓reduceIte, and_self]
    | some p =>
      rcases p with ⟨pkS, otsS, authS, layS, sigS⟩
      rw [hszS] at hsiz; dsimp only at hsiz ⊢
      rw [hsiz.1, hsiz.2.2.2.2.2]
      have hvd : Spec.StatefulHBS.validXMSSDims (xmssDimsToSpec d) = true := by
        unfold Spec.StatefulHBS.xmssSizes at hszS
        cases hv : Spec.StatefulHBS.validXMSSDims (xmssDimsToSpec d)
        · rw [hv] at hszS; cases hszS
        · rfl
      have hdimBounds : d.n.toInt.toNat = 32 ∧ 1 ≤ d.idxBytes.toInt.toNat ∧ d.idxBytes.toInt.toNat ≤ 8 ∧
          d.idxBytes.toInt.toNat + 32 ≤ sigS := by
        have hvd2 := hvd
        unfold Spec.StatefulHBS.validXMSSDims Spec.StatefulHBS.validXMSSBaseDims xmssDimsToSpec at hvd2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvd2
        unfold Spec.StatefulHBS.xmssSizes at hszS; rw [if_pos hvd] at hszS
        unfold xmssDimsToSpec at hszS; dsimp only at hszS
        injection hszS with hsp
        have hsigE : sigS = d.idxBytes.toInt.toNat + d.n.toInt.toNat +
            d.layers.toInt.toNat * (d.otsLen.toInt.toNat * d.n.toInt.toNat + d.treeH.toInt.toNat * d.n.toInt.toNat) :=
          (congrArg (fun x => x.2.2.2.2) hsp).symm
        exact ⟨hvd2.1.1.1.1.1.1.2, hvd2.1.1.2, hvd2.1.2, by omega⟩
      by_cases hbad1 : maxSigs.toNat = 0 ∨ (sLen sBuf).toNat ≠ sigS
      · have hg1 : ((!true || (maxSigs == 0)) || (sLen sBuf != (sigS : Int))) = true := by
          rcases hbad1 with hm0 | hne
          · have h0 : maxSigs = 0 := UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hm0)
            rw [h0, beq_self_eq_true, Bool.or_true]; rfl
          · rw [bne_iff_ne.mpr (show sLen sBuf ≠ (sigS : Int) by omega), Bool.or_true]
        rw [if_pos hbad1, hg1, if_pos rfl]; exact ⟨rfl, rfl, rfl⟩
      · have hg1 : ((!true || (maxSigs == 0)) || (sLen sBuf != (sigS : Int))) = false := by
          have hmne : (maxSigs == 0) = false := beq_false_of_ne (fun h => hbad1 (Or.inl (by rw [h]; rfl)))
          have hsne : (sLen sBuf != (sigS : Int)) = false := by
            have heq : sLen sBuf = (sigS : Int) := by omega
            rw [heq, bne_self_eq_false]
          rw [hmne, hsne]; rfl
        rw [if_neg hbad1, hg1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hiC : i32ToInt d.idxBytes = (d.idxBytes.toInt.toNat : Int) := by change d.idxBytes.toInt = _; omega
        have hnC : i32ToInt d.n = (d.n.toInt.toNat : Int) := by change d.n.toInt = _; omega
        have hidxDec : Spec.GoModel.XMSS.xmssDecodeIdxBytesCore sBuf (i32ToInt d.idxBytes) =
            (UInt64.ofNat (Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sBuf (i : Int)).toNat) d.idxBytes.toInt.toNat), true) := by
          unfold Spec.GoModel.XMSS.xmssDecodeIdxBytesCore
          dsimp only
          rw [hiC]
          have hg2 : (decide ((d.idxBytes.toInt.toNat : Int) < 1) || decide (sLen sBuf < (d.idxBytes.toInt.toNat : Int))) = false := by
            rw [decide_eq_false (show ¬ ((d.idxBytes.toInt.toNat : Int) < 1) by omega),
              decide_eq_false (show ¬ (sLen sBuf < (d.idxBytes.toInt.toNat : Int)) by omega)]; rfl
          rw [hg2, if_neg (by decide)]
          have hl := xmss_decodeIdx_loop sBuf (d.idxBytes.toInt.toNat : Int) d.idxBytes.toInt.toNat 0 (by omega) (by omega) 0 rfl
          simp only [Nat.zero_add] at hl
          change (match forRangeCtl ((0 : Nat) : Int) (d.idxBytes.toInt.toNat : Int) (0 : UInt64) _ with
            | LoopCtl.ret _r => _r | LoopCtl.brk parsed | LoopCtl.cont parsed => (parsed, true)) = _
          rw [hl]
        rw [hidxDec]; dsimp only
        have hdecLt : Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sBuf (i : Int)).toNat) d.idxBytes.toInt.toNat < 18446744073709551616 := by
          have hlt := Spec.StatefulHBS.decodeBEBytes_lt_pow (fun i => (sGet sBuf (i : Int)).toNat) d.idxBytes.toInt.toNat
            (fun i _ => (sGet sBuf (i : Int)).toBitVec.isLt)
          have hle := Nat.pow_le_pow_right (show 1 ≤ 256 by decide) hdimBounds.2.2.1
          have h256_8 : 256 ^ 8 = 18446744073709551616 := by decide
          omega
        have hparsedNat : (UInt64.ofNat (Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sBuf (i : Int)).toNat) d.idxBytes.toInt.toNat)).toNat =
            Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sBuf (i : Int)).toNat) d.idxBytes.toInt.toNat := by
          change _ % 18446744073709551616 = _; exact Nat.mod_eq_of_lt hdecLt
        by_cases hbad2 : maxSigs.toNat ≤ Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sBuf (i : Int)).toNat) d.idxBytes.toInt.toNat
        · have hg2 : (!true || decide (maxSigs ≤ UInt64.ofNat (Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sBuf (i : Int)).toNat) d.idxBytes.toInt.toNat))) = true := by
            rw [decide_eq_true (show maxSigs ≤ UInt64.ofNat _ by
              change maxSigs.toNat ≤ (UInt64.ofNat _).toNat; rw [hparsedNat]; exact hbad2)]; rfl
          unfold xmssDimsToSpec; dsimp only
          rw [if_pos hbad2, hg2, if_pos rfl]; exact ⟨rfl, rfl, rfl⟩
        · have hg2 : (!true || decide (maxSigs ≤ UInt64.ofNat (Spec.StatefulHBS.decodeBEBytes (fun i => (sGet sBuf (i : Int)).toNat) d.idxBytes.toInt.toNat))) = false := by
            rw [decide_eq_false (show ¬ (maxSigs ≤ UInt64.ofNat _) by
              change ¬ (maxSigs.toNat ≤ (UInt64.ofNat _).toNat); rw [hparsedNat]; omega)]; rfl
          unfold xmssDimsToSpec; dsimp only
          rw [if_neg hbad2, hg2, if_neg (by decide)]
          have hcp := xmss_copySigR_loop sBuf d.idxBytes.toInt.toNat rOut hrOut (by omega) 32 (Nat.le_refl 32)
          unfold Spec.GoModel.XMSS.xmssCopySigRCore; dsimp only
          have h32 : (32 : Int) = ((32 : Nat) : Int) := rfl
          rw [hiC, hnC, h32]
          refine ⟨rfl, hparsedNat, by omega, hcp.1, fun i hi => ?_⟩
          rw [hcp.2 i hi, if_pos hi]
  refine ⟨hpk, hdec sig hsig, ?_⟩
  intro hvd hidxLt hfit hdstEx
  rcases hdstEx with ⟨pkS, otsS, authS, layS, sigS, hszS, hdstL, hdstD⟩
  have hvdS : Spec.StatefulHBS.validXMSSDims (xmssDimsToSpec d) = true := by
    rw [← xmss_validDims_eq d hnn]; exact hvd
  have hdimBounds : d.n.toInt.toNat = 32 ∧ 1 ≤ d.idxBytes.toInt.toNat ∧ d.idxBytes.toInt.toNat ≤ 8 ∧
      d.idxBytes.toInt.toNat + 32 ≤ sigS := by
    have hvd2 := hvdS
    unfold Spec.StatefulHBS.validXMSSDims Spec.StatefulHBS.validXMSSBaseDims xmssDimsToSpec at hvd2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvd2
    unfold Spec.StatefulHBS.xmssSizes at hszS; rw [if_pos hvdS] at hszS
    unfold xmssDimsToSpec at hszS; dsimp only at hszS
    injection hszS with hsp
    have hsigE : sigS = d.idxBytes.toInt.toNat + d.n.toInt.toNat +
        d.layers.toInt.toNat * (d.otsLen.toInt.toNat * d.n.toInt.toNat + d.treeH.toInt.toNat * d.n.toInt.toNat) :=
      (congrArg (fun x => x.2.2.2.2) hsp).symm
    exact ⟨hvd2.1.1.1.1.1.1.2, hvd2.1.1.2, hvd2.1.2, by omega⟩
  have hrt := Spec.StatefulHBS.xmssDecodeSigPrefix_roundtrip (xmssDimsToSpec d) idx.toNat maxSigs.toNat
    (fun i => (getArr r (i : Int)).toNat) hvdS hidxLt hfit
  rcases hrt with ⟨pkS', otsS', authS', layS', sigS', hszS', rSpec, hdecSpec, hrSpec⟩
  rw [hszS] at hszS'; injection hszS' with hsp
  have hsigEq : sigS' = sigS := (congrArg (fun x => x.2.2.2.2) hsp).symm
  rw [hsigEq] at hdecSpec
  unfold Spec.GoModel.XMSS.xmssEncodeIdxPrefixCore; dsimp only
  have hiC : i32ToInt d.idxBytes = (d.idxBytes.toInt.toNat : Int) := by change d.idxBytes.toInt = _; omega
  rw [hiC]
  have hge : ((decide ((d.idxBytes.toInt.toNat : Int) < 1) || decide (8 < (d.idxBytes.toInt.toNat : Int))) ||
      decide (sLen dst < (d.idxBytes.toInt.toNat : Int) + 32)) = false := by
    rw [decide_eq_false (show ¬ ((d.idxBytes.toInt.toNat : Int) < 1) by omega),
      decide_eq_false (show ¬ ((8 : Int) < (d.idxBytes.toInt.toNat : Int)) by omega),
      decide_eq_false (show ¬ (sLen dst < (d.idxBytes.toInt.toNat : Int) + 32) by omega)]; rfl
  rw [hge, if_neg (by decide)]
  have hdown := xmss_encodeIdx_down dst d.idxBytes.toInt.toNat (by omega) (by omega)
    (d.idxBytes.toInt.toNat - 1) (by omega) dst idx rfl rfl rfl
  have hsub1 : (d.idxBytes.toInt.toNat : Int) - 1 = ((d.idxBytes.toInt.toNat - 1 : Nat) : Int) := by omega
  rw [hsub1]
  generalize hd1Def : forDown ((d.idxBytes.toInt.toNat - 1 : Nat) : Int) 0 (dst, idx) _ = p1 at hdown ⊢
  rcases p1 with ⟨d1, rem1⟩
  dsimp only at hdown ⊢
  have hrloop : ∀ k : Nat, k ≤ 32 →
      let s := forRange (0 : Int) (k : Int) d1 (fun i s =>
        let pos := (d.idxBytes.toInt.toNat : Int) + i
        if decide (0 ≤ pos) && decide (pos < sLen s) then sSet s pos (getArr r i) else s)
      sLen s = sLen dst ∧ s.off = dst.off ∧ s.data.size = dst.data.size ∧
      (∀ j : Nat, j < (sLen dst).toNat →
        sGet s (j : Int) =
          if d.idxBytes.toInt.toNat ≤ j ∧ j < d.idxBytes.toInt.toNat + k then getArr r ((j - d.idxBytes.toInt.toNat : Nat) : Int)
          else sGet d1 (j : Int)) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only; rw [forRange_zero_nat]
      exact ⟨hdown.1, hdown.2.1, hdown.2.2.1, fun j _ => by rw [if_neg (by omega)]⟩
    | succ k ih =>
      have hprev := ih (by omega)
      dsimp only at hprev ⊢
      rw [forRange_succ_nat]
      generalize hprevS : forRange (0 : Int) (k : Int) d1 _ = sPrev at hprev ⊢
      have hg : (decide ((0 : Int) ≤ (d.idxBytes.toInt.toNat : Int) + (k : Int)) &&
          decide ((d.idxBytes.toInt.toNat : Int) + (k : Int) < sLen sPrev)) = true := by
        rw [hprev.1, decide_eq_true (show (0 : Int) ≤ (d.idxBytes.toInt.toNat : Int) + (k : Int) by omega),
          decide_eq_true (show (d.idxBytes.toInt.toNat : Int) + (k : Int) < sLen dst by omega)]; rfl
      rw [hg, if_pos rfl]
      refine ⟨by rw [sSet_sLen, hprev.1], by rw [sSet_off, hprev.2.1], by rw [sSet_data_size, hprev.2.2.1], fun j hj => ?_⟩
      by_cases hjeq : j = d.idxBytes.toInt.toNat + k
      · subst hjeq
        have hpos : ((d.idxBytes.toInt.toNat + k : Nat) : Int) = (d.idxBytes.toInt.toNat : Int) + (k : Int) := by omega
        rw [hpos, sGet_sSet_same _ _ _ (by omega) (by rw [hprev.1]; omega)
          (by rw [hprev.2.1, hprev.2.2.1]; simp only [← hpos, Int.toNat_ofNat]; omega),
          if_pos (by omega), show d.idxBytes.toInt.toNat + k - d.idxBytes.toInt.toNat = k by omega]
      · rw [sGet_sSet_other _ _ _ _ (by omega), hprev.2.2.2 j hj]
        by_cases hc : d.idxBytes.toInt.toNat ≤ j ∧ j < d.idxBytes.toInt.toNat + k
        · rw [if_pos hc, if_pos ⟨hc.1, by omega⟩]
        · rw [if_neg hc, if_neg (by omega)]
  have h32 : (32 : Int) = ((32 : Nat) : Int) := rfl
  rw [h32]
  have hr32 := hrloop 32 (Nat.le_refl 32)
  generalize hd2Def : forRange (0 : Int) ((32 : Nat) : Int) d1 _ = d2 at hr32 ⊢
  dsimp only at hr32 ⊢
  have hd2Len : sLen d2 = (sigS : Int) := by rw [hr32.1, hdstL]
  have hd2Bytes : ∀ j : Nat, j < d.idxBytes.toInt.toNat + 32 →
      (sGet d2 (j : Int)).toNat =
        if j < d.idxBytes.toInt.toNat then Spec.StatefulHBS.encodeBEByte idx.toNat d.idxBytes.toInt.toNat j
        else (getArr r ((j - d.idxBytes.toInt.toNat : Nat) : Int)).toNat := by
    intro j hj
    rw [hr32.2.2.2 j (by omega)]
    by_cases hlt : j < d.idxBytes.toInt.toNat
    · rw [if_neg (by omega), if_pos hlt, hdown.2.2.2 j (by omega), if_pos (by omega)]
      unfold Spec.StatefulHBS.encodeBEByte
      change ((idx.toNat / 256 ^ (d.idxBytes.toInt.toNat - 1 - j)) % 256) % 256 = _
      exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    · rw [if_pos ⟨by omega, hj⟩, if_neg hlt]
  have hdecGo := hdec d2 (by omega)
  have hspecEq : Spec.StatefulHBS.xmssDecodeSigPrefix (fun i => (sGet d2 (i : Int)).toNat) (sLen d2).toNat (xmssDimsToSpec d) maxSigs.toNat =
      some (fun i => if i < 32 then (sGet d2 (((xmssDimsToSpec d).idxBytes + i : Nat) : Int)).toNat else 0,
        idx.toNat, d.idxBytes.toInt.toNat + 32) := by
    have hlenNat : (sLen d2).toNat = sigS := by rw [hd2Len]; exact Int.toNat_ofNat sigS
    rw [hlenNat]
    unfold Spec.StatefulHBS.xmssDecodeSigPrefix
    rw [hszS]; dsimp only
    have hnot1 : ¬ (maxSigs.toNat = 0 ∨ sigS ≠ sigS) := by omega
    rw [if_neg hnot1]
    have hdecD2 : Spec.StatefulHBS.decodeBEBytes (fun i => (sGet d2 (i : Int)).toNat) (xmssDimsToSpec d).idxBytes = idx.toNat := by
      unfold xmssDimsToSpec; dsimp only
      have haux : ∀ k : Nat, k ≤ d.idxBytes.toInt.toNat →
          Spec.StatefulHBS.decodeBEBytes (fun i => (sGet d2 (i : Int)).toNat) k =
          Spec.StatefulHBS.decodeBEBytes (Spec.StatefulHBS.encodeBEByte idx.toNat d.idxBytes.toInt.toNat) k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          unfold Spec.StatefulHBS.decodeBEBytes
          rw [ih (by omega), hd2Bytes k (by omega), if_pos (by omega)]
      rw [haux d.idxBytes.toInt.toNat (Nat.le_refl _)]
      exact Spec.StatefulHBS.decodeBEBytes_encodeBEByte idx.toNat d.idxBytes.toInt.toNat hfit
    rw [hdecD2, if_neg (by omega)]
    unfold xmssDimsToSpec; dsimp only
    rw [hdimBounds.1]
  rw [hspecEq] at hdecGo
  dsimp only at hdecGo
  refine ⟨rfl, by omega, hdecGo.1, UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hdecGo.2.1), hdecGo.2.2.1, fun i hi => ?_⟩
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  have hgi := hdecGo.2.2.2.2 i hi
  rw [if_pos hi] at hgi
  have hbi := hd2Bytes (d.idxBytes.toInt.toNat + i) (by omega)
  rw [if_neg (by omega), show d.idxBytes.toInt.toNat + i - d.idxBytes.toInt.toNat = i by omega] at hbi
  have hri : rSpec i = (getArr r (i : Int)).toNat := hrSpec i hi
  exact hgi.trans (hbi.trans (by rw [← hri]; exact hri))

#print axioms Spec.Refinement.Conservative.xmss_dims_sizes_and_layerBounds_refines
#print axioms Spec.Refinement.Conservative.xmss_baseW16_wotsSpans_and_antiforgery_refines
#print axioms Spec.Refinement.Conservative.xmss_ltree_subtree_auth_and_treeCoord_refines
#print axioms Spec.Refinement.Conservative.xmss_pkHeader_and_sigPrefix_roundtrip_refines


end Spec.Refinement.Conservative
