import Std.Tactic.BVDecide
import Spec.WireV3
import Spec.HPKE
import Spec.HybridKEM
import Spec.HybridSign
import Spec.BoxProtocols
import Spec.GoModel.Runtime
import Spec.GoModel.Wire
import Spec.GoModel.BoxAEAD
import Spec.GoModel.AuthBox
import Spec.GoModel.BoxCascade
import Spec.GoModel.CascadeV3
import Spec.GoModel.HPKE
import Spec.GoModel.XWing
import Spec.GoModel.MLKEMECDH
import Spec.GoModel.OpenSSH
import Spec.GoModel.MLDSAEd25519
import Spec.GoModel.MLDSAEd448
import Spec.GoModel.Suites
import Spec.GoModel.X509Key

set_option autoImplicit false

namespace Spec.Refinement.RootProtocols

open Spec.GoModel.Runtime

-- =============================================================================
-- 0. Shared Array, GoSlice, Loop-Copy, and Byte-List Helpers
-- =============================================================================

private theorem size_mkArr {α : Type} (n : Nat) (v : α) :
    (mkArr n v).size = n := by
  unfold mkArr
  exact Array.size_mkArray n v

private theorem size_setArr {α : Type} (a : Array α) (i : Int) (v : α) :
    (setArr a i v).size = a.size := by
  unfold setArr
  by_cases h : i < 0
  · simp [h]
  · simp [h, Array.size_setIfInBounds]

private theorem getArr_setArr_same {α : Type} [Inhabited α] (a : Array α) (i : Int) (v : α)
    (h0 : 0 ≤ i) (hlt : i.toNat < a.size) :
    getArr (setArr a i v) i = v := by
  unfold getArr setArr
  have hn : ¬ (i < 0) := by omega
  simp only [hn, ↓reduceIte, Array.getD]
  have hs : i.toNat < (a.setIfInBounds i.toNat v).size := by
    rw [Array.size_setIfInBounds]; exact hlt
  rw [dif_pos hs]
  exact Array.getElem_setIfInBounds_self a v hs

private theorem getArr_setArr_ne {α : Type} [Inhabited α] (a : Array α) (i j : Int) (v : α)
    (hne : i ≠ j) :
    getArr (setArr a i v) j = getArr a j := by
  unfold getArr setArr
  by_cases hi : i < 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    by_cases hj : j < 0
    · simp [hj]
    · simp only [hj, ↓reduceIte, Array.getD]
      have hneN : i.toNat ≠ j.toNat := by omega
      by_cases hlt : j.toNat < a.size
      · have hs : j.toNat < (a.setIfInBounds i.toNat v).size := by
          rw [Array.size_setIfInBounds]; exact hlt
        rw [dif_pos hs, dif_pos hlt]
        exact Array.getElem_setIfInBounds_ne a v hs hneN
      · have hs : ¬ (j.toNat < (a.setIfInBounds i.toNat v).size) := by
          rw [Array.size_setIfInBounds]; exact hlt
        rw [dif_neg hs, dif_neg hlt]

private theorem getArr_ofNat {α : Type} [Inhabited α] (a : Array α) (k : Nat) :
    getArr a (k : Int) = a.getD k default := by
  unfold getArr
  have hn : ¬ ((k : Int) < 0) := by omega
  simp only [hn, ↓reduceIte]
  rfl

private theorem sLen_sSet {α : Type} (s : GoSlice α) (i : Int) (v : α) :
    (sSet s i v).len = s.len ∧ (sSet s i v).off = s.off ∧ (sSet s i v).data.size = s.data.size := by
  unfold sSet
  by_cases h0 : i < 0
  · simp [h0]
  · by_cases hlt : i.toNat < s.len
    · simp [h0, hlt, Array.size_setIfInBounds]
    · simp [h0, hlt]

private theorem sGet_sSet_same {α : Type} [Inhabited α] (s : GoSlice α) (i : Int) (v : α)
    (h0 : 0 ≤ i) (hlt : i.toNat < s.len) (hdata : s.off + s.len ≤ s.data.size) :
    sGet (sSet s i v) i = v := by
  unfold sGet sSet
  have hn : ¬ (i < 0) := by omega
  simp only [hn, hlt, ↓reduceIte, Array.getD]
  have hs : s.off + i.toNat < (s.data.setIfInBounds (s.off + i.toNat) v).size := by
    rw [Array.size_setIfInBounds]; omega
  rw [dif_pos hs]
  exact Array.getElem_setIfInBounds_self s.data v hs

private theorem sGet_sSet_ne {α : Type} [Inhabited α] (s : GoSlice α) (i j : Int) (v : α)
    (hne : i ≠ j) :
    sGet (sSet s i v) j = sGet s j := by
  unfold sGet sSet
  by_cases hi : i < 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    by_cases hilt : i.toNat < s.len
    · simp only [hilt, ↓reduceIte]
      by_cases hj : j < 0
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        by_cases hjlt : j.toNat < s.len
        · simp only [hjlt, ↓reduceIte, Array.getD]
          have hneN : s.off + i.toNat ≠ s.off + j.toNat := by omega
          by_cases hd : s.off + j.toNat < s.data.size
          · have hs : s.off + j.toNat < (s.data.setIfInBounds (s.off + i.toNat) v).size := by
              rw [Array.size_setIfInBounds]; exact hd
            rw [dif_pos hs, dif_pos hd]
            exact Array.getElem_setIfInBounds_ne s.data v hs hneN
          · have hs : ¬ (s.off + j.toNat < (s.data.setIfInBounds (s.off + i.toNat) v).size) := by
              rw [Array.size_setIfInBounds]; exact hd
            rw [dif_neg hs, dif_neg hd]
        · simp [hjlt]
    · simp [hilt]

private theorem sGet_sliceOf {α : Type} [Inhabited α] (a : Array α) (k : Nat) (hk : k < a.size) :
    sGet (sliceOf a) (k : Int) = getArr a (k : Int) := by
  unfold sGet sliceOf getArr
  have hn : ¬ ((k : Int) < 0) := by omega
  simp [hn, hk]

private theorem forRange_setArr_copy (dst : Array UInt8) (dstOff : Nat) (n : Nat)
    (f : Int → UInt8) (hdst : dstOff + n ≤ dst.size) :
    let out := forRange (0 : Int) (n : Int) dst (fun i d => setArr d ((dstOff : Int) + i) (f i))
    out.size = dst.size ∧
    (∀ k : Nat, k < n → getArr out ((dstOff + k : Nat) : Int) = f (k : Int)) ∧
    (∀ k : Nat, (k < dstOff ∨ dstOff + n ≤ k) → getArr out (k : Int) = getArr dst (k : Int)) := by
  induction n with
  | zero =>
    dsimp only
    rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
    exact ⟨rfl, fun k hk => by omega, fun _ _ => rfl⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨hsz, hin, hout⟩
    dsimp only
    rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
        forRange_succ 0 (m : Int) _ _ (by omega)]
    refine ⟨by rw [size_setArr]; exact hsz, ?_, ?_⟩
    · intro k hk
      by_cases hkm : k < m
      · rw [getArr_setArr_ne _ ((dstOff : Int) + (m : Int)) ((dstOff + k : Nat) : Int) _ (by omega)]
        exact hin k hkm
      · have heq : k = m := by omega
        subst heq
        have hi : (dstOff : Int) + (k : Int) = ((dstOff + k : Nat) : Int) := by omega
        rw [hi, getArr_setArr_same _ ((dstOff + k : Nat) : Int) _ (by omega) (by omega)]
    · intro k hk
      rw [getArr_setArr_ne _ ((dstOff : Int) + (m : Int)) (k : Int) _ (by omega)]
      exact hout k (by omega)

private theorem forRange_setArr_copy0 (dst : Array UInt8) (n : Nat)
    (f : Int → UInt8) (hdst : n ≤ dst.size) :
    let out := forRange (0 : Int) (n : Int) dst (fun i d => setArr d i (f i))
    out.size = dst.size ∧
    (∀ k : Nat, k < n → getArr out (k : Int) = f (k : Int)) ∧
    (∀ k : Nat, n ≤ k → getArr out (k : Int) = getArr dst (k : Int)) := by
  have h := forRange_setArr_copy dst 0 n f (by omega)
  have hfun : (fun i d => setArr d (((0 : Nat) : Int) + i) (f i)) = (fun i d => setArr d i (f i)) := by
    funext i d; simp
  rw [hfun] at h
  exact ⟨h.1, fun k hk => by simpa using h.2.1 k hk, fun k hk => h.2.2 k (Or.inr (by omega))⟩

private theorem forRange_sSet_copy (dst : GoSlice UInt8) (dstOff : Nat) (n : Nat)
    (f : Int → UInt8) (hlen : dstOff + n ≤ dst.len) (hdata : dst.off + dst.len ≤ dst.data.size) :
    let out := forRange (0 : Int) (n : Int) dst (fun i d => sSet d ((dstOff : Int) + i) (f i))
    out.len = dst.len ∧ out.off = dst.off ∧ out.data.size = dst.data.size ∧
    (∀ k : Nat, k < n → sGet out ((dstOff + k : Nat) : Int) = f (k : Int)) ∧
    (∀ k : Nat, (k < dstOff ∨ dstOff + n ≤ k) → sGet out (k : Int) = sGet dst (k : Int)) := by
  induction n with
  | zero =>
    dsimp only
    rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
    exact ⟨rfl, rfl, rfl, fun k hk => by omega, fun _ _ => rfl⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨hl, ho, hd, hin, hout⟩
    dsimp only
    rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
        forRange_succ 0 (m : Int) _ _ (by omega)]
    have hs := sLen_sSet (forRange 0 (m : Int) dst (fun i d => sSet d ((dstOff : Int) + i) (f i)))
      ((dstOff : Int) + (m : Int)) (f (m : Int))
    refine ⟨by rw [hs.1, hl], by rw [hs.2.1, ho], by rw [hs.2.2, hd], ?_, ?_⟩
    · intro k hk
      by_cases hkm : k < m
      · rw [sGet_sSet_ne _ ((dstOff : Int) + (m : Int)) ((dstOff + k : Nat) : Int) _ (by omega)]
        exact hin k hkm
      · have heq : k = m := by omega
        subst heq
        have hi : (dstOff : Int) + (k : Int) = ((dstOff + k : Nat) : Int) := by omega
        rw [hi, sGet_sSet_same _ ((dstOff + k : Nat) : Int) _ (by omega) (by omega) (by omega)]
    · intro k hk
      rw [sGet_sSet_ne _ ((dstOff : Int) + (m : Int)) (k : Int) _ (by omega)]
      exact hout k (by omega)

private theorem forRange_sSet_copy0 (dst : GoSlice UInt8) (n : Nat)
    (f : Int → UInt8) (hlen : n ≤ dst.len) (hdata : dst.off + dst.len ≤ dst.data.size) :
    let out := forRange (0 : Int) (n : Int) dst (fun i d => sSet d i (f i))
    out.len = dst.len ∧ out.off = dst.off ∧ out.data.size = dst.data.size ∧
    (∀ k : Nat, k < n → sGet out (k : Int) = f (k : Int)) ∧
    (∀ k : Nat, n ≤ k → sGet out (k : Int) = sGet dst (k : Int)) := by
  have h := forRange_sSet_copy dst 0 n f (by omega) hdata
  have hfun : (fun i d => sSet d (((0 : Nat) : Int) + i) (f i)) = (fun i d => sSet d i (f i)) := by
    funext i d; simp
  rw [hfun] at h
  exact ⟨h.1, h.2.1, h.2.2.1, fun k hk => by simpa using h.2.2.2.1 k hk,
         fun k hk => h.2.2.2.2 k (Or.inr (by omega))⟩

def arrBytes (a : Array UInt8) (n : Nat) : List Nat :=
  (List.range n).map (fun (i : Nat) => (getArr a (i : Int)).toNat)

def sliceBytes (s : GoSlice UInt8) (n : Nat) : List Nat :=
  (List.range n).map (fun (i : Nat) => (sGet s (i : Int)).toNat)

private theorem list_eq_of_getElem {α : Type} (l1 l2 : List α)
    (hlen : l1.length = l2.length)
    (hget : ∀ (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 = l2[i]'h2) :
    l1 = l2 :=
  List.ext_getElem hlen hget

private theorem arrBytes_length (a : Array UInt8) (n : Nat) :
    (arrBytes a n).length = n := by
  unfold arrBytes; simp

private theorem sliceBytes_length (s : GoSlice UInt8) (n : Nat) :
    (sliceBytes s n).length = n := by
  unfold sliceBytes; simp

private theorem arrBytes_getElem (a : Array UInt8) (n i : Nat) (hi : i < (arrBytes a n).length) :
    (arrBytes a n)[i]'hi = (getArr a (i : Int)).toNat := by
  unfold arrBytes
  simp

private theorem sliceBytes_getElem (s : GoSlice UInt8) (n i : Nat) (hi : i < (sliceBytes s n).length) :
    (sliceBytes s n)[i]'hi = (sGet s (i : Int)).toNat := by
  unfold sliceBytes
  simp

private theorem append_congr {α : Type} {a1 a2 b1 b2 : List α} (ha : a1 = a2) (hb : b1 = b2) :
    a1 ++ b1 = a2 ++ b2 := by
  rw [ha, hb]

private theorem arrBytes_add (a : Array UInt8) (m n : Nat) :
    arrBytes a (m + n) =
      arrBytes a m ++ (List.range n).map (fun k => (getArr a ((m + k : Nat) : Int)).toNat) := by
  unfold arrBytes
  rw [List.range_add, List.map_append, List.map_map]
  rfl

private theorem arrBytes_eq_sliceBytes (a : Array UInt8) (s : GoSlice UInt8) (n : Nat)
    (h : ∀ k : Nat, k < n → getArr a (k : Int) = sGet s (k : Int)) :
    arrBytes a n = sliceBytes s n := by
  unfold arrBytes sliceBytes
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact congrArg UInt8.toNat (h k hk)

private theorem arrBytes_eq_arrBytes (a b : Array UInt8) (n : Nat)
    (h : ∀ k : Nat, k < n → getArr a (k : Int) = getArr b (k : Int)) :
    arrBytes a n = arrBytes b n := by
  unfold arrBytes
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact congrArg UInt8.toNat (h k hk)

private theorem arrBytesRange_eq_sliceBytes (a : Array UInt8) (off n : Nat) (s : GoSlice UInt8)
    (h : ∀ k : Nat, k < n → getArr a ((off + k : Nat) : Int) = sGet s (k : Int)) :
    (List.range n).map (fun k => (getArr a ((off + k : Nat) : Int)).toNat) = sliceBytes s n := by
  unfold sliceBytes
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact congrArg UInt8.toNat (h k hk)

private theorem arrBytesRange_eq_arrBytes (a b : Array UInt8) (off n : Nat)
    (h : ∀ k : Nat, k < n → getArr a ((off + k : Nat) : Int) = getArr b (k : Int)) :
    (List.range n).map (fun k => (getArr a ((off + k : Nat) : Int)).toNat) = arrBytes b n := by
  unfold arrBytes
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact congrArg UInt8.toNat (h k hk)

private theorem int_tdiv_nonneg (x d : Int) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    Int.tdiv x d = Int.ofNat (x.toNat / d.toNat) := by
  cases x with
  | ofNat m => cases d with | ofNat n => rfl | negSucc _ => omega
  | negSucc _ => omega

private theorem int_tmod_nonneg (x d : Int) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    Int.tmod x d = Int.ofNat (x.toNat % d.toNat) := by
  cases x with
  | ofNat m => cases d with | ofNat n => rfl | negSucc _ => omega
  | negSucc _ => omega

private theorem forDown_7_0 {σ : Type} (st : σ) (body : Int → σ → σ) :
    forDown 7 0 st body =
      body 0 (body 1 (body 2 (body 3 (body 4 (body 5 (body 6 (body 7 st))))))) := rfl

private theorem forRangeCtl_0_1 {σ ρ : Type} (st : σ) (body : Int → σ → LoopCtl σ ρ) :
    forRangeCtl 0 1 st body = body 0 st := by
  unfold forRangeCtl
  change (match body 0 st with | LoopCtl.cont n => LoopCtl.cont n | LoopCtl.brk n => LoopCtl.brk n | LoopCtl.ret r => LoopCtl.ret r) = _
  cases body 0 st <;> rfl

private theorem forRangeCtl_0_2 {σ ρ : Type} (st : σ) (body : Int → σ → LoopCtl σ ρ) :
    forRangeCtl 0 2 st body =
      match body 0 st with
      | .cont n => body 1 n
      | .brk n => .brk n
      | .ret r => .ret r := by
  unfold forRangeCtl
  change (match body 0 st with
    | LoopCtl.cont n0 => match body 1 n0 with | LoopCtl.cont n1 => LoopCtl.cont n1 | LoopCtl.brk n1 => LoopCtl.brk n1 | LoopCtl.ret r1 => LoopCtl.ret r1
    | LoopCtl.brk n0 => LoopCtl.brk n0 | LoopCtl.ret r0 => LoopCtl.ret r0) = _
  cases body 0 st with
  | cont n0 => dsimp only; cases body 1 n0 <;> rfl
  | brk _ | ret _ => rfl

private theorem forRangeCtl_0_3 {σ ρ : Type} (st : σ) (body : Int → σ → LoopCtl σ ρ) :
    forRangeCtl 0 3 st body =
      match body 0 st with
      | .cont n0 =>
        match body 1 n0 with
        | .cont n1 => body 2 n1
        | .brk n1 => .brk n1
        | .ret r1 => .ret r1
      | .brk n0 => .brk n0
      | .ret r0 => .ret r0 := by
  unfold forRangeCtl
  change (match body 0 st with
    | LoopCtl.cont n0 => match body 1 n0 with
      | LoopCtl.cont n1 => match body 2 n1 with | LoopCtl.cont n2 => LoopCtl.cont n2 | LoopCtl.brk n2 => LoopCtl.brk n2 | LoopCtl.ret r2 => LoopCtl.ret r2
      | LoopCtl.brk n1 => LoopCtl.brk n1 | LoopCtl.ret r1 => LoopCtl.ret r1
    | LoopCtl.brk n0 => LoopCtl.brk n0 | LoopCtl.ret r0 => LoopCtl.ret r0) = _
  cases body 0 st with
  | cont n0 =>
    dsimp only
    cases body 1 n0 with
    | cont n1 => dsimp only; cases body 2 n1 <;> rfl
    | brk _ | ret _ => rfl
  | brk _ | ret _ => rfl

private theorem forRangeCtl_0_4 {σ ρ : Type} (st : σ) (body : Int → σ → LoopCtl σ ρ) :
    forRangeCtl 0 4 st body =
      match body 0 st with
      | .cont n0 =>
        match body 1 n0 with
        | .cont n1 =>
          match body 2 n1 with
          | .cont n2 => body 3 n2
          | .brk n2 => .brk n2
          | .ret r2 => .ret r2
        | .brk n1 => .brk n1
        | .ret r1 => .ret r1
      | .brk n0 => .brk n0
      | .ret r0 => .ret r0 := by
  unfold forRangeCtl
  change (match body 0 st with
    | LoopCtl.cont n0 => match body 1 n0 with
      | LoopCtl.cont n1 => match body 2 n1 with
        | LoopCtl.cont n2 => match body 3 n2 with | LoopCtl.cont n3 => LoopCtl.cont n3 | LoopCtl.brk n3 => LoopCtl.brk n3 | LoopCtl.ret r3 => LoopCtl.ret r3
        | LoopCtl.brk n2 => LoopCtl.brk n2 | LoopCtl.ret r2 => LoopCtl.ret r2
      | LoopCtl.brk n1 => LoopCtl.brk n1 | LoopCtl.ret r1 => LoopCtl.ret r1
    | LoopCtl.brk n0 => LoopCtl.brk n0 | LoopCtl.ret r0 => LoopCtl.ret r0) = _
  cases body 0 st with
  | cont n0 =>
    dsimp only
    cases body 1 n0 with
    | cont n1 =>
      dsimp only
      cases body 2 n1 with
      | cont n2 => dsimp only; cases body 3 n2 <;> rfl
      | brk _ | ret _ => rfl
    | brk _ | ret _ => rfl
  | brk _ | ret _ => rfl

private theorem forRangeCtl_ret_inv {σ ρ : Type} (P : ρ → Prop)
    (body : Int → σ → LoopCtl σ ρ) (hP : ∀ i s r, body i s = .ret r → P r)
    (st : σ) (nb : Int) (hnb : nb = 1 ∨ nb = 2 ∨ nb = 3 ∨ nb = 4) (r : ρ)
    (hr : forRangeCtl 0 nb st body = .ret r) : P r := by
  rcases hnb with rfl | rfl | rfl | rfl
  · rw [forRangeCtl_0_1] at hr; exact hP 0 st r hr
  · rw [forRangeCtl_0_2] at hr
    cases h0 : body 0 st with
    | cont n0 => rw [h0] at hr; dsimp only at hr; exact hP 1 n0 r hr
    | brk n0 => rw [h0] at hr; dsimp only at hr; cases hr
    | ret r0 => rw [h0] at hr; dsimp only at hr; injection hr with heq; subst heq; exact hP 0 st r0 h0
  · rw [forRangeCtl_0_3] at hr
    cases h0 : body 0 st with
    | cont n0 =>
      rw [h0] at hr; dsimp only at hr
      cases h1 : body 1 n0 with
      | cont n1 => rw [h1] at hr; dsimp only at hr; exact hP 2 n1 r hr
      | brk n1 => rw [h1] at hr; dsimp only at hr; cases hr
      | ret r1 => rw [h1] at hr; dsimp only at hr; injection hr with heq; subst heq; exact hP 1 n0 r1 h1
    | brk n0 => rw [h0] at hr; dsimp only at hr; cases hr
    | ret r0 => rw [h0] at hr; dsimp only at hr; injection hr with heq; subst heq; exact hP 0 st r0 h0
  · rw [forRangeCtl_0_4] at hr
    cases h0 : body 0 st with
    | cont n0 =>
      rw [h0] at hr; dsimp only at hr
      cases h1 : body 1 n0 with
      | cont n1 =>
        rw [h1] at hr; dsimp only at hr
        cases h2 : body 2 n1 with
        | cont n2 => rw [h2] at hr; dsimp only at hr; exact hP 3 n2 r hr
        | brk n2 => rw [h2] at hr; dsimp only at hr; cases hr
        | ret r2 => rw [h2] at hr; dsimp only at hr; injection hr with heq; subst heq; exact hP 2 n1 r2 h2
      | brk n1 => rw [h1] at hr; dsimp only at hr; cases hr
      | ret r1 => rw [h1] at hr; dsimp only at hr; injection hr with heq; subst heq; exact hP 1 n0 r1 h1
    | brk n0 => rw [h0] at hr; dsimp only at hr; cases hr
    | ret r0 => rw [h0] at hr; dsimp only at hr; injection hr with heq; subst heq; exact hP 0 st r0 h0

private theorem forRange_setArr_copy_int (dst : Array UInt8) (dstOff n : Int)
    (ho : 0 ≤ dstOff) (hn : 0 ≤ n) (f : Int → UInt8)
    (hdst : dstOff.toNat + n.toNat ≤ dst.size) :
    let out := forRange 0 n dst (fun i d => setArr d (dstOff + i) (f i))
    out.size = dst.size ∧
    (∀ k : Nat, k < n.toNat → getArr out (dstOff + (k : Int)) = f (k : Int)) ∧
    (∀ k : Nat, (k < dstOff.toNat ∨ dstOff.toNat + n.toNat ≤ k) → getArr out (k : Int) = getArr dst (k : Int)) := by
  have h := forRange_setArr_copy dst dstOff.toNat n.toNat f hdst
  have hoEq : ((dstOff.toNat : Nat) : Int) = dstOff := by omega
  have hnEq : ((n.toNat : Nat) : Int) = n := by omega
  have hfun : (fun i d => setArr d (((dstOff.toNat : Nat) : Int) + i) (f i)) =
      (fun i d => setArr d (dstOff + i) (f i)) := by funext i d; rw [hoEq]
  dsimp only at h ⊢
  rw [hnEq, hfun] at h
  refine ⟨h.1, ?_, h.2.2⟩
  intro k hk
  have hkEq : dstOff + (k : Int) = ((dstOff.toNat + k : Nat) : Int) := by omega
  rw [hkEq]; exact h.2.1 k hk

private theorem forRange_setArr_copy0_int (dst : Array UInt8) (n : Int) (hn : 0 ≤ n)
    (f : Int → UInt8) (hdst : n.toNat ≤ dst.size) :
    let out := forRange 0 n dst (fun i d => setArr d i (f i))
    out.size = dst.size ∧
    (∀ k : Nat, k < n.toNat → getArr out (k : Int) = f (k : Int)) ∧
    (∀ k : Nat, n.toNat ≤ k → getArr out (k : Int) = getArr dst (k : Int)) := by
  have h := forRange_setArr_copy0 dst n.toNat f hdst
  have hnEq : ((n.toNat : Nat) : Int) = n := by omega
  dsimp only at h ⊢
  rw [hnEq] at h
  exact h

private theorem arrBytes_1 (a : Array UInt8) :
    arrBytes a 1 = [(getArr a 0).toNat] := rfl

private theorem arrBytes_2 (a : Array UInt8) :
    arrBytes a 2 = [(getArr a 0).toNat, (getArr a 1).toNat] := rfl

private theorem arrBytes_3 (a : Array UInt8) :
    arrBytes a 3 = [(getArr a 0).toNat, (getArr a 1).toNat, (getArr a 2).toNat] := rfl

private theorem arrBytes_4 (a : Array UInt8) :
    arrBytes a 4 = [(getArr a 0).toNat, (getArr a 1).toNat, (getArr a 2).toNat, (getArr a 3).toNat] := rfl

private theorem arrBytes_5 (a : Array UInt8) :
    arrBytes a 5 = [(getArr a 0).toNat, (getArr a 1).toNat, (getArr a 2).toNat,
                    (getArr a 3).toNat, (getArr a 4).toNat] := rfl

private theorem arrBytes_8 (a : Array UInt8) :
    arrBytes a 8 = [(getArr a 0).toNat, (getArr a 1).toNat, (getArr a 2).toNat, (getArr a 3).toNat,
                    (getArr a 4).toNat, (getArr a 5).toNat, (getArr a 6).toNat, (getArr a 7).toNat] := rfl

private theorem getArr_setArr4 {α : Type} [Inhabited α] (a : Array α)
    (i0 i1 i2 i3 : Int) (v0 v1 v2 v3 : α)
    (h0 : 0 ≤ i0 ∧ i0.toNat < a.size) (h1 : 0 ≤ i1 ∧ i1.toNat < a.size)
    (h2 : 0 ≤ i2 ∧ i2.toNat < a.size) (h3 : 0 ≤ i3 ∧ i3.toNat < a.size)
    (hd01 : i0 ≠ i1) (hd02 : i0 ≠ i2) (hd03 : i0 ≠ i3)
    (hd12 : i1 ≠ i2) (hd13 : i1 ≠ i3) (hd23 : i2 ≠ i3) :
    let out := setArr (setArr (setArr (setArr a i0 v0) i1 v1) i2 v2) i3 v3
    out.size = a.size ∧
    getArr out i0 = v0 ∧ getArr out i1 = v1 ∧ getArr out i2 = v2 ∧ getArr out i3 = v3 ∧
    (∀ j : Int, j ≠ i0 → j ≠ i1 → j ≠ i2 → j ≠ i3 → getArr out j = getArr a j) := by
  dsimp only
  have s0 : (setArr a i0 v0).size = a.size := size_setArr _ _ _
  have s1 : (setArr (setArr a i0 v0) i1 v1).size = a.size := by rw [size_setArr, s0]
  have s2 : (setArr (setArr (setArr a i0 v0) i1 v1) i2 v2).size = a.size := by rw [size_setArr, s1]
  refine ⟨by rw [size_setArr, s2], ?_, ?_, ?_, ?_, ?_⟩
  · rw [getArr_setArr_ne _ i3 i0 _ hd03.symm, getArr_setArr_ne _ i2 i0 _ hd02.symm,
        getArr_setArr_ne _ i1 i0 _ hd01.symm, getArr_setArr_same _ i0 _ h0.1 h0.2]
  · rw [getArr_setArr_ne _ i3 i1 _ hd13.symm, getArr_setArr_ne _ i2 i1 _ hd12.symm,
        getArr_setArr_same _ i1 _ h1.1 (by rw [s0]; exact h1.2)]
  · rw [getArr_setArr_ne _ i3 i2 _ hd23.symm,
        getArr_setArr_same _ i2 _ h2.1 (by rw [s1]; exact h2.2)]
  · rw [getArr_setArr_same _ i3 _ h3.1 (by rw [s2]; exact h3.2)]
  · intro j hj0 hj1 hj2 hj3
    rw [getArr_setArr_ne _ i3 j _ hj3.symm, getArr_setArr_ne _ i2 j _ hj2.symm,
        getArr_setArr_ne _ i1 j _ hj1.symm, getArr_setArr_ne _ i0 j _ hj0.symm]

private theorem u64_shr_nat_toBitVec (x : UInt64) (n : Nat) (hn : n < 64) :
    (shrU64 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU64
  simp only [show ¬ (n ≥ 64) by omega, ↓reduceIte, UInt64.toBitVec_shiftRight]
  have hm : ((UInt64.ofNat n).toBitVec % 64#64).toNat = n := by
    rw [BitVec.toNat_umod]; change (UInt64.ofNat n).toNat % 64 = n
    rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn]
  change x.toBitVec >>> ((UInt64.ofNat n).toBitVec % 64#64).toNat = _
  rw [hm]

private theorem u64_shl_nat_toBitVec (x : UInt64) (n : Nat) (hn : n < 64) :
    (shlU64 x n).toBitVec = x.toBitVec <<< n := by
  unfold shlU64
  simp only [show ¬ (n ≥ 64) by omega, ↓reduceIte, UInt64.toBitVec_shiftLeft]
  have hm : ((UInt64.ofNat n).toBitVec % 64#64).toNat = n := by
    rw [BitVec.toNat_umod]; change (UInt64.ofNat n).toNat % 64 = n
    rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn]
  change x.toBitVec <<< ((UInt64.ofNat n).toBitVec % 64#64).toNat = _
  rw [hm]

private theorem nat_and255_eq_mod (n : Nat) : n &&& 255 = n % 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow n 8 i]
  by_cases hi : i < 8
  · have hb : Nat.testBit 255 i = true := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [hi, hb]
  · have hb : Nat.testBit 255 i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by
        have h256 : 256 ≤ 2 ^ i := by
          calc (256 : Nat) = 2 ^ 8 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega)]
      rfl
    simp [hi, hb]

private theorem u64_and255_toNat (x : UInt64) : (x &&& 255).toNat = x.toNat % 256 := by
  change (x.toBitVec &&& 255#64).toNat = x.toNat % 256
  rw [BitVec.toNat_and]
  exact nat_and255_eq_mod x.toNat

private theorem u32_and255_toNat (x : UInt32) : (x &&& 255).toNat = x.toNat % 256 := by
  change (x.toBitVec &&& 255#32).toNat = x.toNat % 256
  rw [BitVec.toNat_and]
  exact nat_and255_eq_mod x.toNat

private theorem u16_and255_toNat (x : UInt16) : (x &&& 255).toNat = x.toNat % 256 := by
  change (x.toBitVec &&& 255#16).toNat = x.toNat % 256
  rw [BitVec.toNat_and]
  exact nat_and255_eq_mod x.toNat

private theorem u64_shr_and255 (v : UInt64) (s : Nat) (hs : s < 64) :
    (u64ToU8 (shrU64 v s &&& 255)).toNat = (v.toNat / 2 ^ s) % 256 := by
  unfold u64ToU8
  have hsh : (shrU64 v s).toNat = v.toNat / 2 ^ s := by
    have hbv := u64_shr_nat_toBitVec v s hs
    have hnat := congrArg BitVec.toNat hbv
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnat
    exact hnat
  have hand : (shrU64 v s &&& 255).toNat = (shrU64 v s).toNat % 256 := u64_and255_toNat _
  simp only [UInt64.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat, hand, hsh]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem u64_and255 (v : UInt64) :
    (u64ToU8 (v &&& 255)).toNat = v.toNat % 256 := by
  unfold u64ToU8
  simp only [UInt64.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat, u64_and255_toNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem u32_shr_and255 (v : UInt32) (s : Nat) (hs : s < 32) :
    (u32ToU8 (shrU32 v s &&& 255)).toNat = (v.toNat / 2 ^ s) % 256 := by
  unfold u32ToU8 shrU32
  have hlt : ¬ (s ≥ 32) := by omega
  simp only [hlt, ↓reduceIte]
  have hsh : (v >>> UInt32.ofNat s).toNat = v.toNat / 2 ^ s := by
    change (v.toBitVec >>> ((UInt32.ofNat s).toBitVec % 32#32).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_umod]
    change v.toNat >>> ((UInt32.ofNat s).toNat % 32) = _
    rw [UInt32.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  have hand : ((v >>> UInt32.ofNat s) &&& 255).toNat = (v >>> UInt32.ofNat s).toNat % 256 := u32_and255_toNat _
  simp only [UInt32.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat, hand, hsh]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem u32_and255 (v : UInt32) :
    (u32ToU8 (v &&& 255)).toNat = v.toNat % 256 := by
  unfold u32ToU8
  simp only [UInt32.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat, u32_and255_toNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem u16_shr8_and255 (v : UInt16) :
    (u16ToU8 (shrU16 v 8 &&& 255)).toNat = (v.toNat / 256) % 256 := by
  unfold u16ToU8 shrU16
  simp only [show ¬ (8 ≥ 16) by omega, ↓reduceIte]
  have hsh : (v >>> UInt16.ofNat 8).toNat = v.toNat / 256 := by
    change (v.toBitVec >>> ((UInt16.ofNat 8).toBitVec % 16#16).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_umod]
    change v.toNat >>> ((UInt16.ofNat 8).toNat % 16) = _
    rw [UInt16.toNat_ofNat]
    have h8 : 8 % 2 ^ 16 % 16 = 8 := by decide
    rw [h8, Nat.shiftRight_eq_div_pow]
  have hand : ((v >>> UInt16.ofNat 8) &&& 255).toNat = (v >>> UInt16.ofNat 8).toNat % 256 := u16_and255_toNat _
  simp only [UInt16.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat, hand, hsh]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem u16_and255 (v : UInt16) :
    (u16ToU8 (v &&& 255)).toNat = v.toNat % 256 := by
  unfold u16ToU8
  simp only [UInt16.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat, u16_and255_toNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

-- =============================================================================
-- 1. Wire (internal/wire) <-> Spec.WireV3
-- =============================================================================

-- Theorem 1.1: Wire StartHeader & KeyHeader encode/decode/validate refine Spec.WireV3.
theorem wire_startHeader_and_keyHeader_refines_spec
    (ver mode kind s : UInt8) (suiteID : UInt16)
    (hv : Spec.WireV3.validNibble ver.toNat)
    (hm : Spec.WireV3.validNibble mode.toNat)
    (hk : Spec.WireV3.validKeyKind kind.toNat)
    (hs : Spec.WireV3.validSuiteByte suiteID.toNat) :
    let sh := Spec.GoModel.Wire.encodeStartHeaderBytes ver mode suiteID
    let kh := Spec.GoModel.Wire.encodeKeyHeaderBytes ver kind suiteID
    ((getArr sh 0).toNat, (getArr sh 1).toNat) =
      Spec.WireV3.encodeStartHeader ver.toNat mode.toNat suiteID.toNat ∧
    Spec.WireV3.decodeStartHeader (getArr sh 0).toNat (getArr sh 1).toNat =
      (ver.toNat, mode.toNat, suiteID.toNat) ∧
    ((getArr kh 0).toNat, (getArr kh 1).toNat) =
      Spec.WireV3.encodeKeyHeader ver.toNat kind.toNat suiteID.toNat ∧
    Spec.GoModel.Wire.validateKeyHeaderCore (sliceOf kh) ver kind suiteID = (2, 0) ∧
    (Spec.GoModel.Wire.validSuiteByteCore s = true ↔ Spec.WireV3.validSuiteByte s.toNat) ∧
    (Spec.GoModel.Wire.validKeyKindByteCore s = true ↔ Spec.WireV3.validKeyKind s.toNat) := by
  unfold Spec.WireV3.validNibble at hv hm
  unfold Spec.WireV3.validKeyKind at hk
  unfold Spec.WireV3.validSuiteByte at hs
  have hpack : ∀ (a b : UInt8), a.toNat < 16 → b.toNat < 16 →
      ((remU8 a 16 * 16 + remU8 b 16) : UInt8).toNat = a.toNat * 16 + b.toNat := by
    intro a b ha hb
    unfold remU8
    simp only [show ((16 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have hma : (a % 16).toNat = a.toNat := by
      rw [UInt8.toNat_mod]; exact Nat.mod_eq_of_lt ha
    have hmb : (b % 16).toNat = b.toNat := by
      rw [UInt8.toNat_mod]; exact Nat.mod_eq_of_lt hb
    rw [UInt8.toNat_add, UInt8.toNat_mul, hma, hmb]
    have h16 : (16 : UInt8).toNat = 16 := rfl
    rw [h16, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsuite : (u16ToU8 (remU16 suiteID 256)).toNat = suiteID.toNat := by
    unfold u16ToU8 remU16
    simp only [show ((256 : UInt16) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    simp only [UInt16.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat, UInt16.toNat_mod]
    have h256 : (256 : UInt16).toNat = 256 := rfl
    rw [h256, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only
  have hsh : ((getArr (Spec.GoModel.Wire.encodeStartHeaderBytes ver mode suiteID) 0).toNat,
              (getArr (Spec.GoModel.Wire.encodeStartHeaderBytes ver mode suiteID) 1).toNat) =
      Spec.WireV3.encodeStartHeader ver.toNat mode.toNat suiteID.toNat := by
    unfold Spec.GoModel.Wire.encodeStartHeaderBytes Spec.WireV3.encodeStartHeader
    rw [getArr_setArr_ne _ 1 0 _ (by omega),
        getArr_setArr_same _ 0 _ (by omega) (by rw [size_mkArr]; omega),
        getArr_setArr_same _ 1 _ (by omega) (by rw [size_setArr, size_mkArr]; omega),
        hpack ver mode hv hm, hsuite]
  have hkh : ((getArr (Spec.GoModel.Wire.encodeKeyHeaderBytes ver kind suiteID) 0).toNat,
              (getArr (Spec.GoModel.Wire.encodeKeyHeaderBytes ver kind suiteID) 1).toNat) =
      Spec.WireV3.encodeKeyHeader ver.toNat kind.toNat suiteID.toNat := by
    unfold Spec.GoModel.Wire.encodeKeyHeaderBytes Spec.WireV3.encodeKeyHeader
    rw [getArr_setArr_ne _ 1 0 _ (by omega),
        getArr_setArr_same _ 0 _ (by omega) (by rw [size_mkArr]; omega),
        getArr_setArr_same _ 1 _ (by omega) (by rw [size_setArr, size_mkArr]; omega),
        hpack ver kind hv (by omega), hsuite]
  refine ⟨hsh, ?_, hkh, ?_, ?_, ?_⟩
  · have h1 := congrArg Prod.fst hsh
    have h2 := congrArg Prod.snd hsh
    dsimp only at h1 h2
    rw [h1, h2]
    exact Spec.WireV3.decodeStartHeader_encodeStartHeader ver.toNat mode.toNat suiteID.toNat hv hm hs
  · let kh := Spec.GoModel.Wire.encodeKeyHeaderBytes ver kind suiteID
    have hsz : kh.size = 2 := by
      dsimp only [kh]; unfold Spec.GoModel.Wire.encodeKeyHeaderBytes; simp [size_setArr, size_mkArr]
    have hg0 : (sGet (sliceOf kh) 0).toNat = ver.toNat * 16 + kind.toNat := by
      rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, sGet_sliceOf kh 0 (by omega)]; exact congrArg Prod.fst hkh
    have hg1 : (sGet (sliceOf kh) 1).toNat = suiteID.toNat := by
      rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, sGet_sliceOf kh 1 (by omega)]; exact congrArg Prod.snd hkh
    change Spec.GoModel.Wire.validateKeyHeaderCore (sliceOf kh) ver kind suiteID = (2, 0)
    unfold Spec.GoModel.Wire.validateKeyHeaderCore sLen sliceOf
    simp only [hsz, show ¬ ((2 : Int) < 2) by omega]
    have hvle : ¬ ((15 : UInt8) < ver) := fun h => by
      have := UInt8.lt_iff_toNat_lt.mp h; have : (15 : UInt8).toNat = 15 := rfl; omega
    simp only [hvle, decide_false, Bool.or_false, ↓reduceIte]
    have hdivEq : divU8 (sGet { data := kh, off := 0, len := 2 } 0) 16 = ver := by
      unfold divU8
      simp only [show ((16 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (sGet { data := kh, off := 0, len := 2 } 0 / 16).toNat = ver.toNat
      rw [UInt8.toNat_div]
      change (sGet (sliceOf kh) 0).toNat / 16 = ver.toNat
      rw [hg0]; omega
    have hremEq : remU8 (sGet { data := kh, off := 0, len := 2 } 0) 16 = kind := by
      unfold remU8
      simp only [show ((16 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (sGet { data := kh, off := 0, len := 2 } 0 % 16).toNat = kind.toNat
      rw [UInt8.toNat_mod]
      change (sGet (sliceOf kh) 0).toNat % 16 = kind.toNat
      rw [hg0]; omega
    have hkindOK : Spec.GoModel.Wire.validKeyKindByteCore kind = true := by
      unfold Spec.GoModel.Wire.validKeyKindByteCore
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
      exact hk
    have hsuiteByte : sGet { data := kh, off := 0, len := 2 } 1 = suiteID.toUInt8 := by
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (sGet (sliceOf kh) 1).toNat = suiteID.toUInt8.toNat
      rw [hg1]; simp [UInt16.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show suiteID.toNat < 256 by omega)]
    have hsuiteOK : Spec.GoModel.Wire.validSuiteByteCore (sGet { data := kh, off := 0, len := 2 } 1) = true := by
      unfold Spec.GoModel.Wire.validSuiteByteCore
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]
      change 1 ≤ (sGet (sliceOf kh) 1).toNat ∧ (sGet (sliceOf kh) 1).toNat ≤ 239
      rw [hg1]; exact hs
    have hsuiteEq : u8ToU16 (sGet { data := kh, off := 0, len := 2 } 1) = suiteID := by
      apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (sGet (sliceOf kh) 1).toNat = suiteID.toNat
      exact hg1
    simp [hdivEq, hremEq, hkindOK, hsuiteOK, hsuiteEq]
  · unfold Spec.GoModel.Wire.validSuiteByteCore Spec.WireV3.validSuiteByte
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]; rfl
  · unfold Spec.GoModel.Wire.validKeyKindByteCore Spec.WireV3.validKeyKind
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le]; rfl

#print axioms Spec.Refinement.RootProtocols.wire_startHeader_and_keyHeader_refines_spec

theorem wire_validateKeyHeader_rejects_v2 (b : GoSlice UInt8) (kind : UInt8) (id : UInt16)
    (hv : divU8 (sGet b 0) 16 = 2) :
    Spec.GoModel.Wire.validateKeyHeaderCore b 3 kind id = (0, 1) ∧
    Spec.WireV3.acceptsKeyHeader (sGet b 0).toNat (sGet b 1).toNat = false := by
  constructor
  · unfold Spec.GoModel.Wire.validateKeyHeaderCore
    split <;> simp [hv]
  · have hn : (sGet b 0).toNat / 16 = 2 := by
      have h := congrArg UInt8.toNat hv
      simpa [divU8, UInt8.toNat_div] using h
    exact (Spec.WireV3.rejects_v2_headers _ _ hn).2

#print axioms Spec.Refinement.RootProtocols.wire_validateKeyHeader_rejects_v2

-- Theorem 1.2: Wire.encodeLP64Header refines Spec.WireV3.u64be and roundtrips via decodeU64be.
theorem wire_encodeLP64Header_refines_u64be (n : UInt64) :
    arrBytes (Spec.GoModel.Wire.encodeLP64Header n) 8 = Spec.WireV3.u64be n.toNat ∧
    Spec.WireV3.decodeU64be (arrBytes (Spec.GoModel.Wire.encodeLP64Header n) 8) = n.toNat := by
  have hdiv : ∀ x : UInt64, (divU64 x 256).toNat = x.toNat / 256 := fun x => by
    unfold divU64
    simp only [show ((256 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_div]
    rfl
  have hrem : ∀ x : UInt64, (u64ToU8 (remU64 x 256)).toNat = x.toNat % 256 := fun x => by
    unfold u64ToU8 remU64
    simp only [show ((256 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      UInt64.toUInt8, Nat.toUInt8, UInt8.toNat_ofNat, UInt64.toNat_mod]
    have h256 : (256 : UInt64).toNat = 256 := rfl
    rw [h256, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hbytes : arrBytes (Spec.GoModel.Wire.encodeLP64Header n) 8 = Spec.WireV3.u64be n.toNat := by
    unfold Spec.GoModel.Wire.encodeLP64Header Spec.WireV3.u64be
    dsimp only
    rw [forDown_7_0]
    dsimp only
    rw [arrBytes_8]
    generalize hr7 : divU64 n 256 = r7
    generalize hr6 : divU64 r7 256 = r6
    generalize hr5 : divU64 r6 256 = r5
    generalize hr4 : divU64 r5 256 = r4
    generalize hr3 : divU64 r4 256 = r3
    generalize hr2 : divU64 r3 256 = r2
    generalize hr1 : divU64 r2 256 = r1
    have hhi := getArr_setArr4 (mkArr 8 (0 : UInt8)) 7 6 5 4
      (u64ToU8 (remU64 n 256)) (u64ToU8 (remU64 r7 256))
      (u64ToU8 (remU64 r6 256)) (u64ToU8 (remU64 r5 256))
      (by rw [size_mkArr]; omega) (by rw [size_mkArr]; omega)
      (by rw [size_mkArr]; omega) (by rw [size_mkArr]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hhi
    generalize setArr (setArr (setArr (setArr (mkArr 8 (0 : UInt8))
      7 (u64ToU8 (remU64 n 256))) 6 (u64ToU8 (remU64 r7 256)))
      5 (u64ToU8 (remU64 r6 256))) 4 (u64ToU8 (remU64 r5 256)) = hi at hhi ⊢
    have hlo := getArr_setArr4 hi 3 2 1 0
      (u64ToU8 (remU64 r4 256)) (u64ToU8 (remU64 r3 256))
      (u64ToU8 (remU64 r2 256)) (u64ToU8 (remU64 r1 256))
      (by rw [hhi.1, size_mkArr]; omega) (by rw [hhi.1, size_mkArr]; omega)
      (by rw [hhi.1, size_mkArr]; omega) (by rw [hhi.1, size_mkArr]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hlo
    rw [hlo.2.2.2.2.1, hlo.2.2.2.1, hlo.2.2.1, hlo.2.1,
        hlo.2.2.2.2.2 4 (by omega) (by omega) (by omega) (by omega), hhi.2.2.2.2.1,
        hlo.2.2.2.2.2 5 (by omega) (by omega) (by omega) (by omega), hhi.2.2.2.1,
        hlo.2.2.2.2.2 6 (by omega) (by omega) (by omega) (by omega), hhi.2.2.1,
        hlo.2.2.2.2.2 7 (by omega) (by omega) (by omega) (by omega), hhi.2.1]
    simp only [hrem, ← hr1, ← hr2, ← hr3, ← hr4, ← hr5, ← hr6, ← hr7, hdiv, Spec.WireV3.encodeBEAux]
  refine ⟨hbytes, ?_⟩
  rw [hbytes]
  exact Spec.WireV3.decodeU64be_u64be n.toNat n.toBitVec.isLt

#print axioms Spec.Refinement.RootProtocols.wire_encodeLP64Header_refines_u64be

-- Theorem 1.3: Wire.encodeLP16Header roundtrip & validateStreamHeaderBounds safety invariants.
theorem wire_streamHeaderBounds_and_lp16_refines_spec
    (n : Int) (hn0 : 0 ≤ n) (hnMax : n ≤ 65535)
    (b : GoSlice UInt8) (p : Spec.GoModel.Wire.streamHeaderParams) :
    let lp := Spec.GoModel.Wire.encodeLP16Header n
    lp.2 = true ∧
    Spec.GoModel.Wire.decodeU16BE (sliceOf lp.1) 0 = (u16 n, true) ∧
    ((Spec.GoModel.Wire.validateStreamHeaderBounds b p).2.2.2.2 = 0 →
      let r := Spec.GoModel.Wire.validateStreamHeaderBounds b p
      r.1 = 2 ∧ r.2.1 = 2 + p.encOrSaltSize ∧ r.2.2.1 = 6 + p.encOrSaltSize ∧
      r.2.2.1 ≤ sLen b ∧ Spec.GoModel.Wire.isValidBoxStreamModeCore p.family p.hdrMode = true ∧
      Spec.GoModel.Wire.validStreamChunkSize p.isAuthStream r.2.2.2.1 = true ∧
      Spec.WireV3.wireVersionV3 = 3) := by
  have hvalid : Spec.GoModel.Wire.validLP16Len n = true := by
    unfold Spec.GoModel.Wire.validLP16Len; simp [hn0, hnMax]
  have hlp : (Spec.GoModel.Wire.encodeLP16Header n).2 = true := by
    unfold Spec.GoModel.Wire.encodeLP16Header; simp [hvalid]
  have hdec : Spec.GoModel.Wire.decodeU16BE (sliceOf (Spec.GoModel.Wire.encodeLP16Header n).1) 0 = (u16 n, true) := by
    unfold Spec.GoModel.Wire.encodeLP16Header Spec.GoModel.Wire.decodeU16BE
    simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let a0 := setArr (mkArr 2 (0 : UInt8)) 0 (u8 (divInt n 256))
    let a1 := setArr a0 1 (u8 (remInt n 256))
    have s0 : a0.size = 2 := by dsimp only [a0]; rw [size_setArr, size_mkArr]
    have s1 : a1.size = 2 := by dsimp only [a1]; rw [size_setArr, s0]
    have hsl : sLen (sliceOf a1) = 2 := by unfold sLen sliceOf; rw [s1]; rfl
    change (if decide ((0 : Int) < 0) || decide (sLen (sliceOf a1) - 2 < 0) then (0, false)
            else (u8ToU16 (sGet (sliceOf a1) 0) * 256 + u8ToU16 (sGet (sliceOf a1) (0 + 1)), true)) = _
    rw [hsl]
    simp only [show ¬ ((0 : Int) < 0) by omega, show ¬ ((2 : Int) - 2 < 0) by omega,
      decide_false, Bool.or_false, ↓reduceIte]
    have g0 : sGet (sliceOf a1) 0 = u8 (divInt n 256) := by
      rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, sGet_sliceOf a1 0 (by omega)]
      rw [show ((0 : Nat) : Int) = 0 from rfl]
      dsimp only [a1]; rw [getArr_setArr_ne a0 1 0 _ (by omega)]
      dsimp only [a0]; exact getArr_setArr_same (mkArr 2 0) 0 _ (by omega) (by rw [size_mkArr]; omega)
    have g1 : sGet (sliceOf a1) (0 + 1) = u8 (remInt n 256) := by
      rw [show (0 : Int) + 1 = ((1 : Nat) : Int) from rfl, sGet_sliceOf a1 1 (by omega)]
      rw [show ((1 : Nat) : Int) = 1 from rfl]
      dsimp only [a1]; exact getArr_setArr_same a0 1 _ (by omega) (by omega)
    rw [g0, g1]
    refine Prod.ext ?_ rfl
    apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    unfold u8ToU16 u8 u16 divInt remInt
    have h256ne : ((256 : Int) == 0) = false := by decide
    simp only [h256ne, Bool.false_eq_true, ↓reduceIte]
    change (({ toBitVec := BitVec.ofInt 8 (Int.tdiv n 256) } : UInt8).toUInt16 * 256 +
            ({ toBitVec := BitVec.ofInt 8 (Int.tmod n 256) } : UInt8).toUInt16).toNat =
           ({ toBitVec := BitVec.ofInt 16 n } : UInt16).toNat
    simp only [UInt16.toNat_add, UInt16.toNat_mul]
    have h256 : (256 : UInt16).toNat = 256 := rfl
    have htdiv : Int.tdiv n 256 = Int.ofNat (n.toNat / 256) := int_tdiv_nonneg n 256 hn0 (by omega)
    have htmod : Int.tmod n 256 = Int.ofNat (n.toNat % 256) := int_tmod_nonneg n 256 hn0 (by omega)
    have hu8Nat : ∀ k : Nat, k < 256 → (UInt8.mk (BitVec.ofInt 8 (Int.ofNat k))).toUInt16.toNat = k := by
      intro k hk
      change (BitVec.ofInt 8 (Int.ofNat k)).toNat = k
      rw [BitVec.toNat_ofInt, Int.ofNat_eq_coe]; omega
    have hu16Nat : (UInt16.mk (BitVec.ofInt 16 n)).toNat = n.toNat := by
      change (BitVec.ofInt 16 n).toNat = n.toNat
      rw [BitVec.toNat_ofInt]; omega
    rw [htdiv, htmod, hu8Nat _ (by omega), hu8Nat _ (by omega), hu16Nat, h256]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  dsimp only
  refine ⟨hlp, hdec, ?_⟩
  intro hok
  unfold Spec.GoModel.Wire.validateStreamHeaderBounds at hok ⊢
  by_cases h1 : (!p.modeSupported || decide (p.encOrSaltSize < 0) || decide (1048576 < p.encOrSaltSize)) = true
  · simp [h1] at hok
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases h2 : Spec.GoModel.Wire.isValidBoxStreamModeCore p.family p.hdrMode = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases h3 : sLen b < 2 + p.encOrSaltSize + 4
      · simp [h3] at hok
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        rcases hdec32 : Spec.GoModel.Wire.decodeU32BE b (2 + p.encOrSaltSize) with ⟨cs, ok⟩
        rw [hdec32] at hok
        dsimp only at hok ⊢
        cases ok
        · simp at hok
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          by_cases hcs : Spec.GoModel.Wire.validStreamChunkSize p.isAuthStream cs = true
          · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, trivial, by omega, by omega, trivial, trivial, rfl⟩
          · simp [hcs] at hok
    · simp [h2] at hok

#print axioms Spec.Refinement.RootProtocols.wire_streamHeaderBounds_and_lp16_refines_spec

-- =============================================================================
-- 2. BoxAEAD (internal/boxaead) <-> Spec.BoxProtocols
-- =============================================================================

private def boxSuiteToSpec (s : Spec.GoModel.BoxAEAD.boxAEADSuiteSpec) :
    Spec.BoxProtocols.BoxAEADSuiteSpec :=
  { aeadID := s.AEADID.toNat, nonceSize := s.NonceSize.toNat, tagSize := s.TagSize.toNat,
    noncePrefixLen := s.NoncePrefixLen.toNat, autoRekeyAt := s.AutoRekeyAt.toNat,
    autoRekeyBytes := s.AutoRekeyBytes.toNat, maxPlaintext := s.MaxPlaintext.toNat,
    maxAAD := s.MaxAAD.toNat, streamAllowed := s.StreamAllowed, usesCTX := s.UsesCTX }

-- Theorem 2.1: BoxAEAD.lookupBoxAEADSuiteCore & checkAEADLimitsCore refine Spec.BoxProtocols.
theorem boxaead_suiteRegistry_and_limits_refines_spec (id : UInt16) (ptLen aadLen : UInt64) :
    let r := Spec.GoModel.BoxAEAD.lookupBoxAEADSuiteCore id
    (if r.2 then some (boxSuiteToSpec r.1) else none) = Spec.BoxProtocols.lookupBoxAEADSuiteSpec id.toNat ∧
    Spec.GoModel.BoxAEAD.checkAEADLimitsCore id ptLen aadLen =
      match Spec.BoxProtocols.lookupBoxAEADSuiteSpec id.toNat with
      | none => (false, false)
      | some sp => (true, decide (ptLen.toNat ≤ sp.maxPlaintext) && decide (aadLen.toNat ≤ sp.maxAAD)) := by
  have hcase : ∀ k : Nat, k < 65536 → ((id == UInt16.ofNat k) = true ↔ id.toNat = k) := by
    intro k hk
    constructor
    · intro h
      have heq := eq_of_beq h
      subst heq
      rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hk]
    · intro heq
      apply beq_iff_eq.mpr
      apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change id.toNat = (UInt16.ofNat k).toNat
      rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hk, heq]
  have h1 : (id == 1) = true ↔ id.toNat = 1 := hcase 1 (by omega)
  have h2 : (id == 2) = true ↔ id.toNat = 2 := hcase 2 (by omega)
  have h5 : (id == 5) = true ↔ id.toNat = 5 := hcase 5 (by omega)
  have h6 : (id == 6) = true ↔ id.toNat = 6 := hcase 6 (by omega)
  have hc1 : (2305843009213693951 : UInt64).toNat = 2305843009213693951 := rfl
  have hc2 : (274877906880 : UInt64).toNat = 274877906880 := rfl
  have hc3 : (68719476704 : UInt64).toNat = 68719476704 := rfl
  have hc4 : (68719476736 : UInt64).toNat = 68719476736 := rfl
  have hcMax : (18446744073709551615 : UInt64).toNat = 18446744073709551615 := rfl
  have haadLt : aadLen.toNat < 2 ^ 64 := aadLen.toBitVec.isLt
  unfold Spec.GoModel.BoxAEAD.checkAEADLimitsCore Spec.GoModel.BoxAEAD.lookupBoxAEADSuiteCore
    Spec.GoModel.BoxAEAD.lookupAESCTXSuiteCore Spec.BoxProtocols.lookupBoxAEADSuiteSpec
    Spec.BoxProtocols.boxMaxUint64 boxSuiteToSpec
  by_cases c1 : id.toNat = 1
  · have b1 : (id == 1) = true := h1.mpr c1
    simp only [b1, c1, ↓reduceIte, Bool.not_true, Bool.false_eq_true, UInt64.lt_iff_toNat_lt, hc1, hcMax]
    refine ⟨by rfl, ?_⟩
    by_cases hp : 2305843009213693951 < ptLen.toNat
    · have hle : ¬ (ptLen.toNat ≤ 2305843009213693951) := by omega
      simp [hp, hle]
    · have hle : ptLen.toNat ≤ 2305843009213693951 := by omega
      have ha : ¬ (18446744073709551615 < aadLen.toNat) := by omega
      have hale : aadLen.toNat ≤ 2 ^ 64 - 1 := by omega
      simp [hp, hle, ha, hale]
  · have b1 : (id == 1) = false := Bool.eq_false_iff.mpr (fun h => c1 (h1.mp h))
    by_cases c2 : id.toNat = 2
    · have b2 : (id == 2) = true := h2.mpr c2
      simp only [b1, b2, c2, ↓reduceIte, Bool.not_true, Bool.false_eq_true, UInt64.lt_iff_toNat_lt, hc2, hcMax]
      refine ⟨by rfl, ?_⟩
      by_cases hp : 274877906880 < ptLen.toNat
      · have hle : ¬ (ptLen.toNat ≤ 274877906880) := by omega
        simp [hp, hle]
      · have hle : ptLen.toNat ≤ 274877906880 := by omega
        have ha : ¬ (18446744073709551615 < aadLen.toNat) := by omega
        have hale : aadLen.toNat ≤ 2 ^ 64 - 1 := by omega
        simp [hp, hle, ha, hale]
    · have b2 : (id == 2) = false := Bool.eq_false_iff.mpr (fun h => c2 (h2.mp h))
      by_cases c6 : id.toNat = 6
      · have b6 : (id == 6) = true := h6.mpr c6
        simp only [b1, b2, b6, c6, ↓reduceIte, Bool.not_true, Bool.false_eq_true, UInt64.lt_iff_toNat_lt, hc3, hc1]
        refine ⟨by rfl, ?_⟩
        by_cases hp : 68719476704 < ptLen.toNat <;> by_cases ha : 2305843009213693951 < aadLen.toNat <;>
          simp [hp, ha, show ptLen.toNat ≤ 68719476704 ↔ ¬ (68719476704 < ptLen.toNat) by omega,
            show aadLen.toNat ≤ 2305843009213693951 ↔ ¬ (2305843009213693951 < aadLen.toNat) by omega]
      · have b6 : (id == 6) = false := Bool.eq_false_iff.mpr (fun h => c6 (h6.mp h))
        by_cases c5 : id.toNat = 5
        · have b5 : (id == 5) = true := h5.mpr c5
          simp only [b1, b2, b6, b5, c5, ↓reduceIte, Bool.not_true, Bool.false_eq_true, UInt64.lt_iff_toNat_lt, hc4]
          refine ⟨by rfl, ?_⟩
          by_cases hp : 68719476736 < ptLen.toNat <;> by_cases ha : 68719476736 < aadLen.toNat <;>
            simp [hp, ha, show ptLen.toNat ≤ 68719476736 ↔ ¬ (68719476736 < ptLen.toNat) by omega,
              show aadLen.toNat ≤ 68719476736 ↔ ¬ (68719476736 < aadLen.toNat) by omega]
        · have b5 : (id == 5) = false := Bool.eq_false_iff.mpr (fun h => c5 (h5.mp h))
          simp only [b1, b2, b6, b5, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
          match hnat : id.toNat with
          | 1 => exact absurd hnat c1
          | 2 => exact absurd hnat c2
          | 5 => exact absurd hnat c5
          | 6 => exact absurd hnat c6
          | 0 | 3 | 4 | _ + 7 => exact ⟨trivial, trivial⟩

#print axioms Spec.Refinement.RootProtocols.boxaead_suiteRegistry_and_limits_refines_spec

private theorem boxaead_decodeFrameHeader_aux
    (a : Array UInt8) (ptLen : UInt32) (ft : UInt8)
    (g0 : getArr a 0 = u32ToU8 (shrU32 ptLen 24 &&& 255))
    (g1 : getArr a 1 = u32ToU8 (shrU32 ptLen 16 &&& 255))
    (g2 : getArr a 2 = u32ToU8 (shrU32 ptLen 8 &&& 255))
    (g3 : getArr a 3 = u32ToU8 (ptLen &&& 255))
    (g4 : getArr a 4 = ft) :
    Spec.GoModel.BoxAEAD.decodeStreamFrameHeaderCore a =
      ({ PlaintextLen := ptLen, FrameType := ft }, true) := by
  unfold Spec.GoModel.BoxAEAD.decodeStreamFrameHeaderCore u8ToInt
  rw [g0, g1, g2, g3, g4]
  have b0 : (u32ToU8 (shrU32 ptLen 24 &&& 255)).toNat = (ptLen.toNat / 16777216) % 256 := u32_shr_and255 ptLen 24 (by omega)
  have b1 : (u32ToU8 (shrU32 ptLen 16 &&& 255)).toNat = (ptLen.toNat / 65536) % 256 := u32_shr_and255 ptLen 16 (by omega)
  have b2 : (u32ToU8 (shrU32 ptLen 8 &&& 255)).toNat = (ptLen.toNat / 256) % 256 := u32_shr_and255 ptLen 8 (by omega)
  have b3 : (u32ToU8 (ptLen &&& 255)).toNat = ptLen.toNat % 256 := u32_and255 ptLen
  have hbounds : ∀ u : UInt8, ¬ (Int.ofNat u.toNat < 0) ∧ ¬ (255 < Int.ofNat u.toNat) := fun u => by
    rw [Int.ofNat_eq_coe]; have : u.toNat < 256 := u.toBitVec.isLt; exact ⟨by omega, by omega⟩
  simp only [(hbounds _).1, (hbounds _).2, decide_false, Bool.or_false, ↓reduceIte]
  refine Prod.ext (congrArg (fun x => ({ PlaintextLen := x, FrameType := ft } : Spec.GoModel.BoxAEAD.streamFrameHeader)) ?_) rfl
  refine UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ?_)
  show UInt32.toNat _ = ptLen.toNat
  have hu32 : ∀ u : UInt8, (u32 (Int.ofNat u.toNat)).toNat = u.toNat := fun u => by
    unfold u32; change (BitVec.ofInt 32 (Int.ofNat u.toNat)).toNat = u.toNat
    rw [BitVec.toNat_ofInt, Int.ofNat_eq_coe]; have : u.toNat < 256 := u.toBitVec.isLt; omega
  simp only [UInt32.toNat_add, UInt32.toNat_mul, hu32]
  have hlt : ptLen.toNat < 2 ^ 32 := ptLen.toBitVec.isLt
  have hrec := Spec.BoxProtocols.decodeU32BE4_encodeU32BE4 ptLen.toNat hlt
  unfold Spec.BoxProtocols.decodeU32BE4 at hrec
  have c1 : (16777216 : UInt32).toNat = 16777216 := rfl
  have c2 : (65536 : UInt32).toNat = 65536 := rfl
  have c3 : (256 : UInt32).toNat = 256 := rfl
  rw [b0, b1, b2, b3, c1, c2, c3]
  have hx0 : (ptLen.toNat / 16777216) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hx1 : (ptLen.toNat / 65536) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hx2 : (ptLen.toNat / 256) % 256 < 256 := Nat.mod_lt _ (by decide)
  have hx3 : ptLen.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize (ptLen.toNat / 16777216) % 256 = x0 at hx0 hrec ⊢
  generalize (ptLen.toNat / 65536) % 256 = x1 at hx1 hrec ⊢
  generalize (ptLen.toNat / 256) % 256 = x2 at hx2 hrec ⊢
  generalize ptLen.toNat % 256 = x3 at hx3 hrec ⊢
  rw [Nat.mod_eq_of_lt (show x0 * 16777216 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show x1 * 65536 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show x0 * 16777216 + x1 * 65536 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show x2 * 256 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show x0 * 16777216 + x1 * 65536 + x2 * 256 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show x0 * 16777216 + x1 * 65536 + x2 * 256 + x3 < 2 ^ 32 by omega)]
  exact hrec

private theorem boxaead_encodeDecodeFrameHeader_aux
    (dstHdr : Array UInt8) (hHdr : 5 ≤ dstHdr.size) (ptLen : UInt32) (ft : UInt8)
    (hftGo : Spec.GoModel.BoxAEAD.validStreamFrameTypeCore ft = true) :
    (Spec.GoModel.BoxAEAD.encodeStreamFrameHeaderCore dstHdr ptLen ft).2 = true ∧
    arrBytes (Spec.GoModel.BoxAEAD.encodeStreamFrameHeaderCore dstHdr ptLen ft).1 5 =
      Spec.BoxProtocols.encodeBoxFrameHeader ptLen.toNat ft.toNat ∧
    Spec.GoModel.BoxAEAD.decodeStreamFrameHeaderCore
      (Spec.GoModel.BoxAEAD.encodeStreamFrameHeaderCore dstHdr ptLen ft).1 =
      ({ PlaintextLen := ptLen, FrameType := ft }, true) := by
  unfold Spec.GoModel.BoxAEAD.encodeStreamFrameHeaderCore
  simp only [hftGo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h4 := getArr_setArr4 dstHdr 0 1 2 3
    (u32ToU8 (shrU32 ptLen 24 &&& 255)) (u32ToU8 (shrU32 ptLen 16 &&& 255))
    (u32ToU8 (shrU32 ptLen 8 &&& 255)) (u32ToU8 (ptLen &&& 255))
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at h4
  generalize setArr (setArr (setArr (setArr dstHdr
    0 (u32ToU8 (shrU32 ptLen 24 &&& 255))) 1 (u32ToU8 (shrU32 ptLen 16 &&& 255)))
    2 (u32ToU8 (shrU32 ptLen 8 &&& 255))) 3 (u32ToU8 (ptLen &&& 255)) = a3 at h4 ⊢
  have g0 : getArr (setArr a3 4 ft) 0 = u32ToU8 (shrU32 ptLen 24 &&& 255) := by
    rw [getArr_setArr_ne a3 4 0 ft (by omega)]; exact h4.2.1
  have g1 : getArr (setArr a3 4 ft) 1 = u32ToU8 (shrU32 ptLen 16 &&& 255) := by
    rw [getArr_setArr_ne a3 4 1 ft (by omega)]; exact h4.2.2.1
  have g2 : getArr (setArr a3 4 ft) 2 = u32ToU8 (shrU32 ptLen 8 &&& 255) := by
    rw [getArr_setArr_ne a3 4 2 ft (by omega)]; exact h4.2.2.2.1
  have g3 : getArr (setArr a3 4 ft) 3 = u32ToU8 (ptLen &&& 255) := by
    rw [getArr_setArr_ne a3 4 3 ft (by omega)]; exact h4.2.2.2.2.1
  have g4 : getArr (setArr a3 4 ft) 4 = ft :=
    getArr_setArr_same a3 4 ft (by omega) (by rw [h4.1]; omega)
  generalize setArr a3 4 ft = a4 at g0 g1 g2 g3 g4 ⊢
  refine ⟨trivial, ?_, boxaead_decodeFrameHeader_aux a4 ptLen ft g0 g1 g2 g3 g4⟩
  rw [arrBytes_5]
  unfold Spec.BoxProtocols.encodeBoxFrameHeader Spec.BoxProtocols.encodeU32BE4
  simp only [List.cons_append, List.nil_append]
  rw [g0, g1, g2, g3, g4, u32_shr_and255 ptLen 24 (by omega),
      u32_shr_and255 ptLen 16 (by omega), u32_shr_and255 ptLen 8 (by omega), u32_and255 ptLen]

private theorem boxaead_buildStreamFrameAAD_aux
    (dstAAD : Array UInt8) (hAAD : 21 ≤ dstAAD.size)
    (ptLen : UInt32) (epoch seq : UInt64) (ft : UInt8)
    (hftGo : Spec.GoModel.BoxAEAD.validStreamFrameTypeCore ft = true) :
    (Spec.GoModel.BoxAEAD.buildStreamFrameAADHeaderCore dstAAD
      { Epoch := epoch, Seq := seq, FrameType := ft, PTLen := ptLen }).2 = true ∧
    arrBytes (Spec.GoModel.BoxAEAD.buildStreamFrameAADHeaderCore dstAAD
      { Epoch := epoch, Seq := seq, FrameType := ft, PTLen := ptLen }).1 21 =
      Spec.BoxProtocols.buildBoxStreamAAD epoch.toNat seq.toNat ft.toNat ptLen.toNat := by
  unfold Spec.GoModel.BoxAEAD.buildStreamFrameAADHeaderCore
  simp only [hftGo, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  have hc0 := getArr_setArr4 dstAAD 0 1 2 3
    (u64ToU8 (shrU64 epoch 56 &&& 255)) (u64ToU8 (shrU64 epoch 48 &&& 255))
    (u64ToU8 (shrU64 epoch 40 &&& 255)) (u64ToU8 (shrU64 epoch 32 &&& 255))
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hc0
  generalize setArr (setArr (setArr (setArr dstAAD
    0 (u64ToU8 (shrU64 epoch 56 &&& 255))) 1 (u64ToU8 (shrU64 epoch 48 &&& 255)))
    2 (u64ToU8 (shrU64 epoch 40 &&& 255))) 3 (u64ToU8 (shrU64 epoch 32 &&& 255)) = c0 at hc0 ⊢
  have hc1 := getArr_setArr4 c0 4 5 6 7
    (u64ToU8 (shrU64 epoch 24 &&& 255)) (u64ToU8 (shrU64 epoch 16 &&& 255))
    (u64ToU8 (shrU64 epoch 8 &&& 255)) (u64ToU8 (epoch &&& 255))
    (by rw [hc0.1]; omega) (by rw [hc0.1]; omega) (by rw [hc0.1]; omega) (by rw [hc0.1]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hc1
  generalize setArr (setArr (setArr (setArr c0
    4 (u64ToU8 (shrU64 epoch 24 &&& 255))) 5 (u64ToU8 (shrU64 epoch 16 &&& 255)))
    6 (u64ToU8 (shrU64 epoch 8 &&& 255))) 7 (u64ToU8 (epoch &&& 255)) = c1 at hc1 ⊢
  have hc2 := getArr_setArr4 c1 8 9 10 11
    (u64ToU8 (shrU64 seq 56 &&& 255)) (u64ToU8 (shrU64 seq 48 &&& 255))
    (u64ToU8 (shrU64 seq 40 &&& 255)) (u64ToU8 (shrU64 seq 32 &&& 255))
    (by rw [hc1.1, hc0.1]; omega) (by rw [hc1.1, hc0.1]; omega)
    (by rw [hc1.1, hc0.1]; omega) (by rw [hc1.1, hc0.1]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hc2
  generalize setArr (setArr (setArr (setArr c1
    8 (u64ToU8 (shrU64 seq 56 &&& 255))) 9 (u64ToU8 (shrU64 seq 48 &&& 255)))
    10 (u64ToU8 (shrU64 seq 40 &&& 255))) 11 (u64ToU8 (shrU64 seq 32 &&& 255)) = c2 at hc2 ⊢
  have hc3 := getArr_setArr4 c2 12 13 14 15
    (u64ToU8 (shrU64 seq 24 &&& 255)) (u64ToU8 (shrU64 seq 16 &&& 255))
    (u64ToU8 (shrU64 seq 8 &&& 255)) (u64ToU8 (seq &&& 255))
    (by rw [hc2.1, hc1.1, hc0.1]; omega) (by rw [hc2.1, hc1.1, hc0.1]; omega)
    (by rw [hc2.1, hc1.1, hc0.1]; omega) (by rw [hc2.1, hc1.1, hc0.1]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hc3
  generalize setArr (setArr (setArr (setArr c2
    12 (u64ToU8 (shrU64 seq 24 &&& 255))) 13 (u64ToU8 (shrU64 seq 16 &&& 255)))
    14 (u64ToU8 (shrU64 seq 8 &&& 255))) 15 (u64ToU8 (seq &&& 255)) = c3 at hc3 ⊢
  have sc4 : (setArr c3 16 ft).size = dstAAD.size := by rw [size_setArr, hc3.1, hc2.1, hc1.1, hc0.1]
  have hc4s : getArr (setArr c3 16 ft) 16 = ft :=
    getArr_setArr_same c3 16 ft (by omega) (by rw [hc3.1, hc2.1, hc1.1, hc0.1]; omega)
  have hc4n : ∀ j : Int, j ≠ 16 → getArr (setArr c3 16 ft) j = getArr c3 j :=
    fun j hj => getArr_setArr_ne c3 16 j ft hj.symm
  generalize setArr c3 16 ft = c4 at sc4 hc4s hc4n ⊢
  have hc5 := getArr_setArr4 c4 17 18 19 20
    (u32ToU8 (shrU32 ptLen 24 &&& 255)) (u32ToU8 (shrU32 ptLen 16 &&& 255))
    (u32ToU8 (shrU32 ptLen 8 &&& 255)) (u32ToU8 (ptLen &&& 255))
    (by rw [sc4]; omega) (by rw [sc4]; omega) (by rw [sc4]; omega) (by rw [sc4]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hc5
  generalize setArr (setArr (setArr (setArr c4
    17 (u32ToU8 (shrU32 ptLen 24 &&& 255))) 18 (u32ToU8 (shrU32 ptLen 16 &&& 255)))
    19 (u32ToU8 (shrU32 ptLen 8 &&& 255))) 20 (u32ToU8 (ptLen &&& 255)) = c5 at hc5 ⊢
  have hlt16 : ∀ j : Int, j < 16 → getArr c5 j = getArr c3 j := fun j hj => by
    rw [hc5.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega), hc4n j (by omega)]
  have hlt12 : ∀ j : Int, j < 12 → getArr c5 j = getArr c2 j := fun j hj => by
    rw [hlt16 j (by omega), hc3.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
  have hlt8 : ∀ j : Int, j < 8 → getArr c5 j = getArr c1 j := fun j hj => by
    rw [hlt12 j (by omega), hc2.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
  have hlt4 : ∀ j : Int, j < 4 → getArr c5 j = getArr c0 j := fun j hj => by
    rw [hlt8 j (by omega), hc1.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
  unfold Spec.BoxProtocols.buildBoxStreamAAD Spec.BoxProtocols.encodeU64BE8 Spec.BoxProtocols.encodeU32BE4
  change [(getArr c5 0).toNat, (getArr c5 1).toNat, (getArr c5 2).toNat, (getArr c5 3).toNat,
          (getArr c5 4).toNat, (getArr c5 5).toNat, (getArr c5 6).toNat, (getArr c5 7).toNat,
          (getArr c5 8).toNat, (getArr c5 9).toNat, (getArr c5 10).toNat, (getArr c5 11).toNat,
          (getArr c5 12).toNat, (getArr c5 13).toNat, (getArr c5 14).toNat, (getArr c5 15).toNat,
          (getArr c5 16).toNat, (getArr c5 17).toNat, (getArr c5 18).toNat, (getArr c5 19).toNat,
          (getArr c5 20).toNat] = _
  rw [hlt4 0 (by omega), hc0.2.1, u64_shr_and255 epoch 56 (by omega),
      hlt4 1 (by omega), hc0.2.2.1, u64_shr_and255 epoch 48 (by omega),
      hlt4 2 (by omega), hc0.2.2.2.1, u64_shr_and255 epoch 40 (by omega),
      hlt4 3 (by omega), hc0.2.2.2.2.1, u64_shr_and255 epoch 32 (by omega),
      hlt8 4 (by omega), hc1.2.1, u64_shr_and255 epoch 24 (by omega),
      hlt8 5 (by omega), hc1.2.2.1, u64_shr_and255 epoch 16 (by omega),
      hlt8 6 (by omega), hc1.2.2.2.1, u64_shr_and255 epoch 8 (by omega),
      hlt8 7 (by omega), hc1.2.2.2.2.1, u64_and255 epoch,
      hlt12 8 (by omega), hc2.2.1, u64_shr_and255 seq 56 (by omega),
      hlt12 9 (by omega), hc2.2.2.1, u64_shr_and255 seq 48 (by omega),
      hlt12 10 (by omega), hc2.2.2.2.1, u64_shr_and255 seq 40 (by omega),
      hlt12 11 (by omega), hc2.2.2.2.2.1, u64_shr_and255 seq 32 (by omega),
      hlt16 12 (by omega), hc3.2.1, u64_shr_and255 seq 24 (by omega),
      hlt16 13 (by omega), hc3.2.2.1, u64_shr_and255 seq 16 (by omega),
      hlt16 14 (by omega), hc3.2.2.2.1, u64_shr_and255 seq 8 (by omega),
      hlt16 15 (by omega), hc3.2.2.2.2.1, u64_and255 seq,
      hc5.2.2.2.2.2 16 (by omega) (by omega) (by omega) (by omega), hc4s,
      hc5.2.1, u32_shr_and255 ptLen 24 (by omega),
      hc5.2.2.1, u32_shr_and255 ptLen 16 (by omega),
      hc5.2.2.2.1, u32_shr_and255 ptLen 8 (by omega),
      hc5.2.2.2.2.1, u32_and255 ptLen]
  rfl

private theorem boxaead_buildStreamNonce_aux
    (dstNonce pfx : Array UInt8) (hNonce : 32 ≤ dstNonce.size)
    (seq : UInt64) (ft : UInt8) (pLen : Int)
    (hftGo : Spec.GoModel.BoxAEAD.validStreamFrameTypeCore ft = true)
    (hpLen : pLen = 15 ∨ pLen = 23) :
    (Spec.GoModel.BoxAEAD.buildStreamNonceCore dstNonce pfx
      { PrefixLen := pLen, Seq := seq, FrameType := ft }).2.2 = true ∧
    (Spec.GoModel.BoxAEAD.buildStreamNonceCore dstNonce pfx
      { PrefixLen := pLen, Seq := seq, FrameType := ft }).2.1 = pLen + 9 ∧
    arrBytes (Spec.GoModel.BoxAEAD.buildStreamNonceCore dstNonce pfx
      { PrefixLen := pLen, Seq := seq, FrameType := ft }).1 (pLen.toNat + 9) =
      Spec.BoxProtocols.buildBoxStreamNonce (arrBytes pfx pLen.toNat) seq.toNat ft.toNat := by
  have hpOk : ((pLen != 15) && (pLen != 23)) = false := by
    rcases hpLen with h | h <;> subst h <;> decide
  have hp0 : 0 ≤ pLen := by rcases hpLen with h | h <;> subst h <;> omega
  have hpLe : pLen.toNat ≤ 23 := by rcases hpLen with h | h <;> subst h <;> omega
  unfold Spec.GoModel.BoxAEAD.buildStreamNonceCore
  simp only [hpOk, hftGo, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, trivial, ?_⟩
  have hz := forRange_setArr_copy0_int dstNonce 32 (by omega) (fun _ => 0) hNonce
  dsimp only at hz
  generalize forRange 0 32 dstNonce (fun i d => setArr d i 0) = z at hz ⊢
  have hmid := forRange_setArr_copy0_int z pLen hp0 (fun j => getArr pfx j) (by rw [hz.1]; omega)
  dsimp only at hmid
  generalize forRange 0 pLen z (fun j d => setArr d j (getArr pfx j)) = mid at hmid ⊢
  have hszM : mid.size = dstNonce.size := by rw [hmid.1, hz.1]
  have hm0 := getArr_setArr4 mid pLen (pLen + 1) (pLen + 2) (pLen + 3)
    (u64ToU8 (shrU64 seq 56 &&& 255)) (u64ToU8 (shrU64 seq 48 &&& 255))
    (u64ToU8 (shrU64 seq 40 &&& 255)) (u64ToU8 (shrU64 seq 32 &&& 255))
    (by rw [hszM]; omega) (by rw [hszM]; omega) (by rw [hszM]; omega) (by rw [hszM]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hm0
  generalize setArr (setArr (setArr (setArr mid
    pLen (u64ToU8 (shrU64 seq 56 &&& 255))) (pLen + 1) (u64ToU8 (shrU64 seq 48 &&& 255)))
    (pLen + 2) (u64ToU8 (shrU64 seq 40 &&& 255))) (pLen + 3) (u64ToU8 (shrU64 seq 32 &&& 255)) = m0 at hm0 ⊢
  have hm1 := getArr_setArr4 m0 (pLen + 4) (pLen + 5) (pLen + 6) (pLen + 7)
    (u64ToU8 (shrU64 seq 24 &&& 255)) (u64ToU8 (shrU64 seq 16 &&& 255))
    (u64ToU8 (shrU64 seq 8 &&& 255)) (u64ToU8 (seq &&& 255))
    (by rw [hm0.1, hszM]; omega) (by rw [hm0.1, hszM]; omega)
    (by rw [hm0.1, hszM]; omega) (by rw [hm0.1, hszM]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hm1
  generalize setArr (setArr (setArr (setArr m0
    (pLen + 4) (u64ToU8 (shrU64 seq 24 &&& 255))) (pLen + 5) (u64ToU8 (shrU64 seq 16 &&& 255)))
    (pLen + 6) (u64ToU8 (shrU64 seq 8 &&& 255))) (pLen + 7) (u64ToU8 (seq &&& 255)) = m1 at hm1 ⊢
  have hm2s : getArr (setArr m1 (pLen + 8) ft) (pLen + 8) = ft :=
    getArr_setArr_same m1 (pLen + 8) ft (by omega) (by rw [hm1.1, hm0.1, hszM]; omega)
  have hm2n : ∀ j : Int, j ≠ pLen + 8 → getArr (setArr m1 (pLen + 8) ft) j = getArr m1 j :=
    fun j hj => getArr_setArr_ne m1 (pLen + 8) j ft hj.symm
  generalize setArr m1 (pLen + 8) ft = m2 at hm2s hm2n ⊢
  unfold Spec.BoxProtocols.buildBoxStreamNonce Spec.BoxProtocols.encodeU64BE8
  rw [arrBytes_add m2 pLen.toNat 9, List.append_assoc]
  refine append_congr ?_ ?_
  · exact arrBytes_eq_arrBytes m2 pfx pLen.toNat (fun k hk => by
      rw [hm2n (k : Int) (by omega),
          hm1.2.2.2.2.2 (k : Int) (by omega) (by omega) (by omega) (by omega),
          hm0.2.2.2.2.2 (k : Int) (by omega) (by omega) (by omega) (by omega),
          hmid.2.1 k hk])
  · have hlt4m : ∀ j : Int, j < pLen + 4 → getArr m2 j = getArr m0 j := fun j hj => by
      rw [hm2n j (by omega), hm1.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
    change [(getArr m2 (pLen.toNat : Int)).toNat,
            (getArr m2 ((pLen.toNat + 1 : Nat) : Int)).toNat,
            (getArr m2 ((pLen.toNat + 2 : Nat) : Int)).toNat,
            (getArr m2 ((pLen.toNat + 3 : Nat) : Int)).toNat,
            (getArr m2 ((pLen.toNat + 4 : Nat) : Int)).toNat,
            (getArr m2 ((pLen.toNat + 5 : Nat) : Int)).toNat,
            (getArr m2 ((pLen.toNat + 6 : Nat) : Int)).toNat,
            (getArr m2 ((pLen.toNat + 7 : Nat) : Int)).toNat,
            (getArr m2 ((pLen.toNat + 8 : Nat) : Int)).toNat] = _
    rw [show (pLen.toNat : Int) = pLen by omega,
        show ((pLen.toNat + 1 : Nat) : Int) = pLen + 1 by omega,
        show ((pLen.toNat + 2 : Nat) : Int) = pLen + 2 by omega,
        show ((pLen.toNat + 3 : Nat) : Int) = pLen + 3 by omega,
        show ((pLen.toNat + 4 : Nat) : Int) = pLen + 4 by omega,
        show ((pLen.toNat + 5 : Nat) : Int) = pLen + 5 by omega,
        show ((pLen.toNat + 6 : Nat) : Int) = pLen + 6 by omega,
        show ((pLen.toNat + 7 : Nat) : Int) = pLen + 7 by omega,
        show ((pLen.toNat + 8 : Nat) : Int) = pLen + 8 by omega,
        hlt4m pLen (by omega), hm0.2.1, u64_shr_and255 seq 56 (by omega),
        hlt4m (pLen + 1) (by omega), hm0.2.2.1, u64_shr_and255 seq 48 (by omega),
        hlt4m (pLen + 2) (by omega), hm0.2.2.2.1, u64_shr_and255 seq 40 (by omega),
        hlt4m (pLen + 3) (by omega), hm0.2.2.2.2.1, u64_shr_and255 seq 32 (by omega),
        hm2n (pLen + 4) (by omega), hm1.2.1, u64_shr_and255 seq 24 (by omega),
        hm2n (pLen + 5) (by omega), hm1.2.2.1, u64_shr_and255 seq 16 (by omega),
        hm2n (pLen + 6) (by omega), hm1.2.2.2.1, u64_shr_and255 seq 8 (by omega),
        hm2n (pLen + 7) (by omega), hm1.2.2.2.2.1, u64_and255 seq,
        hm2s]
    rfl

-- Theorem 2.2: BoxAEAD frame header encode/decode roundtrip, 21-byte AAD, and nonce layout refine Spec.BoxProtocols.
theorem boxaead_frameHeader_aad_nonce_refines_spec
    (dstHdr dstAAD dstNonce pfx : Array UInt8)
    (hHdr : 5 ≤ dstHdr.size) (hAAD : 21 ≤ dstAAD.size) (hNonce : 32 ≤ dstNonce.size)
    (ptLen : UInt32) (epoch seq : UInt64) (ft : UInt8) (pLen : Int)
    (hft : Spec.BoxProtocols.validBoxFrameType ft.toNat = true)
    (hpLen : pLen = 15 ∨ pLen = 23) :
    let enc := Spec.GoModel.BoxAEAD.encodeStreamFrameHeaderCore dstHdr ptLen ft
    let aad := Spec.GoModel.BoxAEAD.buildStreamFrameAADHeaderCore dstAAD
      { Epoch := epoch, Seq := seq, FrameType := ft, PTLen := ptLen }
    let nonce := Spec.GoModel.BoxAEAD.buildStreamNonceCore dstNonce pfx
      { PrefixLen := pLen, Seq := seq, FrameType := ft }
    enc.2 = true ∧
    arrBytes enc.1 5 = Spec.BoxProtocols.encodeBoxFrameHeader ptLen.toNat ft.toNat ∧
    Spec.GoModel.BoxAEAD.decodeStreamFrameHeaderCore enc.1 = ({ PlaintextLen := ptLen, FrameType := ft }, true) ∧
    aad.2 = true ∧
    arrBytes aad.1 21 = Spec.BoxProtocols.buildBoxStreamAAD epoch.toNat seq.toNat ft.toNat ptLen.toNat ∧
    nonce.2.2 = true ∧ nonce.2.1 = pLen + 9 ∧
    arrBytes nonce.1 (pLen.toNat + 9) =
      Spec.BoxProtocols.buildBoxStreamNonce (arrBytes pfx pLen.toNat) seq.toNat ft.toNat := by
  have hftGo : Spec.GoModel.BoxAEAD.validStreamFrameTypeCore ft = true := by
    unfold Spec.GoModel.BoxAEAD.validStreamFrameTypeCore
    unfold Spec.BoxProtocols.validBoxFrameType at hft
    simp only [Bool.or_eq_true, beq_iff_eq] at hft ⊢
    rcases hft with ((h | h) | h) | h
    · left; left; left; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; exact h
    · left; left; right; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; exact h
    · left; right; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; exact h
    · right; apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; exact h
  dsimp only
  have henc := boxaead_encodeDecodeFrameHeader_aux dstHdr hHdr ptLen ft hftGo
  have haad := boxaead_buildStreamFrameAAD_aux dstAAD hAAD ptLen epoch seq ft hftGo
  have hnonce := boxaead_buildStreamNonce_aux dstNonce pfx hNonce seq ft pLen hftGo hpLen
  exact ⟨henc.1, henc.2.1, henc.2.2, haad.1, haad.2, hnonce.1, hnonce.2.1, hnonce.2.2⟩

#print axioms Spec.Refinement.RootProtocols.boxaead_frameHeader_aad_nonce_refines_spec

def boxStateToModel (st : Spec.GoModel.BoxAEAD.streamCoreState) : Spec.BoxProtocols.BoxStreamModel :=
  { epoch := st.Epoch.toNat, seq := st.Seq.toNat, epochBytes := st.EpochBytes.toNat,
    autoRekeyBytes := st.AutoRekeyBytes.toNat, lastWasRekey := st.LastWasRekey,
    finalSeen := st.FinalSeen, closed := st.Closed }

-- Theorem 2.3: BoxAEAD.stepStreamAfterFrameCore refines Spec.BoxProtocols.boxStepStream,
-- preserves validStreamCoreState, and BoxAEAD.splitCTXDeriveLayoutCore enforces exact tag bounds.
theorem boxaead_streamStateMachine_refines_spec
    (st : Spec.GoModel.BoxAEAD.streamCoreState) (hval : Spec.GoModel.BoxAEAD.validStreamCoreState st = true)
    (ft : UInt8) (ptLen : UInt32) (aeadID : UInt16) (ctLen : Int) :
    let step := Spec.GoModel.BoxAEAD.stepStreamAfterFrameCore st ft ptLen
    let specStep := Spec.BoxProtocols.boxStepStream (boxStateToModel st) ft.toNat ptLen.toNat
    boxStateToModel step.1 = specStep.1 ∧
    step.2.2.2 = specStep.2 ∧
    Spec.GoModel.BoxAEAD.validStreamCoreState step.1 = true ∧
    ((Spec.GoModel.BoxAEAD.splitCTXDeriveLayoutCore aeadID ctLen).2.2.2 = true →
      let lay := Spec.GoModel.BoxAEAD.splitCTXDeriveLayoutCore aeadID ctLen
      0 ≤ lay.2.1 ∧ lay.2.1 + 16 = lay.1 ∧ lay.2.2.1 = lay.1 ∧ lay.1 + 32 = ctLen) := by
  have hftEq : Spec.GoModel.BoxAEAD.validStreamFrameTypeCore ft =
      Spec.BoxProtocols.validBoxFrameType ft.toNat := by
    unfold Spec.GoModel.BoxAEAD.validStreamFrameTypeCore Spec.BoxProtocols.validBoxFrameType
    cases h : ft.toNat with
    | zero =>
      have h0 : ft = 0 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h)
      rw [h0]; decide
    | succ k =>
      match k with
      | 0 => have h1 : ft = 1 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h); rw [h1]; decide
      | 1 => have h2 : ft = 2 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h); rw [h2]; decide
      | 2 => have h3 : ft = 3 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h); rw [h3]; decide
      | m + 3 =>
        have hne : ∀ c : UInt8, c.toNat < 4 → (ft == c) = false := fun c hc =>
          Bool.eq_false_iff.mpr (fun heq => by have := congrArg UInt8.toNat (eq_of_beq heq); omega)
        simp [hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide)]
  have hactEq : Spec.GoModel.BoxAEAD.streamActiveCore st =
      Spec.BoxProtocols.boxStreamActive (boxStateToModel st) := by
    unfold Spec.GoModel.BoxAEAD.streamActiveCore Spec.BoxProtocols.boxStreamActive boxStateToModel
    simp [hval]
  have hadv : (Spec.GoModel.BoxAEAD.advanceEpochBytesCore st.EpochBytes st.AutoRekeyBytes ptLen).toNat =
      Spec.BoxProtocols.boxAdvanceEpochBytes st.EpochBytes.toNat st.AutoRekeyBytes.toNat ptLen.toNat := by
    unfold Spec.GoModel.BoxAEAD.advanceEpochBytesCore Spec.BoxProtocols.boxAdvanceEpochBytes
      Spec.BoxProtocols.boxMaxUint64
    by_cases hz : st.AutoRekeyBytes = 0
    · rw [hz]; simp
    · have hnz : (st.AutoRekeyBytes == 0) = false := Bool.eq_false_iff.mpr (fun h => hz (eq_of_beq h))
      have hnzN : (st.AutoRekeyBytes.toNat == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hz (UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (eq_of_beq h))))
      simp only [hnz, hnzN, Bool.false_eq_true, ↓reduceIte]
      have hpt : (u32ToU64 ptLen).toNat = ptLen.toNat := rfl
      have hptLt : ptLen.toNat < 2 ^ 32 := ptLen.toBitVec.isLt
      have hmax : (18446744073709551615 : UInt64).toNat = 2 ^ 64 - 1 := by decide
      have hsub : ((18446744073709551615 : UInt64) - u32ToU64 ptLen).toNat = 2 ^ 64 - 1 - ptLen.toNat := by
        rw [UInt64.toNat_sub, hmax, hpt]
        have h1 : (2 ^ 64 - ptLen.toNat + (2 ^ 64 - 1)) % 2 ^ 64 = (2 ^ 64 + (2 ^ 64 - 1 - ptLen.toNat)) % 2 ^ 64 := by
          congr 1; omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      by_cases hov : 2 ^ 64 - 1 - ptLen.toNat < st.EpochBytes.toNat
      · have hgo : (18446744073709551615 : UInt64) - u32ToU64 ptLen < st.EpochBytes :=
          UInt64.lt_iff_toNat_lt.mpr (by rw [hsub]; exact hov)
        simp [hov, hgo, hmax]
      · have hgo : ¬ ((18446744073709551615 : UInt64) - u32ToU64 ptLen < st.EpochBytes) :=
          fun h => hov (by have := UInt64.lt_iff_toNat_lt.mp h; rw [hsub] at this; exact this)
        simp only [hov, hgo, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [UInt64.toNat_add, hpt, Nat.mod_eq_of_lt (by omega)]
  have hvalClose : ∀ s : Spec.GoModel.BoxAEAD.streamCoreState,
      Spec.GoModel.BoxAEAD.validStreamCoreState s = true →
      Spec.GoModel.BoxAEAD.validStreamCoreState { s with Closed := true } = true := by
    intro s hs
    unfold Spec.GoModel.BoxAEAD.validStreamCoreState at hs ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hs ⊢
    exact ⟨hs.1, Or.inr trivial⟩
  have hvalUpd : ∀ (ep sq eb : UInt64) (lwr fin clo : Bool),
      (!fin || clo) = true →
      Spec.GoModel.BoxAEAD.validStreamCoreState
        { st with Epoch := ep, Seq := sq, EpochBytes := eb, LastWasRekey := lwr, FinalSeen := fin, Closed := clo } = true := by
    intro ep sq eb lwr fin clo hfc
    unfold Spec.GoModel.BoxAEAD.validStreamCoreState at hval ⊢
    simp only [Bool.and_eq_true] at hval ⊢
    exact ⟨hval.1, hfc⟩
  have hstep :
      let step := Spec.GoModel.BoxAEAD.stepStreamAfterFrameCore st ft ptLen
      let specStep := Spec.BoxProtocols.boxStepStream (boxStateToModel st) ft.toNat ptLen.toNat
      boxStateToModel step.1 = specStep.1 ∧ step.2.2.2 = specStep.2 ∧
      Spec.GoModel.BoxAEAD.validStreamCoreState step.1 = true := by
    dsimp only
    unfold Spec.GoModel.BoxAEAD.stepStreamAfterFrameCore Spec.BoxProtocols.boxStepStream
    rw [hactEq, hftEq]
    by_cases hact : (!Spec.BoxProtocols.boxStreamActive (boxStateToModel st) || !Spec.BoxProtocols.validBoxFrameType ft.toNat) = true
    · simp only [hact, ↓reduceIte]
      exact ⟨rfl, trivial, hvalClose st hval⟩
    · simp only [hact, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ft = 2
      · subst h2
        simp only [beq_self_eq_true, show ((2 : UInt8).toNat == 2) = true from rfl, ↓reduceIte]
        have hmax : (18446744073709551615 : UInt64).toNat = Spec.BoxProtocols.boxMaxUint64 := by decide
        have hleIff : ((18446744073709551615 : UInt64) ≤ st.Epoch) ↔ Spec.BoxProtocols.boxMaxUint64 ≤ st.Epoch.toNat := by
          rw [UInt64.le_iff_toNat_le, hmax]
        by_cases hg : st.LastWasRekey = true ∨ Spec.BoxProtocols.boxMaxUint64 ≤ st.Epoch.toNat
        · have b1 : (st.LastWasRekey || decide ((18446744073709551615 : UInt64) ≤ st.Epoch)) = true := by
            rcases hg with h | h <;> simp [h, hleIff]
          have b2 : ((boxStateToModel st).lastWasRekey || decide (Spec.BoxProtocols.boxMaxUint64 ≤ (boxStateToModel st).epoch)) = true := by
            rcases hg with h | h <;> simp [boxStateToModel, h]
          simp only [b1, b2, ↓reduceIte]
          exact ⟨rfl, trivial, hvalClose st hval⟩
        · have hnl : st.LastWasRekey = false := by cases h : st.LastWasRekey <;> simp_all
          have hne : ¬ (Spec.BoxProtocols.boxMaxUint64 ≤ st.Epoch.toNat) := fun h => hg (Or.inr h)
          have hneU : ¬ ((18446744073709551615 : UInt64) ≤ st.Epoch) := fun h => hne (hleIff.mp h)
          simp only [hnl, hne, hneU, boxStateToModel, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hinc : (st.Epoch + 1).toNat = st.Epoch.toNat + 1 := by
            rw [UInt64.toNat_add]
            have h1 : (1 : UInt64).toNat = 1 := rfl
            unfold Spec.BoxProtocols.boxMaxUint64 at hne
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          refine ⟨by simp [boxStateToModel, hinc], trivial, ?_⟩
          apply hvalUpd
          unfold Spec.GoModel.BoxAEAD.validStreamCoreState at hval
          simp only [Bool.and_eq_true] at hval; exact hval.2
      · have hb2 : (ft == 2) = false := Bool.eq_false_iff.mpr (fun h => h2 (eq_of_beq h))
        have hb2n : (ft.toNat == 2) = false :=
          Bool.eq_false_iff.mpr (fun h => h2 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (eq_of_beq h))))
        simp only [hb2, hb2n, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : ft = 1
        · subst h1
          simp only [beq_self_eq_true, show ((1 : UInt8).toNat == 1) = true from rfl, ↓reduceIte]
          exact ⟨rfl, trivial, hvalUpd _ _ _ false true true (by decide)⟩
        · have hb1 : (ft == 1) = false := Bool.eq_false_iff.mpr (fun h => h1 (eq_of_beq h))
          have hb1n : (ft.toNat == 1) = false :=
            Bool.eq_false_iff.mpr (fun h => h1 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (eq_of_beq h))))
          simp only [hb1, hb1n, Bool.false_eq_true, ↓reduceIte]
          have hmax : (18446744073709551615 : UInt64).toNat = Spec.BoxProtocols.boxMaxUint64 := by decide
          have hleIff : ((18446744073709551615 : UInt64) ≤ st.Seq) ↔ Spec.BoxProtocols.boxMaxUint64 ≤ st.Seq.toNat := by
            rw [UInt64.le_iff_toNat_le, hmax]
          by_cases hs : Spec.BoxProtocols.boxMaxUint64 ≤ st.Seq.toNat
          · have hsu : (18446744073709551615 : UInt64) ≤ st.Seq := hleIff.mpr hs
            simp only [hs, hsu, boxStateToModel, decide_true, ↓reduceIte]
            exact ⟨trivial, trivial, hvalClose st hval⟩
          · have hsu : ¬ ((18446744073709551615 : UInt64) ≤ st.Seq) := fun h => hs (hleIff.mp h)
            simp only [hs, hsu, boxStateToModel, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hinc : (st.Seq + 1).toNat = st.Seq.toNat + 1 := by
              rw [UInt64.toNat_add]
              have h1v : (1 : UInt64).toNat = 1 := rfl
              unfold Spec.BoxProtocols.boxMaxUint64 at hs
              rw [h1v, Nat.mod_eq_of_lt (by omega)]
            refine ⟨by simp [boxStateToModel, hinc, hadv], trivial, ?_⟩
            apply hvalUpd
            unfold Spec.GoModel.BoxAEAD.validStreamCoreState at hval
            simp only [Bool.and_eq_true] at hval; exact hval.2
  refine ⟨hstep.1, hstep.2.1, hstep.2.2, ?_⟩
  intro hok
  dsimp only at hok ⊢
  unfold Spec.GoModel.BoxAEAD.splitCTXDeriveLayoutCore at hok ⊢
  cases hlk : Spec.GoModel.BoxAEAD.lookupBoxAEADSuiteCore aeadID with
  | mk sp ok =>
    rw [hlk] at hok
    dsimp only at hok ⊢
    by_cases hbad : (!ok || !sp.UsesCTX || decide (ctLen < 48)) = true
    · simp [hbad] at hok
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have h48 : 48 ≤ ctLen := by
        cases h : decide (ctLen < 48)
        · exact Int.not_lt.mp (of_decide_eq_false h)
        · simp [h] at hbad
      exact ⟨by omega, by omega, trivial, by omega⟩

#print axioms Spec.Refinement.RootProtocols.boxaead_streamStateMachine_refines_spec

-- =============================================================================
-- 3. AuthBox (authbox) <-> Spec.BoxProtocols
-- =============================================================================

def authStateToModel (st : Spec.GoModel.AuthBox.authStreamState) : Spec.BoxProtocols.AuthStreamModel :=
  { expectDelegate := st.ExpectDelegate, delegated := st.Delegated,
    finalSeen := st.FinalSeen, closed := st.Closed, chunkSeq := st.ChunkSeq.toNat }

-- Theorem 3.1: Exact lockstep state-machine simulation between AuthBox and Spec.BoxProtocols.
theorem authbox_streamStateMachine_refines_spec (ephemeral : Bool)
    (st : Spec.GoModel.AuthBox.authStreamState) (ft : UInt8) (aeadOK sigOK hasTrailing : Bool) :
    authStateToModel (Spec.GoModel.AuthBox.initAuthStreamState ephemeral) = Spec.BoxProtocols.authInit ephemeral ∧
    (let r := Spec.GoModel.AuthBox.stepDelegateFrame st aeadOK sigOK
     let s := Spec.BoxProtocols.authStepDelegate (authStateToModel st) aeadOK sigOK
     authStateToModel r.1 = s.1 ∧ r.2.1 = s.2.1 ∧ r.2.2 = s.2.2) ∧
    (let r := Spec.GoModel.AuthBox.stepDataOrFinalFrame st ft aeadOK sigOK
     let s := Spec.BoxProtocols.authStepDataOrFinal (authStateToModel st) ft.toNat aeadOK sigOK
     authStateToModel r.1 = s.1 ∧ r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2) ∧
    (let r := Spec.GoModel.AuthBox.stepRekeyFrame st aeadOK
     let s := Spec.BoxProtocols.authStepRekey (authStateToModel st) aeadOK
     authStateToModel r.1 = s.1 ∧ r.2 = s.2) ∧
    (Spec.GoModel.AuthBox.checkStreamEOF st hasTrailing).toNat =
      Spec.BoxProtocols.authCheckEOF (authStateToModel st) hasTrailing := by
  have hmax : (18446744073709551615 : UInt64).toNat = Spec.BoxProtocols.boxMaxUint64 := by decide
  rcases st with ⟨exp, del, fin, clo, cseq⟩
  refine ⟨by unfold Spec.GoModel.AuthBox.initAuthStreamState Spec.BoxProtocols.authInit authStateToModel; rfl,
          ?_, ?_, ?_, ?_⟩
  · dsimp only
    unfold Spec.GoModel.AuthBox.stepDelegateFrame Spec.BoxProtocols.authStepDelegate authStateToModel
    have h0eq : (cseq != 0) = (cseq.toNat != 0) := by
      cases h : (cseq == 0)
      · have hne : cseq.toNat ≠ 0 := fun h0 => by
          have h1 : cseq = 0 := UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h0)
          rw [h1, beq_self_eq_true] at h; cases h
        simp [bne, h, hne]
      · have h0 : cseq = 0 := eq_of_beq h
        rw [h0]; rfl
    have hgd : (!Spec.GoModel.AuthBox.canVerifyDelegateFrame ⟨exp, del, fin, clo, cseq⟩ aeadOK) =
        (!aeadOK || !exp || del || fin || clo || (cseq.toNat != 0)) := by
      unfold Spec.GoModel.AuthBox.canVerifyDelegateFrame
      rw [h0eq]
      cases aeadOK
      · rfl
      · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        cases (!exp || del || fin || clo || (cseq.toNat != 0)) <;> rfl
    rw [hgd]
    cases (!aeadOK || !exp || del || fin || clo || (cseq.toNat != 0))
    · cases sigOK <;> simp
    · simp
  · dsimp only
    unfold Spec.GoModel.AuthBox.stepDataOrFinalFrame Spec.BoxProtocols.authStepDataOrFinal authStateToModel
    have hft0 : (ft != 0) = (ft.toNat != 0) := by
      cases h : (ft == 0)
      · have hne : ft.toNat ≠ 0 := fun h0 => by
          have h1 : ft = 0 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h0)
          rw [h1, beq_self_eq_true] at h; cases h
        simp [bne, h, hne]
      · have h0 : ft = 0 := eq_of_beq h; rw [h0]; rfl
    have hft1 : (ft != 1) = (ft.toNat != 1) := by
      cases h : (ft == 1)
      · have hne : ft.toNat ≠ 1 := fun h1 => by
          have h2 : ft = 1 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h1)
          rw [h2, beq_self_eq_true] at h; cases h
        simp [bne, h, hne]
      · have h1 : ft = 1 := eq_of_beq h; rw [h1]; rfl
    have hft1eq : (ft == 1) = (ft.toNat == 1) := by
      cases h : (ft == 1)
      · have hne : ft.toNat ≠ 1 := fun h1 => by
          have h2 : ft = 1 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h1)
          rw [h2, beq_self_eq_true] at h; cases h
        simp [h, hne]
      · have h1 : ft = 1 := eq_of_beq h; rw [h1]; rfl
    have hleIff : ((18446744073709551615 : UInt64) ≤ cseq) ↔
        Spec.BoxProtocols.boxMaxUint64 ≤ cseq.toNat := by
      rw [UInt64.le_iff_toNat_le, hmax]
    have hleEq : decide ((18446744073709551615 : UInt64) ≤ cseq) =
        decide (Spec.BoxProtocols.boxMaxUint64 ≤ cseq.toNat) := by
      rw [decide_eq_decide]; exact hleIff
    have hgd : (!Spec.GoModel.AuthBox.canVerifyDataOrFinalFrame ⟨exp, del, fin, clo, cseq⟩ ft aeadOK) =
        (!aeadOK || exp || fin || clo || ((ft.toNat != 0) && (ft.toNat != 1)) ||
         decide (Spec.BoxProtocols.boxMaxUint64 ≤ cseq.toNat)) := by
      unfold Spec.GoModel.AuthBox.canVerifyDataOrFinalFrame
      rw [hft0, hft1, hleEq]
      cases aeadOK
      · rfl
      · simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        cases (exp || fin || clo)
        · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          cases ((ft.toNat != 0) && (ft.toNat != 1))
          · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            cases decide (Spec.BoxProtocols.boxMaxUint64 ≤ cseq.toNat) <;> rfl
          · simp
        · simp
    rw [hgd]
    by_cases hbad : (!aeadOK || exp || fin || clo || ((ft.toNat != 0) && (ft.toNat != 1)) ||
        decide (Spec.BoxProtocols.boxMaxUint64 ≤ cseq.toNat)) = true
    · simp [hbad]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hnotMax : ¬ (Spec.BoxProtocols.boxMaxUint64 ≤ cseq.toNat) := by
        intro hle
        have ht : decide (Spec.BoxProtocols.boxMaxUint64 ≤ cseq.toNat) = true := decide_eq_true hle
        simp [ht] at hbad
      have hinc : (cseq + 1).toNat = cseq.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        unfold Spec.BoxProtocols.boxMaxUint64 at hnotMax
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      cases sigOK
      · simp
      · rw [hft1eq]
        cases (ft.toNat == 1) <;> simp [hinc]
  · dsimp only
    unfold Spec.GoModel.AuthBox.stepRekeyFrame Spec.BoxProtocols.authStepRekey authStateToModel
    cases (!aeadOK || exp || fin || clo) <;> simp
  · unfold Spec.GoModel.AuthBox.checkStreamEOF Spec.BoxProtocols.authCheckEOF authStateToModel
    cases fin <;> cases hasTrailing <;> simp

#print axioms Spec.Refinement.RootProtocols.authbox_streamStateMachine_refines_spec

-- Theorem 3.2: AuthBox single-shot open decisions enforce fail-closed zeroization and
-- stream delegate-before-data / finality invariants matching Spec.BoxProtocols.
theorem authbox_singleOpenDecisions_refines_spec
    (aeadOK sigOK : Bool) (st : Spec.GoModel.AuthBox.authStreamState) (ft : UInt8) :
    let d1 := Spec.GoModel.AuthBox.decideAfterAEAD aeadOK
    let d2 := Spec.GoModel.AuthBox.decideAfterVerify aeadOK sigOK
    (d1.CallVerify = aeadOK ∧ d1.ZeroizePT = !aeadOK ∧ (d1.ErrCode = 0 ↔ aeadOK = true)) ∧
    (d2.CallVerify = aeadOK ∧ d2.ZeroizePT = !(aeadOK && sigOK) ∧
     (d2.ErrCode = 0 ↔ aeadOK = true ∧ sigOK = true)) ∧
    (st.ExpectDelegate = true →
      (Spec.GoModel.AuthBox.stepDataOrFinalFrame st ft aeadOK sigOK).2.2.2 =
        (Spec.BoxProtocols.authStepDataOrFinal (authStateToModel st) ft.toNat aeadOK sigOK).2.2.2 ∧
      (Spec.GoModel.AuthBox.stepDataOrFinalFrame st ft aeadOK sigOK).2.2.2 = false) ∧
    (st.FinalSeen = true →
      (Spec.GoModel.AuthBox.stepDataOrFinalFrame st ft aeadOK sigOK).2.2.2 =
        (Spec.BoxProtocols.authStepDataOrFinal (authStateToModel st) ft.toNat aeadOK sigOK).2.2.2 ∧
      (Spec.GoModel.AuthBox.stepDataOrFinalFrame st ft aeadOK sigOK).2.2.2 = false ∧
      (Spec.GoModel.AuthBox.stepRekeyFrame st aeadOK).2 =
        (Spec.BoxProtocols.authStepRekey (authStateToModel st) aeadOK).2 ∧
      (Spec.GoModel.AuthBox.stepRekeyFrame st aeadOK).2 = false) := by
  have hsim := authbox_streamStateMachine_refines_spec false st ft aeadOK sigOK false
  dsimp only at hsim ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.AuthBox.decideAfterAEAD; cases aeadOK <;> decide
  · unfold Spec.GoModel.AuthBox.decideAfterVerify; cases aeadOK <;> cases sigOK <;> decide
  · intro hexp
    have hsp := (Spec.BoxProtocols.authStream_delegate_required_before_data (authStateToModel st) ft.toNat aeadOK sigOK hexp).1
    exact ⟨hsim.2.2.1.2.2.2, by rw [hsim.2.2.1.2.2.2]; exact hsp⟩
  · intro hfin
    have h := Spec.BoxProtocols.authStream_final_rejects_further_frames (authStateToModel st) ft.toNat aeadOK sigOK hfin
    exact ⟨hsim.2.2.1.2.2.2, by rw [hsim.2.2.1.2.2.2]; exact h.1,
           hsim.2.2.2.1.2, by rw [hsim.2.2.2.1.2]; exact h.2.1⟩

#print axioms Spec.Refinement.RootProtocols.authbox_singleOpenDecisions_refines_spec

-- =============================================================================
-- 4. BoxCascade (internal/cascade) <-> Spec.BoxProtocols
-- =============================================================================

def cascadeStateToModel (st : Spec.GoModel.BoxCascade.cascadeStageState) :
    Spec.BoxProtocols.CascadeStageModel :=
  { totalStages := st.TotalStages.toNat, stageIndex := st.StageIndex.toNat,
    stage0Done := st.Stage0Done, stage1Done := st.Stage1Done, stage2Done := st.Stage2Done,
    hasPSK := st.HasPSK, pskMixed := st.PSKMixed, sealed := st.Sealed, failed := st.Failed }

-- Theorem 4.1: BoxCascade predicates refine Spec.BoxProtocols.cascadeAllComplete/cascadeValid/cascadeCanUseDEM.
theorem boxcascade_statePredicates_refines_spec (st : Spec.GoModel.BoxCascade.cascadeStageState) :
    Spec.GoModel.BoxCascade.cascadeAllStagesComplete st =
      Spec.BoxProtocols.cascadeAllComplete (cascadeStateToModel st) ∧
    Spec.GoModel.BoxCascade.validCascadeState st =
      Spec.BoxProtocols.cascadeValid (cascadeStateToModel st) ∧
    Spec.GoModel.BoxCascade.canUseCascadeDEM st =
      Spec.BoxProtocols.cascadeCanUseDEM (cascadeStateToModel st) := by
  have hbequ : ∀ a b : UInt8, (a == b) = (a.toNat == b.toNat) := fun a b => by
    cases h : (a == b)
    · have hne : a.toNat ≠ b.toNat := fun heq => by
        have h1 : a = b := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq heq)
        rw [h1, beq_self_eq_true] at h; cases h
      simp [hne]
    · have heq := eq_of_beq h; rw [heq]; simp
  have hleu : ∀ a b : UInt8, decide (a ≤ b) = decide (a.toNat ≤ b.toNat) := fun a b => by
    simp [UInt8.le_iff_toNat_le]
  have hall : Spec.GoModel.BoxCascade.cascadeAllStagesComplete st =
      Spec.BoxProtocols.cascadeAllComplete (cascadeStateToModel st) := by
    unfold Spec.GoModel.BoxCascade.cascadeAllStagesComplete Spec.BoxProtocols.cascadeAllComplete cascadeStateToModel
    rw [hbequ st.StageIndex st.TotalStages, hbequ st.TotalStages 2]
    rfl
  refine ⟨hall, ?_, ?_⟩
  · unfold Spec.GoModel.BoxCascade.validCascadeState Spec.GoModel.BoxCascade.validCascadeStageFlags
      Spec.BoxProtocols.cascadeValid cascadeStateToModel
    rw [hall]
    unfold cascadeStateToModel
    rw [hbequ st.TotalStages 2, hbequ st.TotalStages 3, hleu st.StageIndex st.TotalStages,
        hleu 1 st.StageIndex, hleu 2 st.StageIndex, hleu 3 st.StageIndex]
    simp only [Bool.and_assoc]
    rfl
  · unfold Spec.GoModel.BoxCascade.canUseCascadeDEM Spec.BoxProtocols.cascadeCanUseDEM
    rw [hall]
    cases hf : st.Failed <;> cases hs : st.Sealed <;> simp [cascadeStateToModel, hf, hs]

#print axioms Spec.Refinement.RootProtocols.boxcascade_statePredicates_refines_spec

-- Theorem 4.2: BoxCascade stage progression preserves Spec.BoxProtocols.cascadeValid across
-- all GoModel transitions, enforces strict 0 -> 1 -> 2 (-> 3) -> Finalize ordering, and
-- unlocks Spec.BoxProtocols.cascadeCanUseDEM iff all stages + PSK completed.
theorem boxcascade_stageProgression_preserves_valid
    (hasStage2 hasPSK c0 a0 k1 a1 k2 a2 pskOK : Bool)
    (st : Spec.GoModel.BoxCascade.cascadeStageState) (errCode : UInt8)
    (hval : Spec.GoModel.BoxCascade.validCascadeState st = true) :
    Spec.BoxProtocols.cascadeValid (cascadeStateToModel (Spec.GoModel.BoxCascade.initCascadeStageState hasStage2 hasPSK)) = true ∧
    Spec.BoxProtocols.cascadeValid (cascadeStateToModel (Spec.GoModel.BoxCascade.failCascadeTransition st errCode).Next) = true ∧
    Spec.BoxProtocols.cascadeValid (cascadeStateToModel (Spec.GoModel.BoxCascade.stepCascadeStage0 st c0 a0).Next) = true ∧
    Spec.BoxProtocols.cascadeValid (cascadeStateToModel (Spec.GoModel.BoxCascade.stepCascadeStage1 st k1 a1).Next) = true ∧
    Spec.BoxProtocols.cascadeValid (cascadeStateToModel (Spec.GoModel.BoxCascade.stepCascadeStage2 st k2 a2).Next) = true ∧
    Spec.BoxProtocols.cascadeValid (cascadeStateToModel (Spec.GoModel.BoxCascade.stepCascadeFinalize st pskOK).Next) = true ∧
    (Spec.GoModel.BoxCascade.canUseCascadeDEM st = true →
      Spec.BoxProtocols.cascadeCanUseDEM (cascadeStateToModel st) = true ∧
      st.Stage0Done = true ∧ st.Stage1Done = true ∧ st.StageIndex = st.TotalStages ∧
      (st.HasPSK = true → st.PSKMixed = true)) := by
  have hfail : ∀ (s : Spec.GoModel.BoxCascade.cascadeStageState) (e : UInt8),
      Spec.GoModel.BoxCascade.validCascadeState s = true →
      Spec.GoModel.BoxCascade.validCascadeState (Spec.GoModel.BoxCascade.failCascadeTransition s e).Next = true := by
    intro s e hs
    unfold Spec.GoModel.BoxCascade.failCascadeTransition Spec.GoModel.BoxCascade.validCascadeState
      Spec.GoModel.BoxCascade.validCascadeStageFlags at hs ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hs ⊢
    exact ⟨⟨⟨⟨hs.1.1.1.1, hs.1.1.1.2⟩, Or.inr rfl⟩, hs.1.2⟩, Or.inl rfl⟩
  have hinit : Spec.GoModel.BoxCascade.validCascadeState (Spec.GoModel.BoxCascade.initCascadeStageState hasStage2 hasPSK) = true := by
    cases hasStage2 <;> cases hasPSK <;> decide
  have hs0 : Spec.GoModel.BoxCascade.validCascadeState (Spec.GoModel.BoxCascade.stepCascadeStage0 st c0 a0).Next = true := by
    unfold Spec.GoModel.BoxCascade.stepCascadeStage0
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (st.Failed || st.Sealed) = true
    · simp only [h1, ↓reduceIte]; exact hfail st 5 hval
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : st.StageIndex = 0
      · rw [h2]
        simp only [show ((0 : UInt8) != 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        cases c0 <;> cases a0
        · exact hfail st 2 hval
        · exact hfail st 2 hval
        · exact hfail st 3 hval
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold Spec.GoModel.BoxCascade.validCascadeState Spec.GoModel.BoxCascade.validCascadeStageFlags at hval ⊢
          simp only [h2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
          have htot : st.TotalStages = 2 ∨ st.TotalStages = 3 := hval.1.1.1.1
          have hle : (1 : UInt8) ≤ st.TotalStages := by rcases htot with h | h <;> rw [h] <;> decide
          have hns : st.Sealed = false := by cases h : st.Sealed <;> simp_all
          exact ⟨⟨⟨⟨htot, hle⟩, hval.1.1.2⟩, ⟨⟨rfl, hval.1.2.1.2⟩, hval.1.2.2⟩⟩, Or.inl (by simp [hns])⟩
      · have hne : (st.StageIndex != 0) = true := bne_iff_ne.mpr h2
        simp only [hne, ↓reduceIte]; exact hfail st 1 hval
  have hs1 : Spec.GoModel.BoxCascade.validCascadeState (Spec.GoModel.BoxCascade.stepCascadeStage1 st k1 a1).Next = true := by
    unfold Spec.GoModel.BoxCascade.stepCascadeStage1
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (st.Failed || st.Sealed) = true
    · simp only [h1, ↓reduceIte]; exact hfail st 5 hval
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (!st.Stage0Done || st.StageIndex != 1) = true
      · simp only [h2, ↓reduceIte]; exact hfail st 1 hval
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        cases k1 <;> cases a1
        · exact hfail st 2 hval
        · exact hfail st 2 hval
        · exact hfail st 3 hval
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hs1Idx : st.StageIndex = 1 := by
            cases h : (st.StageIndex == 1)
            · simp [bne, h] at h2
            · exact eq_of_beq h
          unfold Spec.GoModel.BoxCascade.validCascadeState Spec.GoModel.BoxCascade.validCascadeStageFlags at hval ⊢
          simp only [hs1Idx, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
          have htot : st.TotalStages = 2 ∨ st.TotalStages = 3 := hval.1.1.1.1
          have hle : (2 : UInt8) ≤ st.TotalStages := by rcases htot with h | h <;> rw [h] <;> decide
          have hs0d : st.Stage0Done = true := by cases h : st.Stage0Done <;> simp_all
          have hns : st.Sealed = false := by cases h : st.Sealed <;> simp_all
          exact ⟨⟨⟨⟨htot, hle⟩, hval.1.1.2⟩, ⟨⟨hs0d, rfl⟩, hval.1.2.2⟩⟩, Or.inl (by simp [hns])⟩
  have hs2 : Spec.GoModel.BoxCascade.validCascadeState (Spec.GoModel.BoxCascade.stepCascadeStage2 st k2 a2).Next = true := by
    unfold Spec.GoModel.BoxCascade.stepCascadeStage2
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (st.Failed || st.Sealed) = true
    · simp only [h1, ↓reduceIte]; exact hfail st 5 hval
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : Spec.GoModel.BoxCascade.readyForCascadeStage2 st = false
      · simp only [h2, Bool.not_false, ↓reduceIte]; exact hfail st 1 hval
      · have h2t : Spec.GoModel.BoxCascade.readyForCascadeStage2 st = true := by
          cases h : Spec.GoModel.BoxCascade.readyForCascadeStage2 st <;> simp_all
        simp only [h2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases k2 <;> cases a2
        · exact hfail st 2 hval
        · exact hfail st 2 hval
        · exact hfail st 3 hval
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold Spec.GoModel.BoxCascade.readyForCascadeStage2 at h2t
          unfold Spec.GoModel.BoxCascade.validCascadeState Spec.GoModel.BoxCascade.validCascadeStageFlags at hval ⊢
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h2t hval ⊢
          have ht3 : st.TotalStages = 3 := h2t.1.1.1
          have hs0d : st.Stage0Done = true := h2t.1.1.2
          have hs1d : st.Stage1Done = true := h2t.1.2
          have hns : st.Sealed = false := by cases h : st.Sealed <;> simp_all
          exact ⟨⟨⟨⟨Or.inr ht3, by rw [ht3]; decide⟩, hval.1.1.2⟩, ⟨⟨hs0d, hs1d⟩, rfl⟩⟩,
                 Or.inl (by simp [hns])⟩
  have hsFin : Spec.GoModel.BoxCascade.validCascadeState (Spec.GoModel.BoxCascade.stepCascadeFinalize st pskOK).Next = true := by
    unfold Spec.GoModel.BoxCascade.stepCascadeFinalize
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (st.Failed || st.Sealed) = true
    · simp only [h1, ↓reduceIte]; exact hfail st 5 hval
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (st.StageIndex != st.TotalStages) = true
      · simp only [h2, ↓reduceIte]; exact hfail st 1 hval
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (st.HasPSK && !pskOK) = true
        · simp only [h3, ↓reduceIte]; exact hfail st 4 hval
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          have hnf : st.Failed = false := by cases h : st.Failed <;> simp_all
          have heq : st.StageIndex = st.TotalStages := by
            cases h : (st.StageIndex == st.TotalStages)
            · simp [bne, h] at h2
            · exact eq_of_beq h
          unfold Spec.GoModel.BoxCascade.validCascadeState Spec.GoModel.BoxCascade.validCascadeStageFlags
            Spec.GoModel.BoxCascade.cascadeAllStagesComplete at hval ⊢
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
          have hs0d : st.Stage0Done = true := by
            have h := hval.1.2.1.1
            rcases hval.1.1.1.1 with ht | ht <;> rw [heq, ht] at h <;> simp_all
          have hs1d : st.Stage1Done = true := by
            have h := hval.1.2.1.2
            rcases hval.1.1.1.1 with ht | ht <;> rw [heq, ht] at h <;> simp_all
          have hs2or : st.TotalStages = 2 ∨ st.Stage2Done = true := by
            rcases hval.1.1.1.1 with ht | ht
            · exact Or.inl ht
            · right; have h := hval.1.2.2; rw [heq, ht] at h; simp_all
          have hpsk : (!st.HasPSK) = true ∨ st.HasPSK = true := by cases st.HasPSK <;> simp
          exact ⟨⟨⟨⟨hval.1.1.1.1, hval.1.1.1.2⟩, Or.inl (by simp [hnf])⟩, hval.1.2⟩,
                 Or.inr ⟨by simp [hnf], ⟨⟨⟨⟨hs0d, hs1d⟩, heq⟩, hs2or⟩, hpsk⟩⟩⟩
  refine ⟨by rw [← (boxcascade_statePredicates_refines_spec _).2.1]; exact hinit,
          by rw [← (boxcascade_statePredicates_refines_spec _).2.1]; exact hfail st errCode hval,
          by rw [← (boxcascade_statePredicates_refines_spec _).2.1]; exact hs0,
          by rw [← (boxcascade_statePredicates_refines_spec _).2.1]; exact hs1,
          by rw [← (boxcascade_statePredicates_refines_spec _).2.1]; exact hs2,
          by rw [← (boxcascade_statePredicates_refines_spec _).2.1]; exact hsFin, ?_⟩
  intro hdem
  rw [(boxcascade_statePredicates_refines_spec st).2.2] at hdem
  have h := Spec.BoxProtocols.cascade_dem_requires_all_stages (cascadeStateToModel st) hdem
  refine ⟨hdem, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
  exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h.2.2.2.2.1)

#print axioms Spec.Refinement.RootProtocols.boxcascade_stageProgression_preserves_valid

-- =============================================================================
-- 5. CascadeV3 (cascade) <-> Spec.BoxProtocols
-- =============================================================================

def replayToModel (w : Spec.GoModel.CascadeV3.replayWindow) : Spec.BoxProtocols.ReplayWindowModel :=
  { size := w.size.toNat, initialized := w.initialized, highest := w.highest.toNat,
    bitmap := ((getArr w.bitmap 1).toBitVec.zeroExtend 128 <<< 64) |||
              (getArr w.bitmap 0).toBitVec.zeroExtend 128 }

private theorem replay_bitmap_bv_getLsbD (b0 b1 : BitVec 64) (d : Nat) (hd : d < 128) :
    (((b1.zeroExtend 128 <<< 64) ||| b0.zeroExtend 128).getLsbD d) =
      if d < 64 then b0.getLsbD d else b1.getLsbD (d - 64) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h64 : d < 64
  · simp [hd, h64]
  · have hd64 : d - 64 < 64 := by omega
    have hoob : b0.getLsbD d = false := BitVec.getLsbD_ge _ _ (by omega)
    simp [hd, h64, hd64, hoob, show d - 64 < 128 by omega]

private theorem replay_bitmap_getLsbD (w0 w1 : UInt64) (d : Nat) (hd : d < 128) :
    (((w1.toBitVec.zeroExtend 128 <<< 64) ||| w0.toBitVec.zeroExtend 128).getLsbD d) =
      if d < 64 then w0.toBitVec.getLsbD d else w1.toBitVec.getLsbD (d - 64) :=
  replay_bitmap_bv_getLsbD w0.toBitVec w1.toBitVec d hd

private theorem u64_shr_and1_eq_zero (x : UInt64) (d : Nat) (hd : d < 64) :
    ((shrU64 x d &&& 1) == 0) = !(x.toBitVec.getLsbD d) := by
  have hbit : ((shrU64 x d &&& 1).toBitVec).getLsbD 0 = x.toBitVec.getLsbD d := by
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, u64_shr_nat_toBitVec x d hd, BitVec.getLsbD_ushiftRight]
    have h1 : (1 : UInt64).toBitVec.getLsbD 0 = true := by decide
    simp [h1]
  have hhi : ∀ j : Nat, 1 ≤ j → ((shrU64 x d &&& 1).toBitVec).getLsbD j = false := by
    intro j hj
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
    have h0 : (1 : UInt64).toBitVec.getLsbD j = false := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h2 : 2 ≤ 2 ^ j := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hj)
      have hd0 : (1 : UInt64).toBitVec.toNat / 2 ^ j = 0 := Nat.div_eq_of_lt (by change 1 < 2 ^ j; omega)
      rw [hd0]; decide
    rw [h0, Bool.and_false]
  cases hx : x.toBitVec.getLsbD d
  · simp only [Bool.not_false]
    apply beq_iff_eq.mpr
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq
    intro j hj
    cases j with
    | zero => rw [hbit, hx]; decide
    | succ k => rw [hhi (k + 1) (by omega)]; exact BitVec.getLsbD_zero.symm
  · simp only [Bool.not_true]
    apply Bool.eq_false_iff.mpr
    intro heq
    have h0 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD 0) (eq_of_beq heq)
    dsimp only at h0
    rw [hbit, hx] at h0
    exact (by decide : true ≠ (0 : UInt64).toBitVec.getLsbD 0) h0

private theorem bv_one_getLsbD_pos (w k : Nat) (hk : 1 ≤ k) :
    (BitVec.ofNat w 1).getLsbD k = false := by
  rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h2 : 2 ≤ 2 ^ k := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
  have h1 : 1 % 2 ^ w ≤ 1 := Nat.mod_le 1 (2 ^ w)
  have hd0 : 1 % 2 ^ w / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
  rw [hd0]; decide

private theorem cascadev3_replayCheck_aux (u : Spec.GoModel.CascadeV3.replayWindow)
    (counter : UInt64) (husz : u.size.toNat ≤ 128) :
    Spec.GoModel.CascadeV3.replayWindow_check u counter =
      Spec.BoxProtocols.replayCheckModel (replayToModel u) counter.toNat := by
  unfold Spec.GoModel.CascadeV3.replayWindow_check Spec.BoxProtocols.replayCheckModel replayToModel
  have hlt : decide (u.highest < counter) = decide (u.highest.toNat < counter.toNat) := by
    simp [UInt64.lt_iff_toNat_lt]
  rw [hlt]
  by_cases h1 : (!u.initialized || decide (u.highest.toNat < counter.toNat)) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hge : counter.toNat ≤ u.highest.toNat := by
      cases h : decide (u.highest.toNat < counter.toNat)
      · have := of_decide_eq_false h; omega
      · simp [h] at h1
    have hdiff : (u.highest - counter).toNat = u.highest.toNat - counter.toNat := by
      rw [UInt64.toNat_sub]
      have hltU : u.highest.toNat < 2 ^ 64 := u.highest.toBitVec.isLt
      have h1' : (2 ^ 64 - counter.toNat + u.highest.toNat) % 2 ^ 64 =
          (2 ^ 64 + (u.highest.toNat - counter.toNat)) % 2 ^ 64 := by congr 1; omega
      rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hszLe : decide (u.size ≤ u.highest - counter) = decide (u.size.toNat ≤ u.highest.toNat - counter.toNat) := by
      simp [UInt64.le_iff_toNat_le, hdiff]
    rw [hszLe]
    by_cases hold : u.size.toNat ≤ u.highest.toNat - counter.toNat
    · simp [hold]
    · simp only [hold, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hd128 : u.highest.toNat - counter.toNat < 128 := by omega
      rw [replay_bitmap_getLsbD _ _ (u.highest.toNat - counter.toNat) hd128]
      by_cases h64 : u.highest.toNat - counter.toNat < 64
      · have h64u : u.highest - counter < 64 := UInt64.lt_iff_toNat_lt.mpr (by rw [hdiff]; exact h64)
        simp only [h64, h64u, decide_true, ↓reduceIte, hdiff]
        exact u64_shr_and1_eq_zero _ _ h64
      · have h64u : ¬ (u.highest - counter < 64) := fun h => h64 (by have := UInt64.lt_iff_toNat_lt.mp h; rw [hdiff] at this; exact this)
        have hsub64 : (u.highest - counter - 64).toNat = u.highest.toNat - counter.toNat - 64 := by
          rw [UInt64.toNat_sub, hdiff]
          have h64n : (64 : UInt64).toNat = 64 := rfl
          rw [h64n]
          have h1' : (2 ^ 64 - 64 + (u.highest.toNat - counter.toNat)) % 2 ^ 64 =
              (2 ^ 64 + (u.highest.toNat - counter.toNat - 64)) % 2 ^ 64 := by congr 1; omega
          rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp only [h64, h64u, decide_false, Bool.false_eq_true, ↓reduceIte, hsub64]
        exact u64_shr_and1_eq_zero _ _ (by omega)

private theorem cascadev3_replayShiftLeft_aux (w : Spec.GoModel.CascadeV3.replayWindow)
    (hw : w.bitmap.size = 2) (sh : UInt64) :
    let w' := Spec.GoModel.CascadeV3.replayWindow_shiftLeft w sh
    w'.bitmap.size = 2 ∧
    (replayToModel w').bitmap =
      if 128 ≤ sh.toNat then BitVec.ofNat 128 0 else (replayToModel w).bitmap <<< sh.toNat := by
  dsimp only
  unfold Spec.GoModel.CascadeV3.replayWindow_shiftLeft replayToModel
  by_cases h128 : 128 ≤ sh.toNat
  · have h128u : (128 : UInt64) ≤ sh := UInt64.le_iff_toNat_le.mpr h128
    simp only [h128, h128u, decide_true, ↓reduceIte]
    refine ⟨by simp [size_setArr, hw], ?_⟩
    rw [getArr_setArr_same _ 1 _ (by omega) (by rw [size_setArr, hw]; omega),
        getArr_setArr_ne _ 1 0 _ (by omega),
        getArr_setArr_same _ 0 _ (by omega) (by omega)]
    decide
  · have h128u : ¬ ((128 : UInt64) ≤ sh) := fun h => h128 (UInt64.le_iff_toNat_le.mp h)
    simp only [h128, h128u, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h64 : 64 ≤ sh.toNat
    · have h64u : (64 : UInt64) ≤ sh := UInt64.le_iff_toNat_le.mpr h64
      simp only [h64u, decide_true, ↓reduceIte]
      refine ⟨by simp [size_setArr, hw], ?_⟩
      rw [getArr_setArr_ne _ 0 1 _ (by omega),
          getArr_setArr_same _ 1 _ (by omega) (by omega),
          getArr_setArr_same _ 0 _ (by omega) (by rw [size_setArr, hw]; omega)]
      have hsub64 : (sh - 64).toNat = sh.toNat - 64 := by
        rw [UInt64.toNat_sub]; have : (64 : UInt64).toNat = 64 := rfl; rw [this]
        have h1' : (2 ^ 64 - 64 + sh.toNat) % 2 ^ 64 = (2 ^ 64 + (sh.toNat - 64)) % 2 ^ 64 := by congr 1; omega
        rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub64]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [replay_bitmap_getLsbD _ _ i hi, BitVec.getLsbD_shiftLeft]
      by_cases hi64 : i < 64
      · simp [hi, hi64, show i < sh.toNat by omega]
      · simp only [hi, hi64, decide_true, ↓reduceIte]
        by_cases hlt : i < sh.toNat
        · simp only [hlt, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
          unfold shlU64
          simp only [show ¬ (sh.toNat - 64 ≥ 64) by omega, ↓reduceIte, UInt64.toBitVec_shiftLeft]
          change ((getArr w.bitmap 0).toBitVec <<< ((UInt64.ofNat (sh.toNat - 64)).toBitVec % 64#64).toNat).getLsbD (i - 64) = false
          have hm : ((UInt64.ofNat (sh.toNat - 64)).toBitVec % 64#64).toNat = sh.toNat - 64 := by
            rw [BitVec.toNat_umod]; change (UInt64.ofNat (sh.toNat - 64)).toNat % 64 = sh.toNat - 64
            rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hm, BitVec.getLsbD_shiftLeft]
          simp [show i - 64 < sh.toNat - 64 by omega]
        · simp only [hlt, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
          rw [replay_bitmap_getLsbD _ _ (i - sh.toNat) (by omega)]
          simp only [show i - sh.toNat < 64 by omega, ↓reduceIte]
          unfold shlU64
          simp only [show ¬ (sh.toNat - 64 ≥ 64) by omega, ↓reduceIte, UInt64.toBitVec_shiftLeft]
          change ((getArr w.bitmap 0).toBitVec <<< ((UInt64.ofNat (sh.toNat - 64)).toBitVec % 64#64).toNat).getLsbD (i - 64) = _
          have hm : ((UInt64.ofNat (sh.toNat - 64)).toBitVec % 64#64).toNat = sh.toNat - 64 := by
            rw [BitVec.toNat_umod]; change (UInt64.ofNat (sh.toNat - 64)).toNat % 64 = sh.toNat - 64
            rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hm, BitVec.getLsbD_shiftLeft]
          have hge : ¬ (i - 64 < sh.toNat - 64) := by omega
          have hsubEq : i - 64 - (sh.toNat - 64) = i - sh.toNat := by omega
          simp [show i - 64 < 64 by omega, hge, hsubEq]
    · have h64u : ¬ ((64 : UInt64) ≤ sh) := fun h => h64 (UInt64.le_iff_toNat_le.mp h)
      simp only [h64u, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp [size_setArr, hw], ?_⟩
      rw [getArr_setArr_ne _ 0 1 _ (by omega),
          getArr_setArr_same _ 1 _ (by omega) (by omega),
          getArr_setArr_same _ 0 _ (by omega) (by rw [size_setArr, hw]; omega),
          getArr_setArr_ne _ 1 0 _ (by omega)]
      have h64sub : (64 - sh).toNat = 64 - sh.toNat := by
        rw [UInt64.toNat_sub]; have : (64 : UInt64).toNat = 64 := rfl; rw [this]
        have h1' : (2 ^ 64 - sh.toNat + 64) % 2 ^ 64 = (2 ^ 64 + (64 - sh.toNat)) % 2 ^ 64 := by congr 1; omega
        rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [h64sub]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [replay_bitmap_getLsbD _ _ i hi, BitVec.getLsbD_shiftLeft]
      have hm1 : ((UInt64.ofNat sh.toNat).toBitVec % 64#64).toNat = sh.toNat := by
        rw [BitVec.toNat_umod]; change (UInt64.ofNat sh.toNat).toNat % 64 = sh.toNat
        rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases hi64 : i < 64
      · simp only [hi64, hi, decide_true, ↓reduceIte]
        unfold shlU64
        simp only [show ¬ (sh.toNat ≥ 64) by omega, ↓reduceIte, UInt64.toBitVec_shiftLeft]
        change ((getArr w.bitmap 0).toBitVec <<< ((UInt64.ofNat sh.toNat).toBitVec % 64#64).toNat).getLsbD i = _
        rw [hm1, BitVec.getLsbD_shiftLeft]
        by_cases hlt : i < sh.toNat
        · simp [hi64, hlt]
        · simp only [hi64, hlt, decide_true, decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
          rw [replay_bitmap_getLsbD _ _ (i - sh.toNat) (by omega)]
          simp [show i - sh.toNat < 64 by omega]
      · simp only [hi64, hi, decide_true, ↓reduceIte, show ¬ (i < sh.toNat) by omega,
          decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
        rw [replay_bitmap_getLsbD _ _ (i - sh.toNat) (by omega)]
        rw [UInt64.toBitVec_or, BitVec.getLsbD_or]
        unfold shlU64
        simp only [show ¬ (sh.toNat ≥ 64) by omega, ↓reduceIte, UInt64.toBitVec_shiftLeft]
        change (((getArr w.bitmap 1).toBitVec <<< ((UInt64.ofNat sh.toNat).toBitVec % 64#64).toNat).getLsbD (i - 64) || _) = _
        rw [hm1, BitVec.getLsbD_shiftLeft]
        by_cases hsh0 : sh.toNat = 0
        · unfold shrU64
          simp only [hsh0, show 64 - 0 ≥ 64 by omega, ↓reduceIte, Nat.sub_zero,
            show ¬ (i < 64) by omega, show ¬ (i - 64 < 0) by omega, decide_false, Bool.not_false,
            show i - 64 < 64 by omega, decide_true, Bool.and_true, Bool.true_and]
          have hz : (0 : UInt64).toBitVec.getLsbD (i - 64) = false := by simp
          rw [hz, Bool.or_false]
        · have h0 : (64 - sh.toNat) < 64 := by omega
          rw [u64_shr_nat_toBitVec _ (64 - sh.toNat) h0, BitVec.getLsbD_ushiftRight]
          by_cases hcross : i - sh.toNat < 64
          · have hlt2 : i - 64 < sh.toNat := by omega
            have hadd : 64 - sh.toNat + (i - 64) = i - sh.toNat := by omega
            simp [hcross, hlt2, hadd]
          · have hge2 : ¬ (i - 64 < sh.toNat) := by omega
            have hgt64 : ¬ (64 - sh.toNat + (i - 64) < 64) := by omega
            have hoob : (getArr w.bitmap 0).toBitVec.getLsbD (64 - sh.toNat + (i - 64)) = false :=
              BitVec.getLsbD_ge _ _ (by omega)
            have hsub2 : i - 64 - sh.toNat = i - sh.toNat - 64 := by omega
            simp [hcross, hge2, hoob, hsub2, show i - 64 < 64 by omega]

private theorem replay_setBitLo_bv_eq (b0 b1 : BitVec 64) (d : Nat) (hd : d < 64) :
    ((b1.zeroExtend 128 <<< 64) ||| (b0 ||| (1#64 <<< d)).zeroExtend 128) =
      (((b1.zeroExtend 128 <<< 64) ||| b0.zeroExtend 128) ||| (1#128 <<< d)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [replay_bitmap_bv_getLsbD _ _ i hi]
  conv => rhs; rw [BitVec.getLsbD_or, replay_bitmap_bv_getLsbD _ _ i hi, BitVec.getLsbD_shiftLeft]
  by_cases hi64 : i < 64
  · simp only [hi64, hi, decide_true, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < d
    · simp [hi64, hlt]
    · by_cases heq : i = d
      · subst heq; simp [hi64]
      · simp [hi64, hlt, bv_one_getLsbD_pos 64 (i - d) (by omega),
              bv_one_getLsbD_pos 128 (i - d) (by omega)]
  · simp only [hi64, hi, decide_true, ↓reduceIte, show ¬ (i < d) by omega,
      decide_false, Bool.not_false, Bool.and_true, Bool.true_and]
    rw [bv_one_getLsbD_pos 128 (i - d) (by omega), Bool.or_false]

private theorem replay_setBitHi_bv_eq (b0 b1 : BitVec 64) (d : Nat) (hd1 : 64 ≤ d) (hd2 : d < 128) :
    (((b1 ||| (1#64 <<< (d - 64))).zeroExtend 128 <<< 64) ||| b0.zeroExtend 128) =
      (((b1.zeroExtend 128 <<< 64) ||| b0.zeroExtend 128) ||| (1#128 <<< d)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [replay_bitmap_bv_getLsbD _ _ i hi]
  conv => rhs; rw [BitVec.getLsbD_or, replay_bitmap_bv_getLsbD _ _ i hi, BitVec.getLsbD_shiftLeft]
  by_cases hi64 : i < 64
  · simp [hi64, hi, show i < d by omega]
  · simp only [hi64, hi, decide_true, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < d
    · simp [show i - 64 < 64 by omega, show i - 64 < d - 64 by omega, hlt]
    · by_cases heq : i = d
      · subst heq; simp [show i - 64 < 64 by omega]
      · have hsubEq : i - 64 - (d - 64) = i - d := by omega
        simp [show i - 64 < 64 by omega, show ¬ (i - 64 < d - 64) by omega,
              hlt, hsubEq, bv_one_getLsbD_pos 64 (i - d) (by omega),
              bv_one_getLsbD_pos 128 (i - d) (by omega)]

private theorem cascadev3_replayMark_aux (w : Spec.GoModel.CascadeV3.replayWindow)
    (hw : w.bitmap.size = 2) (hsz : 1 ≤ w.size.toNat ∧ w.size.toNat ≤ 128)
    (counter : UInt64) :
    (Spec.GoModel.CascadeV3.replayWindow_mark w counter).bitmap.size = 2 ∧
    (Spec.GoModel.CascadeV3.replayWindow_mark w counter).size = w.size ∧
    replayToModel (Spec.GoModel.CascadeV3.replayWindow_mark w counter) =
      Spec.BoxProtocols.replayMarkModel (replayToModel w) counter.toNat := by
  unfold Spec.GoModel.CascadeV3.replayWindow_mark Spec.BoxProtocols.replayMarkModel
  by_cases hInit : w.initialized = true
  · simp only [hInit, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hInitM : (replayToModel w).initialized = true := hInit
    have hHighM : (replayToModel w).highest = w.highest.toNat := rfl
    have hSzM : (replayToModel w).size = w.size.toNat := rfl
    simp only [hInitM, hHighM, hSzM, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hGt : w.highest.toNat < counter.toNat
    · have hGtu : w.highest < counter := UInt64.lt_iff_toNat_lt.mpr hGt
      simp only [hGt, hGtu, decide_true, ↓reduceIte]
      have hdiff : (counter - w.highest).toNat = counter.toNat - w.highest.toNat := by
        rw [UInt64.toNat_sub]
        have hltC : counter.toNat < 2 ^ 64 := counter.toBitVec.isLt
        have h1' : (2 ^ 64 - w.highest.toNat + counter.toNat) % 2 ^ 64 =
            (2 ^ 64 + (counter.toNat - w.highest.toNat)) % 2 ^ 64 := by congr 1; omega
        rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rcases cascadev3_replayShiftLeft_aux w hw (counter - w.highest) with ⟨hshSz, hshBv⟩
      have hwsSz : (Spec.GoModel.CascadeV3.replayWindow_shiftLeft w (counter - w.highest)).size = w.size := by
        unfold Spec.GoModel.CascadeV3.replayWindow_shiftLeft
        split
        · rfl
        · split <;> rfl
      have hwsInit : (Spec.GoModel.CascadeV3.replayWindow_shiftLeft w (counter - w.highest)).initialized = true := by
        unfold Spec.GoModel.CascadeV3.replayWindow_shiftLeft
        split
        · exact hInit
        · split <;> exact hInit
      generalize Spec.GoModel.CascadeV3.replayWindow_shiftLeft w (counter - w.highest) = ws at hshSz hshBv hwsSz hwsInit ⊢
      refine ⟨by rw [size_setArr, hshSz], hwsSz, ?_⟩
      unfold replayToModel; dsimp only
      rw [hwsSz, hwsInit]
      refine congrArg (fun bm => ({ size := w.size.toNat, initialized := true, highest := counter.toNat, bitmap := bm } : Spec.BoxProtocols.ReplayWindowModel)) ?_
      rw [getArr_setArr_ne _ 0 1 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by rw [hshSz]; omega),
          UInt64.toBitVec_or]
      rw [hdiff] at hshBv
      have hlo0 := replay_setBitLo_bv_eq (getArr ws.bitmap 0).toBitVec (getArr ws.bitmap 1).toBitVec 0 (by omega)
      simp only [BitVec.shiftLeft_zero] at hlo0
      change (((getArr ws.bitmap 1).toBitVec.zeroExtend 128 <<< 64) |||
              ((getArr ws.bitmap 0).toBitVec ||| 1#64).zeroExtend 128) = _
      rw [hlo0]; unfold replayToModel at hshBv; exact congrArg (· ||| 1#128) hshBv
    · have hGtu : ¬ (w.highest < counter) := fun h => hGt (UInt64.lt_iff_toNat_lt.mp h)
      simp only [hGt, hGtu, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hdiff : (w.highest - counter).toNat = w.highest.toNat - counter.toNat := by
        rw [UInt64.toNat_sub]
        have hltH : w.highest.toNat < 2 ^ 64 := w.highest.toBitVec.isLt
        have h1' : (2 ^ 64 - counter.toNat + w.highest.toNat) % 2 ^ 64 =
            (2 ^ 64 + (w.highest.toNat - counter.toNat)) % 2 ^ 64 := by congr 1; omega
        rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      by_cases hOld : w.size.toNat ≤ w.highest.toNat - counter.toNat
      · have hOldu : w.size ≤ w.highest - counter := UInt64.le_iff_toNat_le.mpr (by rw [hdiff]; exact hOld)
        simp only [hOld, hOldu, decide_true, ↓reduceIte]
        exact ⟨hw, trivial, trivial⟩
      · have hOldu : ¬ (w.size ≤ w.highest - counter) := fun h => hOld (by have := UInt64.le_iff_toNat_le.mp h; rw [hdiff] at this; exact this)
        simp only [hOld, hOldu, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h64 : w.highest.toNat - counter.toNat < 64
        · have h64u : w.highest - counter < 64 := UInt64.lt_iff_toNat_lt.mpr (by rw [hdiff]; exact h64)
          simp only [h64u, decide_true, ↓reduceIte]
          refine ⟨by rw [size_setArr, hw], trivial, ?_⟩
          unfold replayToModel; dsimp only
          refine congrArg (fun bm => ({ size := w.size.toNat, initialized := true, highest := w.highest.toNat, bitmap := bm } : Spec.BoxProtocols.ReplayWindowModel)) ?_
          rw [getArr_setArr_ne _ 0 1 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega),
              hdiff, UInt64.toBitVec_or, u64_shl_nat_toBitVec 1 _ h64]
          exact replay_setBitLo_bv_eq (getArr w.bitmap 0).toBitVec (getArr w.bitmap 1).toBitVec _ h64
        · have h64u : ¬ (w.highest - counter < 64) := fun h => h64 (by have := UInt64.lt_iff_toNat_lt.mp h; rw [hdiff] at this; exact this)
          simp only [h64u, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by rw [size_setArr, hw], trivial, ?_⟩
          unfold replayToModel; dsimp only
          refine congrArg (fun bm => ({ size := w.size.toNat, initialized := true, highest := w.highest.toNat, bitmap := bm } : Spec.BoxProtocols.ReplayWindowModel)) ?_
          rw [getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_same _ 1 _ (by omega) (by omega),
              UInt64.toBitVec_or]
          have hsub64 : (w.highest - counter - 64).toNat = w.highest.toNat - counter.toNat - 64 := by
            rw [UInt64.toNat_sub, hdiff]; have : (64 : UInt64).toNat = 64 := rfl; rw [this]
            have h1' : (2 ^ 64 - 64 + (w.highest.toNat - counter.toNat)) % 2 ^ 64 =
                (2 ^ 64 + (w.highest.toNat - counter.toNat - 64)) % 2 ^ 64 := by congr 1; omega
            rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hsub64, u64_shl_nat_toBitVec 1 _ (by omega)]
          exact replay_setBitHi_bv_eq (getArr w.bitmap 0).toBitVec (getArr w.bitmap 1).toBitVec _ (by omega) (by omega)
  · have hF : w.initialized = false := by cases hw0 : w.initialized <;> simp_all
    have hFM : (replayToModel w).initialized = false := hF
    simp only [hF, hFM, Bool.not_false, ↓reduceIte]
    refine ⟨by simp [size_setArr, hw], trivial, ?_⟩
    unfold replayToModel; dsimp only
    refine congrArg (fun bm => ({ size := w.size.toNat, initialized := true, highest := counter.toNat, bitmap := bm } : Spec.BoxProtocols.ReplayWindowModel)) ?_
    rw [getArr_setArr_same _ 1 _ (by omega) (by rw [size_setArr, hw]; omega),
        getArr_setArr_ne _ 1 0 _ (by omega),
        getArr_setArr_same _ 0 _ (by omega) (by omega)]
    decide

-- Theorem 5.1: CascadeV3 replayWindow (new, check, shiftLeft, mark) universally refines
-- Spec.BoxProtocols.ReplayWindowModel, including duplicate rejection and highest monotonicity.
theorem cascadev3_replayWindow_refines_spec (w : Spec.GoModel.CascadeV3.replayWindow)
    (hw : w.bitmap.size = 2) (hsz : 1 ≤ w.size.toNat ∧ w.size.toNat ≤ 128)
    (sz counter : UInt64) :
    replayToModel (Spec.GoModel.CascadeV3.newReplayWindow sz) = Spec.BoxProtocols.replayNewModel sz.toNat ∧
    Spec.GoModel.CascadeV3.replayWindow_check w counter =
      Spec.BoxProtocols.replayCheckModel (replayToModel w) counter.toNat ∧
    replayToModel (Spec.GoModel.CascadeV3.replayWindow_mark w counter) =
      Spec.BoxProtocols.replayMarkModel (replayToModel w) counter.toNat ∧
    (Spec.GoModel.CascadeV3.replayWindow_check w counter = true →
      Spec.GoModel.CascadeV3.replayWindow_check (Spec.GoModel.CascadeV3.replayWindow_mark w counter) counter = false) := by
  have hnew : replayToModel (Spec.GoModel.CascadeV3.newReplayWindow sz) =
      Spec.BoxProtocols.replayNewModel sz.toNat := by
    unfold Spec.GoModel.CascadeV3.newReplayWindow Spec.BoxProtocols.replayNewModel replayToModel
    have h0 : (sz == 0) = (sz.toNat == 0) := by
      cases h : (sz == 0)
      · have hne : sz.toNat ≠ 0 := fun h0 => by
          have : sz = 0 := UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h0); subst this; cases h
        simp [hne]
      · have := eq_of_beq h; subst this; rfl
    have h128 : decide ((128 : UInt64) < sz) = decide (128 < sz.toNat) := by
      simp [UInt64.lt_iff_toNat_lt]
    rw [h0, h128]
    by_cases hcond : ((sz.toNat == 0) || decide (128 < sz.toNat)) = true
    · simp only [hcond, ↓reduceIte]; decide
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; congr 1
  have hmark := cascadev3_replayMark_aux w hw hsz counter
  refine ⟨hnew, cascadev3_replayCheck_aux w counter hsz.2, hmark.2.2, ?_⟩
  intro hacc
  rw [cascadev3_replayCheck_aux (Spec.GoModel.CascadeV3.replayWindow_mark w counter) counter (by rw [hmark.2.1]; exact hsz.2),
      hmark.2.2]
  rw [cascadev3_replayCheck_aux w counter hsz.2] at hacc
  exact Spec.BoxProtocols.replayMarkModel_rejects_duplicate (replayToModel w) counter.toNat hsz hacc

#print axioms Spec.Refinement.RootProtocols.cascadev3_replayWindow_refines_spec

-- Theorem 5.2: CascadeV3 handshake state machine refines Spec.BoxProtocols.pqsValidFlightBound
-- and preserves validHandshakeCore across init, flight transitions, Block3A gate, and split.
theorem cascadev3_handshake_refines_spec (pattern : UInt8) (initiator cryptoOK : Bool)
    (st : Spec.GoModel.CascadeV3.pqsHandshakeState)
    (hval : Spec.GoModel.CascadeV3.validHandshakeCore st = true) :
    Spec.GoModel.CascadeV3.validFlightBound st.Pattern st.Flight =
      Spec.BoxProtocols.pqsValidFlightBound st.Pattern.toNat st.Flight.toNat ∧
    ((pattern = 1 ∨ pattern = 2) →
      Spec.GoModel.CascadeV3.validHandshakeCore (Spec.GoModel.CascadeV3.initHandshakeCore pattern initiator).Next = true) ∧
    Spec.GoModel.CascadeV3.validHandshakeCore (Spec.GoModel.CascadeV3.stepHandshakeWriteCore st cryptoOK).Next = true ∧
    Spec.GoModel.CascadeV3.validHandshakeCore (Spec.GoModel.CascadeV3.stepHandshakeReadF1Core st cryptoOK).Next = true ∧
    Spec.GoModel.CascadeV3.validHandshakeCore (Spec.GoModel.CascadeV3.stepHandshakeXXF3ACore st cryptoOK).Next = true ∧
    Spec.GoModel.CascadeV3.validHandshakeCore (Spec.GoModel.CascadeV3.stepHandshakeXXF3BCore st cryptoOK).Next = true ∧
    Spec.GoModel.CascadeV3.validHandshakeCore (Spec.GoModel.CascadeV3.stepHandshakeXXF4Core st cryptoOK).Next = true ∧
    Spec.GoModel.CascadeV3.validHandshakeCore (Spec.GoModel.CascadeV3.stepHandshakeSplitCore st).1.Next = true ∧
    (Spec.GoModel.CascadeV3.canDecapsXXStaticCore st = true → st.Block3AAuthed = true ∧ st.Flight = 2) := by
  have hbequ : ∀ a b : UInt8, (a == b) = (a.toNat == b.toNat) := fun a b => by
    cases h : (a == b)
    · have hne : a.toNat ≠ b.toNat := fun heq => by
        have h1 : a = b := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq heq)
        rw [h1, beq_self_eq_true] at h; cases h
      simp [hne]
    · have h1 := eq_of_beq h; rw [h1]; simp
  have hfb : Spec.GoModel.CascadeV3.validFlightBound st.Pattern st.Flight =
      Spec.BoxProtocols.pqsValidFlightBound st.Pattern.toNat st.Flight.toNat := by
    unfold Spec.GoModel.CascadeV3.validFlightBound Spec.BoxProtocols.pqsValidFlightBound
    rw [hbequ st.Pattern 1, hbequ st.Pattern 2]
    simp [UInt8.le_iff_toNat_le]
  have hfail : ∀ s : Spec.GoModel.CascadeV3.pqsHandshakeState,
      Spec.GoModel.CascadeV3.validHandshakeCore s = true →
      Spec.GoModel.CascadeV3.validHandshakeCore (Spec.GoModel.CascadeV3.failHandshakeCore s).Next = true := by
    intro s hs
    unfold Spec.GoModel.CascadeV3.failHandshakeCore
    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold Spec.GoModel.CascadeV3.validHandshakeCore
      Spec.GoModel.CascadeV3.validHandshakeFlags at hs ⊢
    simp only [Bool.and_eq_true] at hs ⊢
    exact ⟨hs.1, ⟨⟨⟨by simp, by simp⟩, by simp⟩, hs.2.2⟩⟩
  refine ⟨hfb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp; rcases hp with h | h <;> subst h <;> cases initiator <;> decide
  · unfold Spec.GoModel.CascadeV3.stepHandshakeWriteCore
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : Spec.GoModel.CascadeV3.isHandshakeTerminal st = true
    · simp [ht, hval]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : Spec.GoModel.CascadeV3.isExpectedFlightDirection st.Pattern st.Initiator st.Flight true = true
      · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases cryptoOK
        · exact hfail st hval
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hnf : st.Failed = false := by
            unfold Spec.GoModel.CascadeV3.isHandshakeTerminal at ht; cases h : st.Failed <;> simp_all
          have hns : st.SplitDone = false := by
            unfold Spec.GoModel.CascadeV3.isHandshakeTerminal at ht; cases h : st.SplitDone <;> simp_all
          have hnfin : st.Finished = false := by
            unfold Spec.GoModel.CascadeV3.isHandshakeTerminal at ht; cases h : st.Finished <;> simp_all
          unfold Spec.GoModel.CascadeV3.isExpectedFlightDirection Spec.GoModel.CascadeV3.isExpectedIKDirection
            Spec.GoModel.CascadeV3.isExpectedXXDirection at hd
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hd
          rcases hd with ⟨hp, hdir⟩ | ⟨hp, hdir⟩
          · rcases hdir with ⟨hf0, _⟩ | ⟨hf1, _⟩
            · simp only [hp, hf0, show Spec.GoModel.CascadeV3.isFinalFlight 2 (0 + 1) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validFlightBound
                Spec.GoModel.CascadeV3.validHandshakeFlags Spec.GoModel.CascadeV3.validBlock3AFlags
                Spec.GoModel.CascadeV3.isFinalFlight at hval ⊢
              simp only [hp, hf0, hnf, hnfin, hns, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
              refine ⟨⟨Or.inr trivial, Or.inr ⟨trivial, by decide⟩⟩, ⟨⟨⟨Or.inl rfl, Or.inl rfl⟩, Or.inl rfl⟩, ⟨hval.2.2.1, ?_⟩⟩⟩
              rcases hval.2.2.2 with h | h
              · exact Or.inl h
              · cases h.1.1
            · simp only [hp, hf1, show Spec.GoModel.CascadeV3.isFinalFlight 2 (1 + 1) = true by decide, ↓reduceIte]
              unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validFlightBound
                Spec.GoModel.CascadeV3.validHandshakeFlags Spec.GoModel.CascadeV3.validBlock3AFlags
                Spec.GoModel.CascadeV3.isFinalFlight at hval ⊢
              simp only [hp, hf1, hnf, hnfin, hns, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
              refine ⟨⟨Or.inr trivial, Or.inr ⟨trivial, by decide⟩⟩, ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr ⟨trivial, rfl⟩)⟩, Or.inl rfl⟩, ⟨hval.2.2.1, ?_⟩⟩⟩
              rcases hval.2.2.2 with h | h
              · exact Or.inl h
              · cases h.1.1
          · rcases hdir with ⟨hf | hf, _⟩ | ⟨hf | hf, _⟩
            · simp only [hp, hf, show Spec.GoModel.CascadeV3.isFinalFlight 1 (0 + 1) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validFlightBound
                Spec.GoModel.CascadeV3.validHandshakeFlags Spec.GoModel.CascadeV3.validBlock3AFlags
                Spec.GoModel.CascadeV3.isFinalFlight at hval ⊢
              simp only [hp, hf, hnf, hnfin, hns, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
              refine ⟨⟨Or.inl trivial, Or.inl ⟨trivial, by decide⟩⟩, ⟨⟨⟨Or.inl rfl, Or.inl rfl⟩, Or.inl rfl⟩, ⟨hval.2.2.1, ?_⟩⟩⟩
              rcases hval.2.2.2 with h | h
              · exact Or.inl h
              · exact absurd h.2 (by decide)
            · simp only [hp, hf, show Spec.GoModel.CascadeV3.isFinalFlight 1 (2 + 1) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validFlightBound
                Spec.GoModel.CascadeV3.validHandshakeFlags Spec.GoModel.CascadeV3.validBlock3AFlags
                Spec.GoModel.CascadeV3.isFinalFlight at hval ⊢
              simp only [hp, hf, hnf, hnfin, hns, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
              refine ⟨⟨Or.inl trivial, Or.inl ⟨trivial, by decide⟩⟩, ⟨⟨⟨Or.inl rfl, Or.inl rfl⟩, Or.inl rfl⟩, ⟨hval.2.2.1, ?_⟩⟩⟩
              rcases hval.2.2.2 with h | h
              · exact Or.inl h
              · exact Or.inr ⟨h.1, by decide⟩
            · simp only [hp, hf, show Spec.GoModel.CascadeV3.isFinalFlight 1 (1 + 1) = false by decide,
                Bool.false_eq_true, ↓reduceIte]
              unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validFlightBound
                Spec.GoModel.CascadeV3.validHandshakeFlags Spec.GoModel.CascadeV3.validBlock3AFlags
                Spec.GoModel.CascadeV3.isFinalFlight at hval ⊢
              simp only [hp, hf, hnf, hnfin, hns, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
              refine ⟨⟨Or.inl trivial, Or.inl ⟨trivial, by decide⟩⟩, ⟨⟨⟨Or.inl rfl, Or.inl rfl⟩, Or.inl rfl⟩, ⟨hval.2.2.1, ?_⟩⟩⟩
              rcases hval.2.2.2 with h | h
              · exact Or.inl h
              · exact absurd h.2 (by decide)
            · simp only [hp, hf, show Spec.GoModel.CascadeV3.isFinalFlight 1 (3 + 1) = true by decide, ↓reduceIte]
              unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validFlightBound
                Spec.GoModel.CascadeV3.validHandshakeFlags Spec.GoModel.CascadeV3.validBlock3AFlags
                Spec.GoModel.CascadeV3.isFinalFlight at hval ⊢
              simp only [hp, hf, hnf, hnfin, hns, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
              refine ⟨⟨Or.inl trivial, Or.inl ⟨trivial, by decide⟩⟩, ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩, Or.inl rfl⟩, ⟨hval.2.2.1, ?_⟩⟩⟩
              rcases hval.2.2.2 with h | h
              · exact Or.inl h
              · exact Or.inr ⟨h.1, by decide⟩
      · simp [hd, hval]
  · unfold Spec.GoModel.CascadeV3.stepHandshakeReadF1Core
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : Spec.GoModel.CascadeV3.isHandshakeTerminal st = true
    · simp [ht, hval]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : (st.Initiator || st.Flight != 0) = true
      · simp [hd, hval]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        cases cryptoOK
        · exact hval
        · have hf0 : st.Flight = 0 := by
            cases h : (st.Flight == 0)
            · simp [bne, h] at hd
            · exact eq_of_beq h
          unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validFlightBound
            Spec.GoModel.CascadeV3.validHandshakeFlags Spec.GoModel.CascadeV3.validBlock3AFlags at hval ⊢
          simp only [hf0, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval ⊢
          have hfin : st.Finished = false := by
            unfold Spec.GoModel.CascadeV3.isHandshakeTerminal at ht; cases h : st.Finished <;> simp_all
          have hfb1 : (st.Pattern = 1 ∧ (1 : UInt8) ≤ 4) ∨ (st.Pattern = 2 ∧ (1 : UInt8) ≤ 2) := by
            rcases hval.1.1 with hp | hp
            · exact Or.inl ⟨hp, by decide⟩
            · exact Or.inr ⟨hp, by decide⟩
          exact ⟨⟨hval.1.1, hfb1⟩,
            ⟨⟨⟨hval.2.1.1.1, Or.inl (by simp [hfin])⟩, hval.2.1.2⟩,
             ⟨hval.2.2.1, by rcases hval.2.2.2 with h | h; exact Or.inl h; exfalso; exact (by decide : ¬ ((2 : UInt8) ≤ 0)) h.2⟩⟩⟩
  · unfold Spec.GoModel.CascadeV3.stepHandshakeXXF3ACore
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : (Spec.GoModel.CascadeV3.isHandshakeTerminal st || st.Block3AAuthed) = true
    · simp [ht, hval]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : (st.Pattern != 1 || st.Initiator || st.Flight != 2) = true
      · simp [hd, hval]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        have hp1 : st.Pattern = 1 := by
          cases h : (st.Pattern == 1)
          · simp [bne, h] at hd
          · exact eq_of_beq h
        have hni : st.Initiator = false := by cases h : st.Initiator <;> simp_all
        have hf2 : st.Flight = 2 := by
          cases h : (st.Flight == 2)
          · simp [bne, h] at hd
          · exact eq_of_beq h
        cases cryptoOK
        · simp only [Bool.not_false, ↓reduceIte]
          by_cases h3 : (3 : UInt8) ≤ st.Block3AFailures + 1
          · simp only [h3, decide_true, ↓reduceIte]
            apply hfail
            unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validHandshakeFlags
              Spec.GoModel.CascadeV3.validBlock3AFlags at hval ⊢
            simp only [Bool.and_eq_true] at hval ⊢
            exact ⟨hval.1, ⟨hval.2.1, ⟨rfl, hval.2.2.2⟩⟩⟩
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
            unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validHandshakeFlags
              Spec.GoModel.CascadeV3.validBlock3AFlags at hval ⊢
            simp only [Bool.and_eq_true] at hval ⊢
            have hle3 : st.Block3AFailures + 1 ≤ 3 := by
              have h3n : (3 : UInt8).toNat = 3 := rfl
              have hcur : st.Block3AFailures.toNat ≤ 3 := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hval.2.2.1)
              have hnot : ¬ (3 ≤ (st.Block3AFailures + 1).toNat) := fun h => h3 (UInt8.le_iff_toNat_le.mpr (by rw [h3n]; exact h))
              exact UInt8.le_iff_toNat_le.mpr (by rw [h3n]; omega)
            exact ⟨hval.1, ⟨hval.2.1, ⟨decide_eq_true hle3, hval.2.2.2⟩⟩⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validHandshakeFlags
            Spec.GoModel.CascadeV3.validBlock3AFlags at hval ⊢
          simp only [Bool.and_eq_true] at hval ⊢
          exact ⟨hval.1, ⟨hval.2.1, ⟨hval.2.2.1, by simp [hp1, hni, hf2]⟩⟩⟩
  · unfold Spec.GoModel.CascadeV3.stepHandshakeXXF3BCore
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : Spec.GoModel.CascadeV3.canDecapsXXStaticCore st = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases cryptoOK
      · exact hfail st hval
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        unfold Spec.GoModel.CascadeV3.canDecapsXXStaticCore Spec.GoModel.CascadeV3.isHandshakeTerminal at hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_iff_eq] at hc
        unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validFlightBound
          Spec.GoModel.CascadeV3.validHandshakeFlags Spec.GoModel.CascadeV3.validBlock3AFlags at hval ⊢
        simp only [hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2.1.1, hc.2.1.2, hc.2.2,
          Bool.and_eq_true] at hval ⊢
        exact ⟨⟨by decide, rfl⟩, ⟨⟨⟨by decide, by decide⟩, by decide⟩, ⟨hval.2.2.1, rfl⟩⟩⟩
    · simp [hc, hval]
  · unfold Spec.GoModel.CascadeV3.stepHandshakeXXF4Core
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : Spec.GoModel.CascadeV3.isHandshakeTerminal st = true
    · simp [ht, hval]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : (st.Pattern != 1 || !st.Initiator || st.Flight != 3) = true
      · simp [hd, hval]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        cases cryptoOK
        · exact hfail st hval
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hp1 : st.Pattern = 1 := by
            cases h : (st.Pattern == 1)
            · simp [bne, h] at hd
            · exact eq_of_beq h
          have hi : st.Initiator = true := by cases h : st.Initiator <;> simp_all
          have hnf : st.Failed = false := by
            unfold Spec.GoModel.CascadeV3.isHandshakeTerminal at ht; cases h : st.Failed <;> simp_all
          have hns : st.SplitDone = false := by
            unfold Spec.GoModel.CascadeV3.isHandshakeTerminal at ht; cases h : st.SplitDone <;> simp_all
          unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validFlightBound
            Spec.GoModel.CascadeV3.validHandshakeFlags Spec.GoModel.CascadeV3.validBlock3AFlags
            Spec.GoModel.CascadeV3.isFinalFlight at hval ⊢
          simp only [hp1, hi, hnf, hns, Bool.and_eq_true, Bool.or_eq_true] at hval ⊢
          exact ⟨⟨by decide, Or.inl ⟨rfl, rfl⟩⟩, ⟨⟨⟨by decide, by decide⟩, by decide⟩,
            ⟨hval.2.2.1, by rcases hval.2.2.2 with h | h; exact Or.inl h; simp at h⟩⟩⟩
  · unfold Spec.GoModel.CascadeV3.stepHandshakeSplitCore
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (st.Failed || st.SplitDone) = true
    · simp [h1, hval]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : st.Finished = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        unfold Spec.GoModel.CascadeV3.validHandshakeCore Spec.GoModel.CascadeV3.validHandshakeFlags at hval ⊢
        simp only [h2, Bool.and_eq_true] at hval ⊢
        exact ⟨hval.1, ⟨⟨hval.2.1.1, by decide⟩, hval.2.2⟩⟩
      · simp [h2, hval]
  · intro hc
    unfold Spec.GoModel.CascadeV3.canDecapsXXStaticCore at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1.2, hc.1.1.2⟩

#print axioms Spec.Refinement.RootProtocols.cascadev3_handshake_refines_spec

-- Theorem 5.3: CascadeV3 session mode exclusivity, epoch slot invariants, ratchet epoch
-- monotonicity, and datagram/stream sequence monotonicity refine Spec.BoxProtocols.
theorem cascadev3_session_ratchet_and_stream_refines_spec
    (st : Spec.GoModel.CascadeV3.pqsSessionCoreState)
    (hSlots : Spec.GoModel.CascadeV3.validSessionEpochSlotsCore st = true)
    (hMode : Spec.GoModel.CascadeV3.validSessionModeCore st = true)
    (isWriter aeadOK confirmOK : Bool) (ratchetID newEpoch : UInt32) (rwSz : UInt64)
    (sst : Spec.GoModel.CascadeV3.pqsStreamCoreState) (ft : UInt8)
    (hsstInv : sst.CurSeg.toNat = sst.NextSeq.toNat / 262144) :
    Spec.GoModel.CascadeV3.validSessionEpochSlotsCore st =
      Spec.BoxProtocols.pqsEpochSlotsValid st.HasPrevEpoch st.HasPendingRecvEpoch ∧
    Spec.GoModel.CascadeV3.validSessionModeCore st =
      Spec.BoxProtocols.pqsModeSlotsValid st.Mode.toNat st.HasStreamWriter st.HasStreamReader ∧
    Spec.GoModel.CascadeV3.validSessionModeCore (Spec.GoModel.CascadeV3.stepAcquireDatagramModeCore st).Next = true ∧
    Spec.GoModel.CascadeV3.validSessionModeCore (Spec.GoModel.CascadeV3.stepAcquireStreamRoleCore st isWriter).Next = true ∧
    Spec.GoModel.CascadeV3.validSessionEpochSlotsCore (Spec.GoModel.CascadeV3.stepKEMRatchetRespSendCore st ratchetID).Next = true ∧
    Spec.GoModel.CascadeV3.validSessionEpochSlotsCore (Spec.GoModel.CascadeV3.stepKEMRatchetRespRecvCore st ratchetID newEpoch confirmOK).Next = true ∧
    Spec.GoModel.CascadeV3.validSessionEpochSlotsCore (Spec.GoModel.CascadeV3.stepDatagramPromotePendingCore st rwSz).Next = true ∧
    ((Spec.GoModel.CascadeV3.stepDatagramSealCore st aeadOK).Accepted = true →
      (Spec.GoModel.CascadeV3.stepDatagramSealCore st aeadOK).Next.SendSeq.toNat = st.SendSeq.toNat + 1) ∧
    ((Spec.GoModel.CascadeV3.stepStreamSendFrameCore sst ft aeadOK).Accepted = true →
      (Spec.GoModel.CascadeV3.stepStreamSendFrameCore sst ft aeadOK).NoOp = false →
      ft ≠ 6 →
      sst.CurSeg.toNat ≤ (Spec.GoModel.CascadeV3.stepStreamSendFrameCore sst ft aeadOK).Next.CurSeg.toNat) := by
  have hmEq : Spec.GoModel.CascadeV3.validSessionModeCore st =
      Spec.BoxProtocols.pqsModeSlotsValid st.Mode.toNat st.HasStreamWriter st.HasStreamReader := by
    unfold Spec.GoModel.CascadeV3.validSessionModeCore Spec.BoxProtocols.pqsModeSlotsValid
    have hbeq : ∀ c : UInt8, (st.Mode == c) = (st.Mode.toNat == c.toNat) := fun c => by
      cases h : (st.Mode == c)
      · have hne : st.Mode.toNat ≠ c.toNat := fun heq => by
          have h1 : st.Mode = c := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq heq)
          rw [h1, beq_self_eq_true] at h; cases h
        simp [hne]
      · have h1 := eq_of_beq h; rw [h1]; simp
    rw [hbeq 0, hbeq 1, hbeq 2]; rfl
  refine ⟨by unfold Spec.GoModel.CascadeV3.validSessionEpochSlotsCore Spec.BoxProtocols.pqsEpochSlotsValid; rfl,
          hmEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Spec.GoModel.CascadeV3.stepAcquireDatagramModeCore, hMode, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hf : st.Failed = true
    · simp [hf, hMode]
    · by_cases hm2 : (st.Mode == 2) = true
      · simp [hf, hm2, hMode]
      · simp only [hf, hm2, Bool.false_eq_true, ↓reduceIte]
        unfold Spec.GoModel.CascadeV3.validSessionModeCore at hMode ⊢
        simp only [hm2, Bool.false_and, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true] at hMode ⊢
        rcases hMode with ⟨⟨_, hnw⟩, hnr⟩ | ⟨⟨_, hnw⟩, hnr⟩
        · exact Or.inl (Or.inr ⟨⟨rfl, hnw⟩, hnr⟩)
        · exact Or.inl (Or.inr ⟨⟨rfl, hnw⟩, hnr⟩)
  · simp only [Spec.GoModel.CascadeV3.stepAcquireStreamRoleCore, hMode, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hf : st.Failed = true
    · simp [hf, hMode]
    · by_cases hc : (!Spec.GoModel.CascadeV3.canAcquireStreamRoleCore st isWriter) = true
      · simp [hf, hc, hMode]
      · simp only [hf, hc, Bool.false_eq_true, ↓reduceIte]
        unfold Spec.GoModel.CascadeV3.validSessionModeCore
        cases isWriter <;> simp
  · unfold Spec.GoModel.CascadeV3.stepKEMRatchetRespSendCore
    by_cases hf : st.Failed = true
    · simp [hf, hSlots]
    · by_cases hm : (st.Mode != 1) = true
      · simp [hf, hm, hSlots]
      · by_cases hr : (!st.InboundReqActive || st.HasPendingRecvEpoch || (ratchetID != st.InboundRatchetID)) = true
        · simp [hf, hm, hr, hSlots]
        · by_cases ho : (4294967295 : UInt32) ≤ st.CurEpoch
          · simp [hf, hm, hr, ho, hSlots]
          · simp [hf, hm, hr, ho, Spec.GoModel.CascadeV3.validSessionEpochSlotsCore]
  · unfold Spec.GoModel.CascadeV3.stepKEMRatchetRespRecvCore
    by_cases hf : st.Failed = true
    · simp [hf, hSlots]
    · by_cases hm : (st.Mode != 1) = true
      · simp [hf, hm, hSlots]
      · by_cases hr : (!st.OutboundInitActive || st.HasPendingRecvEpoch || decide ((4294967295 : UInt32) ≤ st.CurEpoch)) = true
        · simp [hf, hm, hr, hSlots]
        · by_cases hc : ((ratchetID != st.OutboundRatchetID) || (newEpoch != st.CurEpoch + 1) || !confirmOK) = true
          · simp [hf, hm, hr, hc, hSlots]
          · simp [hf, hm, hr, hc, Spec.GoModel.CascadeV3.validSessionEpochSlotsCore]
  · unfold Spec.GoModel.CascadeV3.stepDatagramPromotePendingCore
    by_cases hf : st.Failed = true
    · simp [hf, hSlots]
    · by_cases hm : (st.Mode != 1) = true
      · simp [hf, hm, hSlots]
      · by_cases hp : st.HasPendingRecvEpoch = true
        · by_cases hrw : (128 : UInt64) < rwSz
          · simp [hf, hm, hp, hrw, hSlots]
          · simp only [hf, hm, hp, hrw, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases st.PendingSwitchSend <;> simp [Spec.GoModel.CascadeV3.validSessionEpochSlotsCore]
        · simp [hf, hm, hp, hSlots]
  · intro hacc
    unfold Spec.GoModel.CascadeV3.stepDatagramSealCore at hacc ⊢
    by_cases hf : st.Failed = true
    · simp [hf] at hacc
    · by_cases hm : (st.Mode != 1) = true
      · simp [hf, hm] at hacc
      · by_cases ho : (decide ((18446744073709551615 : UInt64) ≤ st.SendSeq) || !aeadOK) = true
        · simp [hf, hm, ho] at hacc
        · simp only [hf, hm, ho, Bool.false_eq_true, ↓reduceIte]
          have hlt : st.SendSeq.toNat < 18446744073709551615 := by
            cases h : decide ((18446744073709551615 : UInt64) ≤ st.SendSeq)
            · have := of_decide_eq_false h
              have hnot : ¬ (18446744073709551615 ≤ st.SendSeq.toNat) := fun hl => this (UInt64.le_iff_toNat_le.mpr hl)
              omega
            · simp [h] at ho
          rw [UInt64.toNat_add]
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [h1, Nat.mod_eq_of_lt (by omega)]
  · intro hacc hnoop hne6
    unfold Spec.GoModel.CascadeV3.stepStreamSendFrameCore at hacc hnoop ⊢
    by_cases h1 : (sst.Failed || sst.Closed) = true
    · simp [h1] at hacc
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hacc hnoop ⊢
      by_cases hvalS : (!Spec.GoModel.CascadeV3.validStreamCoreState sst) = true
      · simp [hvalS] at hacc
      simp only [hvalS, Bool.false_eq_true, ↓reduceIte] at hacc hnoop ⊢
      by_cases h2 : Spec.GoModel.CascadeV3.isAllowedStreamFrameCore ft = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc hnoop ⊢
        by_cases h3 : ((ft == 3) && sst.LastWasRekey) = true
        · simp [h3] at hnoop
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hacc hnoop ⊢
          cases aeadOK
          · simp [Spec.GoModel.CascadeV3.failStreamCore] at hacc
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
            unfold Spec.GoModel.CascadeV3.commitStreamFrameCore at hacc ⊢
            by_cases hf3 : ft = 3
            · subst hf3
              simp only [beq_self_eq_true, ↓reduceIte] at hacc ⊢
              by_cases hov : (70368744177663 : UInt64) ≤ sst.CurSeg
              · simp [hov, Spec.GoModel.CascadeV3.failStreamCore] at hacc
              · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hlt : sst.CurSeg.toNat < 70368744177663 := by
                  have hnot : ¬ (70368744177663 ≤ sst.CurSeg.toNat) := fun h => hov (UInt64.le_iff_toNat_le.mpr h)
                  omega
                rw [UInt64.toNat_add]
                have h1v : (1 : UInt64).toNat = 1 := rfl
                rw [h1v, Nat.mod_eq_of_lt (by omega)]; omega
            · have hb3 : (ft == 3) = false := Bool.eq_false_iff.mpr (fun h => hf3 (eq_of_beq h))
              have hb6 : (ft == 6) = false := Bool.eq_false_iff.mpr (fun h => hne6 (eq_of_beq h))
              simp only [hb3, hb6, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
              by_cases hov : (18446744073709551615 : UInt64) ≤ sst.NextSeq
              · simp [hov, Spec.GoModel.CascadeV3.failStreamCore] at hacc
              · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hlt : sst.NextSeq.toNat < 18446744073709551615 := by
                  have hnot : ¬ (18446744073709551615 ≤ sst.NextSeq.toNat) := fun h => hov (UInt64.le_iff_toNat_le.mpr h)
                  omega
                have hinc : (sst.NextSeq + 1).toNat = sst.NextSeq.toNat + 1 := by
                  rw [UInt64.toNat_add]
                  have h1v : (1 : UInt64).toNat = 1 := rfl
                  rw [h1v, Nat.mod_eq_of_lt (by omega)]
                unfold divU64
                simp only [show ((262144 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                  UInt64.toNat_div, hinc]
                have h262 : (262144 : UInt64).toNat = 262144 := rfl
                rw [h262, hsstInv]
                omega
      · simp [h2] at hacc

#print axioms Spec.Refinement.RootProtocols.cascadev3_session_ratchet_and_stream_refines_spec

-- =============================================================================
-- 6. HPKE (RFC 9180 / 9180bis) <-> Spec.HPKE
-- =============================================================================

def hpkeSeqToModel (st : Spec.GoModel.HPKE.hpkeSeqState) : Spec.HPKE.HPKESeqModel :=
  { seq := st.Seq.toNat, nonceLen := st.NonceLen.toNat,
    exportOnly := st.ExportOnly, destroyed := st.Destroyed }

-- Theorem 6.1: HPKE sequence counter state machine refines Spec.HPKE.HPKESeqModel
-- (monotonicity, overflow guard at 2^64 - 1, failed AEAD preserves state, destroyed/exportOnly reject).
theorem hpke_seqState_refines_spec (st : Spec.GoModel.HPKE.hpkeSeqState)
    (aeadOK : Bool) :
    (Spec.GoModel.HPKE.canStepHPKESeqCore st).2 = Spec.HPKE.hpkeCanStep (hpkeSeqToModel st) ∧
    (let r := Spec.GoModel.HPKE.stepHPKESeqCore st aeadOK
     let s := Spec.HPKE.hpkeStepSeq (hpkeSeqToModel st) aeadOK
     hpkeSeqToModel r.1 = s.1 ∧
     (if r.2.2.2 then some r.2.1.toNat else none) = s.2) ∧
    ((Spec.GoModel.HPKE.stepHPKESeqCore st aeadOK).2.2.2 = true →
      (Spec.GoModel.HPKE.stepHPKESeqCore st aeadOK).1.Seq.toNat = st.Seq.toNat + 1 ∧
      (Spec.GoModel.HPKE.stepHPKESeqCore st aeadOK).2.1 = st.Seq) := by
  have hmax : (18446744073709551615 : UInt64).toNat = Spec.HPKE.hpkeMaxSeq := by decide
  have hnnIff : (st.NonceLen == 12) = (st.NonceLen.toNat == Spec.HPKE.hpkeNonceLen) := by
    unfold Spec.HPKE.hpkeNonceLen
    cases h : (st.NonceLen == 12)
    · have hne : st.NonceLen ≠ 12 := fun heq => by rw [heq, beq_self_eq_true] at h; cases h
      have hneN : st.NonceLen.toNat ≠ 12 := by omega
      simp [hneN]
    · have heq := eq_of_beq h; rw [heq]; rfl
  have hcan : (Spec.GoModel.HPKE.canStepHPKESeqCore st).2 = Spec.HPKE.hpkeCanStep (hpkeSeqToModel st) := by
    unfold Spec.GoModel.HPKE.canStepHPKESeqCore Spec.HPKE.hpkeCanStep hpkeSeqToModel
    cases hd : st.Destroyed
    · simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte]
      cases he : st.ExportOnly
      · simp only [Bool.false_eq_true, Bool.not_false, Bool.true_and, Bool.false_or, ↓reduceIte]
        have hne12 : (st.NonceLen != 12) = !(st.NonceLen == 12) := rfl
        rw [hne12, hnnIff]
        cases hn : (st.NonceLen.toNat == Spec.HPKE.hpkeNonceLen)
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
          by_cases hov : (18446744073709551615 : UInt64) ≤ st.Seq
          · have hge : Spec.HPKE.hpkeMaxSeq ≤ st.Seq.toNat := by rw [← hmax]; exact UInt64.le_iff_toNat_le.mp hov
            have hnot : ¬ (st.Seq.toNat < Spec.HPKE.hpkeMaxSeq) := by omega
            simp [hov, hnot]
          · have hlt : st.Seq.toNat < Spec.HPKE.hpkeMaxSeq := by
              have hnot : ¬ (Spec.HPKE.hpkeMaxSeq ≤ st.Seq.toNat) := fun h => hov (UInt64.le_iff_toNat_le.mpr (by rw [hmax]; exact h))
              omega
            simp [hov, hlt]
      · simp
    · simp
  have hstep :
      let r := Spec.GoModel.HPKE.stepHPKESeqCore st aeadOK
      let s := Spec.HPKE.hpkeStepSeq (hpkeSeqToModel st) aeadOK
      hpkeSeqToModel r.1 = s.1 ∧ (if r.2.2.2 then some r.2.1.toNat else none) = s.2 := by
    dsimp only
    unfold Spec.GoModel.HPKE.stepHPKESeqCore Spec.HPKE.hpkeStepSeq
    rw [← hcan]
    cases hcs : Spec.GoModel.HPKE.canStepHPKESeqCore st with
    | mk code allow =>
      dsimp only
      cases allow
      · simp
      · cases aeadOK
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hlt : st.Seq.toNat < Spec.HPKE.hpkeMaxSeq := by
            have hc : Spec.HPKE.hpkeCanStep (hpkeSeqToModel st) = true := by rw [← hcan, hcs]
            unfold Spec.HPKE.hpkeCanStep hpkeSeqToModel at hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          have hinc : (st.Seq + 1).toNat = st.Seq.toNat + 1 := by
            rw [UInt64.toNat_add]
            have h1 : (1 : UInt64).toNat = 1 := rfl
            unfold Spec.HPKE.hpkeMaxSeq at hlt
            rw [h1, Nat.mod_eq_of_lt (by omega)]
          exact ⟨by unfold hpkeSeqToModel; simp [hinc], rfl⟩
  refine ⟨hcan, hstep, ?_⟩
  intro hok
  have hs := hstep.2
  rw [hok] at hs
  simp only [↓reduceIte] at hs
  have hm := Spec.HPKE.hpkeStepSeq_strictly_monotonic (hpkeSeqToModel st) aeadOK
    (Spec.GoModel.HPKE.stepHPKESeqCore st aeadOK).2.1.toNat hs.symm
  have hseq : (Spec.GoModel.HPKE.stepHPKESeqCore st aeadOK).1.Seq.toNat =
      (Spec.HPKE.hpkeStepSeq (hpkeSeqToModel st) aeadOK).1.seq :=
    congrArg Spec.HPKE.HPKESeqModel.seq hstep.1
  rw [hseq, hm.2.1]
  exact ⟨rfl, UInt64.toBitVec_inj.mp (BitVec.eq_of_toNat_eq hm.1)⟩

#print axioms Spec.Refinement.RootProtocols.hpke_seqState_refines_spec

def bytesToBE96 (a : Array UInt8) : BitVec 96 :=
  ((getArr a 0).toBitVec.zeroExtend 96 <<< 88) |||
  ((getArr a 1).toBitVec.zeroExtend 96 <<< 80) |||
  ((getArr a 2).toBitVec.zeroExtend 96 <<< 72) |||
  ((getArr a 3).toBitVec.zeroExtend 96 <<< 64) |||
  ((getArr a 4).toBitVec.zeroExtend 96 <<< 56) |||
  ((getArr a 5).toBitVec.zeroExtend 96 <<< 48) |||
  ((getArr a 6).toBitVec.zeroExtend 96 <<< 40) |||
  ((getArr a 7).toBitVec.zeroExtend 96 <<< 32) |||
  ((getArr a 8).toBitVec.zeroExtend 96 <<< 24) |||
  ((getArr a 9).toBitVec.zeroExtend 96 <<< 16) |||
  ((getArr a 10).toBitVec.zeroExtend 96 <<< 8) |||
  (getArr a 11).toBitVec.zeroExtend 96

-- Theorem 6.2: HPKE.computeHPKEXORNonceCore universally refines Spec.HPKE.computeNonce96
-- and guarantees nonce injectivity across distinct 64-bit sequence numbers.
theorem hpke_xorNonce_refines_spec (dst baseNonce : Array UInt8) (hdst : 12 ≤ dst.size)
    (s1 s2 : UInt64) :
    let r1 := Spec.GoModel.HPKE.computeHPKEXORNonceCore dst baseNonce 12 s1
    let r2 := Spec.GoModel.HPKE.computeHPKEXORNonceCore dst baseNonce 12 s2
    r1.2 = true ∧
    bytesToBE96 r1.1 = Spec.HPKE.computeNonce96 (bytesToBE96 baseNonce) s1.toBitVec ∧
    (s1 ≠ s2 → r1.1 ≠ r2.1) := by
  have hcompute : ∀ (seqNum : UInt64),
      let r := Spec.GoModel.HPKE.computeHPKEXORNonceCore dst baseNonce 12 seqNum
      r.2 = true ∧ bytesToBE96 r.1 = Spec.HPKE.computeNonce96 (bytesToBE96 baseNonce) seqNum.toBitVec := by
    intro seqNum
    dsimp only
    unfold Spec.GoModel.HPKE.computeHPKEXORNonceCore
    simp only [show ((12 : Int) != 12) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    have hpre := forRange_setArr_copy0_int dst 4 (by omega) (fun i => getArr baseNonce i) (by omega)
    dsimp only at hpre
    generalize forRange 0 4 dst (fun i d => setArr d i (getArr baseNonce i)) = pre at hpre ⊢
    have hsbLo := getArr_setArr4 (mkArr 8 (0 : UInt8)) 0 1 2 3
      (u64ToU8 (shrU64 seqNum 56 &&& 255)) (u64ToU8 (shrU64 seqNum 48 &&& 255))
      (u64ToU8 (shrU64 seqNum 40 &&& 255)) (u64ToU8 (shrU64 seqNum 32 &&& 255))
      (by rw [size_mkArr]; omega) (by rw [size_mkArr]; omega)
      (by rw [size_mkArr]; omega) (by rw [size_mkArr]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hsbLo
    generalize setArr (setArr (setArr (setArr (mkArr 8 (0 : UInt8))
      0 (u64ToU8 (shrU64 seqNum 56 &&& 255))) 1 (u64ToU8 (shrU64 seqNum 48 &&& 255)))
      2 (u64ToU8 (shrU64 seqNum 40 &&& 255))) 3 (u64ToU8 (shrU64 seqNum 32 &&& 255)) = sbLo at hsbLo ⊢
    have hsb7 := getArr_setArr4 sbLo 4 5 6 7
      (u64ToU8 (shrU64 seqNum 24 &&& 255)) (u64ToU8 (shrU64 seqNum 16 &&& 255))
      (u64ToU8 (shrU64 seqNum 8 &&& 255)) (u64ToU8 (seqNum &&& 255))
      (by rw [hsbLo.1, size_mkArr]; omega) (by rw [hsbLo.1, size_mkArr]; omega)
      (by rw [hsbLo.1, size_mkArr]; omega) (by rw [hsbLo.1, size_mkArr]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hsb7
    generalize setArr (setArr (setArr (setArr sbLo
      4 (u64ToU8 (shrU64 seqNum 24 &&& 255))) 5 (u64ToU8 (shrU64 seqNum 16 &&& 255)))
      6 (u64ToU8 (shrU64 seqNum 8 &&& 255))) 7 (u64ToU8 (seqNum &&& 255)) = sb7 at hsb7 ⊢
    have hpost := forRange_setArr_copy_int pre 4 8 (by omega) (by omega)
      (fun j => getArr baseNonce (4 + j) ^^^ getArr sb7 j) (by rw [hpre.1]; omega)
    dsimp only at hpost
    generalize forRange 0 8 pre (fun j d => setArr d (4 + j) (getArr baseNonce (4 + j) ^^^ getArr sb7 j)) = post at hpost ⊢
    have hgetByte : ∀ k : Nat, k < 8 → (u64ToU8 (shrU64 seqNum (56 - 8 * k) &&& 255)).toBitVec =
        (seqNum.toBitVec >>> (56 - 8 * k)).setWidth 8 := by
      intro k hk
      apply BitVec.eq_of_toNat_eq
      change (u64ToU8 (shrU64 seqNum (56 - 8 * k) &&& 255)).toNat = _
      rw [u64_shr_and255 seqNum (56 - 8 * k) (by omega), BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
      rfl
    have hgetLow : (u64ToU8 (seqNum &&& 255)).toBitVec = seqNum.toBitVec.setWidth 8 := by
      apply BitVec.eq_of_toNat_eq
      change (u64ToU8 (seqNum &&& 255)).toNat = _
      rw [u64_and255 seqNum, BitVec.toNat_setWidth]; rfl
    unfold bytesToBE96 Spec.HPKE.computeNonce96
    have hp0 : getArr post 0 = getArr baseNonce 0 := (hpost.2.2 0 (Or.inl (by omega))).trans (hpre.2.1 0 (by omega))
    have hp1 : getArr post 1 = getArr baseNonce 1 := (hpost.2.2 1 (Or.inl (by omega))).trans (hpre.2.1 1 (by omega))
    have hp2 : getArr post 2 = getArr baseNonce 2 := (hpost.2.2 2 (Or.inl (by omega))).trans (hpre.2.1 2 (by omega))
    have hp3 : getArr post 3 = getArr baseNonce 3 := (hpost.2.2 3 (Or.inl (by omega))).trans (hpre.2.1 3 (by omega))
    have hp4 : getArr post 4 = getArr baseNonce 4 ^^^ getArr sb7 0 := hpost.2.1 0 (by omega)
    have hp5 : getArr post 5 = getArr baseNonce 5 ^^^ getArr sb7 1 := hpost.2.1 1 (by omega)
    have hp6 : getArr post 6 = getArr baseNonce 6 ^^^ getArr sb7 2 := hpost.2.1 2 (by omega)
    have hp7 : getArr post 7 = getArr baseNonce 7 ^^^ getArr sb7 3 := hpost.2.1 3 (by omega)
    have hp8 : getArr post 8 = getArr baseNonce 8 ^^^ getArr sb7 4 := hpost.2.1 4 (by omega)
    have hp9 : getArr post 9 = getArr baseNonce 9 ^^^ getArr sb7 5 := hpost.2.1 5 (by omega)
    have hp10 : getArr post 10 = getArr baseNonce 10 ^^^ getArr sb7 6 := hpost.2.1 6 (by omega)
    have hp11 : getArr post 11 = getArr baseNonce 11 ^^^ getArr sb7 7 := hpost.2.1 7 (by omega)
    have hs0 : getArr sb7 0 = u64ToU8 (shrU64 seqNum 56 &&& 255) := by
      rw [hsb7.2.2.2.2.2 0 (by omega) (by omega) (by omega) (by omega), hsbLo.2.1]
    have hs1 : getArr sb7 1 = u64ToU8 (shrU64 seqNum 48 &&& 255) := by
      rw [hsb7.2.2.2.2.2 1 (by omega) (by omega) (by omega) (by omega), hsbLo.2.2.1]
    have hs2 : getArr sb7 2 = u64ToU8 (shrU64 seqNum 40 &&& 255) := by
      rw [hsb7.2.2.2.2.2 2 (by omega) (by omega) (by omega) (by omega), hsbLo.2.2.2.1]
    have hs3 : getArr sb7 3 = u64ToU8 (shrU64 seqNum 32 &&& 255) := by
      rw [hsb7.2.2.2.2.2 3 (by omega) (by omega) (by omega) (by omega), hsbLo.2.2.2.2.1]
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11]
    rw [hs0, hs1, hs2, hs3, hsb7.2.1, hsb7.2.2.1, hsb7.2.2.2.1, hsb7.2.2.2.2.1]
    simp only [UInt8.toBitVec_xor, hgetByte 0 (by omega), hgetByte 1 (by omega), hgetByte 2 (by omega),
      hgetByte 3 (by omega), hgetByte 4 (by omega), hgetByte 5 (by omega), hgetByte 6 (by omega), hgetLow]
    generalize (getArr baseNonce 0).toBitVec = b0; generalize (getArr baseNonce 1).toBitVec = b1
    generalize (getArr baseNonce 2).toBitVec = b2; generalize (getArr baseNonce 3).toBitVec = b3
    generalize (getArr baseNonce 4).toBitVec = b4; generalize (getArr baseNonce 5).toBitVec = b5
    generalize (getArr baseNonce 6).toBitVec = b6; generalize (getArr baseNonce 7).toBitVec = b7
    generalize (getArr baseNonce 8).toBitVec = b8; generalize (getArr baseNonce 9).toBitVec = b9
    generalize (getArr baseNonce 10).toBitVec = b10; generalize (getArr baseNonce 11).toBitVec = b11
    generalize seqNum.toBitVec = sq
    bv_decide
  dsimp only
  have hc1 := hcompute s1
  have hc2 := hcompute s2
  refine ⟨hc1.1, hc1.2, ?_⟩
  intro hne heq
  have hbv := congrArg bytesToBE96 heq
  rw [hc1.2, hc2.2] at hbv
  have hneBv : s1.toBitVec ≠ s2.toBitVec := fun h => hne (UInt64.toBitVec_inj.mp h)
  exact Spec.HPKE.computeNonce96_injective (bytesToBE96 baseNonce) s1.toBitVec s2.toBitVec hneBv hbv

#print axioms Spec.Refinement.RootProtocols.hpke_xorNonce_refines_spec

private theorem hpke_encodeSuiteID_aux
    (dstS : Array UInt8) (hdstS : 18 ≤ dstS.size) (kemID kdfID aeadID : UInt16) :
    let enc := Spec.GoModel.HPKE.encodeHPKESuiteIDCore dstS kemID kdfID aeadID
    arrBytes enc.1 enc.2.toNat = Spec.HPKE.encodeSuiteIDSpec kemID.toNat kdfID.toNat aeadID.toNat := by
  dsimp only
  unfold Spec.GoModel.HPKE.encodeHPKESuiteIDCore Spec.GoModel.HPKE.isPrivateHPKEKEMIDCore
    Spec.HPKE.encodeSuiteIDSpec Spec.HPKE.hpkePrivateKEMMin
  have hpIff : ((65280 : UInt16) ≤ kemID) ↔ kemID.toNat ≥ 65280 := by
    rw [UInt16.le_iff_toNat_le]; rfl
  by_cases hp : kemID.toNat ≥ 65280
  · have hpu : (65280 : UInt16) ≤ kemID := hpIff.mpr hp
    simp only [hp, hpu, decide_true, ↓reduceIte]
    have hp0 := getArr_setArr4 dstS 0 1 2 3 71 80 81 67
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hp0
    generalize setArr (setArr (setArr (setArr dstS 0 71) 1 80) 2 81) 3 67 = p0 at hp0 ⊢
    have hp1 := getArr_setArr4 p0 4 5 6 7 45 72 80 75
      (by rw [hp0.1]; omega) (by rw [hp0.1]; omega) (by rw [hp0.1]; omega) (by rw [hp0.1]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hp1
    generalize setArr (setArr (setArr (setArr p0 4 45) 5 72) 6 80) 7 75 = p1 at hp1 ⊢
    have hp2 := getArr_setArr4 p1 8 9 10 11 69 45 118 49
      (by rw [hp1.1, hp0.1]; omega) (by rw [hp1.1, hp0.1]; omega)
      (by rw [hp1.1, hp0.1]; omega) (by rw [hp1.1, hp0.1]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hp2
    generalize setArr (setArr (setArr (setArr p1 8 69) 9 45) 10 118) 11 49 = p2 at hp2 ⊢
    have hp3 := getArr_setArr4 p2 12 13 14 15
      (u16ToU8 (shrU16 kemID 8 &&& 255)) (u16ToU8 (kemID &&& 255))
      (u16ToU8 (shrU16 kdfID 8 &&& 255)) (u16ToU8 (kdfID &&& 255))
      (by rw [hp2.1, hp1.1, hp0.1]; omega) (by rw [hp2.1, hp1.1, hp0.1]; omega)
      (by rw [hp2.1, hp1.1, hp0.1]; omega) (by rw [hp2.1, hp1.1, hp0.1]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hp3
    generalize setArr (setArr (setArr (setArr p2
      12 (u16ToU8 (shrU16 kemID 8 &&& 255))) 13 (u16ToU8 (kemID &&& 255)))
      14 (u16ToU8 (shrU16 kdfID 8 &&& 255))) 15 (u16ToU8 (kdfID &&& 255)) = p3 at hp3 ⊢
    have hp4s16 : getArr (setArr (setArr p3 16 (u16ToU8 (shrU16 aeadID 8 &&& 255))) 17 (u16ToU8 (aeadID &&& 255))) 16 =
        u16ToU8 (shrU16 aeadID 8 &&& 255) := by
      rw [getArr_setArr_ne _ 17 16 _ (by omega),
          getArr_setArr_same p3 16 _ (by omega) (by rw [hp3.1, hp2.1, hp1.1, hp0.1]; omega)]
    have hp4s17 : getArr (setArr (setArr p3 16 (u16ToU8 (shrU16 aeadID 8 &&& 255))) 17 (u16ToU8 (aeadID &&& 255))) 17 =
        u16ToU8 (aeadID &&& 255) :=
      getArr_setArr_same _ 17 _ (by omega) (by rw [size_setArr, hp3.1, hp2.1, hp1.1, hp0.1]; omega)
    have hlt16 : ∀ j : Int, j < 16 →
        getArr (setArr (setArr p3 16 (u16ToU8 (shrU16 aeadID 8 &&& 255))) 17 (u16ToU8 (aeadID &&& 255))) j = getArr p3 j := fun j hj => by
      rw [getArr_setArr_ne _ 17 j _ (by omega), getArr_setArr_ne p3 16 j _ (by omega)]
    generalize setArr (setArr p3 16 (u16ToU8 (shrU16 aeadID 8 &&& 255))) 17 (u16ToU8 (aeadID &&& 255)) = p4 at hp4s16 hp4s17 hlt16 ⊢
    have hlt12 : ∀ j : Int, j < 12 → getArr p4 j = getArr p2 j := fun j hj => by
      rw [hlt16 j (by omega), hp3.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
    have hlt8 : ∀ j : Int, j < 8 → getArr p4 j = getArr p1 j := fun j hj => by
      rw [hlt12 j (by omega), hp2.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
    have hlt4 : ∀ j : Int, j < 4 → getArr p4 j = getArr p0 j := fun j hj => by
      rw [hlt8 j (by omega), hp1.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
    rw [show (18 : Int).toNat = 18 from rfl]
    unfold Spec.HPKE.privSuitePrefix Spec.HPKE.i2osp2
    change [(getArr p4 0).toNat, (getArr p4 1).toNat, (getArr p4 2).toNat, (getArr p4 3).toNat,
            (getArr p4 4).toNat, (getArr p4 5).toNat, (getArr p4 6).toNat, (getArr p4 7).toNat,
            (getArr p4 8).toNat, (getArr p4 9).toNat, (getArr p4 10).toNat, (getArr p4 11).toNat,
            (getArr p4 12).toNat, (getArr p4 13).toNat, (getArr p4 14).toNat, (getArr p4 15).toNat,
            (getArr p4 16).toNat, (getArr p4 17).toNat] = _
    rw [hlt4 0 (by omega), hp0.2.1, hlt4 1 (by omega), hp0.2.2.1,
        hlt4 2 (by omega), hp0.2.2.2.1, hlt4 3 (by omega), hp0.2.2.2.2.1,
        hlt8 4 (by omega), hp1.2.1, hlt8 5 (by omega), hp1.2.2.1,
        hlt8 6 (by omega), hp1.2.2.2.1, hlt8 7 (by omega), hp1.2.2.2.2.1,
        hlt12 8 (by omega), hp2.2.1, hlt12 9 (by omega), hp2.2.2.1,
        hlt12 10 (by omega), hp2.2.2.2.1, hlt12 11 (by omega), hp2.2.2.2.2.1,
        hlt16 12 (by omega), hp3.2.1, u16_shr8_and255,
        hlt16 13 (by omega), hp3.2.2.1, u16_and255,
        hlt16 14 (by omega), hp3.2.2.2.1, u16_shr8_and255,
        hlt16 15 (by omega), hp3.2.2.2.2.1, u16_and255,
        hp4s16, u16_shr8_and255, hp4s17, u16_and255]
    rfl
  · have hpu : ¬ ((65280 : UInt16) ≤ kemID) := fun h => hp (hpIff.mp h)
    simp only [hp, hpu, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hs0 := getArr_setArr4 dstS 0 1 2 3 72 80 75 69
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hs0
    generalize setArr (setArr (setArr (setArr dstS 0 72) 1 80) 2 75) 3 69 = s0 at hs0 ⊢
    have hs1 := getArr_setArr4 s0 4 5 6 7
      (u16ToU8 (shrU16 kemID 8 &&& 255)) (u16ToU8 (kemID &&& 255))
      (u16ToU8 (shrU16 kdfID 8 &&& 255)) (u16ToU8 (kdfID &&& 255))
      (by rw [hs0.1]; omega) (by rw [hs0.1]; omega) (by rw [hs0.1]; omega) (by rw [hs0.1]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hs1
    generalize setArr (setArr (setArr (setArr s0
      4 (u16ToU8 (shrU16 kemID 8 &&& 255))) 5 (u16ToU8 (kemID &&& 255)))
      6 (u16ToU8 (shrU16 kdfID 8 &&& 255))) 7 (u16ToU8 (kdfID &&& 255)) = s1 at hs1 ⊢
    have hs2s8 : getArr (setArr (setArr s1 8 (u16ToU8 (shrU16 aeadID 8 &&& 255))) 9 (u16ToU8 (aeadID &&& 255))) 8 =
        u16ToU8 (shrU16 aeadID 8 &&& 255) := by
      rw [getArr_setArr_ne _ 9 8 _ (by omega), getArr_setArr_same s1 8 _ (by omega) (by rw [hs1.1, hs0.1]; omega)]
    have hs2s9 : getArr (setArr (setArr s1 8 (u16ToU8 (shrU16 aeadID 8 &&& 255))) 9 (u16ToU8 (aeadID &&& 255))) 9 =
        u16ToU8 (aeadID &&& 255) :=
      getArr_setArr_same _ 9 _ (by omega) (by rw [size_setArr, hs1.1, hs0.1]; omega)
    have hlt8 : ∀ j : Int, j < 8 →
        getArr (setArr (setArr s1 8 (u16ToU8 (shrU16 aeadID 8 &&& 255))) 9 (u16ToU8 (aeadID &&& 255))) j = getArr s1 j := fun j hj => by
      rw [getArr_setArr_ne _ 9 j _ (by omega), getArr_setArr_ne s1 8 j _ (by omega)]
    generalize setArr (setArr s1 8 (u16ToU8 (shrU16 aeadID 8 &&& 255))) 9 (u16ToU8 (aeadID &&& 255)) = s2 at hs2s8 hs2s9 hlt8 ⊢
    have hlt4 : ∀ j : Int, j < 4 → getArr s2 j = getArr s0 j := fun j hj => by
      rw [hlt8 j (by omega), hs1.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
    rw [show (10 : Int).toNat = 10 from rfl]
    unfold Spec.HPKE.stdSuitePrefix Spec.HPKE.i2osp2
    change [(getArr s2 0).toNat, (getArr s2 1).toNat, (getArr s2 2).toNat, (getArr s2 3).toNat,
            (getArr s2 4).toNat, (getArr s2 5).toNat, (getArr s2 6).toNat, (getArr s2 7).toNat,
            (getArr s2 8).toNat, (getArr s2 9).toNat] = _
    rw [hlt4 0 (by omega), hs0.2.1, hlt4 1 (by omega), hs0.2.2.1,
        hlt4 2 (by omega), hs0.2.2.2.1, hlt4 3 (by omega), hs0.2.2.2.2.1,
        hlt8 4 (by omega), hs1.2.1, u16_shr8_and255,
        hlt8 5 (by omega), hs1.2.2.1, u16_and255,
        hlt8 6 (by omega), hs1.2.2.2.1, u16_shr8_and255,
        hlt8 7 (by omega), hs1.2.2.2.2.1, u16_and255,
        hs2s8, u16_shr8_and255, hs2s9, u16_and255]
    rfl

-- Theorem 6.3: HPKE KEM/cipher suite ID encoding, KDF/AEAD registries, mode/PSK checks,
-- and export length validation refine Spec.HPKE.
theorem hpke_suiteID_registries_and_keySchedule_refines_spec
    (dstK dstS : Array UInt8) (hdstK : 5 ≤ dstK.size) (hdstS : 18 ≤ dstS.size)
    (kemID kdfID aeadID : UInt16) (mode : UInt8) (pskKeyLen pskIDLen exportLen : Int)
    (hpk0 : 0 ≤ pskKeyLen) (hpi0 : 0 ≤ pskIDLen) (hexp0 : 0 ≤ exportLen) :
    arrBytes (Spec.GoModel.HPKE.encodeHPKEKEMSuiteIDCore dstK kemID) 5 =
      Spec.HPKE.encodeKEMSuiteIDSpec kemID.toNat ∧
    (let enc := Spec.GoModel.HPKE.encodeHPKESuiteIDCore dstS kemID kdfID aeadID
     arrBytes enc.1 enc.2.toNat = Spec.HPKE.encodeSuiteIDSpec kemID.toNat kdfID.toNat aeadID.toNat) ∧
    (let (nh, one, ok) := Spec.GoModel.HPKE.lookupHPKEKDFCore kdfID
     (if ok then some ({ nh := nh.toNat, oneStage := one } : Spec.HPKE.HPKEKDFParams) else none) =
       Spec.HPKE.lookupKDFSpec kdfID.toNat) ∧
    (let (nk, nn, nt, expOnly, ok) := Spec.GoModel.HPKE.lookupHPKEAEADCore aeadID
     (if ok then some ({ nk := nk.toNat, nn := nn.toNat, nt := nt.toNat, exportOnly := expOnly } : Spec.HPKE.HPKEAEADParams) else none) =
       Spec.HPKE.lookupAEADSpec aeadID.toNat) ∧
    Spec.GoModel.HPKE.validateHPKEModeAndPSKCore mode pskKeyLen pskIDLen =
      Spec.HPKE.validModeAndPSKSpec mode.toNat pskKeyLen.toNat pskIDLen.toNat ∧
    Spec.GoModel.HPKE.validateHPKEExportLenCore kdfID exportLen =
      Spec.HPKE.validExportLenSpec kdfID.toNat exportLen.toNat := by
  have hkdf : let (nh, one, ok) := Spec.GoModel.HPKE.lookupHPKEKDFCore kdfID
      (if ok then some ({ nh := nh.toNat, oneStage := one } : Spec.HPKE.HPKEKDFParams) else none) =
        Spec.HPKE.lookupKDFSpec kdfID.toNat := by
    have hu : ∀ k : Nat, k < 65536 → ((kdfID == UInt16.ofNat k) = true ↔ kdfID.toNat = k) := fun k hk => by
      constructor
      · intro h; have := eq_of_beq h; subst this; rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hk]
      · intro h; apply beq_iff_eq.mpr; apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        change kdfID.toNat = (UInt16.ofNat k).toNat; rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hk, h]
    by_cases hmem : kdfID.toNat ∈ [1, 2, 3, 16, 17, 18, 19]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h
      · have hid : kdfID = 1 := eq_of_beq ((hu 1 (by omega)).mpr h); rw [hid]; decide
      · have hid : kdfID = 2 := eq_of_beq ((hu 2 (by omega)).mpr h); rw [hid]; decide
      · have hid : kdfID = 3 := eq_of_beq ((hu 3 (by omega)).mpr h); rw [hid]; decide
      · have hid : kdfID = 16 := eq_of_beq ((hu 16 (by omega)).mpr h); rw [hid]; decide
      · have hid : kdfID = 17 := eq_of_beq ((hu 17 (by omega)).mpr h); rw [hid]; decide
      · have hid : kdfID = 18 := eq_of_beq ((hu 18 (by omega)).mpr h); rw [hid]; decide
      · have hid : kdfID = 19 := eq_of_beq ((hu 19 (by omega)).mpr h); rw [hid]; decide
    · unfold Spec.GoModel.HPKE.lookupHPKEKDFCore Spec.HPKE.lookupKDFSpec
      have hne : ∀ c : UInt16, c.toNat ∈ [1, 2, 3, 16, 17, 18, 19] → (kdfID == c) = false :=
        fun c hc => Bool.eq_false_iff.mpr (fun q => hmem (by rw [eq_of_beq q]; exact hc))
      simp only [hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
        hne 16 (by decide), hne 17 (by decide), hne 18 (by decide), hne 19 (by decide),
        Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      split <;> first | rfl | (exfalso; apply hmem; simp [*])
  have haead : let (nk, nn, nt, expOnly, ok) := Spec.GoModel.HPKE.lookupHPKEAEADCore aeadID
      (if ok then some ({ nk := nk.toNat, nn := nn.toNat, nt := nt.toNat, exportOnly := expOnly } : Spec.HPKE.HPKEAEADParams) else none) =
        Spec.HPKE.lookupAEADSpec aeadID.toNat := by
    have hu : ∀ k : Nat, k < 65536 → ((aeadID == UInt16.ofNat k) = true ↔ aeadID.toNat = k) := fun k hk => by
      constructor
      · intro h; have := eq_of_beq h; subst this; rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hk]
      · intro h; apply beq_iff_eq.mpr; apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        change aeadID.toNat = (UInt16.ofNat k).toNat; rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hk, h]
    by_cases c1 : aeadID.toNat = 1
    · have hid : aeadID = 1 := eq_of_beq ((hu 1 (by omega)).mpr c1); rw [hid]; decide
    · by_cases c2 : aeadID.toNat = 2
      · have hid : aeadID = 2 := eq_of_beq ((hu 2 (by omega)).mpr c2); rw [hid]; decide
      · by_cases c3 : aeadID.toNat = 3
        · have hid : aeadID = 3 := eq_of_beq ((hu 3 (by omega)).mpr c3); rw [hid]; decide
        · by_cases cF : aeadID.toNat = 65535
          · have hid : aeadID = 65535 := eq_of_beq ((hu 65535 (by omega)).mpr cF); rw [hid]; decide
          · unfold Spec.GoModel.HPKE.lookupHPKEAEADCore Spec.HPKE.lookupAEADSpec
            have b1 : (aeadID == 1) = false := Bool.eq_false_iff.mpr (fun q => c1 ((hu 1 (by omega)).mp q))
            have b2 : (aeadID == 2) = false := Bool.eq_false_iff.mpr (fun q => c2 ((hu 2 (by omega)).mp q))
            have b3 : (aeadID == 3) = false := Bool.eq_false_iff.mpr (fun q => c3 ((hu 3 (by omega)).mp q))
            have bF : (aeadID == 65535) = false := Bool.eq_false_iff.mpr (fun q => cF ((hu 65535 (by omega)).mp q))
            simp only [b1, b2, b3, bF, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, hkdf, haead, ?_, ?_⟩
  · unfold Spec.GoModel.HPKE.encodeHPKEKEMSuiteIDCore Spec.HPKE.encodeKEMSuiteIDSpec
      Spec.HPKE.kemPrefix Spec.HPKE.i2osp2
    dsimp only
    rw [arrBytes_5]
    have hc0 := getArr_setArr4 dstK 0 1 2 3 75 69 77 (u16ToU8 (shrU16 kemID 8 &&& 255))
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at hc0
    generalize setArr (setArr (setArr (setArr dstK 0 75) 1 69) 2 77) 3 (u16ToU8 (shrU16 kemID 8 &&& 255)) = c0 at hc0 ⊢
    rw [getArr_setArr_ne c0 4 0 _ (by omega), hc0.2.1,
        getArr_setArr_ne c0 4 1 _ (by omega), hc0.2.2.1,
        getArr_setArr_ne c0 4 2 _ (by omega), hc0.2.2.2.1,
        getArr_setArr_ne c0 4 3 _ (by omega), hc0.2.2.2.2.1,
        getArr_setArr_same c0 4 _ (by omega) (by rw [hc0.1]; omega),
        u16_shr8_and255, u16_and255]
    rfl
  · exact hpke_encodeSuiteID_aux dstS hdstS kemID kdfID aeadID
  · unfold Spec.GoModel.HPKE.validateHPKEModeAndPSKCore Spec.HPKE.validModeAndPSKSpec
      Spec.HPKE.hpkeModeBase Spec.HPKE.hpkeModePSK Spec.HPKE.hpkeMinPSKLen
    by_cases m0 : mode = 0
    · subst m0
      have hk0 : (pskKeyLen == 0) = (pskKeyLen.toNat == 0) := by
        cases h : (pskKeyLen == 0)
        · have hne : pskKeyLen ≠ 0 := fun q => by rw [q, beq_self_eq_true] at h; cases h
          have hneN : pskKeyLen.toNat ≠ 0 := by omega
          simp [hneN]
        · have heq := eq_of_beq h; rw [heq]; rfl
      have hi0 : (pskIDLen == 0) = (pskIDLen.toNat == 0) := by
        cases h : (pskIDLen == 0)
        · have hne : pskIDLen ≠ 0 := fun q => by rw [q, beq_self_eq_true] at h; cases h
          have hneN : pskIDLen.toNat ≠ 0 := by omega
          simp [hneN]
        · have heq := eq_of_beq h; rw [heq]; rfl
      simp [hk0, hi0]
    · have bm0 : (mode == 0) = false := Bool.eq_false_iff.mpr (fun h => m0 (eq_of_beq h))
      have bm0n : (mode.toNat == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => m0 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (eq_of_beq h))))
      by_cases m1 : mode = 1
      · subst m1
        simp only [bm0, bm0n, show ((1 : UInt8) != 1) = false from rfl,
          show ((1 : UInt8).toNat == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte]
        have h32 : decide ((32 : Int) ≤ pskKeyLen) = decide (32 ≤ pskKeyLen.toNat) := by
          by_cases h : (32 : Int) ≤ pskKeyLen <;> simp [h, show 32 ≤ pskKeyLen.toNat ↔ (32 : Int) ≤ pskKeyLen by omega]
        have h0i : decide ((0 : Int) < pskIDLen) = decide (0 < pskIDLen.toNat) := by
          by_cases h : (0 : Int) < pskIDLen <;> simp [h, show 0 < pskIDLen.toNat ↔ (0 : Int) < pskIDLen by omega]
        rw [h32, h0i]
      · have bm1 : (mode != 1) = true := bne_iff_ne.mpr m1
        have bm1n : (mode.toNat == 1) = false :=
          Bool.eq_false_iff.mpr (fun h => m1 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (eq_of_beq h))))
        simp [bm0, bm0n, bm1, bm1n]
  · unfold Spec.GoModel.HPKE.validateHPKEExportLenCore Spec.HPKE.validExportLenSpec Spec.HPKE.hpkeMaxUint16
    rcases hlk : Spec.GoModel.HPKE.lookupHPKEKDFCore kdfID with ⟨nh, one, ok⟩
    rw [hlk] at hkdf
    dsimp only at hkdf ⊢
    rw [← hkdf]
    cases ok
    · simp
    · simp only [Bool.not_true, Bool.false_or, show ¬ (exportLen < 0) by omega, decide_false, ↓reduceIte]
      have hnhNonneg : 0 ≤ nh := by
        unfold Spec.GoModel.HPKE.lookupHPKEKDFCore at hlk
        split at hlk; · cases hlk; omega
        split at hlk; · cases hlk; omega
        split at hlk; · cases hlk; omega
        split at hlk; · cases hlk; omega
        split at hlk; · cases hlk; omega
        cases hlk
      by_cases hhi : 65535 < exportLen
      · have hhiN : exportLen.toNat > 65535 := by omega
        simp [hhi, hhiN]
      · have hhiN : ¬ (exportLen.toNat > 65535) := by omega
        simp only [hhi, hhiN, decide_false, Bool.false_eq_true, ↓reduceIte]
        cases one
        · simp only [Bool.not_false, Bool.true_and]
          by_cases hlim : 255 * nh < exportLen
          · have hlimN : exportLen.toNat > 255 * nh.toNat := by omega
            simp [hlim, hlimN]
          · have hlimN : ¬ (exportLen.toNat > 255 * nh.toNat) := by omega
            simp [hlim, hlimN]
        · simp

#print axioms Spec.Refinement.RootProtocols.hpke_suiteID_registries_and_keySchedule_refines_spec

-- =============================================================================
-- 7. XWing (kem/hybrid/xwing) <-> Spec.HybridKEM
-- =============================================================================

private theorem xwing_copyLoop_aux (dst : Array UInt8) (hdst : 134 ≤ dst.size)
    (args : Spec.GoModel.XWing.xwingCombinerArgs) (n : Nat) (hn : n ≤ 32) :
    let out := forRange (0 : Int) (n : Int) dst (fun i d =>
      setArr (setArr (setArr (setArr d i (sGet args.SSPQ i)) (32 + i) (sGet args.SSX i))
        (64 + i) (sGet args.CTX i)) (96 + i) (sGet args.PKX i))
    out.size = dst.size ∧
    (∀ k : Nat, k < n →
      getArr out (k : Int) = sGet args.SSPQ (k : Int) ∧
      getArr out ((32 + k : Nat) : Int) = sGet args.SSX (k : Int) ∧
      getArr out ((64 + k : Nat) : Int) = sGet args.CTX (k : Int) ∧
      getArr out ((96 + k : Nat) : Int) = sGet args.PKX (k : Int)) := by
  induction n with
  | zero =>
    dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
    exact ⟨rfl, fun k hk => by omega⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨hsz, hget⟩
    dsimp only
    rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
        forRange_succ 0 (m : Int) _ _ (by omega)]
    generalize forRange 0 (m : Int) dst (fun i d =>
      setArr (setArr (setArr (setArr d i (sGet args.SSPQ i)) (32 + i) (sGet args.SSX i))
        (64 + i) (sGet args.CTX i)) (96 + i) (sGet args.PKX i)) = prev at hsz hget ⊢
    have h4 := getArr_setArr4 prev (m : Int) (32 + (m : Int)) (64 + (m : Int)) (96 + (m : Int))
      (sGet args.SSPQ (m : Int)) (sGet args.SSX (m : Int)) (sGet args.CTX (m : Int)) (sGet args.PKX (m : Int))
      (by rw [hsz]; omega) (by rw [hsz]; omega) (by rw [hsz]; omega) (by rw [hsz]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at h4
    refine ⟨by rw [h4.1, hsz], fun k hk => ?_⟩
    by_cases hkm : k < m
    · rcases hget k hkm with ⟨g0, g1, g2, g3⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h4.2.2.2.2.2 _ (by omega) (by omega) (by omega) (by omega)]; exact g0
      · rw [h4.2.2.2.2.2 _ (by omega) (by omega) (by omega) (by omega)]; exact g1
      · rw [h4.2.2.2.2.2 _ (by omega) (by omega) (by omega) (by omega)]; exact g2
      · rw [h4.2.2.2.2.2 _ (by omega) (by omega) (by omega) (by omega)]; exact g3
    · have heq : k = m := by omega
      subst heq
      refine ⟨h4.2.1, ?_, ?_, ?_⟩
      · rw [show ((32 + k : Nat) : Int) = 32 + (k : Int) by omega]; exact h4.2.2.1
      · rw [show ((64 + k : Nat) : Int) = 64 + (k : Int) by omega]; exact h4.2.2.2.1
      · rw [show ((96 + k : Nat) : Int) = 96 + (k : Int) by omega]; exact h4.2.2.2.2.1

-- Theorem 7.1: XWing.buildXWingCombinerInputCore refines Spec.HybridKEM.xwingCombinerInput
-- byte-for-byte across all 134 bytes (including label "\./ /^\") and preserves combiner injectivity.
theorem xwing_combinerInput_refines_spec (dst : Array UInt8) (hdst : 134 ≤ dst.size)
    (args : Spec.GoModel.XWing.xwingCombinerArgs)
    (h1 : args.SSPQ.len = 32) (h2 : args.SSX.len = 32) (h3 : args.CTX.len = 32) (h4 : args.PKX.len = 32) :
    let r := Spec.GoModel.XWing.buildXWingCombinerInputCore dst args
    r.2 = true ∧
    arrBytes r.1 134 =
      Spec.HybridKEM.xwingCombinerInput
        (sliceBytes args.SSPQ 32) (sliceBytes args.SSX 32)
        (sliceBytes args.CTX 32) (sliceBytes args.PKX 32) := by
  dsimp only
  unfold Spec.GoModel.XWing.buildXWingCombinerInputCore sLen
  simp only [h1, h2, h3, h4, show (Int.ofNat 32 != 32) = false from rfl,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  rcases xwing_copyLoop_aux dst hdst args 32 (Nat.le_refl 32) with ⟨hsz, hget⟩
  rw [show ((32 : Nat) : Int) = 32 from rfl] at hsz hget
  generalize forRange 0 32 dst (fun i d =>
    setArr (setArr (setArr (setArr d i (sGet args.SSPQ i)) (32 + i) (sGet args.SSX i)) (64 + i) (sGet args.CTX i)) (96 + i) (sGet args.PKX i)) = mid at hsz hget ⊢
  have hl3 := getArr_setArr4 mid 128 129 130 131 92 46 47 47
    (by rw [hsz]; omega) (by rw [hsz]; omega) (by rw [hsz]; omega) (by rw [hsz]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hl3
  generalize setArr (setArr (setArr (setArr mid 128 92) 129 46) 130 47) 131 47 = l3 at hl3 ⊢
  have hl5s132 : getArr (setArr (setArr l3 132 94) 133 92) 132 = 94 := by
    rw [getArr_setArr_ne _ 133 132 _ (by omega), getArr_setArr_same l3 132 _ (by omega) (by rw [hl3.1, hsz]; omega)]
  have hl5s133 : getArr (setArr (setArr l3 132 94) 133 92) 133 = 92 :=
    getArr_setArr_same _ 133 _ (by omega) (by rw [size_setArr, hl3.1, hsz]; omega)
  have hl5n : ∀ j : Int, j < 132 → getArr (setArr (setArr l3 132 94) 133 92) j = getArr l3 j := fun j hj => by
    rw [getArr_setArr_ne _ 133 j _ (by omega), getArr_setArr_ne l3 132 j _ (by omega)]
  generalize setArr (setArr l3 132 94) 133 92 = l5 at hl5s132 hl5s133 hl5n ⊢
  have hpre : ∀ i : Nat, i < 128 → getArr l5 (i : Int) = getArr mid (i : Int) := fun i hi => by
    rw [hl5n (i : Int) (by omega), hl3.2.2.2.2.2 (i : Int) (by omega) (by omega) (by omega) (by omega)]
  unfold Spec.HybridKEM.xwingCombinerInput Spec.HybridKEM.xwingLabel
  rw [show (134 : Nat) = 128 + 6 from rfl, arrBytes_add,
      show (128 : Nat) = 96 + 32 from rfl, arrBytes_add,
      show (96 : Nat) = 64 + 32 from rfl, arrBytes_add,
      show (64 : Nat) = 32 + 32 from rfl, arrBytes_add]
  simp only [List.append_assoc]
  refine append_congr ?_ (append_congr ?_ (append_congr ?_ (append_congr ?_ ?_)))
  · exact arrBytes_eq_sliceBytes l5 args.SSPQ 32 (fun k hk => by rw [hpre k (by omega), (hget k hk).1])
  · exact arrBytesRange_eq_sliceBytes l5 32 32 args.SSX (fun k hk => by rw [hpre (32 + k) (by omega), (hget k hk).2.1])
  · exact arrBytesRange_eq_sliceBytes l5 64 32 args.CTX (fun k hk => by rw [hpre (64 + k) (by omega), (hget k hk).2.2.1])
  · exact arrBytesRange_eq_sliceBytes l5 96 32 args.PKX (fun k hk => by rw [hpre (96 + k) (by omega), (hget k hk).2.2.2])
  · change [(getArr l5 128).toNat, (getArr l5 129).toNat, (getArr l5 130).toNat,
            (getArr l5 131).toNat, (getArr l5 132).toNat, (getArr l5 133).toNat] = _
    rw [hl5n 128 (by omega), hl3.2.1, hl5n 129 (by omega), hl3.2.2.1,
        hl5n 130 (by omega), hl3.2.2.2.1, hl5n 131 (by omega), hl3.2.2.2.2.1,
        hl5s132, hl5s133]
    rfl

#print axioms Spec.Refinement.RootProtocols.xwing_combinerInput_refines_spec

-- Theorem 7.2: XWing PK/CT packing, expanded seed split, and wire-length checks refine Spec.HybridKEM.
theorem xwing_pack_split_and_lens_refines_spec
    (dstPK dstCT pqS xS expS : Array UInt8)
    (hPK : 1216 ≤ dstPK.size) (hCT : 1120 ≤ dstCT.size) (hPQS : 64 ≤ pqS.size) (hXS : 32 ≤ xS.size)
    (pqPK xPK pqCT xCT : GoSlice UInt8)
    (hpqPK : pqPK.len = 1184) (hxPK : xPK.len = 32)
    (hpqCT : pqCT.len = 1088) (hxCT : xCT.len = 32)
    (ssLen ctLen pkLen : Int) :
    let pk := Spec.GoModel.XWing.packXWingPublicKeyCore dstPK pqPK xPK
    let ct := Spec.GoModel.XWing.packXWingCiphertextCore dstCT pqCT xCT
    let sp := Spec.GoModel.XWing.splitXWingExpandedSeedCore pqS xS expS
    pk.2 = true ∧
    arrBytes pk.1 1216 = Spec.HybridKEM.xwingPackPK (sliceBytes pqPK 1184) (sliceBytes xPK 32) ∧
    ct.2 = true ∧
    arrBytes ct.1 1120 = Spec.HybridKEM.xwingPackCT (sliceBytes pqCT 1088) (sliceBytes xCT 32) ∧
    arrBytes sp.1 64 ++ arrBytes sp.2 32 = arrBytes expS 96 ∧
    (Spec.GoModel.XWing.validXWingPKLenCore pkLen = true ↔ pkLen = (Spec.HybridKEM.xwingPKSize : Int)) ∧
    (Spec.GoModel.XWing.validateXWingEncapOutLensCore ssLen ctLen = true ↔
      ssLen = (Spec.HybridKEM.xwingSSSize : Int) ∧ ctLen = (Spec.HybridKEM.xwingCTSize : Int)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.XWing.packXWingPublicKeyCore sLen; simp [hpqPK, hxPK]
  · unfold Spec.GoModel.XWing.packXWingPublicKeyCore sLen Spec.HybridKEM.xwingPackPK
    simp only [hpqPK, hxPK, show (Int.ofNat 1184 != 1184) = false from rfl,
      show (Int.ofNat 32 != 32) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have h1 := forRange_setArr_copy0_int dstPK 1184 (by omega) (fun i => sGet pqPK i) (by omega)
    dsimp only at h1
    generalize forRange 0 1184 dstPK (fun i d => setArr d i (sGet pqPK i)) = mid at h1 ⊢
    have h2 := forRange_setArr_copy_int mid 1184 32 (by omega) (by omega) (fun j => sGet xPK j) (by rw [h1.1]; omega)
    dsimp only at h2
    apply list_eq_of_getElem
    · simp [arrBytes_length, sliceBytes_length]
    · intro i hi1 hi2
      rw [arrBytes_length] at hi1; rw [arrBytes_getElem]
      by_cases hlt : i < 1184
      · rw [h2.2.2 i (Or.inl hlt), h1.2.1 i hlt,
            List.getElem_append_left (by rw [sliceBytes_length]; exact hlt), sliceBytes_getElem]
      · rw [show (i : Int) = 1184 + ((i - 1184 : Nat) : Int) by omega,
            h2.2.1 (i - 1184) (by omega),
            List.getElem_append_right (by rw [sliceBytes_length]; omega), sliceBytes_getElem]
        simp [sliceBytes_length]
  · unfold Spec.GoModel.XWing.packXWingCiphertextCore sLen; simp [hpqCT, hxCT]
  · unfold Spec.GoModel.XWing.packXWingCiphertextCore sLen Spec.HybridKEM.xwingPackCT
    simp only [hpqCT, hxCT, show (Int.ofNat 1088 != 1088) = false from rfl,
      show (Int.ofNat 32 != 32) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have h1 := forRange_setArr_copy0_int dstCT 1088 (by omega) (fun i => sGet pqCT i) (by omega)
    dsimp only at h1
    generalize forRange 0 1088 dstCT (fun i d => setArr d i (sGet pqCT i)) = mid at h1 ⊢
    have h2 := forRange_setArr_copy_int mid 1088 32 (by omega) (by omega) (fun j => sGet xCT j) (by rw [h1.1]; omega)
    dsimp only at h2
    apply list_eq_of_getElem
    · simp [arrBytes_length, sliceBytes_length]
    · intro i hi1 hi2
      rw [arrBytes_length] at hi1; rw [arrBytes_getElem]
      by_cases hlt : i < 1088
      · rw [h2.2.2 i (Or.inl hlt), h1.2.1 i hlt,
            List.getElem_append_left (by rw [sliceBytes_length]; exact hlt), sliceBytes_getElem]
      · rw [show (i : Int) = 1088 + ((i - 1088 : Nat) : Int) by omega,
            h2.2.1 (i - 1088) (by omega),
            List.getElem_append_right (by rw [sliceBytes_length]; omega), sliceBytes_getElem]
        simp [sliceBytes_length]
  · unfold Spec.GoModel.XWing.splitXWingExpandedSeedCore
    have h1 := forRange_setArr_copy0_int pqS 64 (by omega) (fun i => getArr expS i) hPQS
    dsimp only at h1
    have h2 := forRange_setArr_copy0_int xS 32 (by omega) (fun j => getArr expS (64 + j)) hXS
    dsimp only at h2
    apply list_eq_of_getElem
    · simp [arrBytes_length]
    · intro i hi1 hi2
      rw [arrBytes_length] at hi2; rw [arrBytes_getElem]
      by_cases hlt : i < 64
      · rw [List.getElem_append_left (by rw [arrBytes_length]; exact hlt), arrBytes_getElem, h1.2.1 i hlt]
      · rw [List.getElem_append_right (by rw [arrBytes_length]; omega), arrBytes_getElem]
        simp only [arrBytes_length]
        rw [h2.2.1 (i - 64) (by omega), show (64 : Int) + ((i - 64 : Nat) : Int) = (i : Int) by omega]
  · unfold Spec.GoModel.XWing.validXWingPKLenCore Spec.HybridKEM.xwingPKSize
      Spec.HybridKEM.xwingPQPKSize Spec.HybridKEM.xwingX25519Size
    simp [beq_iff_eq]
  · unfold Spec.GoModel.XWing.validateXWingEncapOutLensCore Spec.HybridKEM.xwingSSSize
      Spec.HybridKEM.xwingCTSize Spec.HybridKEM.xwingPQCTSize Spec.HybridKEM.xwingX25519Size
    simp [Bool.and_eq_true, beq_iff_eq]

#print axioms Spec.Refinement.RootProtocols.xwing_pack_split_and_lens_refines_spec

-- =============================================================================
-- 8. MLKEMECDH (kem/hybrid/mlkemecdh) <-> Spec.HybridKEM
-- =============================================================================

-- Theorem 8.1: MLKEMECDH layout lookup and length validators refine Spec.HybridKEM.mlkemECDHParams.
theorem mlkemecdh_lookup_and_lens_refines_spec (id : UInt8) (pkLen ssLen ctLen : Int) :
    let (lay, ok) := Spec.GoModel.MLKEMECDH.lookupHybridLayoutCore id
    (ok = true ↔ id = 1 ∨ id = 2) ∧
    (id = 1 → let p := Spec.HybridKEM.mlkemECDHParams .mlkem768P256
      ok = true ∧ lay.PQPKSize.toNat = p.pqPKSize ∧ lay.PQCTSize.toNat = p.pqCTSize ∧
      lay.ECPointSize.toNat = p.ecPointSize ∧ lay.ECDHSize.toNat = p.ecdhSize ∧
      lay.PKSize.toNat = p.pkSize ∧ lay.CTSize.toNat = p.ctSize ∧
      lay.EncSeedSize.toNat = p.encSeedSize ∧ lay.CombinerSize.toNat = p.combinerSize) ∧
    (id = 2 → let p := Spec.HybridKEM.mlkemECDHParams .mlkem1024P384
      ok = true ∧ lay.PQPKSize.toNat = p.pqPKSize ∧ lay.PQCTSize.toNat = p.pqCTSize ∧
      lay.ECPointSize.toNat = p.ecPointSize ∧ lay.ECDHSize.toNat = p.ecdhSize ∧
      lay.PKSize.toNat = p.pkSize ∧ lay.CTSize.toNat = p.ctSize ∧
      lay.EncSeedSize.toNat = p.encSeedSize ∧ lay.CombinerSize.toNat = p.combinerSize) ∧
    ((Spec.GoModel.MLKEMECDH.validateHybridPublicKeyLenCore id pkLen).2.2 = true ↔
      (id = 1 ∧ pkLen = ((Spec.HybridKEM.mlkemECDHParams .mlkem768P256).pkSize : Int)) ∨
      (id = 2 ∧ pkLen = ((Spec.HybridKEM.mlkemECDHParams .mlkem1024P384).pkSize : Int))) ∧
    ((Spec.GoModel.MLKEMECDH.validateHybridEncapOutLensCore id ssLen ctLen).2.2 = true ↔
      ssLen = (Spec.HybridKEM.mlkemECDHSSSize : Int) ∧
      ((id = 1 ∧ ctLen = ((Spec.HybridKEM.mlkemECDHParams .mlkem768P256).ctSize : Int)) ∨
       (id = 2 ∧ ctLen = ((Spec.HybridKEM.mlkemECDHParams .mlkem1024P384).ctSize : Int)))) := by
  dsimp only
  by_cases h1 : id = 1
  · subst h1
    refine ⟨by decide, fun _ => by decide, fun h => absurd h (by decide), ?_, ?_⟩
    · unfold Spec.GoModel.MLKEMECDH.validateHybridPublicKeyLenCore Spec.GoModel.MLKEMECDH.lookupHybridLayoutCore
        Spec.HybridKEM.mlkemECDHParams u16ToInt
      by_cases hpk : pkLen = 1249 <;> simp [hpk]
    · unfold Spec.GoModel.MLKEMECDH.validateHybridEncapOutLensCore Spec.GoModel.MLKEMECDH.lookupHybridLayoutCore
        Spec.HybridKEM.mlkemECDHParams Spec.HybridKEM.mlkemECDHSSSize u16ToInt
      by_cases hss : ssLen = 32 <;> by_cases hct : ctLen = 1153 <;> simp [hss, hct]
  · by_cases h2 : id = 2
    · subst h2
      refine ⟨by decide, fun h => absurd h (by decide), fun _ => by decide, ?_, ?_⟩
      · unfold Spec.GoModel.MLKEMECDH.validateHybridPublicKeyLenCore Spec.GoModel.MLKEMECDH.lookupHybridLayoutCore
          Spec.HybridKEM.mlkemECDHParams u16ToInt
        by_cases hpk : pkLen = 1665 <;> simp [hpk]
      · unfold Spec.GoModel.MLKEMECDH.validateHybridEncapOutLensCore Spec.GoModel.MLKEMECDH.lookupHybridLayoutCore
          Spec.HybridKEM.mlkemECDHParams Spec.HybridKEM.mlkemECDHSSSize u16ToInt
        by_cases hss : ssLen = 32 <;> by_cases hct : ctLen = 1665 <;> simp [hss, hct]
    · have b1 : (id == 1) = false := Bool.eq_false_iff.mpr (fun q => h1 (eq_of_beq q))
      have b2 : (id == 2) = false := Bool.eq_false_iff.mpr (fun q => h2 (eq_of_beq q))
      unfold Spec.GoModel.MLKEMECDH.validateHybridPublicKeyLenCore Spec.GoModel.MLKEMECDH.validateHybridEncapOutLensCore
        Spec.GoModel.MLKEMECDH.lookupHybridLayoutCore
      simp [b1, b2, h1, h2]

#print axioms Spec.Refinement.RootProtocols.mlkemecdh_lookup_and_lens_refines_spec

private theorem mlkemecdh_copySecrets_aux
    (d : Array UInt8) (args : Spec.GoModel.MLKEMECDH.hybridCombinerArgs) (sstLen : Nat)
    (hsl : sstLen ≤ 48) (hd : 32 + sstLen ≤ d.size)
    (hq : 32 ≤ args.SSPQ.len) (hs : sstLen ≤ args.SST.len) :
    let out := Spec.GoModel.MLKEMECDH.copyHybridSecretsCore d args (sstLen : Int)
    out.size = d.size ∧
    (∀ k : Nat, k < 32 → getArr out (k : Int) = sGet args.SSPQ (k : Int)) ∧
    (∀ k : Nat, k < sstLen → getArr out ((32 + k : Nat) : Int) = sGet args.SST (k : Int)) := by
  dsimp only
  unfold Spec.GoModel.MLKEMECDH.copyHybridSecretsCore sLen
  simp only [Int.ofNat_eq_coe, show ¬ ((sstLen : Int) < 0) by omega, show ¬ ((48 : Int) < (sstLen : Int)) by omega,
    show ¬ ((args.SSPQ.len : Int) < 32) by omega, show ¬ ((args.SST.len : Int) < (sstLen : Int)) by omega,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have h1 := forRange_setArr_copy0 d 32 (fun i => sGet args.SSPQ i) (by omega)
  dsimp only at h1; rw [show ((32 : Nat) : Int) = 32 from rfl] at h1
  let mid := forRange 0 32 d (fun i a => setArr a i (sGet args.SSPQ i))
  have h2 := forRange_setArr_copy mid 32 sstLen (fun j => sGet args.SST j) (by dsimp only [mid]; rw [h1.1]; omega)
  dsimp only at h2; rw [show ((32 : Nat) : Int) = 32 from rfl] at h2
  exact ⟨by rw [h2.1, h1.1], fun k hk => by rw [h2.2.2 k (Or.inl hk), h1.2.1 k hk], h2.2.1⟩

private theorem mlkemecdh_copyPoints_aux
    (d : Array UInt8) (args : Spec.GoModel.MLKEMECDH.hybridCombinerArgs) (ctOff ptLen : Nat)
    (hco : ctOff ≤ 80) (hpl : ptLen ≤ 97) (hd : ctOff + 2 * ptLen ≤ d.size)
    (hc : ptLen ≤ args.CTT.len) (hp : ptLen ≤ args.PKT.len) :
    let out := Spec.GoModel.MLKEMECDH.copyHybridPointsCore d args (ctOff : Int) (ptLen : Int)
    out.size = d.size ∧
    (∀ k : Nat, k < ctOff → getArr out (k : Int) = getArr d (k : Int)) ∧
    (∀ k : Nat, k < ptLen → getArr out ((ctOff + k : Nat) : Int) = sGet args.CTT (k : Int)) ∧
    (∀ k : Nat, k < ptLen → getArr out ((ctOff + ptLen + k : Nat) : Int) = sGet args.PKT (k : Int)) := by
  dsimp only
  unfold Spec.GoModel.MLKEMECDH.copyHybridPointsCore sLen
  simp only [Int.ofNat_eq_coe, show ¬ ((ctOff : Int) < 0) by omega, show ¬ ((80 : Int) < (ctOff : Int)) by omega,
    show ¬ ((ptLen : Int) < 0) by omega, show ¬ ((97 : Int) < (ptLen : Int)) by omega,
    show ¬ ((args.CTT.len : Int) < (ptLen : Int)) by omega,
    show ¬ ((args.PKT.len : Int) < (ptLen : Int)) by omega,
    decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have h1 := forRange_setArr_copy d ctOff ptLen (fun m => sGet args.CTT m) (by omega)
  dsimp only at h1
  let mid := forRange 0 (ptLen : Int) d (fun m a => setArr a ((ctOff : Int) + m) (sGet args.CTT m))
  have h2 := forRange_setArr_copy mid (ctOff + ptLen) ptLen (fun p => sGet args.PKT p) (by dsimp only [mid]; rw [h1.1]; omega)
  dsimp only at h2
  have hadd : (ctOff : Int) + (ptLen : Int) = ((ctOff + ptLen : Nat) : Int) := by omega
  rw [hadd]
  exact ⟨by rw [h2.1, h1.1],
    fun k hk => by rw [h2.2.2 k (Or.inl (by omega)), h1.2.2 k (Or.inl hk)],
    fun k hk => by rw [h2.2.2 (ctOff + k) (Or.inl (by omega)), h1.2.1 k hk],
    h2.2.1⟩

private theorem mlkemecdh_write768Label_aux (m2 : Array UInt8) (hm2sz : 207 ≤ m2.size) :
    (∀ i : Nat, i < 194 → getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) (i : Int) = getArr m2 (i : Int)) ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 194 = 77 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 195 = 76 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 196 = 75 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 197 = 69 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 198 = 77 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 199 = 55 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 200 = 54 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 201 = 56 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 202 = 45 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 203 = 80 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 204 = 50 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 205 = 53 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2) 206 = 54 := by
  unfold Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore
  dsimp only
  have hb0 := getArr_setArr4 m2 194 195 196 197 77 76 75 69
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hb0
  generalize setArr (setArr (setArr (setArr m2 194 77) 195 76) 196 75) 197 69 = b0 at hb0 ⊢
  have hb1 := getArr_setArr4 b0 198 199 200 201 77 55 54 56
    (by rw [hb0.1]; omega) (by rw [hb0.1]; omega)
    (by rw [hb0.1]; omega) (by rw [hb0.1]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hb1
  generalize setArr (setArr (setArr (setArr b0 198 77) 199 55) 200 54) 201 56 = b1 at hb1 ⊢
  have hb2 := getArr_setArr4 b1 202 203 204 205 45 80 50 53
    (by rw [hb1.1, hb0.1]; omega) (by rw [hb1.1, hb0.1]; omega)
    (by rw [hb1.1, hb0.1]; omega) (by rw [hb1.1, hb0.1]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hb2
  generalize setArr (setArr (setArr (setArr b1 202 45) 203 80) 204 50) 205 53 = b2 at hb2 ⊢
  have hb3s : getArr (setArr b2 206 54) 206 = 54 :=
    getArr_setArr_same b2 206 54 (by omega) (by rw [hb2.1, hb1.1, hb0.1]; omega)
  have hb3n : ∀ j : Int, j ≠ 206 → getArr (setArr b2 206 54) j = getArr b2 j :=
    fun j hj => getArr_setArr_ne b2 206 j 54 hj.symm
  generalize setArr b2 206 54 = b3 at hb3s hb3n ⊢
  have hlt202 : ∀ j : Int, j < 202 → getArr b3 j = getArr b1 j := fun j hj => by
    rw [hb3n j (by omega), hb2.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
  have hlt198 : ∀ j : Int, j < 198 → getArr b3 j = getArr b0 j := fun j hj => by
    rw [hlt202 j (by omega), hb1.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
  refine ⟨fun i hi => by rw [hlt198 (i : Int) (by omega), hb0.2.2.2.2.2 (i : Int) (by omega) (by omega) (by omega) (by omega)],
    by rw [hlt198 194 (by omega), hb0.2.1],
    by rw [hlt198 195 (by omega), hb0.2.2.1],
    by rw [hlt198 196 (by omega), hb0.2.2.2.1],
    by rw [hlt198 197 (by omega), hb0.2.2.2.2.1],
    by rw [hlt202 198 (by omega), hb1.2.1],
    by rw [hlt202 199 (by omega), hb1.2.2.1],
    by rw [hlt202 200 (by omega), hb1.2.2.2.1],
    by rw [hlt202 201 (by omega), hb1.2.2.2.2.1],
    by rw [hb3n 202 (by omega), hb2.2.1],
    by rw [hb3n 203 (by omega), hb2.2.2.1],
    by rw [hb3n 204 (by omega), hb2.2.2.2.1],
    by rw [hb3n 205 (by omega), hb2.2.2.2.2.1],
    hb3s⟩

private theorem mlkemecdh_write1024Label_aux (m2 : Array UInt8) (hm2sz : 288 ≤ m2.size) :
    (∀ i : Nat, i < 274 → getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) (i : Int) = getArr m2 (i : Int)) ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 274 = 77 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 275 = 76 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 276 = 75 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 277 = 69 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 278 = 77 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 279 = 49 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 280 = 48 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 281 = 50 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 282 = 52 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 283 = 45 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 284 = 80 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 285 = 51 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 286 = 56 ∧
    getArr (Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2) 287 = 52 := by
  unfold Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore
  dsimp only
  have hb0 := getArr_setArr4 m2 274 275 276 277 77 76 75 69
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hb0
  generalize setArr (setArr (setArr (setArr m2 274 77) 275 76) 276 75) 277 69 = b0 at hb0 ⊢
  have hb1 := getArr_setArr4 b0 278 279 280 281 77 49 48 50
    (by rw [hb0.1]; omega) (by rw [hb0.1]; omega)
    (by rw [hb0.1]; omega) (by rw [hb0.1]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hb1
  generalize setArr (setArr (setArr (setArr b0 278 77) 279 49) 280 48) 281 50 = b1 at hb1 ⊢
  have hb2 := getArr_setArr4 b1 282 283 284 285 52 45 80 51
    (by rw [hb1.1, hb0.1]; omega) (by rw [hb1.1, hb0.1]; omega)
    (by rw [hb1.1, hb0.1]; omega) (by rw [hb1.1, hb0.1]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at hb2
  generalize setArr (setArr (setArr (setArr b1 282 52) 283 45) 284 80) 285 51 = b2 at hb2 ⊢
  have hb3s286 : getArr (setArr (setArr b2 286 56) 287 52) 286 = 56 := by
    rw [getArr_setArr_ne _ 287 286 _ (by omega),
        getArr_setArr_same b2 286 56 (by omega) (by rw [hb2.1, hb1.1, hb0.1]; omega)]
  have hb3s287 : getArr (setArr (setArr b2 286 56) 287 52) 287 = 52 :=
    getArr_setArr_same _ 287 52 (by omega) (by rw [size_setArr, hb2.1, hb1.1, hb0.1]; omega)
  have hlt286 : ∀ j : Int, j < 286 → getArr (setArr (setArr b2 286 56) 287 52) j = getArr b2 j := fun j hj => by
    rw [getArr_setArr_ne _ 287 j _ (by omega), getArr_setArr_ne b2 286 j _ (by omega)]
  generalize setArr (setArr b2 286 56) 287 52 = b3 at hb3s286 hb3s287 hlt286 ⊢
  have hlt282 : ∀ j : Int, j < 282 → getArr b3 j = getArr b1 j := fun j hj => by
    rw [hlt286 j (by omega), hb2.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
  have hlt278 : ∀ j : Int, j < 278 → getArr b3 j = getArr b0 j := fun j hj => by
    rw [hlt282 j (by omega), hb1.2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega)]
  refine ⟨fun i hi => by rw [hlt278 (i : Int) (by omega), hb0.2.2.2.2.2 (i : Int) (by omega) (by omega) (by omega) (by omega)],
    by rw [hlt278 274 (by omega), hb0.2.1],
    by rw [hlt278 275 (by omega), hb0.2.2.1],
    by rw [hlt278 276 (by omega), hb0.2.2.2.1],
    by rw [hlt278 277 (by omega), hb0.2.2.2.2.1],
    by rw [hlt282 278 (by omega), hb1.2.1],
    by rw [hlt282 279 (by omega), hb1.2.2.1],
    by rw [hlt282 280 (by omega), hb1.2.2.2.1],
    by rw [hlt282 281 (by omega), hb1.2.2.2.2.1],
    by rw [hlt286 282 (by omega), hb2.2.1],
    by rw [hlt286 283 (by omega), hb2.2.2.1],
    by rw [hlt286 284 (by omega), hb2.2.2.2.1],
    by rw [hlt286 285 (by omega), hb2.2.2.2.2.1],
    hb3s286, hb3s287⟩

-- Theorem 8.2: MLKEMECDH.buildHybridCombinerInputCore refines Spec.HybridKEM.mlkemECDHCombinerInput
-- byte-for-byte for BOTH MLKEM768-P256 (207 bytes) and MLKEM1024-P384 (288 bytes).
theorem mlkemecdh_combiner_and_pack_refines_spec
    (dst : Array UInt8) (hdst : 288 ≤ dst.size)
    (a768 : Spec.GoModel.MLKEMECDH.hybridCombinerArgs)
    (h768 : a768.SSPQ.len = 32 ∧ a768.SST.len = 32 ∧ a768.CTT.len = 65 ∧ a768.PKT.len = 65)
    (a1024 : Spec.GoModel.MLKEMECDH.hybridCombinerArgs)
    (h1024 : a1024.SSPQ.len = 32 ∧ a1024.SST.len = 48 ∧ a1024.CTT.len = 97 ∧ a1024.PKT.len = 97) :
    let r768 := Spec.GoModel.MLKEMECDH.buildHybridCombinerInputCore dst 1 a768
    let r1024 := Spec.GoModel.MLKEMECDH.buildHybridCombinerInputCore dst 2 a1024
    r768.2.2 = true ∧ r768.2.1 = 207 ∧
    arrBytes r768.1 207 =
      Spec.HybridKEM.mlkemECDHCombinerInput .mlkem768P256
        (sliceBytes a768.SSPQ 32) (sliceBytes a768.SST 32)
        (sliceBytes a768.CTT 65) (sliceBytes a768.PKT 65) ∧
    r1024.2.2 = true ∧ r1024.2.1 = 288 ∧
    arrBytes r1024.1 288 =
      Spec.HybridKEM.mlkemECDHCombinerInput .mlkem1024P384
        (sliceBytes a1024.SSPQ 32) (sliceBytes a1024.SST 48)
        (sliceBytes a1024.CTT 97) (sliceBytes a1024.PKT 97) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.MLKEMECDH.buildHybridCombinerInputCore Spec.GoModel.MLKEMECDH.buildHybrid768CombinerCore sLen
    simp [h768.1, h768.2.1, h768.2.2.1, h768.2.2.2]
  · unfold Spec.GoModel.MLKEMECDH.buildHybridCombinerInputCore Spec.GoModel.MLKEMECDH.buildHybrid768CombinerCore sLen
    simp [h768.1, h768.2.1, h768.2.2.1, h768.2.2.2]
  · unfold Spec.GoModel.MLKEMECDH.buildHybridCombinerInputCore Spec.GoModel.MLKEMECDH.buildHybrid768CombinerCore sLen
    simp only [beq_self_eq_true, ↓reduceIte, h768.1, h768.2.1, h768.2.2.1, h768.2.2.2,
      show (Int.ofNat 32 != 32) = false from rfl, show (Int.ofNat 65 != 65) = false from rfl,
      Bool.or_false, Bool.false_eq_true]
    rcases mlkemecdh_copySecrets_aux dst a768 32 (by omega) (by omega) (by omega) (by omega) with ⟨s1, gq, gt⟩
    rw [show ((32 : Nat) : Int) = 32 from rfl] at s1 gq gt
    let m1 := Spec.GoModel.MLKEMECDH.copyHybridSecretsCore dst a768 32
    rcases mlkemecdh_copyPoints_aux m1 a768 64 65 (by omega) (by omega) (by dsimp only [m1]; rw [s1]; omega) (by omega) (by omega) with ⟨s2, gpre, gc, gp⟩
    rw [show ((64 : Nat) : Int) = 64 from rfl, show ((65 : Nat) : Int) = 65 from rfl] at s2 gpre gc gp
    let m2 := Spec.GoModel.MLKEMECDH.copyHybridPointsCore m1 a768 64 65
    have hlbl768 := mlkemecdh_write768Label_aux m2 (by dsimp only [m2, m1]; rw [s2, s1]; omega)
    generalize Spec.GoModel.MLKEMECDH.writeHybrid768LabelCore m2 = out768 at hlbl768 ⊢
    unfold Spec.HybridKEM.mlkemECDHCombinerInput Spec.HybridKEM.mlkemECDHParams Spec.HybridKEM.mlkem768P256Label
    rw [show (207 : Nat) = 194 + 13 from rfl, arrBytes_add,
        show (194 : Nat) = 129 + 65 from rfl, arrBytes_add,
        show (129 : Nat) = 64 + 65 from rfl, arrBytes_add,
        show (64 : Nat) = 32 + 32 from rfl, arrBytes_add]
    simp only [List.append_assoc]
    refine append_congr ?_ (append_congr ?_ (append_congr ?_ (append_congr ?_ ?_)))
    · exact arrBytes_eq_sliceBytes out768 _ 32 (fun k hk => by rw [hlbl768.1 k (by omega), gpre k (by omega), gq k hk])
    · exact arrBytesRange_eq_sliceBytes out768 32 32 _ (fun k hk => by rw [hlbl768.1 (32 + k) (by omega), gpre (32 + k) (by omega), gt k hk])
    · exact arrBytesRange_eq_sliceBytes out768 64 65 _ (fun k hk => by rw [hlbl768.1 (64 + k) (by omega), gc k hk])
    · exact arrBytesRange_eq_sliceBytes out768 129 65 _ (fun k hk => by rw [hlbl768.1 (129 + k) (by omega), gp k hk])
    · change [(getArr out768 194).toNat, (getArr out768 195).toNat, (getArr out768 196).toNat, (getArr out768 197).toNat,
              (getArr out768 198).toNat, (getArr out768 199).toNat, (getArr out768 200).toNat, (getArr out768 201).toNat,
              (getArr out768 202).toNat, (getArr out768 203).toNat, (getArr out768 204).toNat, (getArr out768 205).toNat,
              (getArr out768 206).toNat] = _
      rw [hlbl768.2.1, hlbl768.2.2.1, hlbl768.2.2.2.1, hlbl768.2.2.2.2.1,
          hlbl768.2.2.2.2.2.1, hlbl768.2.2.2.2.2.2.1, hlbl768.2.2.2.2.2.2.2.1,
          hlbl768.2.2.2.2.2.2.2.2.1, hlbl768.2.2.2.2.2.2.2.2.2.1,
          hlbl768.2.2.2.2.2.2.2.2.2.2.1, hlbl768.2.2.2.2.2.2.2.2.2.2.2.1,
          hlbl768.2.2.2.2.2.2.2.2.2.2.2.2.1, hlbl768.2.2.2.2.2.2.2.2.2.2.2.2.2]
      rfl
  · unfold Spec.GoModel.MLKEMECDH.buildHybridCombinerInputCore Spec.GoModel.MLKEMECDH.buildHybrid1024CombinerCore sLen
    simp [h1024.1, h1024.2.1, h1024.2.2.1, h1024.2.2.2]
  · unfold Spec.GoModel.MLKEMECDH.buildHybridCombinerInputCore Spec.GoModel.MLKEMECDH.buildHybrid1024CombinerCore sLen
    simp [h1024.1, h1024.2.1, h1024.2.2.1, h1024.2.2.2]
  · unfold Spec.GoModel.MLKEMECDH.buildHybridCombinerInputCore Spec.GoModel.MLKEMECDH.buildHybrid1024CombinerCore sLen
    simp only [show ((2 : UInt8) == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      h1024.1, h1024.2.1, h1024.2.2.1, h1024.2.2.2,
      show (Int.ofNat 32 != 32) = false from rfl, show (Int.ofNat 48 != 48) = false from rfl,
      show (Int.ofNat 97 != 97) = false from rfl, Bool.or_false]
    rcases mlkemecdh_copySecrets_aux dst a1024 48 (by omega) (by omega) (by omega) (by omega) with ⟨s1, gq, gt⟩
    rw [show ((48 : Nat) : Int) = 48 from rfl] at s1 gq gt
    let m1 := Spec.GoModel.MLKEMECDH.copyHybridSecretsCore dst a1024 48
    rcases mlkemecdh_copyPoints_aux m1 a1024 80 97 (by omega) (by omega) (by dsimp only [m1]; rw [s1]; omega) (by omega) (by omega) with ⟨s2, gpre, gc, gp⟩
    rw [show ((80 : Nat) : Int) = 80 from rfl, show ((97 : Nat) : Int) = 97 from rfl] at s2 gpre gc gp
    let m2 := Spec.GoModel.MLKEMECDH.copyHybridPointsCore m1 a1024 80 97
    have hlbl1024 := mlkemecdh_write1024Label_aux m2 (by dsimp only [m2, m1]; rw [s2, s1]; omega)
    generalize Spec.GoModel.MLKEMECDH.writeHybrid1024LabelCore m2 = out1024 at hlbl1024 ⊢
    unfold Spec.HybridKEM.mlkemECDHCombinerInput Spec.HybridKEM.mlkemECDHParams Spec.HybridKEM.mlkem1024P384Label
    rw [show (288 : Nat) = 274 + 14 from rfl, arrBytes_add,
        show (274 : Nat) = 177 + 97 from rfl, arrBytes_add,
        show (177 : Nat) = 80 + 97 from rfl, arrBytes_add,
        show (80 : Nat) = 32 + 48 from rfl, arrBytes_add]
    simp only [List.append_assoc]
    refine append_congr ?_ (append_congr ?_ (append_congr ?_ (append_congr ?_ ?_)))
    · exact arrBytes_eq_sliceBytes out1024 _ 32 (fun k hk => by rw [hlbl1024.1 k (by omega), gpre k (by omega), gq k hk])
    · exact arrBytesRange_eq_sliceBytes out1024 32 48 _ (fun k hk => by rw [hlbl1024.1 (32 + k) (by omega), gpre (32 + k) (by omega), gt k hk])
    · exact arrBytesRange_eq_sliceBytes out1024 80 97 _ (fun k hk => by rw [hlbl1024.1 (80 + k) (by omega), gc k hk])
    · exact arrBytesRange_eq_sliceBytes out1024 177 97 _ (fun k hk => by rw [hlbl1024.1 (177 + k) (by omega), gp k hk])
    · change [(getArr out1024 274).toNat, (getArr out1024 275).toNat, (getArr out1024 276).toNat, (getArr out1024 277).toNat,
              (getArr out1024 278).toNat, (getArr out1024 279).toNat, (getArr out1024 280).toNat, (getArr out1024 281).toNat,
              (getArr out1024 282).toNat, (getArr out1024 283).toNat, (getArr out1024 284).toNat, (getArr out1024 285).toNat,
              (getArr out1024 286).toNat, (getArr out1024 287).toNat] = _
      rw [hlbl1024.2.1, hlbl1024.2.2.1, hlbl1024.2.2.2.1, hlbl1024.2.2.2.2.1,
          hlbl1024.2.2.2.2.2.1, hlbl1024.2.2.2.2.2.2.1, hlbl1024.2.2.2.2.2.2.2.1,
          hlbl1024.2.2.2.2.2.2.2.2.1, hlbl1024.2.2.2.2.2.2.2.2.2.1,
          hlbl1024.2.2.2.2.2.2.2.2.2.2.1, hlbl1024.2.2.2.2.2.2.2.2.2.2.2.1,
          hlbl1024.2.2.2.2.2.2.2.2.2.2.2.2.1, hlbl1024.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hlbl1024.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      rfl

#print axioms Spec.Refinement.RootProtocols.mlkemecdh_combiner_and_pack_refines_spec

-- =============================================================================
-- 9. OpenSSH (kem/hybrid/openssh) <-> Spec.HybridKEM
-- =============================================================================

-- Theorem 9.1: OpenSSH combiner input, seed split, and wire-length checks refine Spec.HybridKEM.
theorem openssh_combiner_and_seedSplit_refines_spec
    (dst pqS xS expS : Array UInt8)
    (hdst : 64 ≤ dst.size) (hpqS : 32 ≤ pqS.size) (hxS : 32 ≤ xS.size)
    (pqSS xSS : GoSlice UInt8) (hpq : pqSS.len = 32) (hx : xSS.len = 32)
    (pkLen ssLen ctLen : Int) :
    let c := Spec.GoModel.OpenSSH.buildOpenSSHCombinerInputCore dst pqSS xSS
    let sp := Spec.GoModel.OpenSSH.splitOpenSSHExpandedSeedCore pqS xS expS
    c.2 = true ∧
    arrBytes c.1 64 = Spec.HybridKEM.opensshCombinerInput (sliceBytes pqSS 32) (sliceBytes xSS 32) ∧
    arrBytes sp.1 32 ++ arrBytes sp.2 32 = arrBytes expS 64 ∧
    (Spec.GoModel.OpenSSH.validOpenSSHPKLenCore pkLen = true ↔ pkLen = (Spec.HybridKEM.opensshPKSize : Int)) ∧
    (Spec.GoModel.OpenSSH.validateOpenSSHEncapOutLensCore ssLen ctLen = true ↔
      ssLen = (Spec.HybridKEM.opensshSSSize : Int) ∧ ctLen = (Spec.HybridKEM.opensshCTSize : Int)) := by
  have hloop : ∀ n : Nat, n ≤ 32 →
      let out := forRange (0 : Int) (n : Int) dst (fun i d =>
        setArr (setArr d i (sGet pqSS i)) (32 + i) (sGet xSS i))
      out.size = dst.size ∧
      (∀ k : Nat, k < n → getArr out (k : Int) = sGet pqSS (k : Int) ∧
                          getArr out ((32 + k : Nat) : Int) = sGet xSS (k : Int)) := by
    intro n hn
    induction n with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      exact ⟨rfl, fun k hk => by omega⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨hsz, hget⟩
      dsimp only
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
          forRange_succ 0 (m : Int) _ _ (by omega)]
      let prev := forRange 0 (m : Int) dst (fun i d =>
        setArr (setArr d i (sGet pqSS i)) (32 + i) (sGet xSS i))
      let d0 := setArr prev (m : Int) (sGet pqSS (m : Int))
      have s0 : d0.size = dst.size := by dsimp only [d0]; rw [size_setArr, hsz]
      refine ⟨by rw [size_setArr, s0], fun k hk => ?_⟩
      by_cases hkm : k < m
      · rcases hget k hkm with ⟨g0, g1⟩
        exact ⟨by rw [getArr_setArr_ne d0 _ _ _ (by omega)]; dsimp only [d0]; rw [getArr_setArr_ne prev _ _ _ (by omega)]; exact g0,
               by rw [getArr_setArr_ne d0 _ _ _ (by omega)]; dsimp only [d0]; rw [getArr_setArr_ne prev _ _ _ (by omega)]; exact g1⟩
      · have heq : k = m := by omega
        subst heq
        exact ⟨by rw [getArr_setArr_ne d0 _ _ _ (by omega)]; dsimp only [d0]; exact getArr_setArr_same prev _ _ (by omega) (by rw [hsz]; omega),
               by rw [show ((32 + k : Nat) : Int) = 32 + (k : Int) by omega]; exact getArr_setArr_same d0 _ _ (by omega) (by rw [s0]; omega)⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.OpenSSH.buildOpenSSHCombinerInputCore sLen; simp [hpq, hx]
  · unfold Spec.GoModel.OpenSSH.buildOpenSSHCombinerInputCore sLen Spec.HybridKEM.opensshCombinerInput
    simp only [hpq, hx, show (Int.ofNat 32 != 32) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rcases hloop 32 (Nat.le_refl 32) with ⟨_, hget⟩
    rw [show ((32 : Nat) : Int) = 32 from rfl] at hget
    apply list_eq_of_getElem
    · simp [arrBytes_length, sliceBytes_length]
    · intro i hi1 hi2
      rw [arrBytes_length] at hi1; rw [arrBytes_getElem]
      by_cases hlt : i < 32
      · rw [(hget i hlt).1, List.getElem_append_left (by rw [sliceBytes_length]; exact hlt), sliceBytes_getElem]
      · rw [show (i : Int) = ((32 + (i - 32) : Nat) : Int) by omega, (hget (i - 32) (by omega)).2,
            List.getElem_append_right (by rw [sliceBytes_length]; omega), sliceBytes_getElem]
        simp [sliceBytes_length]
  · unfold Spec.GoModel.OpenSSH.splitOpenSSHExpandedSeedCore
    have h1 := forRange_setArr_copy0_int pqS 32 (by omega) (fun i => getArr expS i) hpqS
    dsimp only at h1
    have h2 := forRange_setArr_copy0_int xS 32 (by omega) (fun j => getArr expS (32 + j)) hxS
    dsimp only at h2
    apply list_eq_of_getElem
    · simp [arrBytes_length]
    · intro i hi1 hi2
      rw [arrBytes_length] at hi2; rw [arrBytes_getElem]
      by_cases hlt : i < 32
      · rw [List.getElem_append_left (by rw [arrBytes_length]; exact hlt), arrBytes_getElem, h1.2.1 i hlt]
      · rw [List.getElem_append_right (by rw [arrBytes_length]; omega), arrBytes_getElem]
        simp only [arrBytes_length]
        rw [h2.2.1 (i - 32) (by omega), show (32 : Int) + ((i - 32 : Nat) : Int) = (i : Int) by omega]
  · unfold Spec.GoModel.OpenSSH.validOpenSSHPKLenCore Spec.HybridKEM.opensshPKSize
      Spec.HybridKEM.opensshSNTRUPPKSize Spec.HybridKEM.opensshX25519Size
    simp [beq_iff_eq]
  · unfold Spec.GoModel.OpenSSH.validateOpenSSHEncapOutLensCore Spec.HybridKEM.opensshSSSize
      Spec.HybridKEM.opensshCTSize Spec.HybridKEM.opensshSNTRUPCTSize Spec.HybridKEM.opensshX25519Size
    simp [Bool.and_eq_true, beq_iff_eq]

#print axioms Spec.Refinement.RootProtocols.openssh_combiner_and_seedSplit_refines_spec

-- Theorem 9.2: OpenSSH PK & CT pack/split roundtrips refine Spec.HybridKEM.opensshPackPK/CT.
theorem openssh_pack_split_roundtrip_refines_spec
    (dstPK dstCT pqOutPK xOutPK pqOutCT xOutCT : Array UInt8)
    (hdPK : dstPK.size = 1190) (hdCT : dstCT.size = 1071)
    (hpqO1 : 1158 ≤ pqOutPK.size) (hxO1 : 32 ≤ xOutPK.size)
    (hpqO2 : 1039 ≤ pqOutCT.size) (hxO2 : 32 ≤ xOutCT.size)
    (pqPK xPK pqCT xCT : GoSlice UInt8)
    (hpqPK : pqPK.len = 1158) (hxPK : xPK.len = 32)
    (hpqCT : pqCT.len = 1039) (hxCT : xCT.len = 32) :
    let pk := Spec.GoModel.OpenSSH.packOpenSSHPublicKeyCore dstPK pqPK xPK
    let spPK := Spec.GoModel.OpenSSH.splitOpenSSHPublicKeyCore pqOutPK xOutPK (sliceOf pk.1)
    let ct := Spec.GoModel.OpenSSH.packOpenSSHCiphertextCore dstCT pqCT xCT
    let spCT := Spec.GoModel.OpenSSH.splitOpenSSHCiphertextCore pqOutCT xOutCT (sliceOf ct.1)
    pk.2 = true ∧ spPK.2.2 = true ∧
    arrBytes pk.1 1190 = Spec.HybridKEM.opensshPackPK (sliceBytes pqPK 1158) (sliceBytes xPK 32) ∧
    arrBytes spPK.1 1158 = sliceBytes pqPK 1158 ∧ arrBytes spPK.2.1 32 = sliceBytes xPK 32 ∧
    ct.2 = true ∧ spCT.2.2 = true ∧
    arrBytes ct.1 1071 = Spec.HybridKEM.opensshPackCT (sliceBytes pqCT 1039) (sliceBytes xCT 32) ∧
    arrBytes spCT.1 1039 = sliceBytes pqCT 1039 ∧ arrBytes spCT.2.1 32 = sliceBytes xCT 32 := by
  have hpk :
      let pk := Spec.GoModel.OpenSSH.packOpenSSHPublicKeyCore dstPK pqPK xPK
      pk.2 = true ∧ pk.1.size = 1190 ∧
      (∀ k : Nat, k < 1158 → getArr pk.1 (k : Int) = sGet pqPK (k : Int)) ∧
      (∀ k : Nat, k < 32 → getArr pk.1 ((1158 + k : Nat) : Int) = sGet xPK (k : Int)) := by
    dsimp only
    unfold Spec.GoModel.OpenSSH.packOpenSSHPublicKeyCore sLen
    simp only [hpqPK, hxPK, show (Int.ofNat 1158 != 1158) = false from rfl,
      show (Int.ofNat 32 != 32) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have h1 := forRange_setArr_copy0_int dstPK 1158 (by omega) (fun i => sGet pqPK i) (by omega)
    dsimp only at h1
    generalize forRange 0 1158 dstPK (fun i d => setArr d i (sGet pqPK i)) = mid at h1 ⊢
    have h2 := forRange_setArr_copy_int mid 1158 32 (by omega) (by omega) (fun j => sGet xPK j) (by rw [h1.1]; omega)
    dsimp only at h2
    refine ⟨trivial, by rw [h2.1, h1.1, hdPK], fun k hk => by rw [h2.2.2 k (Or.inl hk), h1.2.1 k hk], ?_⟩
    intro k hk; rw [show ((1158 + k : Nat) : Int) = 1158 + (k : Int) by omega]; exact h2.2.1 k hk
  have hct :
      let ct := Spec.GoModel.OpenSSH.packOpenSSHCiphertextCore dstCT pqCT xCT
      ct.2 = true ∧ ct.1.size = 1071 ∧
      (∀ k : Nat, k < 1039 → getArr ct.1 (k : Int) = sGet pqCT (k : Int)) ∧
      (∀ k : Nat, k < 32 → getArr ct.1 ((1039 + k : Nat) : Int) = sGet xCT (k : Int)) := by
    dsimp only
    unfold Spec.GoModel.OpenSSH.packOpenSSHCiphertextCore sLen
    simp only [hpqCT, hxCT, show (Int.ofNat 1039 != 1039) = false from rfl,
      show (Int.ofNat 32 != 32) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have h1 := forRange_setArr_copy0_int dstCT 1039 (by omega) (fun i => sGet pqCT i) (by omega)
    dsimp only at h1
    generalize forRange 0 1039 dstCT (fun i d => setArr d i (sGet pqCT i)) = mid at h1 ⊢
    have h2 := forRange_setArr_copy_int mid 1039 32 (by omega) (by omega) (fun j => sGet xCT j) (by rw [h1.1]; omega)
    dsimp only at h2
    refine ⟨trivial, by rw [h2.1, h1.1, hdCT], fun k hk => by rw [h2.2.2 k (Or.inl hk), h1.2.1 k hk], ?_⟩
    intro k hk; rw [show ((1039 + k : Nat) : Int) = 1039 + (k : Int) by omega]; exact h2.2.1 k hk
  dsimp only at hpk hct ⊢
  let pk1 := (Spec.GoModel.OpenSSH.packOpenSSHPublicKeyCore dstPK pqPK xPK).1
  let ct1 := (Spec.GoModel.OpenSSH.packOpenSSHCiphertextCore dstCT pqCT xCT).1
  have hpkSz : pk1.size = 1190 := hpk.2.1
  have hctSz : ct1.size = 1071 := hct.2.1
  have hpkBytes : arrBytes pk1 1190 = Spec.HybridKEM.opensshPackPK (sliceBytes pqPK 1158) (sliceBytes xPK 32) := by
    unfold Spec.HybridKEM.opensshPackPK
    apply list_eq_of_getElem
    · simp [arrBytes_length, sliceBytes_length]
    · intro i hi1 hi2
      rw [arrBytes_length] at hi1; rw [arrBytes_getElem]
      by_cases hlt : i < 1158
      · rw [hpk.2.2.1 i hlt, List.getElem_append_left (by rw [sliceBytes_length]; exact hlt), sliceBytes_getElem]
      · rw [show (i : Int) = ((1158 + (i - 1158) : Nat) : Int) by omega, hpk.2.2.2 (i - 1158) (by omega),
            List.getElem_append_right (by rw [sliceBytes_length]; omega), sliceBytes_getElem]
        simp [sliceBytes_length]
  have hctBytes : arrBytes ct1 1071 = Spec.HybridKEM.opensshPackCT (sliceBytes pqCT 1039) (sliceBytes xCT 32) := by
    unfold Spec.HybridKEM.opensshPackCT
    apply list_eq_of_getElem
    · simp [arrBytes_length, sliceBytes_length]
    · intro i hi1 hi2
      rw [arrBytes_length] at hi1; rw [arrBytes_getElem]
      by_cases hlt : i < 1039
      · rw [hct.2.2.1 i hlt, List.getElem_append_left (by rw [sliceBytes_length]; exact hlt), sliceBytes_getElem]
      · rw [show (i : Int) = ((1039 + (i - 1039) : Nat) : Int) by omega, hct.2.2.2 (i - 1039) (by omega),
            List.getElem_append_right (by rw [sliceBytes_length]; omega), sliceBytes_getElem]
        simp [sliceBytes_length]
  have hspPK : let sp := Spec.GoModel.OpenSSH.splitOpenSSHPublicKeyCore pqOutPK xOutPK (sliceOf pk1)
      sp.2.2 = true ∧ arrBytes sp.1 1158 = sliceBytes pqPK 1158 ∧ arrBytes sp.2.1 32 = sliceBytes xPK 32 := by
    dsimp only
    unfold Spec.GoModel.OpenSSH.splitOpenSSHPublicKeyCore sLen
    have hslPK : (sliceOf pk1).len = 1190 := hpkSz
    simp only [hslPK, show (Int.ofNat 1190 != 1190) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have h1 := forRange_setArr_copy0_int pqOutPK 1158 (by omega) (fun i => sGet (sliceOf pk1) i) hpqO1
    dsimp only at h1
    have h2 := forRange_setArr_copy0_int xOutPK 32 (by omega) (fun j => sGet (sliceOf pk1) (1158 + j)) hxO1
    dsimp only at h2
    refine ⟨trivial, ?_, ?_⟩
    · apply list_eq_of_getElem _ _ (by simp [arrBytes_length, sliceBytes_length])
      intro i hi1 hi2; rw [arrBytes_length] at hi1; rw [arrBytes_getElem, sliceBytes_getElem]
      rw [h1.2.1 i hi1, sGet_sliceOf pk1 i (by omega), hpk.2.2.1 i hi1]
    · apply list_eq_of_getElem _ _ (by simp [arrBytes_length, sliceBytes_length])
      intro i hi1 hi2; rw [arrBytes_length] at hi1; rw [arrBytes_getElem, sliceBytes_getElem]
      rw [h2.2.1 i hi1, show (1158 : Int) + (i : Int) = ((1158 + i : Nat) : Int) by omega,
          sGet_sliceOf pk1 (1158 + i) (by omega), hpk.2.2.2 i hi1]
  have hspCT : let sp := Spec.GoModel.OpenSSH.splitOpenSSHCiphertextCore pqOutCT xOutCT (sliceOf ct1)
      sp.2.2 = true ∧ arrBytes sp.1 1039 = sliceBytes pqCT 1039 ∧ arrBytes sp.2.1 32 = sliceBytes xCT 32 := by
    dsimp only
    unfold Spec.GoModel.OpenSSH.splitOpenSSHCiphertextCore sLen
    have hslCT : (sliceOf ct1).len = 1071 := hctSz
    simp only [hslCT, show (Int.ofNat 1071 != 1071) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have h1 := forRange_setArr_copy0_int pqOutCT 1039 (by omega) (fun i => sGet (sliceOf ct1) i) hpqO2
    dsimp only at h1
    have h2 := forRange_setArr_copy0_int xOutCT 32 (by omega) (fun j => sGet (sliceOf ct1) (1039 + j)) hxO2
    dsimp only at h2
    refine ⟨trivial, ?_, ?_⟩
    · apply list_eq_of_getElem _ _ (by simp [arrBytes_length, sliceBytes_length])
      intro i hi1 hi2; rw [arrBytes_length] at hi1; rw [arrBytes_getElem, sliceBytes_getElem]
      rw [h1.2.1 i hi1, sGet_sliceOf ct1 i (by omega), hct.2.2.1 i hi1]
    · apply list_eq_of_getElem _ _ (by simp [arrBytes_length, sliceBytes_length])
      intro i hi1 hi2; rw [arrBytes_length] at hi1; rw [arrBytes_getElem, sliceBytes_getElem]
      rw [h2.2.1 i hi1, show (1039 : Int) + (i : Int) = ((1039 + i : Nat) : Int) by omega,
          sGet_sliceOf ct1 (1039 + i) (by omega), hct.2.2.2 i hi1]
  exact ⟨hpk.1, hspPK.1, hpkBytes, hspPK.2.1, hspPK.2.2, hct.1, hspCT.1, hctBytes, hspCT.2.1, hspCT.2.2⟩

#print axioms Spec.Refinement.RootProtocols.openssh_pack_split_roundtrip_refines_spec

-- =============================================================================
-- 10. MLDSAEd25519 (sign/hybrid/mldsaed25519) <-> Spec.HybridSign
-- =============================================================================

private theorem mldsaEd25519_header_aux
    (dstM pre lbl : Array UInt8) (ctx : GoSlice UInt8)
    (hdstM : 382 ≤ dstM.size) (hctx : ctx.len ≤ 255) :
    let hdr := Spec.GoModel.MLDSAEd25519.encodeComposite25519HeaderCore dstM pre lbl ctx
    hdr.2.2 = true ∧ hdr.2.1 = 63 + (ctx.len : Int) ∧ hdr.1.size = dstM.size ∧
    (∀ k : Nat, k < 32 → getArr hdr.1 (k : Int) = getArr pre (k : Int)) ∧
    (∀ k : Nat, k < 30 → getArr hdr.1 ((32 + k : Nat) : Int) = getArr lbl (k : Int)) ∧
    (getArr hdr.1 62).toNat = ctx.len ∧
    (∀ k : Nat, k < ctx.len → getArr hdr.1 ((63 + k : Nat) : Int) = sGet ctx (k : Int)) := by
  dsimp only
  unfold Spec.GoModel.MLDSAEd25519.encodeComposite25519HeaderCore sLen
  simp only [Int.ofNat_eq_coe, show ¬ ((255 : Int) < (ctx.len : Int)) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  have h1 := forRange_setArr_copy0_int dstM 32 (by omega) (fun i => getArr pre i) (by omega)
  dsimp only at h1
  generalize forRange 0 32 dstM (fun i d => setArr d i (getArr pre i)) = m1 at h1 ⊢
  have h2 := forRange_setArr_copy_int m1 32 30 (by omega) (by omega) (fun j => getArr lbl j) (by rw [h1.1]; omega)
  dsimp only at h2
  generalize forRange 0 30 m1 (fun j d => setArr d (32 + j) (getArr lbl j)) = m2 at h2 ⊢
  have sm3 : (setArr m2 62 (u8 (ctx.len : Int))).size = dstM.size := by rw [size_setArr, h2.1, h1.1]
  have hm3s : getArr (setArr m2 62 (u8 (ctx.len : Int))) 62 = u8 (ctx.len : Int) :=
    getArr_setArr_same m2 62 _ (by omega) (by rw [h2.1, h1.1]; omega)
  have hm3n : ∀ j : Int, j ≠ 62 → getArr (setArr m2 62 (u8 (ctx.len : Int))) j = getArr m2 j :=
    fun j hj => getArr_setArr_ne m2 62 j _ hj.symm
  generalize setArr m2 62 (u8 (ctx.len : Int)) = m3 at sm3 hm3s hm3n ⊢
  have h3 := forRange_setArr_copy_int m3 63 (ctx.len : Int) (by omega) (by omega) (fun m => sGet ctx m) (by rw [sm3]; omega)
  dsimp only at h3
  have hu8c : (u8 (ctx.len : Int)).toNat = ctx.len := by
    unfold u8; change (BitVec.ofInt 8 (ctx.len : Int)).toNat = ctx.len
    rw [BitVec.toNat_ofInt]; omega
  refine ⟨trivial, trivial, by rw [h3.1, sm3], ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [h3.2.2 k (Or.inl (by omega)), hm3n (k : Int) (by omega),
        h2.2.2 k (Or.inl (by omega)), h1.2.1 k hk]
  · intro k hk
    rw [h3.2.2 (32 + k) (Or.inl (by omega)), hm3n ((32 + k : Nat) : Int) (by omega),
        show ((32 + k : Nat) : Int) = 32 + (k : Int) by omega, h2.2.1 k hk]
  · rw [show (62 : Int) = ((62 : Nat) : Int) from rfl, h3.2.2 62 (Or.inl (by omega))]
    rw [show ((62 : Nat) : Int) = 62 from rfl, hm3s, hu8c]
  · intro k hk
    rw [show ((63 + k : Nat) : Int) = 63 + (k : Int) by omega]; exact h3.2.1 k (by omega)

-- Theorem 10.1: MLDSAEd25519 M' framing and label-length encoding refine Spec.HybridSign.
theorem mldsaEd25519_mprime_and_labelLen_refines_spec
    (dstLbl dstM pre lbl dig : Array UInt8) (ctx : GoSlice UInt8)
    (hdstL : 2 ≤ dstLbl.size) (hdstM : 382 ≤ dstM.size) (hctx : ctx.len ≤ 255) :
    let ll := Spec.GoModel.MLDSAEd25519.encodeComposite25519LabelLenCore dstLbl
    let hdr := Spec.GoModel.MLDSAEd25519.encodeComposite25519HeaderCore dstM pre lbl ctx
    let full := Spec.GoModel.MLDSAEd25519.appendComposite25519DigestCore hdr.1 hdr.2.1 dig
    arrBytes ll.1 2 = Spec.HybridSign.compositeLabelLenBE ∧ ll.2 = 30 ∧
    hdr.2.2 = true ∧ full.2.2 = true ∧
    full.2.1 = 63 + (ctx.len : Int) + 64 ∧
    arrBytes full.1 full.2.1.toNat =
      Spec.HybridSign.buildCompositeMPrime
        (arrBytes pre 32) (arrBytes lbl 30) (sliceBytes ctx ctx.len) (arrBytes dig 64) := by
  dsimp only
  have hll : arrBytes (Spec.GoModel.MLDSAEd25519.encodeComposite25519LabelLenCore dstLbl).1 2 =
      Spec.HybridSign.compositeLabelLenBE ∧
      (Spec.GoModel.MLDSAEd25519.encodeComposite25519LabelLenCore dstLbl).2 = 30 := by
    unfold Spec.GoModel.MLDSAEd25519.encodeComposite25519LabelLenCore Spec.HybridSign.compositeLabelLenBE
    rw [arrBytes_2]
    rw [getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega),
        getArr_setArr_same _ 1 _ (by omega) (by rw [size_setArr]; omega)]
    exact ⟨rfl, rfl⟩
  have hhdr := mldsaEd25519_header_aux dstM pre lbl ctx hdstM hctx
  dsimp only at hhdr
  have hcEnd : (Spec.GoModel.MLDSAEd25519.encodeComposite25519HeaderCore dstM pre lbl ctx).2.1 = ((63 + ctx.len : Nat) : Int) := by
    rw [hhdr.2.1]; omega
  refine ⟨hll.1, hll.2, hhdr.1, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.MLDSAEd25519.appendComposite25519DigestCore
    rw [hcEnd]; simp only [show ¬ (((63 + ctx.len : Nat) : Int) < 63) by omega,
      show ¬ ((318 : Int) < ((63 + ctx.len : Nat) : Int)) by omega,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  · unfold Spec.GoModel.MLDSAEd25519.appendComposite25519DigestCore
    rw [hcEnd]; simp only [show ¬ (((63 + ctx.len : Nat) : Int) < 63) by omega,
      show ¬ ((318 : Int) < ((63 + ctx.len : Nat) : Int)) by omega,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    omega
  · unfold Spec.GoModel.MLDSAEd25519.appendComposite25519DigestCore
    rw [hcEnd]; simp only [show ¬ (((63 + ctx.len : Nat) : Int) < 63) by omega,
      show ¬ ((318 : Int) < ((63 + ctx.len : Nat) : Int)) by omega,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have h4 := forRange_setArr_copy_int (Spec.GoModel.MLDSAEd25519.encodeComposite25519HeaderCore dstM pre lbl ctx).1
      ((63 + ctx.len : Nat) : Int) 64 (by omega) (by omega) (fun p => getArr dig p) (by rw [hhdr.2.2.1]; omega)
    dsimp only at h4
    generalize forRange 0 64 (Spec.GoModel.MLDSAEd25519.encodeComposite25519HeaderCore dstM pre lbl ctx).1
      (fun p d => setArr d (((63 + ctx.len : Nat) : Int) + p) (getArr dig p)) = fullArr at h4 ⊢
    have htotNat : ((((63 + ctx.len : Nat) : Int) + 64)).toNat = 63 + ctx.len + 64 := by omega
    rw [htotNat]
    unfold Spec.HybridSign.buildCompositeMPrime
    rw [sliceBytes_length, arrBytes_add fullArr (63 + ctx.len) 64, arrBytes_add fullArr 63 ctx.len,
        show (63 : Nat) = 62 + 1 from rfl, arrBytes_add fullArr 62 1,
        show (62 : Nat) = 32 + 30 from rfl, arrBytes_add fullArr 32 30]
    simp only [List.append_assoc]
    refine append_congr ?_ (append_congr ?_ (append_congr ?_ (append_congr ?_ ?_)))
    · exact arrBytes_eq_arrBytes fullArr pre 32 (fun k hk => by rw [h4.2.2 k (Or.inl (by omega)), hhdr.2.2.2.1 k hk])
    · exact arrBytesRange_eq_arrBytes fullArr lbl 32 30 (fun k hk => by rw [h4.2.2 (32 + k) (Or.inl (by omega)), hhdr.2.2.2.2.1 k hk])
    · change [(getArr fullArr 62).toNat] = [ctx.len]
      rw [show (62 : Int) = ((62 : Nat) : Int) from rfl, h4.2.2 62 (Or.inl (by omega)),
          show ((62 : Nat) : Int) = 62 from rfl, hhdr.2.2.2.2.2.1]
    · exact arrBytesRange_eq_sliceBytes fullArr 63 ctx.len ctx (fun k hk => by rw [h4.2.2 (63 + k) (Or.inl (by omega)), hhdr.2.2.2.2.2.2 k hk])
    · exact arrBytesRange_eq_arrBytes fullArr dig (63 + ctx.len) 64 (fun k hk => by
        rw [show ((63 + ctx.len + k : Nat) : Int) = ((63 + ctx.len : Nat) : Int) + (k : Int) by omega]
        exact h4.2.1 k hk)

#print axioms Spec.Refinement.RootProtocols.mldsaEd25519_mprime_and_labelLen_refines_spec

-- Theorem 10.2: MLDSAEd25519 option, seed split, key/sig packing, and sig split refine Spec.HybridSign.
theorem mldsaEd25519_seed_key_sig_option_refines_spec
    (ctxLen pqSL edSL rootSL sigLen : Int) (hpq0 : 0 ≤ pqSL) (hed0 : 0 ≤ edSL) (hroot0 : 0 ≤ rootSL)
    (extMu : Bool) (ph hID : UInt8)
    (pqS edS expS dstPK : Array UInt8) (hpqS : 32 ≤ pqS.size) (hedS : 32 ≤ edS.size) (hdPK : 1984 ≤ dstPK.size)
    (pqPK edPK : GoSlice UInt8) (hpqPK : pqPK.len = 1952) (hedPK : edPK.len = 32) :
    Spec.GoModel.MLDSAEd25519.validateComposite25519OptionCore ctxLen extMu ph hID =
      Spec.HybridSign.validCompositeOption ctxLen extMu ph.toNat hID.toNat ∧
    Spec.GoModel.MLDSAEd25519.validateComposite25519SeedsCore pqSL edSL rootSL =
      Spec.HybridSign.validCompositeSeedLens .mldsa65Ed25519 pqSL.toNat edSL.toNat rootSL.toNat ∧
    (let sp := Spec.GoModel.MLDSAEd25519.splitComposite25519ExpandedSeedCore pqS edS expS
     arrBytes sp.1 32 ++ arrBytes sp.2 32 = arrBytes expS 64) ∧
    (let pk := Spec.GoModel.MLDSAEd25519.packComposite25519PublicKeyCore dstPK pqPK edPK
     pk.2 = true ∧ arrBytes pk.1 1984 = sliceBytes pqPK 1952 ++ sliceBytes edPK 32) ∧
    ((Spec.GoModel.MLDSAEd25519.validateComposite25519SigSplitCore sigLen).2.2 = true ↔
      sigLen = ((Spec.HybridSign.compositeParams .mldsa65Ed25519).sigSize : Int)) := by
  have hu8z : ∀ x : UInt8, (x == 0) = (x.toNat == 0) := fun x => by
    cases h : (x == 0)
    · have hne : x.toNat ≠ 0 := fun h0 => by
        have : x = 0 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h0); subst this; cases h
      simp [hne]
    · have := eq_of_beq h; subst this; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.MLDSAEd25519.validateComposite25519OptionCore Spec.HybridSign.validCompositeOption
    have hph : (ph != 0) = !(ph.toNat == 0) := by rw [← hu8z]; rfl
    have hh : (hID != 0) = !(hID.toNat == 0) := by rw [← hu8z]; rfl
    rw [hph, hh]
    by_cases h1 : ctxLen < 0
    · simp [h1, show ¬ (0 ≤ ctxLen) by omega]
    · by_cases h2 : 255 < ctxLen
      · simp [h1, h2, show ¬ (ctxLen ≤ 255) by omega]
      · simp only [h1, h2, show 0 ≤ ctxLen by omega, show ctxLen ≤ 255 by omega,
          decide_false, decide_true, Bool.or_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
        cases extMu <;> cases (ph.toNat == 0) <;> cases (hID.toNat == 0) <;> decide
  · unfold Spec.GoModel.MLDSAEd25519.validateComposite25519SeedsCore Spec.HybridSign.validCompositeSeedLens
      Spec.HybridSign.compositeParams
    have hi32 : ∀ x : Int, 0 ≤ x → (x == 32) = (x.toNat == 32) := fun x hx => by
      by_cases h : x = 32
      · subst h; rfl
      · have hne : x.toNat ≠ 32 := by omega
        have hb : (x == 32) = false := Bool.eq_false_iff.mpr (fun q => h (eq_of_beq q))
        simp [hb, hne]
    have h1 : (pqSL != 32) = (pqSL.toNat != 32) := by
      simp only [bne, hi32 pqSL hpq0]
    have h2 : (edSL != 32) = (edSL.toNat != 32) := by
      simp only [bne, hi32 edSL hed0]
    rw [h1, h2, hi32 rootSL hroot0]
  · dsimp only
    unfold Spec.GoModel.MLDSAEd25519.splitComposite25519ExpandedSeedCore
    have h1 := forRange_setArr_copy0_int pqS 32 (by omega) (fun i => getArr expS i) hpqS
    dsimp only at h1
    have h2 := forRange_setArr_copy0_int edS 32 (by omega) (fun j => getArr expS (32 + j)) hedS
    dsimp only at h2
    apply list_eq_of_getElem _ _ (by simp [arrBytes_length])
    intro i hi1 hi2; rw [arrBytes_length] at hi2; rw [arrBytes_getElem]
    by_cases hlt : i < 32
    · rw [List.getElem_append_left (by rw [arrBytes_length]; exact hlt), arrBytes_getElem, h1.2.1 i hlt]
    · rw [List.getElem_append_right (by rw [arrBytes_length]; omega), arrBytes_getElem]
      simp only [arrBytes_length]
      rw [h2.2.1 (i - 32) (by omega), show (32 : Int) + ((i - 32 : Nat) : Int) = (i : Int) by omega]
  · dsimp only
    unfold Spec.GoModel.MLDSAEd25519.packComposite25519PublicKeyCore sLen
    simp only [hpqPK, hedPK, show (Int.ofNat 1952 != 1952) = false from rfl,
      show (Int.ofNat 32 != 32) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have h1 := forRange_setArr_copy0_int dstPK 1952 (by omega) (fun i => sGet pqPK i) (by omega)
    dsimp only at h1
    generalize forRange 0 1952 dstPK (fun i d => setArr d i (sGet pqPK i)) = mid at h1 ⊢
    have h2 := forRange_setArr_copy_int mid 1952 32 (by omega) (by omega) (fun j => sGet edPK j) (by rw [h1.1]; omega)
    dsimp only at h2
    refine ⟨trivial, ?_⟩
    apply list_eq_of_getElem _ _ (by simp [arrBytes_length, sliceBytes_length])
    intro i hi1 hi2; rw [arrBytes_length] at hi1; rw [arrBytes_getElem]
    by_cases hlt : i < 1952
    · rw [h2.2.2 i (Or.inl hlt), h1.2.1 i hlt,
          List.getElem_append_left (by rw [sliceBytes_length]; exact hlt), sliceBytes_getElem]
    · rw [show (i : Int) = 1952 + ((i - 1952 : Nat) : Int) by omega, h2.2.1 (i - 1952) (by omega),
          List.getElem_append_right (by rw [sliceBytes_length]; omega), sliceBytes_getElem]
      simp [sliceBytes_length]
  · unfold Spec.GoModel.MLDSAEd25519.validateComposite25519SigSplitCore
      Spec.GoModel.MLDSAEd25519.validComposite25519SigLenCore Spec.HybridSign.compositeParams
    by_cases h : sigLen = 3373
    · subst h; simp
    · have hb : (sigLen == 3373) = false := Bool.eq_false_iff.mpr (fun q => h (eq_of_beq q))
      simp [hb, h]

#print axioms Spec.Refinement.RootProtocols.mldsaEd25519_seed_key_sig_option_refines_spec

-- =============================================================================
-- 11. MLDSAEd448 (sign/hybrid/mldsaed448) <-> Spec.HybridSign
-- =============================================================================

private theorem mldsaEd448_header_aux
    (dstM pre lbl : Array UInt8) (ctx : GoSlice UInt8)
    (hdstM : 382 ≤ dstM.size) (hctx : ctx.len ≤ 255) :
    let hdr := Spec.GoModel.MLDSAEd448.encodeComposite448HeaderCore dstM pre lbl ctx
    hdr.2.2 = true ∧ hdr.2.1 = 63 + (ctx.len : Int) ∧ hdr.1.size = dstM.size ∧
    (∀ k : Nat, k < 32 → getArr hdr.1 (k : Int) = getArr pre (k : Int)) ∧
    (∀ k : Nat, k < 30 → getArr hdr.1 ((32 + k : Nat) : Int) = getArr lbl (k : Int)) ∧
    (getArr hdr.1 62).toNat = ctx.len ∧
    (∀ k : Nat, k < ctx.len → getArr hdr.1 ((63 + k : Nat) : Int) = sGet ctx (k : Int)) := by
  dsimp only
  unfold Spec.GoModel.MLDSAEd448.encodeComposite448HeaderCore sLen
  simp only [Int.ofNat_eq_coe, show ¬ ((255 : Int) < (ctx.len : Int)) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
  have h1 := forRange_setArr_copy0_int dstM 32 (by omega) (fun i => getArr pre i) (by omega)
  dsimp only at h1
  generalize forRange 0 32 dstM (fun i d => setArr d i (getArr pre i)) = m1 at h1 ⊢
  have h2 := forRange_setArr_copy_int m1 32 30 (by omega) (by omega) (fun j => getArr lbl j) (by rw [h1.1]; omega)
  dsimp only at h2
  generalize forRange 0 30 m1 (fun j d => setArr d (32 + j) (getArr lbl j)) = m2 at h2 ⊢
  have sm3 : (setArr m2 62 (u8 (ctx.len : Int))).size = dstM.size := by rw [size_setArr, h2.1, h1.1]
  have hm3s : getArr (setArr m2 62 (u8 (ctx.len : Int))) 62 = u8 (ctx.len : Int) :=
    getArr_setArr_same m2 62 _ (by omega) (by rw [h2.1, h1.1]; omega)
  have hm3n : ∀ j : Int, j ≠ 62 → getArr (setArr m2 62 (u8 (ctx.len : Int))) j = getArr m2 j :=
    fun j hj => getArr_setArr_ne m2 62 j _ hj.symm
  generalize setArr m2 62 (u8 (ctx.len : Int)) = m3 at sm3 hm3s hm3n ⊢
  have h3 := forRange_setArr_copy_int m3 63 (ctx.len : Int) (by omega) (by omega) (fun m => sGet ctx m) (by rw [sm3]; omega)
  dsimp only at h3
  have hu8c : (u8 (ctx.len : Int)).toNat = ctx.len := by
    unfold u8; change (BitVec.ofInt 8 (ctx.len : Int)).toNat = ctx.len
    rw [BitVec.toNat_ofInt]; omega
  refine ⟨trivial, trivial, by rw [h3.1, sm3], ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [h3.2.2 k (Or.inl (by omega)), hm3n (k : Int) (by omega),
        h2.2.2 k (Or.inl (by omega)), h1.2.1 k hk]
  · intro k hk
    rw [h3.2.2 (32 + k) (Or.inl (by omega)), hm3n ((32 + k : Nat) : Int) (by omega),
        show ((32 + k : Nat) : Int) = 32 + (k : Int) by omega, h2.2.1 k hk]
  · rw [show (62 : Int) = ((62 : Nat) : Int) from rfl, h3.2.2 62 (Or.inl (by omega))]
    rw [show ((62 : Nat) : Int) = 62 from rfl, hm3s, hu8c]
  · intro k hk
    rw [show ((63 + k : Nat) : Int) = 63 + (k : Int) by omega]; exact h3.2.1 k (by omega)

-- Theorem 11.1: MLDSAEd448 M' framing and label-length encoding refine Spec.HybridSign.
theorem mldsaEd448_mprime_and_labelLen_refines_spec
    (dstLbl dstM pre lbl dig : Array UInt8) (ctx : GoSlice UInt8)
    (hdstL : 2 ≤ dstLbl.size) (hdstM : 382 ≤ dstM.size) (hctx : ctx.len ≤ 255) :
    let ll := Spec.GoModel.MLDSAEd448.encodeComposite448LabelLenCore dstLbl
    let hdr := Spec.GoModel.MLDSAEd448.encodeComposite448HeaderCore dstM pre lbl ctx
    let full := Spec.GoModel.MLDSAEd448.appendComposite448DigestCore hdr.1 hdr.2.1 dig
    arrBytes ll.1 2 = Spec.HybridSign.compositeLabelLenBE ∧ ll.2 = 30 ∧
    hdr.2.2 = true ∧ full.2.2 = true ∧
    full.2.1 = 63 + (ctx.len : Int) + 64 ∧
    arrBytes full.1 full.2.1.toNat =
      Spec.HybridSign.buildCompositeMPrime
        (arrBytes pre 32) (arrBytes lbl 30) (sliceBytes ctx ctx.len) (arrBytes dig 64) := by
  dsimp only
  have hll : arrBytes (Spec.GoModel.MLDSAEd448.encodeComposite448LabelLenCore dstLbl).1 2 =
      Spec.HybridSign.compositeLabelLenBE ∧
      (Spec.GoModel.MLDSAEd448.encodeComposite448LabelLenCore dstLbl).2 = 30 := by
    unfold Spec.GoModel.MLDSAEd448.encodeComposite448LabelLenCore Spec.HybridSign.compositeLabelLenBE
    rw [arrBytes_2]
    rw [getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega),
        getArr_setArr_same _ 1 _ (by omega) (by rw [size_setArr]; omega)]
    exact ⟨rfl, rfl⟩
  have hhdr := mldsaEd448_header_aux dstM pre lbl ctx hdstM hctx
  dsimp only at hhdr
  have hcEnd : (Spec.GoModel.MLDSAEd448.encodeComposite448HeaderCore dstM pre lbl ctx).2.1 = ((63 + ctx.len : Nat) : Int) := by
    rw [hhdr.2.1]; omega
  refine ⟨hll.1, hll.2, hhdr.1, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.MLDSAEd448.appendComposite448DigestCore
    rw [hcEnd]; simp only [show ¬ (((63 + ctx.len : Nat) : Int) < 63) by omega,
      show ¬ ((318 : Int) < ((63 + ctx.len : Nat) : Int)) by omega,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  · unfold Spec.GoModel.MLDSAEd448.appendComposite448DigestCore
    rw [hcEnd]; simp only [show ¬ (((63 + ctx.len : Nat) : Int) < 63) by omega,
      show ¬ ((318 : Int) < ((63 + ctx.len : Nat) : Int)) by omega,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    omega
  · unfold Spec.GoModel.MLDSAEd448.appendComposite448DigestCore
    rw [hcEnd]; simp only [show ¬ (((63 + ctx.len : Nat) : Int) < 63) by omega,
      show ¬ ((318 : Int) < ((63 + ctx.len : Nat) : Int)) by omega,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    have h4 := forRange_setArr_copy_int (Spec.GoModel.MLDSAEd448.encodeComposite448HeaderCore dstM pre lbl ctx).1
      ((63 + ctx.len : Nat) : Int) 64 (by omega) (by omega) (fun p => getArr dig p) (by rw [hhdr.2.2.1]; omega)
    dsimp only at h4
    generalize forRange 0 64 (Spec.GoModel.MLDSAEd448.encodeComposite448HeaderCore dstM pre lbl ctx).1
      (fun p d => setArr d (((63 + ctx.len : Nat) : Int) + p) (getArr dig p)) = fullArr at h4 ⊢
    have htotNat : ((((63 + ctx.len : Nat) : Int) + 64)).toNat = 63 + ctx.len + 64 := by omega
    rw [htotNat]
    unfold Spec.HybridSign.buildCompositeMPrime
    rw [sliceBytes_length, arrBytes_add fullArr (63 + ctx.len) 64, arrBytes_add fullArr 63 ctx.len,
        show (63 : Nat) = 62 + 1 from rfl, arrBytes_add fullArr 62 1,
        show (62 : Nat) = 32 + 30 from rfl, arrBytes_add fullArr 32 30]
    simp only [List.append_assoc]
    refine append_congr ?_ (append_congr ?_ (append_congr ?_ (append_congr ?_ ?_)))
    · exact arrBytes_eq_arrBytes fullArr pre 32 (fun k hk => by rw [h4.2.2 k (Or.inl (by omega)), hhdr.2.2.2.1 k hk])
    · exact arrBytesRange_eq_arrBytes fullArr lbl 32 30 (fun k hk => by rw [h4.2.2 (32 + k) (Or.inl (by omega)), hhdr.2.2.2.2.1 k hk])
    · change [(getArr fullArr 62).toNat] = [ctx.len]
      rw [show (62 : Int) = ((62 : Nat) : Int) from rfl, h4.2.2 62 (Or.inl (by omega)),
          show ((62 : Nat) : Int) = 62 from rfl, hhdr.2.2.2.2.2.1]
    · exact arrBytesRange_eq_sliceBytes fullArr 63 ctx.len ctx (fun k hk => by rw [h4.2.2 (63 + k) (Or.inl (by omega)), hhdr.2.2.2.2.2.2 k hk])
    · exact arrBytesRange_eq_arrBytes fullArr dig (63 + ctx.len) 64 (fun k hk => by
        rw [show ((63 + ctx.len + k : Nat) : Int) = ((63 + ctx.len : Nat) : Int) + (k : Int) by omega]
        exact h4.2.1 k hk)

#print axioms Spec.Refinement.RootProtocols.mldsaEd448_mprime_and_labelLen_refines_spec

-- Theorem 11.2: MLDSAEd448 option, seed split (89 = 32 + 57), PK pack/split (2649 = 2592 + 57),
-- and Sig pack/split (4741 = 4627 + 114) refine Spec.HybridSign.
theorem mldsaEd448_seed_key_sig_split_option_refines_spec
    (ctxLen pqSL edSL rootSL : Int) (hpq0 : 0 ≤ pqSL) (hed0 : 0 ≤ edSL) (hroot0 : 0 ≤ rootSL)
    (extMu : Bool) (ph hID : UInt8)
    (pqS edS expS dstPK edPKOut edSigIn edSigOut : Array UInt8)
    (hpqS : 32 ≤ pqS.size) (hedS : 57 ≤ edS.size)
    (hdPK : dstPK.size = 2649) (hePKO : 57 ≤ edPKOut.size) (heSigO : 114 ≤ edSigOut.size)
    (pqPK edPK dstSig pqSig : GoSlice UInt8)
    (hpqPK : pqPK.len = 2592) (hedPK : edPK.len = 57)
    (hdSig : dstSig.len = 4741) (hdSigD : dstSig.off + dstSig.len ≤ dstSig.data.size) (hpqSig : pqSig.len = 4627) :
    Spec.GoModel.MLDSAEd448.validateComposite448OptionCore ctxLen extMu ph hID =
      Spec.HybridSign.validCompositeOption ctxLen extMu ph.toNat hID.toNat ∧
    Spec.GoModel.MLDSAEd448.validateComposite448SeedsCore pqSL edSL rootSL =
      Spec.HybridSign.validCompositeSeedLens .mldsa87Ed448 pqSL.toNat edSL.toNat rootSL.toNat ∧
    (let sp := Spec.GoModel.MLDSAEd448.splitComposite448ExpandedSeedCore pqS edS expS
     arrBytes sp.1 32 ++ arrBytes sp.2 57 = arrBytes expS 89) ∧
    (let pk := Spec.GoModel.MLDSAEd448.packComposite448PublicKeyCore dstPK pqPK edPK
     let spEd := Spec.GoModel.MLDSAEd448.splitComposite448EdPKCore edPKOut (sliceOf pk.1)
     pk.2 = true ∧ spEd.2 = true ∧ arrBytes spEd.1 57 = sliceBytes edPK 57) ∧
    (let sig := Spec.GoModel.MLDSAEd448.packComposite448SigCore dstSig pqSig edSigIn
     let spSig := Spec.GoModel.MLDSAEd448.splitComposite448EdSigCore edSigOut sig.1
     sig.2 = true ∧ spSig.2 = true ∧ arrBytes spSig.1 114 = arrBytes edSigIn 114) := by
  have hu8z : ∀ x : UInt8, (x == 0) = (x.toNat == 0) := fun x => by
    cases h : (x == 0)
    · have hne : x.toNat ≠ 0 := fun h0 => by
        have : x = 0 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h0); subst this; cases h
      simp [hne]
    · have := eq_of_beq h; subst this; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.MLDSAEd448.validateComposite448OptionCore Spec.HybridSign.validCompositeOption
    have hph : (ph != 0) = !(ph.toNat == 0) := by rw [← hu8z]; rfl
    have hh : (hID != 0) = !(hID.toNat == 0) := by rw [← hu8z]; rfl
    rw [hph, hh]
    by_cases h1 : ctxLen < 0
    · simp [h1, show ¬ (0 ≤ ctxLen) by omega]
    · by_cases h2 : 255 < ctxLen
      · simp [h1, h2, show ¬ (ctxLen ≤ 255) by omega]
      · simp only [h1, h2, show 0 ≤ ctxLen by omega, show ctxLen ≤ 255 by omega,
          decide_false, decide_true, Bool.or_false, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
        cases extMu <;> cases (ph.toNat == 0) <;> cases (hID.toNat == 0) <;> decide
  · unfold Spec.GoModel.MLDSAEd448.validateComposite448SeedsCore Spec.HybridSign.validCompositeSeedLens
      Spec.HybridSign.compositeParams
    have hiK : ∀ (x : Int) (k : Nat), 0 ≤ x → (x == (k : Int)) = (x.toNat == k) := fun x k hx => by
      by_cases h : x = (k : Int)
      · subst h; simp
      · have hne : x.toNat ≠ k := by omega
        have hb : (x == (k : Int)) = false := Bool.eq_false_iff.mpr (fun q => h (eq_of_beq q))
        simp [hb, hne]
    have h1 : (pqSL != 32) = (pqSL.toNat != 32) := by
      have := hiK pqSL 32 hpq0; rw [show ((32 : Nat) : Int) = 32 from rfl] at this; simp only [bne, this]
    have h2 : (edSL != 57) = (edSL.toNat != 57) := by
      have := hiK edSL 57 hed0; rw [show ((57 : Nat) : Int) = 57 from rfl] at this; simp only [bne, this]
    have h3 : (rootSL == 32) = (rootSL.toNat == 32) := by
      have := hiK rootSL 32 hroot0; rw [show ((32 : Nat) : Int) = 32 from rfl] at this; exact this
    rw [h1, h2, h3]
  · dsimp only
    unfold Spec.GoModel.MLDSAEd448.splitComposite448ExpandedSeedCore
    have h1 := forRange_setArr_copy0_int pqS 32 (by omega) (fun i => getArr expS i) hpqS
    dsimp only at h1
    have h2 := forRange_setArr_copy0_int edS 57 (by omega) (fun j => getArr expS (32 + j)) hedS
    dsimp only at h2
    apply list_eq_of_getElem _ _ (by simp [arrBytes_length])
    intro i hi1 hi2; rw [arrBytes_length] at hi2; rw [arrBytes_getElem]
    by_cases hlt : i < 32
    · rw [List.getElem_append_left (by rw [arrBytes_length]; exact hlt), arrBytes_getElem, h1.2.1 i hlt]
    · rw [List.getElem_append_right (by rw [arrBytes_length]; omega), arrBytes_getElem]
      simp only [arrBytes_length]
      rw [h2.2.1 (i - 32) (by omega), show (32 : Int) + ((i - 32 : Nat) : Int) = (i : Int) by omega]
  · dsimp only
    have hpk :
        let pk := Spec.GoModel.MLDSAEd448.packComposite448PublicKeyCore dstPK pqPK edPK
        pk.2 = true ∧ pk.1.size = 2649 ∧
        (∀ k : Nat, k < 57 → getArr pk.1 (2592 + (k : Int)) = sGet edPK (k : Int)) := by
      dsimp only
      unfold Spec.GoModel.MLDSAEd448.packComposite448PublicKeyCore sLen
      simp only [hpqPK, hedPK, show (Int.ofNat 2592 != 2592) = false from rfl,
        show (Int.ofNat 57 != 57) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have h1 := forRange_setArr_copy0_int dstPK 2592 (by omega) (fun i => sGet pqPK i) (by omega)
      dsimp only at h1
      generalize forRange 0 2592 dstPK (fun i d => setArr d i (sGet pqPK i)) = mid at h1 ⊢
      have h2 := forRange_setArr_copy_int mid 2592 57 (by omega) (by omega) (fun j => sGet edPK j) (by rw [h1.1]; omega)
      dsimp only at h2
      exact ⟨trivial, by rw [h2.1, h1.1, hdPK], h2.2.1⟩
    dsimp only at hpk
    generalize (Spec.GoModel.MLDSAEd448.packComposite448PublicKeyCore dstPK pqPK edPK).1 = packed at hpk ⊢
    have hszP : packed.size = 2649 := hpk.2.1
    have hslP : (sliceOf packed).len = 2649 := hszP
    unfold Spec.GoModel.MLDSAEd448.splitComposite448EdPKCore sLen
    simp only [hslP, show (Int.ofNat 2649 != 2649) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have h3 := forRange_setArr_copy0_int edPKOut 57 (by omega) (fun i => sGet (sliceOf packed) (2592 + i)) hePKO
    dsimp only at h3
    refine ⟨hpk.1, trivial, ?_⟩
    apply list_eq_of_getElem _ _ (by simp [arrBytes_length, sliceBytes_length])
    intro i hi1 hi2; rw [arrBytes_length] at hi1; rw [arrBytes_getElem, sliceBytes_getElem]
    rw [h3.2.1 i hi1, show (2592 : Int) + (i : Int) = ((2592 + i : Nat) : Int) by omega,
        sGet_sliceOf packed (2592 + i) (by omega),
        show ((2592 + i : Nat) : Int) = 2592 + (i : Int) by omega, hpk.2.2 i hi1]
  · dsimp only
    have hsig :
        let sig := Spec.GoModel.MLDSAEd448.packComposite448SigCore dstSig pqSig edSigIn
        sig.2 = true ∧ sig.1.len = 4741 ∧
        (∀ k : Nat, k < 114 → sGet sig.1 (4627 + (k : Int)) = getArr edSigIn (k : Int)) := by
      dsimp only
      unfold Spec.GoModel.MLDSAEd448.packComposite448SigCore sLen
      simp only [hdSig, hpqSig, show (Int.ofNat 4741 != 4741) = false from rfl,
        show (Int.ofNat 4627 != 4627) = false from rfl, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have h1 := forRange_sSet_copy0 dstSig 4627 (fun i => sGet pqSig i) (by omega) hdSigD
      dsimp only at h1; simp only [show ((4627 : Nat) : Int) = 4627 from rfl] at h1
      generalize forRange 0 4627 dstSig (fun i d => sSet d i (sGet pqSig i)) = mid at h1 ⊢
      have h2 := forRange_sSet_copy mid 4627 114 (fun j => getArr edSigIn j) (by rw [h1.1]; omega)
        (by rw [h1.1, h1.2.1, h1.2.2.1]; exact hdSigD)
      dsimp only at h2
      have hfun2 : (fun i d => sSet d (((4627 : Nat) : Int) + i) (getArr edSigIn i)) =
          (fun j d => sSet d (4627 + j) (getArr edSigIn j)) := rfl
      rw [show ((114 : Nat) : Int) = 114 from rfl, hfun2] at h2
      refine ⟨trivial, by rw [h2.1, h1.1, hdSig], ?_⟩
      intro k hk; rw [show (4627 : Int) + (k : Int) = ((4627 + k : Nat) : Int) by omega]; exact h2.2.2.2.1 k hk
    dsimp only at hsig
    generalize (Spec.GoModel.MLDSAEd448.packComposite448SigCore dstSig pqSig edSigIn).1 = packed at hsig ⊢
    have hlenP : packed.len = 4741 := hsig.2.1
    unfold Spec.GoModel.MLDSAEd448.splitComposite448EdSigCore sLen
    simp only [hlenP, show (Int.ofNat 4741 != 4741) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    have h3 := forRange_setArr_copy0_int edSigOut 114 (by omega) (fun i => sGet packed (4627 + i)) heSigO
    dsimp only at h3
    refine ⟨hsig.1, trivial, ?_⟩
    apply list_eq_of_getElem _ _ (by simp [arrBytes_length])
    intro i hi1 hi2; rw [arrBytes_length] at hi1; rw [arrBytes_getElem, arrBytes_getElem]
    rw [h3.2.1 i hi1, hsig.2.2 i hi1]

#print axioms Spec.Refinement.RootProtocols.mldsaEd448_seed_key_sig_split_option_refines_spec

-- =============================================================================
-- 12. Suites (suites) <-> Spec.BoxProtocols
-- =============================================================================

private def consSuiteToSpec (m : Spec.GoModel.Suites.consSuiteMeta) : Spec.BoxProtocols.ConsSuiteSpec :=
  { suiteID := m.SuiteID.toNat, family := m.Family.toNat, stageCount := m.StageCount.toNat,
    classicalPKSize := m.ClassicalPKSize.toNat, kemPKSize := m.KEMPKSize.toNat,
    encOrSaltSize := m.EncOrSaltSize.toNat, tagSize := m.TagSize.toNat,
    sigPKSize := m.SigPKSize.toNat, sigSKSize := m.SigSKSize.toNat,
    sigSize := m.SigSize.toNat, isAuthBox := m.IsAuthBox }

-- Theorem 12.1: Family disjointness and lookup refinement over all UInt16 IDs.
theorem suites_registry_disjointness_and_lookup_refines_spec (id : UInt16) :
    let c := Spec.GoModel.Suites.isCascadePresetIDCore id
    let se := Spec.GoModel.Suites.isSealBoxNonNISTIDCore id
    let ab := Spec.GoModel.Suites.isAuthBoxPresetIDCore id
    let (m, ok) := Spec.GoModel.Suites.lookupConservativeSuiteCore id
    ((c && se) = false ∧ (c && ab) = false ∧ (se && ab) = false) ∧
    (if ok then some (consSuiteToSpec m) else none) = Spec.BoxProtocols.lookupConsSuiteSpec id.toNat ∧
    Spec.BoxProtocols.conservativeSuiteIDs.all (fun sid =>
      let r := Spec.GoModel.Suites.lookupConservativeSuiteCore (UInt16.ofNat sid)
      r.2 && Spec.GoModel.Suites.validConsSuiteMetaCore r.1) = true := by
  dsimp only
  have hu : ∀ k : Nat, k < 65536 → id.toNat = k → id = UInt16.ofNat k := by
    intro k hk h
    apply UInt16.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    change id.toNat = (UInt16.ofNat k).toNat
    rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt hk, h]
  refine ⟨?_, ?_, by decide⟩
  · unfold Spec.GoModel.Suites.isCascadePresetIDCore Spec.GoModel.Suites.isSealBoxNonNISTIDCore
      Spec.GoModel.Suites.isAuthBoxPresetIDCore Spec.GoModel.Suites.isConsSLHAuthIDCore
    refine ⟨?_, ?_, ?_⟩ <;>
      apply Bool.eq_false_iff.mpr <;> intro h <;>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    · rcases h with ⟨((h | h) | h) | h, hR⟩ <;> subst id <;> simp at hR
    · rcases h with ⟨((h | h) | h) | h, hR⟩ <;> subst id <;> simp at hR
    · rcases h with ⟨(h | h) | h, hR⟩ <;> subst id <;> simp at hR
  · by_cases hmem : id.toNat ∈ Spec.BoxProtocols.conservativeSuiteIDs
    · simp only [Spec.BoxProtocols.conservativeSuiteIDs, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> rw [hu _ (by omega) h] <;> decide
    · unfold Spec.GoModel.Suites.lookupConservativeSuiteCore Spec.GoModel.Suites.lookupCascadePresetCore
        Spec.GoModel.Suites.lookupSealBoxNonNISTCore Spec.GoModel.Suites.lookupAuthBoxPresetCore
        Spec.GoModel.Suites.isCascadePresetIDCore Spec.GoModel.Suites.isSealBoxNonNISTIDCore
        Spec.BoxProtocols.lookupConsSuiteSpec
      have hne : ∀ c : UInt16, c.toNat ∈ Spec.BoxProtocols.conservativeSuiteIDs → (id == c) = false :=
        fun c hc => Bool.eq_false_iff.mpr (fun q => hmem (by rw [eq_of_beq q]; exact hc))
      simp only [hne 0x23 (by decide), hne 0x24 (by decide), hne 0x25 (by decide),
        hne 0x26 (by decide), hne 0x33 (by decide), hne 0x34 (by decide), hne 0x35 (by decide),
        hne 0x43 (by decide), hne 0x44 (by decide), hne 0x45 (by decide), hne 0x46 (by decide),
        Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      split <;> first | rfl | (exfalso; apply hmem; simp [Spec.BoxProtocols.conservativeSuiteIDs, *])

#print axioms Spec.Refinement.RootProtocols.suites_registry_disjointness_and_lookup_refines_spec

-- The 16 modes of the low nibble are checked for every registered preset.
theorem suites_preset_header_modes_refine_wire_v3 :
    Spec.BoxProtocols.conservativeSuiteIDs.all (fun id =>
      let (m, found) := Spec.GoModel.Suites.lookupConservativeSuiteCore (UInt16.ofNat id)
      found && (List.range 16).all (fun mode =>
        let hdr : Spec.GoModel.Suites.consHeaderCheck :=
          { Version := 3, SuiteID := UInt16.ofNat id, Family := UInt8.ofNat (id / 16),
            Mode := UInt8.ofNat mode }
        (Spec.GoModel.Suites.validateConsHeaderCore m hdr ==
          Spec.WireV3.acceptsStartHeader (0x30 + mode) id) &&
        !(Spec.GoModel.Suites.validateConsHeaderCore m { hdr with Version := 2 }))) = true := by
  decide

#print axioms Spec.Refinement.RootProtocols.suites_preset_header_modes_refine_wire_v3

-- Theorem 12.2: Suites overhead computation, Wire v3 header validation, and 2/3-stage layout
-- containment invariants refine Spec.BoxProtocols.consSuiteOverheadSpec.
theorem suites_overhead_header_and_stageLayout_refines_spec
    (m : Spec.GoModel.Suites.consSuiteMeta) (hval : Spec.GoModel.Suites.validConsSuiteMetaCore m = true)
    (hdr : Spec.GoModel.Suites.consHeaderCheck) (st1 st2 : Spec.GoModel.Suites.consStageDims) :
    (let ov := Spec.GoModel.Suites.computeConsSuiteOverheadCore m
     let sp := Spec.BoxProtocols.consSuiteOverheadSpec (consSuiteToSpec m)
     ov.2.2.2 = true ∧ ov.1.toNat = sp.1 ∧ ov.2.1.toNat = sp.2 ∧ ov.2.2.1 = ov.2.1) ∧
    (Spec.GoModel.Suites.validateConsHeaderCore m hdr = true →
      hdr.Version = 3 ∧ hdr.SuiteID = m.SuiteID ∧ hdr.Family = m.Family) ∧
    ((Spec.GoModel.Suites.validateCons2StageLayoutCore m st1).2 = true →
      let lay := (Spec.GoModel.Suites.validateCons2StageLayoutCore m st1).1
      lay.PKTotal = m.KEMPKSize ∧ lay.Stage1PKOff = m.ClassicalPKSize ∧
      lay.Stage1PKEnd = m.ClassicalPKSize + st1.PKSize) ∧
    ((Spec.GoModel.Suites.validateCons3StageLayoutCore m st1 st2).2 = true →
      let lay := (Spec.GoModel.Suites.validateCons3StageLayoutCore m st1 st2).1
      lay.PKTotal = m.KEMPKSize ∧ lay.Stage1PKEnd = lay.Stage2PKOff ∧
      lay.Stage2PKEnd = m.ClassicalPKSize + st1.PKSize + st2.PKSize) := by
  have hnonneg : 0 ≤ m.EncOrSaltSize ∧ 0 ≤ m.TagSize ∧ 0 ≤ m.SigSize := by
    unfold Spec.GoModel.Suites.validConsSuiteMetaCore Spec.GoModel.Suites.validConsSuiteFamilyCore
      Spec.GoModel.Suites.validConsAuthMetaCore Spec.GoModel.Suites.validConsSealMetaCore
      Spec.GoModel.Suites.validConsCascadeMetaCore Spec.GoModel.Suites.validConsSuiteSizesCore
      Spec.GoModel.Suites.validConsBoxSizesCore Spec.GoModel.Suites.validConsCascadeSizesCore
      Spec.GoModel.Suites.validConsBoxClassicalSizeCore at hval
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    have hsig : 0 ≤ m.SigSize := by
      have hfam := hval.1.2
      omega
    have hsizes := hval.2.2
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    unfold Spec.GoModel.Suites.computeConsSuiteOverheadCore Spec.BoxProtocols.consSuiteOverheadSpec consSuiteToSpec
      Spec.BoxProtocols.cascadeDatagramHeaderSize Spec.BoxProtocols.cascadeDatagramFrameTypeSize
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hf2 : (m.Family == 2) = (m.Family.toNat == 2) := by
      cases h : (m.Family == 2)
      · have hne : m.Family.toNat ≠ 2 := fun h2 => by
          have h1 : m.Family = 2 := UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h2)
          rw [h1, beq_self_eq_true] at h; cases h
        simp [hne]
      · have h1 := eq_of_beq h; rw [h1]; rfl
    rw [hf2]
    cases (m.Family.toNat == 2)
    · cases m.IsAuthBox <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨trivial, by omega, by omega, trivial⟩
    · simp only [↓reduceIte]; exact ⟨trivial, by omega, by omega, trivial⟩
  · intro h
    unfold Spec.GoModel.Suites.validateConsHeaderCore at h
    by_cases hb : (!Spec.GoModel.Suites.validConsSuiteMetaCore m || (hdr.Version != 3) ||
        (hdr.SuiteID != m.SuiteID) || (hdr.Family != m.Family)) = true
    · simp [hb] at h
    · have hv : hdr.Version = 3 := by
        cases q : (hdr.Version == 3)
        · simp [bne, q] at hb
        · exact eq_of_beq q
      have hs : hdr.SuiteID = m.SuiteID := by
        cases q : (hdr.SuiteID == m.SuiteID)
        · simp [bne, q] at hb
        · exact eq_of_beq q
      have hf : hdr.Family = m.Family := by
        cases q : (hdr.Family == m.Family)
        · simp [bne, q] at hb
        · exact eq_of_beq q
      exact ⟨hv, hs, hf⟩
  · intro h
    unfold Spec.GoModel.Suites.validateCons2StageLayoutCore at h ⊢
    by_cases h1 : (!Spec.GoModel.Suites.validConsSuiteMetaCore m || (m.StageCount != 2) ||
        !Spec.GoModel.Suites.validConsStageDimsCore st1) = true
    · simp [h1] at h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : (m.ClassicalPKSize + st1.PKSize != m.KEMPKSize) = true
      · simp [h2] at h
      · have heq : m.ClassicalPKSize + st1.PKSize = m.KEMPKSize := by
          cases q : (m.ClassicalPKSize + st1.PKSize == m.KEMPKSize)
          · simp [bne, q] at h2
          · exact eq_of_beq q
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hf : (m.Family == 2) = true
        · simp only [hf, ↓reduceIte]; exact ⟨heq, trivial, trivial⟩
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h3 : (m.ClassicalPKSize + st1.CTSize + m.TagSize != m.EncOrSaltSize) = true
          · simp [h3] at h
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact ⟨heq, trivial, trivial⟩
  · intro h
    unfold Spec.GoModel.Suites.validateCons3StageLayoutCore at h ⊢
    by_cases h1 : (!Spec.GoModel.Suites.validConsSuiteMetaCore m || (m.StageCount != 3) ||
        !Spec.GoModel.Suites.validConsStageDimsCore st1 || !Spec.GoModel.Suites.validConsStageDimsCore st2) = true
    · simp [h1] at h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : (m.ClassicalPKSize + st1.PKSize + st2.PKSize != m.KEMPKSize) = true
      · simp [h2] at h
      · have heq : m.ClassicalPKSize + st1.PKSize + st2.PKSize = m.KEMPKSize := by
          cases q : (m.ClassicalPKSize + st1.PKSize + st2.PKSize == m.KEMPKSize)
          · simp [bne, q] at h2
          · exact eq_of_beq q
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hf : (m.Family == 2) = true
        · simp only [hf, ↓reduceIte]; exact ⟨heq, trivial, trivial⟩
        · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h3 : (m.ClassicalPKSize + st1.CTSize + m.TagSize + st2.CTSize + m.TagSize != m.EncOrSaltSize) = true
          · simp [h3] at h
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]; exact ⟨heq, trivial, trivial⟩

#print axioms Spec.Refinement.RootProtocols.suites_overhead_header_and_stageLayout_refines_spec

theorem suites_preset_datagram_overheads_match :
    Spec.GoModel.Suites.consCascadeDatagramHdrSz.toNat =
      Spec.BoxProtocols.cascadeDatagramHeaderSize ∧
    Spec.GoModel.Suites.consCascadeDatagramTypeSz.toNat =
      Spec.BoxProtocols.cascadeDatagramFrameTypeSize ∧
    ([0x23, 0x24, 0x25, 0x26] : List UInt16).map (fun id =>
      let (m, found) := Spec.GoModel.Suites.lookupConservativeSuiteCore id
      let (_, overhead, _, valid) := Spec.GoModel.Suites.computeConsSuiteOverheadCore m
      (overhead, found && valid)) = [(42, true), (26, true), (42, true), (26, true)] := by
  decide

#print axioms Spec.Refinement.RootProtocols.suites_preset_datagram_overheads_match

-- =============================================================================
-- 13. X509Key (x509key) <-> Spec.BoxProtocols (ITU-T X.690 DER Canonical TLV)
-- =============================================================================

private theorem u8_ofInt_nonneg (x : Int) (h0 : 0 ≤ x) (h256 : x < 256) :
    (u8 x).toNat = x.toNat := by
  unfold u8
  change (BitVec.ofInt 8 x).toNat = x.toNat
  rw [BitVec.toNat_ofInt]
  omega

private theorem divInt_nonneg_eq (x d : Int) (hx : 0 ≤ x) (hd : 0 < d) :
    divInt x d = ((x.toNat / d.toNat : Nat) : Int) := by
  unfold divInt
  have hne : (d == 0) = false := Bool.eq_false_iff.mpr (fun q => by have := eq_of_beq q; omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [int_tdiv_nonneg x d hx (by omega), Int.ofNat_eq_coe]

private theorem arrBytes_setArr3 (dst : Array UInt8) (hdst : 3 ≤ dst.size) (v0 v1 v2 : UInt8) :
    arrBytes (setArr (setArr (setArr dst 0 v0) 1 v1) 2 v2) 3 = [v0.toNat, v1.toNat, v2.toNat] := by
  rw [arrBytes_3]
  have h0 := getArr_setArr_same dst 0 v0 (by omega) (by omega)
  have h1 := getArr_setArr_same (setArr dst 0 v0) 1 v1 (by omega) (by rw [size_setArr]; omega)
  have h2 := getArr_setArr_same (setArr (setArr dst 0 v0) 1 v1) 2 v2 (by omega) (by rw [size_setArr, size_setArr]; omega)
  rw [getArr_setArr_ne _ 2 0 _ (by omega), getArr_setArr_ne _ 1 0 _ (by omega), h0,
      getArr_setArr_ne _ 2 1 _ (by omega), h1, h2]

private theorem arrBytes_setArr4 (dst : Array UInt8) (hdst : 4 ≤ dst.size) (v0 v1 v2 v3 : UInt8) :
    arrBytes (setArr (setArr (setArr (setArr dst 0 v0) 1 v1) 2 v2) 3 v3) 4 =
      [v0.toNat, v1.toNat, v2.toNat, v3.toNat] := by
  rw [arrBytes_4]
  have h := getArr_setArr4 dst 0 1 2 3 v0 v1 v2 v3
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at h
  rw [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]

private theorem arrBytes_setArr5 (dst : Array UInt8) (hdst : 5 ≤ dst.size) (v0 v1 v2 v3 v4 : UInt8) :
    arrBytes (setArr (setArr (setArr (setArr (setArr dst 0 v0) 1 v1) 2 v2) 3 v3) 4 v4) 5 =
      [v0.toNat, v1.toNat, v2.toNat, v3.toNat, v4.toNat] := by
  rw [arrBytes_5]
  have h := getArr_setArr4 dst 0 1 2 3 v0 v1 v2 v3
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only at h
  generalize setArr (setArr (setArr (setArr dst 0 v0) 1 v1) 2 v2) 3 v3 = a at h ⊢
  rw [getArr_setArr_ne a 4 0 _ (by omega), h.2.1,
      getArr_setArr_ne a 4 1 _ (by omega), h.2.2.1,
      getArr_setArr_ne a 4 2 _ (by omega), h.2.2.2.1,
      getArr_setArr_ne a 4 3 _ (by omega), h.2.2.2.2.1,
      getArr_setArr_same a 4 v4 (by omega) (by rw [h.1]; omega)]

private theorem u8_ofInt_nat (m : Nat) (hm : m < 256) :
    (u8 (m : Int)).toNat = m := by
  have h := u8_ofInt_nonneg (m : Int) (by omega) (by omega)
  simpa using h

private theorem divInt_nat_eq (m d : Nat) (hd : 0 < d) :
    divInt (m : Int) (d : Int) = ((m / d : Nat) : Int) := by
  have h := divInt_nonneg_eq (m : Int) (d : Int) (by omega) (by omega)
  simpa using h

private theorem int_sub_div_mul (m d : Nat) :
    (m : Int) - ((m / d : Nat) : Int) * (d : Int) = ((m % d : Nat) : Int) := by
  have h1 : (m / d) * d + m % d = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m d
  have h2 : (((m / d) * d + m % d : Nat) : Int) = (m : Int) := congrArg Int.ofNat h1
  rw [Int.natCast_add, Int.natCast_mul] at h2
  omega

private theorem nat_mod_mul_mod (n a b : Nat) :
    (n % (a * b)) % a = n % a :=
  Nat.mod_mul_right_mod n a b

-- Theorem 13.1: X509Key.encodeDERLengthCore universally refines Spec.BoxProtocols.derEncodeLength
-- and roundtrips through Spec.BoxProtocols.derDecodeLength for all 0 <= n <= 2^31 - 1.
theorem x509_derLength_encode_refines_spec (dst : Array UInt8) (hdst : 5 ≤ dst.size)
    (n : Int) (hn0 : 0 ≤ n) (hnMax : n ≤ (Spec.BoxProtocols.derMaxLen : Int)) :
    let r := Spec.GoModel.X509Key.encodeDERLengthCore dst n
    r.2.2 = true ∧ 1 ≤ r.2.1 ∧ r.2.1 ≤ 5 ∧
    Spec.BoxProtocols.derEncodeLength n.toNat = some (arrBytes r.1 r.2.1.toNat) ∧
    Spec.BoxProtocols.derDecodeLength (arrBytes r.1 r.2.1.toNat) = some (n.toNat, r.2.1.toNat) := by
  unfold Spec.BoxProtocols.derMaxLen at hnMax
  have hneq : n = (n.toNat : Int) := by omega
  have henc :
      let r := Spec.GoModel.X509Key.encodeDERLengthCore dst n
      r.2.2 = true ∧ 1 ≤ r.2.1 ∧ r.2.1 ≤ 5 ∧
      Spec.BoxProtocols.derEncodeLength n.toNat = some (arrBytes r.1 r.2.1.toNat) := by
    dsimp only
    unfold Spec.GoModel.X509Key.encodeDERLengthCore Spec.BoxProtocols.derEncodeLength Spec.BoxProtocols.derMaxLen
    simp only [show ¬ (n < 0) by omega, show ¬ (2147483647 < n) by omega, show ¬ (n.toNat > 2147483647) by omega,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : n < 128
    · have c1n : n.toNat < 128 := by omega
      simp only [c1, c1n, decide_true, ↓reduceIte]
      refine ⟨trivial, by omega, by omega, ?_⟩
      rw [show (1 : Int).toNat = 1 from rfl, arrBytes_1,
          getArr_setArr_same dst 0 _ (by omega) (by omega), u8_ofInt_nonneg n hn0 (by omega)]
    · have c1n : ¬ (n.toNat < 128) := by omega
      simp only [c1, c1n, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : n < 256
      · have c2n : n.toNat < 256 := by omega
        simp only [c2, c2n, decide_true, ↓reduceIte]
        refine ⟨trivial, by omega, by omega, ?_⟩
        rw [show (2 : Int).toNat = 2 from rfl, arrBytes_2,
            getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_same dst 0 _ (by omega) (by omega),
            getArr_setArr_same _ 1 _ (by omega) (by rw [size_setArr]; omega), u8_ofInt_nonneg n hn0 (by omega)]
        rfl
      · have c2n : ¬ (n.toNat < 256) := by omega
        simp only [c2, c2n, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases c3 : n < 65536
        · have c3n : n.toNat < 65536 := by omega
          simp only [c3, c3n, decide_true, ↓reduceIte]
          refine ⟨trivial, by omega, by omega, ?_⟩
          rw [show (3 : Int).toNat = 3 from rfl, arrBytes_setArr3 dst (by omega), hneq,
              show (256 : Int) = ((256 : Nat) : Int) from rfl,
              divInt_nat_eq n.toNat 256 (by decide), int_sub_div_mul n.toNat 256,
              u8_ofInt_nat (n.toNat / 256) (Nat.div_lt_of_lt_mul (by omega)),
              u8_ofInt_nat (n.toNat % 256) (Nat.mod_lt _ (by decide))]
          rfl
        · have c3n : ¬ (n.toNat < 65536) := by omega
          simp only [c3, c3n, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases c4 : n < 16777216
          · have c4n : n.toNat < 16777216 := by omega
            simp only [c4, c4n, decide_true, ↓reduceIte]
            refine ⟨trivial, by omega, by omega, ?_⟩
            rw [show (4 : Int).toNat = 4 from rfl, arrBytes_setArr4 dst (by omega), hneq,
                show (65536 : Int) = ((65536 : Nat) : Int) from rfl,
                show (256 : Int) = ((256 : Nat) : Int) from rfl,
                divInt_nat_eq n.toNat 65536 (by decide), int_sub_div_mul n.toNat 65536,
                divInt_nat_eq (n.toNat % 65536) 256 (by decide), int_sub_div_mul (n.toNat % 65536) 256,
                nat_mod_mul_mod n.toNat 256 256,
                u8_ofInt_nat (n.toNat / 65536) (Nat.div_lt_of_lt_mul (by omega)),
                u8_ofInt_nat ((n.toNat % 65536) / 256) (Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by decide))),
                u8_ofInt_nat (n.toNat % 256) (Nat.mod_lt _ (by decide))]
            rfl
          · have c4n : ¬ (n.toNat < 16777216) := by omega
            simp only [c4, c4n, decide_false, Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, by omega, by omega, ?_⟩
            rw [show (5 : Int).toNat = 5 from rfl, arrBytes_setArr5 dst (by omega), hneq,
                show (16777216 : Int) = ((16777216 : Nat) : Int) from rfl,
                show (65536 : Int) = ((65536 : Nat) : Int) from rfl,
                show (256 : Int) = ((256 : Nat) : Int) from rfl,
                divInt_nat_eq n.toNat 16777216 (by decide), int_sub_div_mul n.toNat 16777216,
                divInt_nat_eq (n.toNat % 16777216) 65536 (by decide), int_sub_div_mul (n.toNat % 16777216) 65536,
                nat_mod_mul_mod n.toNat 65536 256,
                divInt_nat_eq (n.toNat % 65536) 256 (by decide), int_sub_div_mul (n.toNat % 65536) 256,
                nat_mod_mul_mod n.toNat 256 256,
                u8_ofInt_nat (n.toNat / 16777216) (Nat.div_lt_of_lt_mul (by omega)),
                u8_ofInt_nat ((n.toNat % 16777216) / 65536) (Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by decide))),
                u8_ofInt_nat ((n.toNat % 65536) / 256) (Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by decide))),
                u8_ofInt_nat (n.toNat % 256) (Nat.mod_lt _ (by decide))]
            rfl
  dsimp only at henc ⊢
  refine ⟨henc.1, henc.2.1, henc.2.2.1, henc.2.2.2, ?_⟩
  have hrt := Spec.BoxProtocols.derDecodeLength_encodeLength_roundtrip n.toNat [] (by unfold Spec.BoxProtocols.derMaxLen; omega)
  rw [henc.2.2.2] at hrt
  simpa [arrBytes_length] using hrt

#print axioms Spec.Refinement.RootProtocols.x509_derLength_encode_refines_spec

-- Theorem 13.2: X509Key.parseDERHeaderAtCore rejects indefinite form (0x80), non-minimal leading
-- zero (0x81..0x84 0x00), and non-minimal short-in-long (0x81 <128), refining Spec.BoxProtocols.
theorem x509_derHeader_canonicalRejection_refines_spec (src : GoSlice UInt8) (off end_go : Int)
    (b : UInt8) (k : UInt8) :
    (sGet src (off + 1) = 128 →
      (Spec.GoModel.X509Key.parseDERHeaderAtCore src off end_go).2 = false ∧
      Spec.BoxProtocols.derDecodeLength [128] = none) ∧
    (1 ≤ k.toNat → k.toNat ≤ 4 → sGet src (off + 1) = 128 + k → sGet src (off + 2) = 0 →
      (Spec.GoModel.X509Key.parseDERHeaderAtCore src off end_go).2 = false ∧
      Spec.BoxProtocols.derDecodeLength [128 + k.toNat, 0] = none) ∧
    (b.toNat < 128 → sGet src (off + 1) = 129 → sGet src (off + 2) = b →
      (Spec.GoModel.X509Key.parseDERHeaderAtCore src off end_go).2 = false ∧
      Spec.BoxProtocols.derDecodeLength [129, b.toNat] = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h128
    refine ⟨?_, Spec.BoxProtocols.derDecodeLength_rejects_indefinite []⟩
    unfold Spec.GoModel.X509Key.parseDERHeaderAtCore
    by_cases hb : (!Spec.GoModel.X509Key.validDERSliceBoundsCore off end_go (sLen src) || decide (end_go - off < 2)) = true
    · simp [hb]
    · simp [hb, h128]
  · intro hk1 hk4 hlen hz
    refine ⟨?_, Spec.BoxProtocols.derDecodeLength_rejects_nonminimal_leading_zero k.toNat [] hk1 hk4⟩
    unfold Spec.GoModel.X509Key.parseDERHeaderAtCore Spec.GoModel.X509Key.parseDERLongLengthAtCore
    by_cases hb : (!Spec.GoModel.X509Key.validDERSliceBoundsCore off end_go (sLen src) || decide (end_go - off < 2)) = true
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, hlen]
      have hne128 : ((128 : UInt8) + k == 128) = false := by
        apply Bool.eq_false_iff.mpr; intro heq
        have hn := congrArg UInt8.toNat (eq_of_beq heq)
        rw [UInt8.toNat_add] at hn
        have h128n : (128 : UInt8).toNat = 128 := rfl
        rw [h128n, Nat.mod_eq_of_lt (by omega)] at hn; omega
      have hge128 : ¬ (u8ToInt (128 + k) < 128) := by
        unfold u8ToInt; rw [Int.ofNat_eq_coe, UInt8.toNat_add]
        have h128n : (128 : UInt8).toNat = 128 := rfl
        rw [h128n, Nat.mod_eq_of_lt (by omega)]; omega
      have hlt256 : ¬ (256 ≤ u8ToInt (128 + k)) ∧ ¬ (u8ToInt (128 + k) < 0) := by
        unfold u8ToInt; rw [Int.ofNat_eq_coe]; have hlt : (128 + k).toNat < 256 := (128 + k).toBitVec.isLt
        exact ⟨by omega, by omega⟩
      simp [hne128, hge128, hlt256.1, hlt256.2, hz]
  · intro hb128 h129 hval
    refine ⟨?_, Spec.BoxProtocols.derDecodeLength_rejects_nonminimal_short_in_long b.toNat [] hb128⟩
    unfold Spec.GoModel.X509Key.parseDERHeaderAtCore Spec.GoModel.X509Key.parseDERLongLengthAtCore
    by_cases hb : (!Spec.GoModel.X509Key.validDERSliceBoundsCore off end_go (sLen src) || decide (end_go - off < 2)) = true
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, h129, hval]
      have h129v : u8ToInt (129 : UInt8) = 129 := rfl
      rw [h129v]
      simp only [show ((129 : UInt8) == 128) = false from rfl, show ¬ ((129 : Int) < 0) by omega,
        show ¬ ((256 : Int) ≤ 129) by omega, show ¬ ((129 : Int) < 128) by omega,
        show (129 : Int) - 128 = 1 from rfl, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (!Spec.GoModel.X509Key.validDERLongHeaderCore (off + 2) 1 end_go (sLen src) || (b == 0)) = true
      · simp [hcond]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hcur : u8ToInt (sGet src (off + 2 + 0)) = u8ToInt b := by simp [hval]
        have hbv : Spec.GoModel.X509Key.validDERByteValCore (u8ToInt b) = true := by
          unfold Spec.GoModel.X509Key.validDERByteValCore u8ToInt
          have hbl : b.toNat < 256 := b.toBitVec.isLt
          simp [Int.ofNat_eq_coe, show (0 : Int) ≤ (b.toNat : Int) by omega, show (b.toNat : Int) < 256 by omega]
        rw [forRangeCtl_0_1]
        simp only [show ¬ ((8388607 : Int) < 0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
          hcur, hbv, Bool.not_true, Int.zero_mul, Int.zero_add]
        unfold Spec.GoModel.X509Key.validDERLongValCore u8ToInt
        have hlt : ¬ ((128 : Int) ≤ (b.toNat : Int)) := by omega
        simp [Int.ofNat_eq_coe, hlt]

#print axioms Spec.Refinement.RootProtocols.x509_derHeader_canonicalRejection_refines_spec

-- Theorem 13.3: X509Key DER header, BitString zero-unused-bits, SPKI, and PKCS#8 parsers
-- enforce Spec.BoxProtocols.validDERSpan containment and strict field ordering.
theorem x509_bitString_spki_pkcs8_span_containment_refines_spec
    (src : GoSlice UInt8) (off end_go : Int) :
    ((Spec.GoModel.X509Key.parseDERHeaderAtCore src off end_go).2 = true →
      let sp := (Spec.GoModel.X509Key.parseDERHeaderAtCore src off end_go).1
      0 ≤ off ∧ off + 2 ≤ sp.ValStart ∧ sp.ValStart ≤ sp.ValEnd ∧ sp.ValEnd = sp.NextOffset ∧
      sp.NextOffset ≤ end_go ∧ end_go ≤ sLen src ∧
      Spec.BoxProtocols.validDERSpan sp.ValStart.toNat sp.ValEnd.toNat src.len) ∧
    ((Spec.GoModel.X509Key.parseDERBitStringZeroUnusedAtCore src off end_go).2.2 = true →
      let r := Spec.GoModel.X509Key.parseDERBitStringZeroUnusedAtCore src off end_go
      0 ≤ r.1 ∧ r.1 ≤ r.2.1 ∧ r.2.1 = end_go ∧
      sGet src (r.1 - 1) = 0 ∧
      Spec.BoxProtocols.validDERSpan r.1.toNat r.2.1.toNat src.len) ∧
    ((Spec.GoModel.X509Key.parseDERSPKISpansCore src).2 = true →
      let sp := (Spec.GoModel.X509Key.parseDERSPKISpansCore src).1
      Spec.BoxProtocols.validDERSpan sp.AlgStart.toNat sp.AlgEnd.toNat src.len ∧
      Spec.BoxProtocols.validDERSpan sp.PubStart.toNat sp.PubEnd.toNat src.len ∧
      sp.AlgEnd ≤ sp.PubStart) ∧
    ((Spec.GoModel.X509Key.parseDERPKCS8SpansCore src).2 = true →
      let sp := (Spec.GoModel.X509Key.parseDERPKCS8SpansCore src).1
      (sp.Version = 0 ∨ sp.Version = 1) ∧
      (sp.HasPub = true → sp.Version = 1) ∧
      Spec.BoxProtocols.validDERSpan sp.AlgStart.toNat sp.AlgEnd.toNat src.len ∧
      Spec.BoxProtocols.validDERSpan sp.PKStart.toNat sp.PKEnd.toNat src.len ∧
      sp.AlgEnd ≤ sp.PKStart) := by
  have hlong : ∀ (s : GoSlice UInt8) (ls nb eg : Int),
      (Spec.GoModel.X509Key.parseDERLongLengthAtCore s ls nb eg).2 = true →
      0 ≤ ls ∧ 1 ≤ nb ∧ nb ≤ 4 ∧ ls + nb ≤ eg ∧ eg ≤ sLen s ∧
      128 ≤ (Spec.GoModel.X509Key.parseDERLongLengthAtCore s ls nb eg).1 ∧
      (Spec.GoModel.X509Key.parseDERLongLengthAtCore s ls nb eg).1 ≤ eg - (ls + nb) := by
    intro s ls nb eg hok
    unfold Spec.GoModel.X509Key.parseDERLongLengthAtCore at hok ⊢
    by_cases h1 : (!Spec.GoModel.X509Key.validDERLongHeaderCore ls nb eg (sLen s) || (sGet s ls == 0)) = true
    · simp [h1] at hok
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hhdr : Spec.GoModel.X509Key.validDERLongHeaderCore ls nb eg (sLen s) = true := by
        cases h : Spec.GoModel.X509Key.validDERLongHeaderCore ls nb eg (sLen s) <;> simp_all
      unfold Spec.GoModel.X509Key.validDERLongHeaderCore Spec.GoModel.X509Key.validDERSliceBoundsCore at hhdr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
      have hnbCases : nb = 1 ∨ nb = 2 ∨ nb = 3 ∨ nb = 4 := by omega
      revert hok
      split
      · rename_i r hres
        intro hok
        have hfalse : r.2 = false := by
          refine forRangeCtl_ret_inv (fun p : Int × Bool => p.2 = false) _ ?_ 0 nb hnbCases r hres
          intro i tot r' hb
          by_cases hov : (8388607 : Int) < tot
          · simp [hov] at hb; rw [← hb]
          · simp only [hov, decide_false, Bool.false_eq_true, ↓reduceIte] at hb
            by_cases hbv : Spec.GoModel.X509Key.validDERByteValCore (u8ToInt (sGet s (ls + i))) = true
            · simp [hbv] at hb
            · simp [hbv] at hb; rw [← hb]
        rw [hfalse] at hok; cases hok
      · rename_i tot hres
        intro hok
        by_cases hv : Spec.GoModel.X509Key.validDERLongValCore tot (eg - (ls + nb)) = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold Spec.GoModel.X509Key.validDERLongValCore at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          exact ⟨hhdr.1.1.1.1.1, hhdr.1.1.2, hhdr.1.2, by omega, hhdr.1.1.1.2, hv.1, hv.2⟩
        · simp [hv] at hok
      · rename_i tot hres
        intro hok
        by_cases hv : Spec.GoModel.X509Key.validDERLongValCore tot (eg - (ls + nb)) = true
        · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold Spec.GoModel.X509Key.validDERLongValCore at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          exact ⟨hhdr.1.1.1.1.1, hhdr.1.1.2, hhdr.1.2, by omega, hhdr.1.1.1.2, hv.1, hv.2⟩
        · simp [hv] at hok
  have hhdr : ∀ (s : GoSlice UInt8) (o e : Int),
      (Spec.GoModel.X509Key.parseDERHeaderAtCore s o e).2 = true →
      let sp := (Spec.GoModel.X509Key.parseDERHeaderAtCore s o e).1
      0 ≤ o ∧ o + 2 ≤ sp.ValStart ∧ sp.ValStart ≤ sp.ValEnd ∧ sp.ValEnd = sp.NextOffset ∧
      sp.NextOffset ≤ e ∧ e ≤ sLen s ∧
      Spec.BoxProtocols.validDERSpan sp.ValStart.toNat sp.ValEnd.toNat s.len := by
    intro s o e hok
    dsimp only
    unfold Spec.GoModel.X509Key.parseDERHeaderAtCore at hok ⊢
    by_cases h1 : (!Spec.GoModel.X509Key.validDERSliceBoundsCore o e (sLen s) || decide (e - o < 2)) = true
    · simp [h1] at hok
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hb : Spec.GoModel.X509Key.validDERSliceBoundsCore o e (sLen s) = true := by
        cases q : Spec.GoModel.X509Key.validDERSliceBoundsCore o e (sLen s) <;> simp_all
      unfold Spec.GoModel.X509Key.validDERSliceBoundsCore sLen at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_coe] at hb
      by_cases h128 : (sGet s (o + 1) == 128) = true
      · simp [h128] at hok
      · simp only [h128, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases h256 : (decide (u8ToInt (sGet s (o + 1)) < 0) || decide (256 ≤ u8ToInt (sGet s (o + 1)))) = true
        · simp [h256] at hok
        · simp only [h256, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          by_cases hshort : u8ToInt (sGet s (o + 1)) < 128
          · simp only [hshort, decide_true, ↓reduceIte] at hok ⊢
            by_cases hfit : e - (o + 2) < u8ToInt (sGet s (o + 1))
            · simp [hfit] at hok
            · simp only [hfit, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hu0 : 0 ≤ u8ToInt (sGet s (o + 1)) := by unfold u8ToInt; rw [Int.ofNat_eq_coe]; omega
              unfold Spec.BoxProtocols.validDERSpan sLen
              rw [Int.ofNat_eq_coe]
              exact ⟨hb.1.1, by omega, by omega, trivial, by omega, hb.2, ⟨by omega, by omega⟩⟩
          · simp only [hshort, decide_false, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            cases hll : Spec.GoModel.X509Key.parseDERLongLengthAtCore s (o + 2) (u8ToInt (sGet s (o + 1)) - 128) e with
            | mk vl lok =>
              rw [hll] at hok
              dsimp only at hok ⊢
              cases lok
              · simp at hok
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hl := hlong s (o + 2) (u8ToInt (sGet s (o + 1)) - 128) e (by rw [hll])
                rw [hll] at hl
                dsimp only at hl
                unfold Spec.BoxProtocols.validDERSpan
                unfold sLen at hl ⊢
                rw [Int.ofNat_eq_coe] at hl ⊢
                exact ⟨hb.1.1, by omega, by omega, trivial, by omega, hb.2, ⟨by omega, by omega⟩⟩
  have hbit : ∀ (s : GoSlice UInt8) (o e : Int),
      (Spec.GoModel.X509Key.parseDERBitStringZeroUnusedAtCore s o e).2.2 = true →
      let r := Spec.GoModel.X509Key.parseDERBitStringZeroUnusedAtCore s o e
      0 ≤ r.1 ∧ o + 2 < r.1 ∧ r.1 ≤ r.2.1 ∧ r.2.1 = e ∧ e ≤ sLen s ∧
      sGet s (r.1 - 1) = 0 ∧
      Spec.BoxProtocols.validDERSpan r.1.toNat r.2.1.toNat s.len := by
    intro s o e hok
    dsimp only
    unfold Spec.GoModel.X509Key.parseDERBitStringZeroUnusedAtCore at hok ⊢
    cases hp : Spec.GoModel.X509Key.parseDERHeaderAtCore s o e with
    | mk sp ok =>
      rw [hp] at hok
      dsimp only at hok ⊢
      by_cases h1 : (!ok || (sp.Tag != 3) || (sp.NextOffset != e) || decide (sp.ValEnd - sp.ValStart < 1)) = true
      · simp [h1] at hok
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases h2 : (sGet s sp.ValStart != 0) = true
        · simp [h2] at hok
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          have hokT : ok = true := by cases ok <;> simp_all
          have hsp := hhdr s o e (by rw [hp]; exact hokT)
          rw [hp] at hsp
          dsimp only at hsp
          have hne : sp.NextOffset = e := by
            cases q : (sp.NextOffset == e)
            · simp [bne, q] at h1
            · exact eq_of_beq q
          have hge1 : 1 ≤ sp.ValEnd - sp.ValStart := by
            cases q : decide (sp.ValEnd - sp.ValStart < 1)
            · have := of_decide_eq_false q; omega
            · simp [q] at h1
          have hz0 : sGet s sp.ValStart = 0 := by
            cases q : (sGet s sp.ValStart == 0)
            · simp [bne, q] at h2
            · exact eq_of_beq q
          unfold Spec.BoxProtocols.validDERSpan sLen at hsp ⊢
          rw [Int.ofNat_eq_coe] at hsp ⊢
          exact ⟨by omega, by omega, by omega, by omega, hsp.2.2.2.2.2.1, by simpa using hz0, ⟨by omega, by omega⟩⟩
  refine ⟨hhdr src off end_go,
          fun h => let b := hbit src off end_go h; ⟨b.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.2.1, b.2.2.2.2.2.2⟩,
          ?_, ?_⟩
  · intro hok
    dsimp only
    unfold Spec.GoModel.X509Key.parseDERSPKISpansCore Spec.GoModel.X509Key.parseDERExactTLVCore at hok ⊢
    rcases h1 : Spec.GoModel.X509Key.parseDERHeaderAtCore src 0 (sLen src) with ⟨seqSp, ok1⟩
    rw [h1] at hok
    dsimp only at hok ⊢
    by_cases b1 : (!ok1 || (seqSp.Tag != 48) || (seqSp.NextOffset != sLen src)) = true
    · simp [b1] at hok
    · simp only [b1, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hok ⊢
      rcases h2 : Spec.GoModel.X509Key.parseDERHeaderAtCore src seqSp.ValStart seqSp.ValEnd with ⟨algSp, ok2⟩
      rw [h2] at hok
      dsimp only at hok ⊢
      by_cases b2 : (!ok2 || (algSp.Tag != 48) || !Spec.GoModel.X509Key.parseDEROIDOnlyAtCore src algSp.ValStart algSp.ValEnd) = true
      · simp [b2] at hok
      · simp only [b2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        rcases h3 : Spec.GoModel.X509Key.parseDERBitStringZeroUnusedAtCore src algSp.NextOffset seqSp.ValEnd with ⟨ps, pe, ok3⟩
        rw [h3] at hok
        dsimp only at hok ⊢
        cases ok3
        · simp at hok
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hok2 : ok2 = true := by cases ok2 <;> simp_all
          have ha := hhdr src seqSp.ValStart seqSp.ValEnd (by rw [h2]; exact hok2)
          rw [h2] at ha; dsimp only at ha
          have hp := hbit src algSp.NextOffset seqSp.ValEnd (by rw [h3])
          rw [h3] at hp; dsimp only at hp
          exact ⟨ha.2.2.2.2.2.2, hp.2.2.2.2.2.2, by omega⟩
  · intro hok
    dsimp only
    unfold Spec.GoModel.X509Key.parseDERPKCS8SpansCore Spec.GoModel.X509Key.parseDERExactTLVCore at hok ⊢
    rcases h1 : Spec.GoModel.X509Key.parseDERHeaderAtCore src 0 (sLen src) with ⟨seqSp, ok1⟩
    rw [h1] at hok
    dsimp only at hok ⊢
    by_cases b1 : (!ok1 || (seqSp.Tag != 48) || (seqSp.NextOffset != sLen src)) = true
    · simp [b1] at hok
    · simp only [b1, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hok ⊢
      rcases hpre : Spec.GoModel.X509Key.parseDERPKCS8PrefixCore src seqSp.ValStart seqSp.ValEnd with ⟨ver, aS, aE, afterAlg, preOK⟩
      rw [hpre] at hok
      dsimp only at hok ⊢
      cases preOK
      · simp at hok
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        rcases hpk : Spec.GoModel.X509Key.parseDERHeaderAtCore src afterAlg seqSp.ValEnd with ⟨pkSp, pkOK⟩
        rw [hpk] at hok
        dsimp only at hok ⊢
        by_cases bpk : (!pkOK || (pkSp.Tag != 4)) = true
        · simp [bpk] at hok
        · simp only [bpk, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          rcases hpub : Spec.GoModel.X509Key.parseDEROptionalV1PubKeyAtCore ver src pkSp.NextOffset seqSp.ValEnd with ⟨hasPub, pS, pE, pubOK⟩
          rw [hpub] at hok
          dsimp only at hok ⊢
          cases pubOK
          · simp at hok
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hpkT : pkOK = true := by cases pkOK <;> simp_all
            have hpkBounds := hhdr src afterAlg seqSp.ValEnd (by rw [hpk]; exact hpkT)
            rw [hpk] at hpkBounds; dsimp only at hpkBounds
            -- Extract prefix invariants (ver in {0,1}, algSpan valid, aE = afterAlg)
            have hpreInv : (ver = 0 ∨ ver = 1) ∧ aE = afterAlg ∧
                Spec.BoxProtocols.validDERSpan aS.toNat aE.toNat src.len := by
              unfold Spec.GoModel.X509Key.parseDERPKCS8PrefixCore at hpre
              rcases hv : Spec.GoModel.X509Key.parseDERSmallNonNegIntAtCore src seqSp.ValStart seqSp.ValEnd with ⟨v, av, vok⟩
              rw [hv] at hpre; dsimp only at hpre
              by_cases bv : (!vok || !Spec.GoModel.X509Key.validDERVersionCore v) = true
              · simp [bv] at hpre
              · simp only [bv, Bool.false_eq_true, ↓reduceIte] at hpre
                rcases ha : Spec.GoModel.X509Key.parseDERHeaderAtCore src av seqSp.ValEnd with ⟨algSp, aok⟩
                rw [ha] at hpre; dsimp only at hpre
                by_cases ba : (!aok || (algSp.Tag != 48) || !Spec.GoModel.X509Key.parseDEROIDOnlyAtCore src algSp.ValStart algSp.ValEnd) = true
                · simp [ba] at hpre
                · simp only [ba, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hpre
                  have hvv : Spec.GoModel.X509Key.validDERVersionCore v = true := by
                    cases q : Spec.GoModel.X509Key.validDERVersionCore v <;> simp_all
                  unfold Spec.GoModel.X509Key.validDERVersionCore at hvv
                  simp only [Bool.or_eq_true, beq_iff_eq] at hvv
                  have haT : aok = true := by cases aok <;> simp_all
                  have haB := hhdr src av seqSp.ValEnd (by rw [ha]; exact haT)
                  rw [ha] at haB; dsimp only at haB
                  rcases hpre with ⟨hvEq, haSEq, haEEq, hAftEq, _⟩
                  rw [← hvEq, ← haSEq, ← haEEq, ← hAftEq]
                  exact ⟨hvv, haB.2.2.2.1, haB.2.2.2.2.2.2⟩
            have hpubV1 : hasPub = true → ver = 1 := by
              intro hp
              unfold Spec.GoModel.X509Key.parseDEROptionalV1PubKeyAtCore at hpub
              by_cases hc1 : (!Spec.GoModel.X509Key.validDERVersionCore ver ||
                  !Spec.GoModel.X509Key.validDERSliceBoundsCore pkSp.NextOffset seqSp.ValEnd (sLen src)) = true
              · simp [hc1] at hpub
              · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hpub
                by_cases hc2 : (pkSp.NextOffset == seqSp.ValEnd) = true
                · simp [hc2] at hpub; rw [hpub.1] at hp; cases hp
                · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hpub
                  rcases ho : Spec.GoModel.X509Key.parseDERHeaderAtCore src pkSp.NextOffset seqSp.ValEnd with ⟨oSp, oOk⟩
                  rw [ho] at hpub; dsimp only at hpub
                  by_cases hc3 : (!oOk || (oSp.NextOffset != seqSp.ValEnd) || !Spec.GoModel.X509Key.validDEROptionalV1TagCore ver oSp.Tag) = true
                  · simp [hc3] at hpub
                  · have hv1 : Spec.GoModel.X509Key.validDEROptionalV1TagCore ver oSp.Tag = true := by
                      cases q : Spec.GoModel.X509Key.validDEROptionalV1TagCore ver oSp.Tag <;> simp_all
                    unfold Spec.GoModel.X509Key.validDEROptionalV1TagCore at hv1
                    simp only [Bool.and_eq_true, beq_iff_eq] at hv1
                    exact hv1.1
            exact ⟨hpreInv.1, hpubV1, hpreInv.2.2, hpkBounds.2.2.2.2.2.2, by omega⟩

#print axioms Spec.Refinement.RootProtocols.x509_bitString_spki_pkcs8_span_containment_refines_spec

private theorem sliceRangeMap_cons (src : GoSlice UInt8) (base : Int) (m : Nat) :
    (List.range (m + 1)).map (fun i : Nat => (sGet src (base + (i : Int))).toNat) =
      (sGet src base).toNat :: (List.range m).map (fun i : Nat => (sGet src (base + 1 + (i : Int))).toNat) := by
  apply list_eq_of_getElem
  · simp
  · intro i h1 h2
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ]
      have hidx : base + ((k + 1 : Nat) : Int) = base + 1 + (k : Int) := by omega
      rw [hidx]

private theorem sliceRangeMap_take_1 (src : GoSlice UInt8) (base : Int) (m : Nat) (hm : 1 ≤ m) :
    ((List.range m).map (fun i : Nat => (sGet src (base + (i : Int))).toNat)).take 1 =
      [(sGet src base).toNat] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [sliceRangeMap_cons]; rfl

private theorem sliceRangeMap_take_2 (src : GoSlice UInt8) (base : Int) (m : Nat) (hm : 2 ≤ m) :
    ((List.range m).map (fun i : Nat => (sGet src (base + (i : Int))).toNat)).take 2 =
      [(sGet src base).toNat, (sGet src (base + 1)).toNat] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 = (k + 1) + 1 by omega, sliceRangeMap_cons, sliceRangeMap_cons]
  have h1 : base + 1 = base + 1 := rfl
  rfl

private theorem sliceRangeMap_take_3 (src : GoSlice UInt8) (base : Int) (m : Nat) (hm : 3 ≤ m) :
    ((List.range m).map (fun i : Nat => (sGet src (base + (i : Int))).toNat)).take 3 =
      [(sGet src base).toNat, (sGet src (base + 1)).toNat, (sGet src (base + 2)).toNat] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [show k + 3 = (k + 2) + 1 by omega, sliceRangeMap_cons,
      show k + 2 = (k + 1) + 1 by omega, sliceRangeMap_cons, sliceRangeMap_cons]
  have h2 : base + 1 + 1 = base + 2 := by omega
  simp [h2]

private theorem sliceRangeMap_take_4 (src : GoSlice UInt8) (base : Int) (m : Nat) (hm : 4 ≤ m) :
    ((List.range m).map (fun i : Nat => (sGet src (base + (i : Int))).toNat)).take 4 =
      [(sGet src base).toNat, (sGet src (base + 1)).toNat,
       (sGet src (base + 2)).toNat, (sGet src (base + 3)).toNat] := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [show k + 4 = (k + 3) + 1 by omega, sliceRangeMap_cons,
      show k + 3 = (k + 2) + 1 by omega, sliceRangeMap_cons,
      show k + 2 = (k + 1) + 1 by omega, sliceRangeMap_cons, sliceRangeMap_cons]
  have h2 : base + 1 + 1 = base + 2 := by omega
  have h3 : base + 2 + 1 = base + 3 := by omega
  simp [h2, h3]

private theorem validDERByteVal_u8 (x : UInt8) :
    Spec.GoModel.X509Key.validDERByteValCore (u8ToInt x) = true := by
  unfold Spec.GoModel.X509Key.validDERByteValCore u8ToInt
  have hlt : x.toNat < 256 := x.toBitVec.isLt
  simp [Int.ofNat_eq_coe, show (0 : Int) ≤ (x.toNat : Int) by omega, show (x.toNat : Int) < 256 by omega]

private theorem derLongStep_ok (src : GoSlice UInt8) (ls i tot : Int) (htot : tot ≤ 8388607) :
    (if decide ((8388607 : Int) < tot) = true then LoopCtl.ret ((0 : Int), false)
     else if (!Spec.GoModel.X509Key.validDERByteValCore (u8ToInt (sGet src (ls + i)))) = true then
       LoopCtl.ret ((0 : Int), false)
     else LoopCtl.cont (tot * 256 + u8ToInt (sGet src (ls + i)))) =
      LoopCtl.cont (tot * 256 + ((sGet src (ls + i)).toNat : Int)) := by
  have hnot : decide ((8388607 : Int) < tot) = false := decide_eq_false (by omega)
  rw [hnot, if_neg (by decide), validDERByteVal_u8, Bool.not_true, if_neg (by decide)]
  rfl

private theorem derLongStep_overflow (src : GoSlice UInt8) (ls i tot : Int) (htot : 8388607 < tot) :
    (if decide ((8388607 : Int) < tot) = true then LoopCtl.ret ((0 : Int), false)
     else if (!Spec.GoModel.X509Key.validDERByteValCore (u8ToInt (sGet src (ls + i)))) = true then
       LoopCtl.ret ((0 : Int), false)
     else LoopCtl.cont (tot * 256 + u8ToInt (sGet src (ls + i)))) =
      LoopCtl.ret ((0 : Int), false) := by
  rw [decide_eq_true htot, if_pos rfl]

private theorem parseDERLongLengthAtCore_exact (src : GoSlice UInt8) (ls : Int) (nb : Nat) (eg : Int)
    (hls : 0 ≤ ls) (hnb1 : 1 ≤ nb) (hnb4 : nb ≤ 4) (hfit : ls + (nb : Int) ≤ eg) (heg : eg ≤ sLen src)
    (hfirst : sGet src ls ≠ 0) :
    let bs := ((List.range (eg - ls).toNat).map (fun i : Nat => (sGet src (ls + (i : Int))).toNat)).take nb
    let val := bs.foldl (fun acc b => acc * 256 + b) 0
    Spec.GoModel.X509Key.parseDERLongLengthAtCore src ls (nb : Int) eg =
      if 128 ≤ val ∧ val ≤ Spec.BoxProtocols.derMaxLen ∧ (val : Int) ≤ eg - (ls + (nb : Int)) then
        ((val : Int), true)
      else
        (0, false) := by
  dsimp only
  unfold Spec.GoModel.X509Key.parseDERLongLengthAtCore Spec.GoModel.X509Key.validDERLongHeaderCore
    Spec.GoModel.X509Key.validDERSliceBoundsCore Spec.GoModel.X509Key.validDERLongValCore
    Spec.BoxProtocols.derMaxLen
  have hhdr : (((((decide (0 ≤ ls) && decide (ls ≤ eg)) && decide (eg ≤ sLen src)) &&
      decide (1 ≤ (nb : Int))) && decide ((nb : Int) ≤ 4)) && decide ((nb : Int) ≤ eg - ls)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have hnz : (sGet src ls == 0) = false := beq_false_of_ne hfirst
  simp only [hhdr, hnz, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hb0Lt : (sGet src ls).toNat < 256 := (sGet src ls).toBitVec.isLt
  have hb0Pos : 1 ≤ (sGet src ls).toNat := by
    have : (sGet src ls).toNat ≠ 0 := fun h => hfirst (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h))
    omega
  have hb1Lt : (sGet src (ls + 1)).toNat < 256 := (sGet src (ls + 1)).toBitVec.isLt
  have hb2Lt : (sGet src (ls + 2)).toNat < 256 := (sGet src (ls + 2)).toBitVec.isLt
  have hb3Lt : (sGet src (ls + 3)).toNat < 256 := (sGet src (ls + 3)).toBitVec.isLt
  have hfinal : ∀ (v : Nat) (k : Int), v ≤ 2147483647 →
      (if (!(decide ((128 : Int) ≤ (v : Int)) && decide ((v : Int) ≤ eg - (ls + k)))) = true then
        ((0 : Int), false)
       else ((v : Int), true)) =
      (if 128 ≤ v ∧ v ≤ 2147483647 ∧ (v : Int) ≤ eg - (ls + k) then ((v : Int), true) else (0, false)) := by
    intro v k hv
    by_cases hc : 128 ≤ v ∧ v ≤ 2147483647 ∧ (v : Int) ≤ eg - (ls + k)
    · rw [if_pos hc]
      have hok : (decide ((128 : Int) ≤ (v : Int)) && decide ((v : Int) ≤ eg - (ls + k))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [hok]; rfl
    · rw [if_neg hc]
      have hbad : (decide ((128 : Int) ≤ (v : Int)) && decide ((v : Int) ≤ eg - (ls + k))) = false := by
        cases h : (decide ((128 : Int) ≤ (v : Int)) && decide ((v : Int) ≤ eg - (ls + k)))
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
      rw [hbad]; rfl
  have hfold1 : ∀ a : Nat, List.foldl (fun acc b => acc * 256 + b) 0 [a] = a := by
    intro a; dsimp [List.foldl]; omega
  have hfold2 : ∀ a b : Nat, List.foldl (fun acc x => acc * 256 + x) 0 [a, b] = a * 256 + b := by
    intro a b; dsimp [List.foldl]; omega
  have hfold3 : ∀ a b c : Nat, List.foldl (fun acc x => acc * 256 + x) 0 [a, b, c] = (a * 256 + b) * 256 + c := by
    intro a b c; dsimp [List.foldl]; omega
  have hfold4 : ∀ a b c d : Nat, List.foldl (fun acc x => acc * 256 + x) 0 [a, b, c, d] = ((a * 256 + b) * 256 + c) * 256 + d := by
    intro a b c d; dsimp [List.foldl]; omega
  rcases (by omega : nb = 1 ∨ nb = 2 ∨ nb = 3 ∨ nb = 4) with rfl | rfl | rfl | rfl
  · rw [show ((1 : Nat) : Int) = 1 from rfl, forRangeCtl_0_1,
        sliceRangeMap_take_1 src ls (eg - ls).toNat (by omega),
        derLongStep_ok src ls 0 0 (by omega)]
    dsimp only
    rw [Int.add_zero, Int.zero_mul, Int.zero_add, hfold1]
    exact hfinal (sGet src ls).toNat 1 (by omega)
  · rw [show ((2 : Nat) : Int) = 2 from rfl, forRangeCtl_0_2,
        sliceRangeMap_take_2 src ls (eg - ls).toNat (by omega),
        derLongStep_ok src ls 0 0 (by omega)]
    dsimp only
    rw [Int.add_zero, Int.zero_mul, Int.zero_add,
        derLongStep_ok src ls 1 ((sGet src ls).toNat : Int) (by omega)]
    dsimp only
    have hvalEq : ((sGet src ls).toNat : Int) * 256 + ((sGet src (ls + 1)).toNat : Int) =
        (((sGet src ls).toNat * 256 + (sGet src (ls + 1)).toNat : Nat) : Int) := by
      omega
    rw [hvalEq, hfold2]
    exact hfinal _ 2 (by omega)
  · rw [show ((3 : Nat) : Int) = 3 from rfl, forRangeCtl_0_3,
        sliceRangeMap_take_3 src ls (eg - ls).toNat (by omega),
        derLongStep_ok src ls 0 0 (by omega)]
    dsimp only
    rw [Int.add_zero, Int.zero_mul, Int.zero_add,
        derLongStep_ok src ls 1 ((sGet src ls).toNat : Int) (by omega)]
    dsimp only
    rw [derLongStep_ok src ls 2 (((sGet src ls).toNat : Int) * 256 + ((sGet src (ls + 1)).toNat : Int)) (by omega)]
    dsimp only
    have hvalEq : (((sGet src ls).toNat : Int) * 256 + ((sGet src (ls + 1)).toNat : Int)) * 256 +
        ((sGet src (ls + 2)).toNat : Int) =
        ((((sGet src ls).toNat * 256 + (sGet src (ls + 1)).toNat) * 256 + (sGet src (ls + 2)).toNat : Nat) : Int) := by
      omega
    rw [hvalEq, hfold3]
    exact hfinal _ 3 (by omega)
  · rw [show ((4 : Nat) : Int) = 4 from rfl, forRangeCtl_0_4,
        sliceRangeMap_take_4 src ls (eg - ls).toNat (by omega),
        derLongStep_ok src ls 0 0 (by omega)]
    dsimp only
    rw [Int.add_zero, Int.zero_mul, Int.zero_add,
        derLongStep_ok src ls 1 ((sGet src ls).toNat : Int) (by omega)]
    dsimp only
    rw [derLongStep_ok src ls 2 (((sGet src ls).toNat : Int) * 256 + ((sGet src (ls + 1)).toNat : Int)) (by omega)]
    dsimp only
    let t3 := (((sGet src ls).toNat : Int) * 256 + ((sGet src (ls + 1)).toNat : Int)) * 256 +
        ((sGet src (ls + 2)).toNat : Int)
    let val4 := (((sGet src ls).toNat * 256 + (sGet src (ls + 1)).toNat) * 256 +
        (sGet src (ls + 2)).toNat) * 256 + (sGet src (ls + 3)).toNat
    have ht3Nat : t3 = ((((sGet src ls).toNat * 256 + (sGet src (ls + 1)).toNat) * 256 +
        (sGet src (ls + 2)).toNat : Nat) : Int) := by
      dsimp only [t3]; omega
    rw [hfold4]
    by_cases hov : (8388607 : Int) < t3
    · rw [derLongStep_overflow src ls 3 t3 hov]
      dsimp only
      have hgt : ¬ (val4 ≤ 2147483647) := by dsimp only [val4]; omega
      rw [if_neg (fun c => hgt c.2.1)]
    · rw [derLongStep_ok src ls 3 t3 (by omega)]
      dsimp only
      have hvalEq : t3 * 256 + ((sGet src (ls + 3)).toNat : Int) = (val4 : Int) := by
        rw [ht3Nat]; dsimp only [val4]; omega
      rw [hvalEq]
      exact hfinal val4 4 (by dsimp only [val4]; omega)

private theorem derDecodeLength_long_nonempty (b0 first : Nat) (tl : List Nat)
    (hb0Lo : 128 < b0) (hb0Hi : b0 < 256)
    (hnb4 : b0 - 128 ≤ 4) (hlen : b0 - 128 ≤ (first :: tl).length)
    (hfirst : first ≠ 0)
    (hall : ((first :: tl).take (b0 - 128)).all (fun x => decide (x < 256)) = true) :
    let nb := b0 - 128
    let val := ((first :: tl).take nb).foldl (fun acc b => acc * 256 + b) 0
    Spec.BoxProtocols.derDecodeLength (b0 :: first :: tl) =
      if val < 128 ∨ Spec.BoxProtocols.derMaxLen < val then none else some (val, 1 + nb) := by
  dsimp only
  unfold Spec.BoxProtocols.derDecodeLength
  have hne128 : (b0 == 128) = false := beq_false_of_ne (by omega)
  have hcond : (b0 - 128 == 0 || decide (b0 - 128 > 4) || decide ((first :: tl).length < b0 - 128)) = false := by
    cases h : (b0 - 128 == 0 || decide (b0 - 128 > 4) || decide ((first :: tl).length < b0 - 128))
    · rfl
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega
  have hf0 : (first == 0) = false := beq_false_of_ne hfirst
  simp only [show ¬ (b0 ≥ 256) by omega, show ¬ (b0 < 128) by omega, hne128, hcond, hf0, hall,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let val := ((first :: tl).take (b0 - 128)).foldl (fun acc b => acc * 256 + b) 0
  change (if (decide (val < 128) || decide (val > Spec.BoxProtocols.derMaxLen)) = true
          then none else some (val, 1 + (b0 - 128))) = _
  by_cases hbad : val < 128 ∨ Spec.BoxProtocols.derMaxLen < val
  · rw [if_pos hbad]
    have hb : (decide (val < 128) || decide (val > Spec.BoxProtocols.derMaxLen)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [if_pos hb]
  · rw [if_neg hbad]
    have hb : (decide (val < 128) || decide (val > Spec.BoxProtocols.derMaxLen)) = false := by
      cases h : (decide (val < 128) || decide (val > Spec.BoxProtocols.derMaxLen))
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega
    rw [hb]; rfl

-- Theorem 13.4: Positive bidirectional equivalence of X509Key.parseDERHeaderAtCore against
-- Spec.BoxProtocols.derDecodeLength (Tag, ValStart, ValEnd, NextOffset, decoded length)
-- plus end-to-end GoModel encode-then-parse roundtrip (encodeDERLengthCore / encodeDERTLVHeaderCore
-- -> parseDERHeaderAtCore / parseDERExactTLVCore) for all 0 <= bodyLen <= 2147483641.
theorem x509_derHeader_positive_and_roundtrip_refines_spec
    (src : GoSlice UInt8) (off end_go : Int)
    (dst : Array UInt8) (tag : UInt8) (bodyLen rtEnd : Int) :
    (0 ≤ off → off + 2 ≤ end_go → end_go ≤ sLen src →
      let lenBytes : List Nat :=
        (List.range (end_go - (off + 1)).toNat).map (fun i : Nat => (sGet src (off + 1 + (i : Int))).toNat)
      (∀ valLen lenFieldBytes : Nat,
        Spec.BoxProtocols.derDecodeLength lenBytes = some (valLen, lenFieldBytes) →
        off + 1 + (lenFieldBytes : Int) + (valLen : Int) ≤ end_go →
        Spec.GoModel.X509Key.parseDERHeaderAtCore src off end_go =
          ({ Tag := sGet src off,
             ValStart := off + 1 + (lenFieldBytes : Int),
             ValEnd := off + 1 + (lenFieldBytes : Int) + (valLen : Int),
             NextOffset := off + 1 + (lenFieldBytes : Int) + (valLen : Int) }, true)) ∧
      (∀ sp : Spec.GoModel.X509Key.derTLVSpan,
        Spec.GoModel.X509Key.parseDERHeaderAtCore src off end_go = (sp, true) →
        sp.Tag = sGet src off ∧
        1 ≤ sp.ValStart - (off + 1) ∧ 0 ≤ sp.ValEnd - sp.ValStart ∧
        sp.NextOffset = sp.ValEnd ∧ sp.ValEnd ≤ end_go ∧
        Spec.BoxProtocols.derDecodeLength lenBytes =
          some ((sp.ValEnd - sp.ValStart).toNat, (sp.ValStart - (off + 1)).toNat))) ∧
    (0 ≤ bodyLen → bodyLen ≤ 2147483641 →
      let enc := Spec.GoModel.X509Key.encodeDERTLVHeaderCore dst tag bodyLen
      let lenEnc := Spec.GoModel.X509Key.encodeDERLengthCore (mkArr 5 0) bodyLen
      enc.2.2.1 ≤ rtEnd → rtEnd ≤ (dst.size : Int) →
      enc.2.2.2 = true ∧ lenEnc.2.2 = true ∧
      enc.2.1 = 1 + lenEnc.2.1 ∧ enc.2.2.1 = enc.2.1 + bodyLen ∧
      Spec.BoxProtocols.derEncodeLength bodyLen.toNat = some (arrBytes lenEnc.1 lenEnc.2.1.toNat) ∧
      Spec.GoModel.X509Key.parseDERHeaderAtCore (sliceOf enc.1) 0 rtEnd =
        ({ Tag := tag, ValStart := enc.2.1, ValEnd := enc.2.2.1, NextOffset := enc.2.2.1 }, true) ∧
      (enc.2.2.1 = (dst.size : Int) →
        Spec.GoModel.X509Key.parseDERExactTLVCore (sliceOf enc.1) tag = (enc.2.1, enc.2.2.1, true))) := by
  have hpos : ∀ (s : GoSlice UInt8) (o e : Int),
      0 ≤ o → o + 2 ≤ e → e ≤ sLen s →
      let lenBytes : List Nat :=
        (List.range (e - (o + 1)).toNat).map (fun i : Nat => (sGet s (o + 1 + (i : Int))).toNat)
      (∀ valLen lenFieldBytes : Nat,
        Spec.BoxProtocols.derDecodeLength lenBytes = some (valLen, lenFieldBytes) →
        o + 1 + (lenFieldBytes : Int) + (valLen : Int) ≤ e →
        Spec.GoModel.X509Key.parseDERHeaderAtCore s o e =
          ({ Tag := sGet s o,
             ValStart := o + 1 + (lenFieldBytes : Int),
             ValEnd := o + 1 + (lenFieldBytes : Int) + (valLen : Int),
             NextOffset := o + 1 + (lenFieldBytes : Int) + (valLen : Int) }, true)) ∧
      (∀ sp : Spec.GoModel.X509Key.derTLVSpan,
        Spec.GoModel.X509Key.parseDERHeaderAtCore s o e = (sp, true) →
        sp.Tag = sGet s o ∧
        1 ≤ sp.ValStart - (o + 1) ∧ 0 ≤ sp.ValEnd - sp.ValStart ∧
        sp.NextOffset = sp.ValEnd ∧ sp.ValEnd ≤ e ∧
        Spec.BoxProtocols.derDecodeLength lenBytes =
          some ((sp.ValEnd - sp.ValStart).toNat, (sp.ValStart - (o + 1)).toNat)) := by
    intro s o e ho ho2 he
    dsimp only
    let b0u := sGet s (o + 1)
    let b0 := b0u.toNat
    have hb0Lt : b0 < 256 := b0u.toBitVec.isLt
    let rest := (List.range (e - (o + 2)).toNat).map (fun i : Nat => (sGet s (o + 2 + (i : Int))).toNat)
    have hcons : (List.range (e - (o + 1)).toNat).map (fun i : Nat => (sGet s (o + 1 + (i : Int))).toNat) =
        b0 :: rest := by
      have hlenEq : (e - (o + 1)).toNat = (e - (o + 2)).toNat + 1 := by omega
      rw [hlenEq, sliceRangeMap_cons]
      have hbase : o + 1 + 1 = o + 2 := by omega
      simp [b0, b0u, rest, hbase]
    have hrestAll : ∀ k : Nat, (rest.take k).all (fun x => decide (x < 256)) = true := by
      intro k
      apply List.all_eq_true.mpr
      intro x hx
      have hmem : x ∈ rest := List.mem_of_mem_take hx
      rw [List.mem_map] at hmem
      rcases hmem with ⟨idx, _, rfl⟩
      exact decide_eq_true (sGet s (o + 2 + (idx : Int))).toBitVec.isLt
    have hvalBounds : Spec.GoModel.X509Key.validDERSliceBoundsCore o e (sLen s) = true := by
      unfold Spec.GoModel.X509Key.validDERSliceBoundsCore
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have huB0 : u8ToInt b0u = (b0 : Int) := rfl
    have hparseBase : Spec.GoModel.X509Key.parseDERHeaderAtCore s o e =
        if b0u == 128 then (({} : Spec.GoModel.X509Key.derTLVSpan), false)
        else if decide ((b0 : Int) < 128) then
          if decide (e - (o + 2) < (b0 : Int)) then (({} : Spec.GoModel.X509Key.derTLVSpan), false)
          else ({ Tag := sGet s o, ValStart := o + 2, ValEnd := o + 2 + (b0 : Int),
                  NextOffset := o + 2 + (b0 : Int) }, true)
        else
          let (valLen, lenOK) := Spec.GoModel.X509Key.parseDERLongLengthAtCore s (o + 2) ((b0 : Int) - 128) e
          if !lenOK then (({} : Spec.GoModel.X509Key.derTLVSpan), false)
          else
            let valStart := (o + 2) + ((b0 : Int) - 128)
            ({ Tag := sGet s o, ValStart := valStart, ValEnd := valStart + valLen,
               NextOffset := valStart + valLen }, true) := by
      unfold Spec.GoModel.X509Key.parseDERHeaderAtCore
      simp only [hvalBounds, Bool.not_true, show ¬ (e - o < 2) by omega, decide_false,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      change (if b0u == 128 then (({} : Spec.GoModel.X509Key.derTLVSpan), false)
        else if (decide (u8ToInt b0u < 0) || decide (256 ≤ u8ToInt b0u)) then (({} : Spec.GoModel.X509Key.derTLVSpan), false)
        else _) = _
      rw [huB0]
      simp only [show ¬ ((b0 : Int) < 0) by omega, show ¬ ((256 : Int) ≤ (b0 : Int)) by omega,
        decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    rw [hcons]
    by_cases hshort : b0 < 128
    · have hne128 : (b0u == 128) = false := beq_false_of_ne (fun h => by
        have := congrArg UInt8.toNat h; change b0 = 128 at this; omega)
      have hdec : Spec.BoxProtocols.derDecodeLength (b0 :: rest) = some (b0, 1) := by
        unfold Spec.BoxProtocols.derDecodeLength
        simp [show ¬ (b0 ≥ 256) by omega, hshort]
      rw [hdec, hparseBase]
      simp only [hne128, show (b0 : Int) < 128 by omega, decide_true, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro valLen lenFieldBytes hopt hfit
        injection hopt with hp
        rcases Prod.mk.inj hp with ⟨hvl, hlf⟩
        subst hvl; subst hlf
        have hnf : ¬ (e - (o + 2) < (b0 : Int)) := by omega
        simp only [hnf, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h1 : o + 1 + ((1 : Nat) : Int) = o + 2 := by omega
        rw [h1]
      · intro sp hsp
        by_cases hfit : e - (o + 2) < (b0 : Int)
        · simp [hfit] at hsp
        · simp only [hfit, decide_false, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp
          rcases hsp with ⟨rfl, _⟩
          dsimp only
          have hs1 : (o + 2 + (b0 : Int) - (o + 2)).toNat = b0 := by omega
          have hs2 : (o + 2 - (o + 1)).toNat = 1 := by omega
          exact ⟨rfl, by omega, by omega, rfl, by omega, by rw [hs1, hs2]⟩
    · by_cases h128 : b0 = 128
      · have heq128 : (b0u == 128) = true := beq_iff_eq.mpr (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h128))
        have hdec : Spec.BoxProtocols.derDecodeLength (b0 :: rest) = none := by
          rw [h128]; exact Spec.BoxProtocols.derDecodeLength_rejects_indefinite rest
        rw [hdec, hparseBase, heq128]
        simp only [↓reduceIte]
        exact ⟨fun _ _ hc _ => (by cases hc), fun _ hc => (by cases hc)⟩
      · have hne128 : (b0u == 128) = false := beq_false_of_ne (fun h => h128 (congrArg UInt8.toNat h))
        let nb : Nat := b0 - 128
        have hnb1 : 1 ≤ nb := by omega
        have hnbInt : (b0 : Int) - 128 = (nb : Int) := by omega
        rw [hparseBase]
        simp only [hne128, show ¬ ((b0 : Int) < 128) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, hnbInt]
        by_cases hnbValid : nb ≤ 4 ∧ (nb : Int) ≤ e - (o + 2)
        · have hrestLen : nb ≤ rest.length := by simp [rest]; omega
          have hmPos : 1 ≤ (e - (o + 2)).toNat := by omega
          obtain ⟨m', hm'⟩ : ∃ m', (e - (o + 2)).toNat = m' + 1 := ⟨(e - (o + 2)).toNat - 1, by omega⟩
          have hrestCons : rest = (sGet s (o + 2)).toNat ::
              (List.range m').map (fun i : Nat => (sGet s (o + 2 + 1 + (i : Int))).toNat) := by
            dsimp only [rest]; rw [hm', sliceRangeMap_cons]
          by_cases hfirst0 : sGet s (o + 2) = 0
          · have hdecNone : Spec.BoxProtocols.derDecodeLength (b0 :: rest) = none := by
              unfold Spec.BoxProtocols.derDecodeLength
              simp only [show ¬ (b0 ≥ 256) by omega, hshort, beq_false_of_ne h128,
                Bool.false_eq_true, ↓reduceIte]
              have hcond : (b0 - 128 == 0 || decide (b0 - 128 > 4) || decide (rest.length < b0 - 128)) = false := by
                cases h : (b0 - 128 == 0 || decide (b0 - 128 > 4) || decide (rest.length < b0 - 128))
                · rfl
                · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h; omega
              simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              rw [hrestCons, hfirst0]; simp
            have hllFalse : (Spec.GoModel.X509Key.parseDERLongLengthAtCore s (o + 2) (nb : Int) e).2 = false := by
              unfold Spec.GoModel.X509Key.parseDERLongLengthAtCore; simp [hfirst0]
            rw [hdecNone]
            rcases hll : Spec.GoModel.X509Key.parseDERLongLengthAtCore s (o + 2) (nb : Int) e with ⟨vl, lok⟩
            rw [hll] at hllFalse; dsimp only at hllFalse; subst hllFalse
            exact ⟨fun _ _ hc _ => (by cases hc), fun _ hc => (by simp at hc)⟩
          · have hllEq := parseDERLongLengthAtCore_exact s (o + 2) nb e (by omega) hnb1 hnbValid.1 (by omega) he hfirst0
            dsimp only at hllEq
            let val := (rest.take nb).foldl (fun acc b => acc * 256 + b) 0
            have hfirstNat : (sGet s (o + 2)).toNat ≠ 0 := fun h =>
              hfirst0 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq h))
            have hdecEq : Spec.BoxProtocols.derDecodeLength (b0 :: rest) =
                if val < 128 ∨ Spec.BoxProtocols.derMaxLen < val then none else some (val, 1 + nb) := by
              have hle' : b0 - 128 ≤ ((sGet s (o + 2)).toNat ::
                  (List.range m').map (fun i : Nat => (sGet s (o + 2 + 1 + (i : Int))).toNat)).length := by
                rw [← hrestCons]; exact hrestLen
              have hall' : (((sGet s (o + 2)).toNat ::
                  (List.range m').map (fun i : Nat => (sGet s (o + 2 + 1 + (i : Int))).toNat)).take (b0 - 128)).all
                  (fun x => decide (x < 256)) = true := by
                rw [← hrestCons]; exact hrestAll nb
              have hd := derDecodeLength_long_nonempty b0 (sGet s (o + 2)).toNat
                ((List.range m').map (fun i : Nat => (sGet s (o + 2 + 1 + (i : Int))).toNat))
                (by omega) hb0Lt hnbValid.1 hle' hfirstNat hall'
              dsimp only at hd
              rw [← hrestCons] at hd
              exact hd
            rw [hdecEq]
            constructor
            · intro valLen lenFieldBytes hopt hfit
              by_cases hbad : val < 128 ∨ Spec.BoxProtocols.derMaxLen < val
              · rw [if_pos hbad] at hopt; cases hopt
              · rw [if_neg hbad] at hopt
                injection hopt with hp
                rcases Prod.mk.inj hp with ⟨hvl, hlf⟩
                subst hvl; subst hlf
                have hok : 128 ≤ val ∧ val ≤ Spec.BoxProtocols.derMaxLen ∧ (val : Int) ≤ e - (o + 2 + (nb : Int)) := by
                  refine ⟨by omega, by omega, by omega⟩
                have hllTrue : Spec.GoModel.X509Key.parseDERLongLengthAtCore s (o + 2) (nb : Int) e = ((val : Int), true) := by
                  rw [hllEq, if_pos hok]
                rw [hllTrue]
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hvs : o + 2 + (nb : Int) = o + 1 + ((1 + nb : Nat) : Int) := by omega
                rw [hvs]
            · intro sp hsp
              by_cases hok : 128 ≤ val ∧ val ≤ Spec.BoxProtocols.derMaxLen ∧ (val : Int) ≤ e - (o + 2 + (nb : Int))
              · have hllTrue : Spec.GoModel.X509Key.parseDERLongLengthAtCore s (o + 2) (nb : Int) e = ((val : Int), true) := by
                  rw [hllEq, if_pos hok]
                rw [hllTrue] at hsp
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hsp
                rcases hsp with ⟨rfl, _⟩
                dsimp only
                have hnotBad : ¬ (val < 128 ∨ Spec.BoxProtocols.derMaxLen < val) := by omega
                rw [if_neg hnotBad]
                have hs1 : (o + 2 + (nb : Int) + (val : Int) - (o + 2 + (nb : Int))).toNat = val := by omega
                have hs2 : (o + 2 + (nb : Int) - (o + 1)).toNat = 1 + nb := by omega
                exact ⟨rfl, by omega, by omega, rfl, by omega, by rw [hs1, hs2]⟩
              · have hllFalse : Spec.GoModel.X509Key.parseDERLongLengthAtCore s (o + 2) (nb : Int) e = (0, false) := by
                  rw [hllEq, if_neg hok]
                rw [hllFalse] at hsp
                simp at hsp
        · have hdecNone : Spec.BoxProtocols.derDecodeLength (b0 :: rest) = none := by
            unfold Spec.BoxProtocols.derDecodeLength
            simp only [show ¬ (b0 ≥ 256) by omega, hshort, beq_false_of_ne h128,
              Bool.false_eq_true, ↓reduceIte]
            have hcond : (b0 - 128 == 0 || decide (b0 - 128 > 4) || decide (rest.length < b0 - 128)) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, rest, List.length_map, List.length_range]
              omega
            simp [hcond]
          have hllFalse : (Spec.GoModel.X509Key.parseDERLongLengthAtCore s (o + 2) (nb : Int) e).2 = false := by
            unfold Spec.GoModel.X509Key.parseDERLongLengthAtCore Spec.GoModel.X509Key.validDERLongHeaderCore
            have hbad : (Spec.GoModel.X509Key.validDERSliceBoundsCore (o + 2) e (sLen s) &&
                decide (1 ≤ (nb : Int)) && decide ((nb : Int) ≤ 4) && decide ((nb : Int) ≤ e - (o + 2))) = false := by
              cases h : (Spec.GoModel.X509Key.validDERSliceBoundsCore (o + 2) e (sLen s) &&
                  decide (1 ≤ (nb : Int)) && decide ((nb : Int) ≤ 4) && decide ((nb : Int) ≤ e - (o + 2)))
              · rfl
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
            simp [hbad]
          rw [hdecNone]
          rcases hll : Spec.GoModel.X509Key.parseDERLongLengthAtCore s (o + 2) (nb : Int) e with ⟨vl, lok⟩
          rw [hll] at hllFalse; dsimp only at hllFalse; subst hllFalse
          exact ⟨fun _ _ hc _ => (by cases hc), fun _ hc => (by simp at hc)⟩
  refine ⟨hpos src off end_go, ?_⟩
  intro h0 hmax
  dsimp only
  intro hend hendLe
  have hlenSpec := x509_derLength_encode_refines_spec (mkArr 5 0) (by rw [size_mkArr]; omega) bodyLen h0
    (by unfold Spec.BoxProtocols.derMaxLen; omega)
  dsimp only at hlenSpec
  rcases hlenEq : Spec.GoModel.X509Key.encodeDERLengthCore (mkArr 5 0) bodyLen with ⟨lenArr, nLen, lenOK⟩
  rw [hlenEq] at hlenSpec
  dsimp only at hlenSpec
  rcases hlenSpec with ⟨hlenOK, hnLen1, hnLen5, hderEnc, _⟩
  have hencDef : Spec.GoModel.X509Key.encodeDERTLVHeaderCore dst tag bodyLen =
      (forRange 0 nLen (setArr dst 0 tag) (fun i d => setArr d (1 + i) (getArr lenArr i)),
       1 + nLen, 1 + nLen + bodyLen, true) := by
    unfold Spec.GoModel.X509Key.encodeDERTLVHeaderCore
    simp only [show ¬ (bodyLen < 0) by omega, show ¬ ((2147483641 : Int) < bodyLen) by omega,
      decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hlenEq, hlenOK, Bool.not_true]
  rw [hencDef] at hend ⊢
  dsimp only at hend ⊢
  have hdstLen : 1 + nLen.toNat ≤ dst.size := by omega
  have hcopy := forRange_setArr_copy (setArr dst 0 tag) 1 nLen.toNat (fun i => getArr lenArr i)
    (by rw [size_setArr]; exact hdstLen)
  have hnCast : ((nLen.toNat : Nat) : Int) = nLen := by omega
  have hfunEq : (fun i d => setArr d (((1 : Nat) : Int) + i) (getArr lenArr i)) =
      (fun i d => setArr d ((1 : Int) + i) (getArr lenArr i)) := rfl
  dsimp only at hcopy
  rw [hnCast, hfunEq, size_setArr] at hcopy
  let outArr := forRange 0 nLen (setArr dst 0 tag) (fun i d => setArr d (1 + i) (getArr lenArr i))
  have houtSz : outArr.size = dst.size := hcopy.1
  have htag0 : sGet (sliceOf outArr) 0 = tag := by
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, sGet_sliceOf outArr 0 (by omega)]
    rw [hcopy.2.2 0 (Or.inl (by omega)), show ((0 : Nat) : Int) = 0 from rfl,
        getArr_setArr_same dst 0 tag (by omega) (by omega)]
  have hlenPrefix :
      (List.range (rtEnd - (0 + 1)).toNat).map (fun i : Nat => (sGet (sliceOf outArr) (0 + 1 + (i : Int))).toNat) =
        arrBytes lenArr nLen.toNat ++
        (List.range ((rtEnd - (0 + 1)).toNat - nLen.toNat)).map
          (fun i : Nat => (sGet (sliceOf outArr) (1 + (nLen.toNat + i : Nat))).toNat) := by
    have hsplit : (rtEnd - (0 + 1)).toNat = nLen.toNat + ((rtEnd - (0 + 1)).toNat - nLen.toNat) := by omega
    conv => lhs; rw [hsplit]
    rw [List.range_add, List.map_append, List.map_map]
    apply append_congr
    · unfold arrBytes
      apply List.map_congr_left
      intro k hk
      rw [List.mem_range] at hk
      have hidx : (0 : Int) + 1 + (k : Int) = ((1 + k : Nat) : Int) := by omega
      rw [hidx, sGet_sliceOf outArr (1 + k) (by omega), hcopy.2.1 k hk]
    · apply List.map_congr_left
      intro k _
      have hidx : (0 : Int) + 1 + ((nLen.toNat + k : Nat) : Int) = 1 + ((nLen.toNat + k : Nat) : Int) := by omega
      simp [hidx]
  have hdecRT := Spec.BoxProtocols.derDecodeLength_encodeLength_roundtrip bodyLen.toNat
    ((List.range ((rtEnd - (0 + 1)).toNat - nLen.toNat)).map
      (fun i : Nat => (sGet (sliceOf outArr) (1 + (nLen.toNat + i : Nat))).toNat))
    (by unfold Spec.BoxProtocols.derMaxLen; omega)
  rw [hderEnc] at hdecRT
  dsimp only at hdecRT
  rw [arrBytes_length, ← hlenPrefix] at hdecRT
  have hparse := (hpos (sliceOf outArr) 0 rtEnd (by omega) (by omega)
    (by unfold sLen sliceOf; rw [houtSz]; exact hendLe)).1 bodyLen.toNat nLen.toNat hdecRT (by omega)
  have hparseEq : Spec.GoModel.X509Key.parseDERHeaderAtCore (sliceOf outArr) 0 rtEnd =
      ({ Tag := tag, ValStart := 1 + nLen, ValEnd := 1 + nLen + bodyLen,
         NextOffset := 1 + nLen + bodyLen }, true) := by
    rw [hparse, htag0]
    have h1 : (0 : Int) + 1 + (nLen.toNat : Int) = 1 + nLen := by omega
    have h2 : (bodyLen.toNat : Int) = bodyLen := by omega
    rw [h1, h2]
  refine ⟨rfl, hlenOK, rfl, rfl, hderEnc, hparseEq, ?_⟩
  intro htotEq
  have hslen : sLen (sliceOf outArr) = rtEnd := by
    unfold sLen sliceOf; dsimp only; rw [houtSz, Int.ofNat_eq_coe]; omega
  unfold Spec.GoModel.X509Key.parseDERExactTLVCore
  rw [hslen, hparseEq]
  have hrtEq : 1 + nLen + bodyLen = rtEnd := by omega
  simp [hrtEq]

#print axioms Spec.Refinement.RootProtocols.x509_derHeader_positive_and_roundtrip_refines_spec

end Spec.Refinement.RootProtocols
