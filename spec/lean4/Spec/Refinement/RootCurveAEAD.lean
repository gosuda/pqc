import Std.Tactic.BVDecide
import Spec.X448
import Spec.Ed448
import Spec.Decaf448
import Spec.AEAD
import Spec.AESGCMSIV
import Spec.BoxProtocols
import Spec.GoModel.Runtime
import Spec.GoModel.StdCrypto
import Spec.GoModel.Kernels
import Spec.GoModel.SubtleExt
import Spec.GoModel.X448
import Spec.GoModel.Ed448
import Spec.GoModel.Decaf448
import Spec.GoModel.AEGIS256
import Spec.GoModel.AESGCMSIV
import Spec.GoModel.XAES256GCM

set_option autoImplicit false

namespace Spec.Refinement.RootCurveAEAD

open Spec.GoModel.Runtime

-- =============================================================================
-- 0. Shared Array, BitVec, Byte-Packing, and Exhaustive UInt8 Proof Helpers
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

private theorem getArr_mkArr {α : Type} [Inhabited α] (n : Nat) (v : α) (i : Int)
    (h0 : 0 ≤ i) (hlt : i.toNat < n) :
    getArr (mkArr n v) i = v := by
  unfold getArr mkArr
  have hn : ¬ (i < 0) := by omega
  simp [hn, Array.getD, hlt]

private theorem getArr_ofNat {α : Type} [Inhabited α] (a : Array α) (k : Nat) :
    getArr a (k : Int) = a.getD k default := by
  unfold getArr
  have hn : ¬ ((k : Int) < 0) := by omega
  simp only [hn, ↓reduceIte]
  rfl

private theorem array_ext_getArr {α : Type} [Inhabited α] (a b : Array α)
    (hsz : a.size = b.size)
    (hget : ∀ k : Nat, k < a.size → getArr a (k : Int) = getArr b (k : Int)) :
    a = b := by
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have hg := hget i hi1
    rw [getArr_ofNat, getArr_ofNat] at hg
    simp only [Array.getD, hi1, hi2, ↓reduceDIte] at hg
    exact hg

private theorem array16_getD {α : Type}
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 d : α) :
    let a := #[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
    a.size = 16 ∧
    a.getD 0 d = v0 ∧ a.getD 1 d = v1 ∧ a.getD 2 d = v2 ∧ a.getD 3 d = v3 ∧
    a.getD 4 d = v4 ∧ a.getD 5 d = v5 ∧ a.getD 6 d = v6 ∧ a.getD 7 d = v7 ∧
    a.getD 8 d = v8 ∧ a.getD 9 d = v9 ∧ a.getD 10 d = v10 ∧ a.getD 11 d = v11 ∧
    a.getD 12 d = v12 ∧ a.getD 13 d = v13 ∧ a.getD 14 d = v14 ∧ a.getD 15 d = v15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setArr4_get {α : Type} [Inhabited α] (dst : Array α) (off : Int)
    (hoff0 : 0 ≤ off) (hoff : off.toNat + 4 ≤ dst.size) (v0 v1 v2 v3 : α) :
    let d3 := setArr (setArr (setArr (setArr dst off v0) (off + 1) v1) (off + 2) v2) (off + 3) v3
    d3.size = dst.size ∧
    getArr d3 off = v0 ∧ getArr d3 (off + 1) = v1 ∧
    getArr d3 (off + 2) = v2 ∧ getArr d3 (off + 3) = v3 ∧
    (∀ j : Int, j ≠ off → j ≠ off + 1 → j ≠ off + 2 → j ≠ off + 3 →
      getArr d3 j = getArr dst j) := by
  dsimp only
  generalize h0 : setArr dst off v0 = d0
  generalize h1 : setArr d0 (off + 1) v1 = d1
  generalize h2 : setArr d1 (off + 2) v2 = d2
  generalize h3 : setArr d2 (off + 3) v3 = d3
  have s0 : d0.size = dst.size := by rw [← h0, size_setArr]
  have s1 : d1.size = dst.size := by rw [← h1, size_setArr, s0]
  have s2 : d2.size = dst.size := by rw [← h2, size_setArr, s1]
  have s3 : d3.size = dst.size := by rw [← h3, size_setArr, s2]
  have g0 : getArr d3 off = v0 := by
    rw [← h3, getArr_setArr_ne d2 _ _ _ (by omega), ← h2, getArr_setArr_ne d1 _ _ _ (by omega),
        ← h1, getArr_setArr_ne d0 _ _ _ (by omega), ← h0]
    exact getArr_setArr_same dst off v0 hoff0 (by omega)
  have g1 : getArr d3 (off + 1) = v1 := by
    rw [← h3, getArr_setArr_ne d2 _ _ _ (by omega), ← h2, getArr_setArr_ne d1 _ _ _ (by omega), ← h1]
    exact getArr_setArr_same d0 (off + 1) v1 (by omega) (by omega)
  have g2 : getArr d3 (off + 2) = v2 := by
    rw [← h3, getArr_setArr_ne d2 _ _ _ (by omega), ← h2]
    exact getArr_setArr_same d1 (off + 2) v2 (by omega) (by omega)
  have g3 : getArr d3 (off + 3) = v3 := by
    rw [← h3]; exact getArr_setArr_same d2 (off + 3) v3 (by omega) (by omega)
  have go : ∀ j : Int, j ≠ off → j ≠ off + 1 → j ≠ off + 2 → j ≠ off + 3 →
      getArr d3 j = getArr dst j := by
    intro j hj0 hj1 hj2 hj3
    rw [← h3, getArr_setArr_ne d2 _ _ _ (by omega), ← h2, getArr_setArr_ne d1 _ _ _ (by omega),
        ← h1, getArr_setArr_ne d0 _ _ _ (by omega), ← h0, getArr_setArr_ne dst _ _ _ (by omega)]
  exact ⟨s3, g0, g1, g2, g3, go⟩

private theorem setArr16_get {α : Type} [Inhabited α] (dst : Array α) (hdst : dst.size = 16)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : α) :
    let d15 := setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr
      (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr dst
      0 v0) 1 v1) 2 v2) 3 v3) 4 v4) 5 v5) 6 v6) 7 v7)
      8 v8) 9 v9) 10 v10) 11 v11) 12 v12) 13 v13) 14 v14) 15 v15
    d15.size = 16 ∧
    getArr d15 0 = v0 ∧ getArr d15 1 = v1 ∧ getArr d15 2 = v2 ∧ getArr d15 3 = v3 ∧
    getArr d15 4 = v4 ∧ getArr d15 5 = v5 ∧ getArr d15 6 = v6 ∧ getArr d15 7 = v7 ∧
    getArr d15 8 = v8 ∧ getArr d15 9 = v9 ∧ getArr d15 10 = v10 ∧ getArr d15 11 = v11 ∧
    getArr d15 12 = v12 ∧ getArr d15 13 = v13 ∧ getArr d15 14 = v14 ∧ getArr d15 15 = v15 := by
  dsimp only
  have ha := setArr4_get dst 0 (by decide) (by rw [hdst]; decide) v0 v1 v2 v3
  dsimp only at ha
  rw [show (0 : Int) + 1 = 1 from rfl, show (0 : Int) + 2 = 2 from rfl, show (0 : Int) + 3 = 3 from rfl] at ha
  generalize setArr (setArr (setArr (setArr dst 0 v0) 1 v1) 2 v2) 3 v3 = a at ha ⊢
  rcases ha with ⟨sa, ga0, ga1, ga2, ga3, _⟩
  have hb := setArr4_get a 4 (by decide) (by rw [sa, hdst]; decide) v4 v5 v6 v7
  dsimp only at hb
  rw [show (4 : Int) + 1 = 5 from rfl, show (4 : Int) + 2 = 6 from rfl, show (4 : Int) + 3 = 7 from rfl] at hb
  generalize setArr (setArr (setArr (setArr a 4 v4) 5 v5) 6 v6) 7 v7 = b at hb ⊢
  rcases hb with ⟨sb, gb4, gb5, gb6, gb7, gbo⟩
  have hc := setArr4_get b 8 (by decide) (by rw [sb, sa, hdst]; decide) v8 v9 v10 v11
  dsimp only at hc
  rw [show (8 : Int) + 1 = 9 from rfl, show (8 : Int) + 2 = 10 from rfl, show (8 : Int) + 3 = 11 from rfl] at hc
  generalize setArr (setArr (setArr (setArr b 8 v8) 9 v9) 10 v10) 11 v11 = c at hc ⊢
  rcases hc with ⟨sc, gc8, gc9, gc10, gc11, gco⟩
  have hd := setArr4_get c 12 (by decide) (by rw [sc, sb, sa, hdst]; decide) v12 v13 v14 v15
  dsimp only at hd
  rw [show (12 : Int) + 1 = 13 from rfl, show (12 : Int) + 2 = 14 from rfl, show (12 : Int) + 3 = 15 from rfl] at hd
  generalize setArr (setArr (setArr (setArr c 12 v12) 13 v13) 14 v14) 15 v15 = d at hd ⊢
  rcases hd with ⟨sd, gd12, gd13, gd14, gd15, gdo⟩
  exact ⟨by rw [sd, sc, sb, sa, hdst],
    by rw [gdo 0 (by decide) (by decide) (by decide) (by decide), gco 0 (by decide) (by decide) (by decide) (by decide), gbo 0 (by decide) (by decide) (by decide) (by decide), ga0],
    by rw [gdo 1 (by decide) (by decide) (by decide) (by decide), gco 1 (by decide) (by decide) (by decide) (by decide), gbo 1 (by decide) (by decide) (by decide) (by decide), ga1],
    by rw [gdo 2 (by decide) (by decide) (by decide) (by decide), gco 2 (by decide) (by decide) (by decide) (by decide), gbo 2 (by decide) (by decide) (by decide) (by decide), ga2],
    by rw [gdo 3 (by decide) (by decide) (by decide) (by decide), gco 3 (by decide) (by decide) (by decide) (by decide), gbo 3 (by decide) (by decide) (by decide) (by decide), ga3],
    by rw [gdo 4 (by decide) (by decide) (by decide) (by decide), gco 4 (by decide) (by decide) (by decide) (by decide), gb4],
    by rw [gdo 5 (by decide) (by decide) (by decide) (by decide), gco 5 (by decide) (by decide) (by decide) (by decide), gb5],
    by rw [gdo 6 (by decide) (by decide) (by decide) (by decide), gco 6 (by decide) (by decide) (by decide) (by decide), gb6],
    by rw [gdo 7 (by decide) (by decide) (by decide) (by decide), gco 7 (by decide) (by decide) (by decide) (by decide), gb7],
    by rw [gdo 8 (by decide) (by decide) (by decide) (by decide), gc8],
    by rw [gdo 9 (by decide) (by decide) (by decide) (by decide), gc9],
    by rw [gdo 10 (by decide) (by decide) (by decide) (by decide), gc10],
    by rw [gdo 11 (by decide) (by decide) (by decide) (by decide), gc11],
    gd12, gd13, gd14, gd15⟩

private theorem u16_toBitVec_not (a : UInt16) : (~~~a).toBitVec = ~~~a.toBitVec := rfl
private theorem u64_toBitVec_not (a : UInt64) : (~~~a).toBitVec = ~~~a.toBitVec := rfl
private theorem u64_toBitVec_sub (a b : UInt64) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem u8_toBitVec_sub (a b : UInt8) : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
private theorem u8_toBitVec_add (a b : UInt8) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl
private theorem u64_toBitVec_add (a b : UInt64) : (a + b).toBitVec = a.toBitVec + b.toBitVec := rfl

private theorem u8_zero_bv : (0 : UInt8).toBitVec = 0#8 := rfl
private theorem u8_one_bv : (1 : UInt8).toBitVec = 1#8 := rfl
private theorem u64_zero_bv : (0 : UInt64).toBitVec = 0#64 := rfl
private theorem u64_one_bv : (1 : UInt64).toBitVec = 1#64 := rfl
private theorem u64_polyval_bv : (16212958658533785600 : UInt64).toBitVec = 16212958658533785600#64 := rfl

private theorem u8_toUInt64_toBitVec (b : UInt8) :
    b.toUInt64.toBitVec = b.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans b.toBitVec.isLt (by decide))).symm

private theorem u64_shr_nat_toBitVec (x : UInt64) (n : Nat) (hn : n < 64) :
    (shrU64 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU64
  simp only [show ¬ (n ≥ 64) by omega, ↓reduceIte, UInt64.toBitVec_shiftRight]
  have hm : ((UInt64.ofNat n).toBitVec % 64#64).toNat = n := by
    rw [BitVec.toNat_umod]
    change (UInt64.ofNat n).toNat % 64 = n
    rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt hn
  change x.toBitVec >>> ((UInt64.ofNat n).toBitVec % 64#64).toNat = _
  rw [hm]

private theorem u64_shl_nat_toBitVec (x : UInt64) (n : Nat) (hn : n < 64) :
    (shlU64 x n).toBitVec = x.toBitVec <<< n := by
  unfold shlU64
  simp only [show ¬ (n ≥ 64) by omega, ↓reduceIte, UInt64.toBitVec_shiftLeft]
  have hm : ((UInt64.ofNat n).toBitVec % 64#64).toNat = n := by
    rw [BitVec.toNat_umod]
    change (UInt64.ofNat n).toNat % 64 = n
    rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt hn
  change x.toBitVec <<< ((UInt64.ofNat n).toBitVec % 64#64).toNat = _
  rw [hm]

private theorem u8_shr_nat_toBitVec (x : UInt8) (n : Nat) (hn : n < 8) :
    (shrU8 x n).toBitVec = x.toBitVec >>> n := by
  unfold shrU8
  simp only [show ¬ (n ≥ 8) by omega, ↓reduceIte, UInt8.toBitVec_shiftRight]
  have hm : ((UInt8.ofNat n).toBitVec % 8#8).toNat = n := by
    rw [BitVec.toNat_umod]
    change (UInt8.ofNat n).toNat % 8 = n
    rw [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 8 by omega)]
    exact Nat.mod_eq_of_lt hn
  change x.toBitVec >>> ((UInt8.ofNat n).toBitVec % 8#8).toNat = _
  rw [hm]

private theorem u8_shl_nat_toBitVec (x : UInt8) (n : Nat) (hn : n < 8) :
    (shlU8 x n).toBitVec = x.toBitVec <<< n := by
  unfold shlU8
  simp only [show ¬ (n ≥ 8) by omega, ↓reduceIte, UInt8.toBitVec_shiftLeft]
  have hm : ((UInt8.ofNat n).toBitVec % 8#8).toNat = n := by
    rw [BitVec.toNat_umod]
    change (UInt8.ofNat n).toNat % 8 = n
    rw [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 8 by omega)]
    exact Nat.mod_eq_of_lt hn
  change x.toBitVec <<< ((UInt8.ofNat n).toBitVec % 8#8).toNat = _
  rw [hm]

private theorem oneBV_getLsbD_pos (w k : Nat) (hk : 1 ≤ k) :
    (BitVec.ofNat w 1).getLsbD k = false := by
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h2 : 2 ≤ 2 ^ k := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk)
  have hmod : 1 % 2 ^ w ≤ 1 := Nat.mod_le 1 (2 ^ w)
  have hdiv : 1 % 2 ^ w / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
  simp [hdiv]

-- Balanced binary tree exhaustive UInt8 checker (depth 8, avoids maxRecDepth issues).
private def checkU8Tree (p : UInt8 → Bool) : Nat → Nat → Bool
  | 0, lo => p (UInt8.ofNat lo)
  | d + 1, lo => checkU8Tree p d lo && checkU8Tree p d (lo + 2 ^ d)

private theorem checkU8Tree_spec (p : UInt8 → Bool) :
    ∀ (d lo : Nat), checkU8Tree p d lo = true →
      ∀ k : Nat, lo ≤ k → k < lo + 2 ^ d → p (UInt8.ofNat k) = true
  | 0, lo, h, k, h1, h2 => by
    have hk : k = lo := by simp at h2; omega
    subst hk; exact h
  | d + 1, lo, h, k, h1, h2 => by
    simp only [checkU8Tree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ, Nat.mul_two]
    by_cases hmid : k < lo + 2 ^ d
    · exact checkU8Tree_spec p d lo h.1 k h1 hmid
    · exact checkU8Tree_spec p d (lo + 2 ^ d) h.2 k (by omega) (by omega)

private theorem forall_u8_of_tree (p : UInt8 → Bool)
    (h : checkU8Tree p 8 0 = true) (x : UInt8) : p x = true := by
  have hx : UInt8.ofNat x.toNat = x := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat x.toNat).toNat = x.toNat
    rw [UInt8.toNat_ofNat]
    exact Nat.mod_eq_of_lt x.toBitVec.isLt
  rw [← hx]
  exact checkU8Tree_spec p 8 0 h x.toNat (Nat.zero_le _) x.toBitVec.isLt

-- Little-endian 16-byte to BitVec 128 packing matching Spec.AEAD.aesPackBytes
def bytesToLE128 (a : Array UInt8) : BitVec 128 :=
  Spec.AEAD.aesPackBytes
    (getArr a 0).toBitVec (getArr a 1).toBitVec (getArr a 2).toBitVec (getArr a 3).toBitVec
    (getArr a 4).toBitVec (getArr a 5).toBitVec (getArr a 6).toBitVec (getArr a 7).toBitVec
    (getArr a 8).toBitVec (getArr a 9).toBitVec (getArr a 10).toBitVec (getArr a 11).toBitVec
    (getArr a 12).toBitVec (getArr a 13).toBitVec (getArr a 14).toBitVec (getArr a 15).toBitVec

-- Little-endian 12-byte to BitVec 96 packing (for RFC 8452 nonces)
def bytesToLE96 (a : Array UInt8) : BitVec 96 :=
  (getArr a 0).toBitVec.zeroExtend 96 |||
  ((getArr a 1).toBitVec.zeroExtend 96 <<< 8) |||
  ((getArr a 2).toBitVec.zeroExtend 96 <<< 16) |||
  ((getArr a 3).toBitVec.zeroExtend 96 <<< 24) |||
  ((getArr a 4).toBitVec.zeroExtend 96 <<< 32) |||
  ((getArr a 5).toBitVec.zeroExtend 96 <<< 40) |||
  ((getArr a 6).toBitVec.zeroExtend 96 <<< 48) |||
  ((getArr a 7).toBitVec.zeroExtend 96 <<< 56) |||
  ((getArr a 8).toBitVec.zeroExtend 96 <<< 64) |||
  ((getArr a 9).toBitVec.zeroExtend 96 <<< 72) |||
  ((getArr a 10).toBitVec.zeroExtend 96 <<< 80) |||
  ((getArr a 11).toBitVec.zeroExtend 96 <<< 88)

-- Big-endian 16-byte to BitVec 128 packing (for C2SP XAES-256-GCM)
def bytesToBE128 (a : Array UInt8) : BitVec 128 :=
  ((getArr a 0).toBitVec.zeroExtend 128 <<< 120) |||
  ((getArr a 1).toBitVec.zeroExtend 128 <<< 112) |||
  ((getArr a 2).toBitVec.zeroExtend 128 <<< 104) |||
  ((getArr a 3).toBitVec.zeroExtend 128 <<< 96) |||
  ((getArr a 4).toBitVec.zeroExtend 128 <<< 88) |||
  ((getArr a 5).toBitVec.zeroExtend 128 <<< 80) |||
  ((getArr a 6).toBitVec.zeroExtend 128 <<< 72) |||
  ((getArr a 7).toBitVec.zeroExtend 128 <<< 64) |||
  ((getArr a 8).toBitVec.zeroExtend 128 <<< 56) |||
  ((getArr a 9).toBitVec.zeroExtend 128 <<< 48) |||
  ((getArr a 10).toBitVec.zeroExtend 128 <<< 40) |||
  ((getArr a 11).toBitVec.zeroExtend 128 <<< 32) |||
  ((getArr a 12).toBitVec.zeroExtend 128 <<< 24) |||
  ((getArr a 13).toBitVec.zeroExtend 128 <<< 16) |||
  ((getArr a 14).toBitVec.zeroExtend 128 <<< 8) |||
  (getArr a 15).toBitVec.zeroExtend 128

-- Big-endian 12-byte to BitVec 96 packing (for C2SP XAES-256-GCM N1 prefix)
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

private theorem aesGetByte_aesPackBytes
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    let p := Spec.AEAD.aesPackBytes b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    Spec.AEAD.aesGetByte p 0 = b0 ∧ Spec.AEAD.aesGetByte p 1 = b1 ∧
    Spec.AEAD.aesGetByte p 2 = b2 ∧ Spec.AEAD.aesGetByte p 3 = b3 ∧
    Spec.AEAD.aesGetByte p 4 = b4 ∧ Spec.AEAD.aesGetByte p 5 = b5 ∧
    Spec.AEAD.aesGetByte p 6 = b6 ∧ Spec.AEAD.aesGetByte p 7 = b7 ∧
    Spec.AEAD.aesGetByte p 8 = b8 ∧ Spec.AEAD.aesGetByte p 9 = b9 ∧
    Spec.AEAD.aesGetByte p 10 = b10 ∧ Spec.AEAD.aesGetByte p 11 = b11 ∧
    Spec.AEAD.aesGetByte p 12 = b12 ∧ Spec.AEAD.aesGetByte p 13 = b13 ∧
    Spec.AEAD.aesGetByte p 14 = b14 ∧ Spec.AEAD.aesGetByte p 15 = b15 := by
  dsimp only
  unfold Spec.AEAD.aesGetByte Spec.AEAD.aesPackBytes
  bv_decide

private theorem aesPackBytes_xor
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    Spec.AEAD.aesPackBytes a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ^^^
      Spec.AEAD.aesPackBytes b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =
    Spec.AEAD.aesPackBytes
      (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3)
      (a4 ^^^ b4) (a5 ^^^ b5) (a6 ^^^ b6) (a7 ^^^ b7)
      (a8 ^^^ b8) (a9 ^^^ b9) (a10 ^^^ b10) (a11 ^^^ b11)
      (a12 ^^^ b12) (a13 ^^^ b13) (a14 ^^^ b14) (a15 ^^^ b15) := by
  unfold Spec.AEAD.aesPackBytes
  bv_decide

private theorem aesPackBytes_and
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
     b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    Spec.AEAD.aesPackBytes a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 &&&
      Spec.AEAD.aesPackBytes b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =
    Spec.AEAD.aesPackBytes
      (a0 &&& b0) (a1 &&& b1) (a2 &&& b2) (a3 &&& b3)
      (a4 &&& b4) (a5 &&& b5) (a6 &&& b6) (a7 &&& b7)
      (a8 &&& b8) (a9 &&& b9) (a10 &&& b10) (a11 &&& b11)
      (a12 &&& b12) (a13 &&& b13) (a14 &&& b14) (a15 &&& b15) := by
  unfold Spec.AEAD.aesPackBytes
  bv_decide

-- =============================================================================
-- 1. AEGIS-256: Exhaustive Bitsliced S-Box, Full-State FIPS 197 AES Round,
--    and 6-Block RFC 10032 State Update Refinement
-- =============================================================================

private structure BpTopBool where
  x7 : Bool
  y1 : Bool
  y2 : Bool
  y3 : Bool
  y4 : Bool
  y5 : Bool
  y6 : Bool
  y7 : Bool
  y8 : Bool
  y9 : Bool
  y10 : Bool
  y11 : Bool
  y12 : Bool
  y13 : Bool
  y14 : Bool
  y15 : Bool
  y16 : Bool
  y17 : Bool
  y18 : Bool
  y19 : Bool
  y20 : Bool
  y21 : Bool

private structure BpMidBool where
  z0 : Bool
  z1 : Bool
  z2 : Bool
  z3 : Bool
  z4 : Bool
  z5 : Bool
  z6 : Bool
  z7 : Bool
  z8 : Bool
  z9 : Bool
  z10 : Bool
  z11 : Bool
  z12 : Bool
  z13 : Bool
  z14 : Bool
  z15 : Bool
  z16 : Bool
  z17 : Bool

private def bpTopBool (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) : BpTopBool :=
  let y14 := xor x3 x5
  let y13 := xor x0 x6
  let y9  := xor x0 x3
  let y8  := xor x0 x5
  let t0  := xor x1 x2
  let y1  := xor t0 x7
  let y4  := xor y1 x3
  let y12 := xor y13 y14
  let y2  := xor y1 x0
  let y5  := xor y1 x6
  let y3  := xor y5 y8
  let t1  := xor x4 y12
  let y15 := xor t1 x5
  let y20 := xor t1 x1
  let y6  := xor y15 x7
  let y10 := xor y15 t0
  let y11 := xor y20 y9
  let y7  := xor x7 y11
  let y17 := xor y10 y11
  let y19 := xor y10 y8
  let y16 := xor t0 y11
  let y21 := xor y13 y16
  let y18 := xor x0 y16
  { x7, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21 }

private def bpMidBool (s : BpTopBool) : BpMidBool :=
  let t2  := s.y12 && s.y15
  let t4  := xor (s.y3 && s.y6) t2
  let t6  := xor (s.y4 && s.x7) t2
  let t7  := s.y13 && s.y16
  let t9  := xor (s.y5 && s.y1) t7
  let t11 := xor (s.y2 && s.y7) t7
  let t12 := s.y9 && s.y11
  let t14 := xor (s.y14 && s.y17) t12
  let t16 := xor (s.y8 && s.y10) t12
  let t21 := xor (xor t4 t14) s.y20
  let t22 := xor (xor t6 t16) s.y19
  let t23 := xor (xor t9 t14) s.y21
  let t24 := xor (xor t11 t16) s.y18
  let t25 := xor t21 t22
  let t26 := t21 && t23
  let t27 := xor t24 t26
  let t29 := xor (t25 && t27) t22
  let t33 := xor ((xor t22 t26) && (xor t23 t24)) t24
  let t36 := t24 && (xor t27 t33)
  let t37 := xor t36 (xor t23 t33)
  let t40 := xor t25 (t29 && (xor t27 t36))
  let t41 := xor t40 t37
  let t42 := xor t29 t33
  let t43 := xor t29 t40
  let t44 := xor t33 t37
  let t45 := xor t42 t41
  { z0 := t44 && s.y15, z1 := t37 && s.y6, z2 := t33 && s.x7, z3 := t43 && s.y16,
    z4 := t40 && s.y1, z5 := t29 && s.y7, z6 := t42 && s.y11, z7 := t45 && s.y17,
    z8 := t41 && s.y10, z9 := t44 && s.y12, z10 := t37 && s.y3, z11 := t33 && s.y4,
    z12 := t43 && s.y13, z13 := t40 && s.y5, z14 := t29 && s.y2, z15 := t42 && s.y9,
    z16 := t45 && s.y14, z17 := t41 && s.y8 }

private def bpBotBool (m : BpMidBool) :
    Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  let t46 := xor m.z15 m.z16
  let t47 := xor m.z10 m.z11
  let t48 := xor m.z5 m.z13
  let t49 := xor m.z9 m.z10
  let t50 := xor m.z2 m.z12
  let t51 := xor m.z2 m.z5
  let t52 := xor m.z7 m.z8
  let t53 := xor m.z0 m.z3
  let t54 := xor m.z6 m.z7
  let t55 := xor m.z16 m.z17
  let t56 := xor m.z12 t48
  let t57 := xor t50 t53
  let t58 := xor m.z4 t46
  let t59 := xor m.z3 t54
  let t60 := xor t46 t57
  let t61 := xor m.z14 t57
  let t62 := xor t52 t58
  let t63 := xor t49 t58
  let t64 := xor m.z4 t59
  let t65 := xor t61 t62
  let t66 := xor m.z1 t63
  let s0  := xor t59 t63
  let s6  := !(xor t56 t62)
  let s7  := !(xor t48 t60)
  let t67 := xor t64 t65
  let s3  := xor t53 t66
  let s4  := xor t51 t66
  let s5  := xor t47 t65
  let s1  := !(xor t64 s3)
  let s2  := !(xor t55 t67)
  (s0, s1, s2, s3, s4, s5, s6, s7)

private def packBoolByte (s0 s1 s2 s3 s4 s5 s6 s7 : Bool) : UInt8 :=
  (if s7 then 1 else 0) |||
  (if s6 then 2 else 0) |||
  (if s5 then 4 else 0) |||
  (if s4 then 8 else 0) |||
  (if s3 then 16 else 0) |||
  (if s2 then 32 else 0) |||
  (if s1 then 64 else 0) |||
  (if s0 then 128 else 0)

private def bpSBoxByte (b : UInt8) : UInt8 :=
  let bv := b.toBitVec
  let r := bpBotBool (bpMidBool (bpTopBool
    (bv.getLsbD 7) (bv.getLsbD 6) (bv.getLsbD 5) (bv.getLsbD 4)
    (bv.getLsbD 3) (bv.getLsbD 2) (bv.getLsbD 1) (bv.getLsbD 0)))
  packBoolByte r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2

private def sboxList : List UInt8 :=
  [ 0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16 ]

private theorem aesSBox_eq_sboxList (b : UInt8) :
    Spec.GoModel.StdCrypto.aesSBox b = (Array.mk sboxList).getD b.toNat 0 := rfl

set_option maxRecDepth 2000 in
private theorem sboxList_length : sboxList.length = 256 := rfl

private def checkListIdx (P : Nat → UInt8 → Bool) : Nat → List UInt8 → Bool
  | _, [] => true
  | i, v :: vs => if P i v then checkListIdx P (i + 1) vs else false

private theorem checkListIdx_getElem (P : Nat → UInt8 → Bool) :
    ∀ (l : List UInt8) (base idx : Nat) (h : idx < l.length),
      checkListIdx P base l = true → P (base + idx) l[idx] = true
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | v :: vs, base, 0, _, h => by
    unfold checkListIdx at h
    split at h
    · simpa using ‹P base v = true›
    · cases h
  | v :: vs, base, idx + 1, h, hc => by
    unfold checkListIdx at hc
    split at hc
    · have ih := checkListIdx_getElem P vs (base + 1) idx (Nat.lt_of_succ_lt_succ h) hc
      simpa [Nat.add_assoc, Nat.add_comm 1 idx] using ih
    · cases hc

private theorem checkListIdx_aesSBox (P : Nat → UInt8 → Bool)
    (h : checkListIdx P 0 sboxList = true) (b : UInt8) :
    P b.toNat (Spec.GoModel.StdCrypto.aesSBox b) = true := by
  have hb : b.toNat < sboxList.length := by rw [sboxList_length]; exact b.toBitVec.isLt
  have heq : Spec.GoModel.StdCrypto.aesSBox b = sboxList[b.toNat] := by
    rw [aesSBox_eq_sboxList]
    unfold Array.getD
    have hsz : b.toNat < (Array.mk sboxList).size := hb
    simp only [hsz, ↓reduceDIte]
    rfl
  rw [heq]
  have hget := checkListIdx_getElem P sboxList 0 b.toNat hb h
  simpa using hget

private theorem u8_getLsbD_eq_div_mod (b : UInt8) (k : Nat) :
    b.toBitVec.getLsbD k = ((b.toNat / 2 ^ k) % 2 == 1) := by
  change Nat.testBit b.toNat k = _
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (b.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  generalize (b.toNat / 2 ^ k) % 2 = r at hlt ⊢
  match r with | 0 => rfl | 1 => rfl | _ + 2 => omega

private def packBoolNat (s0 s1 s2 s3 s4 s5 s6 s7 : Bool) : Nat :=
  (if s7 then 1 else 0) + (if s6 then 2 else 0) + (if s5 then 4 else 0) + (if s4 then 8 else 0) +
  (if s3 then 16 else 0) + (if s2 then 32 else 0) + (if s1 then 64 else 0) + (if s0 then 128 else 0)

private theorem packBoolByte_toNat (s0 s1 s2 s3 s4 s5 s6 s7 : Bool) :
    (packBoolByte s0 s1 s2 s3 s4 s5 s6 s7).toNat = packBoolNat s0 s1 s2 s3 s4 s5 s6 s7 := by
  have hbv : (packBoolByte s0 s1 s2 s3 s4 s5 s6 s7).toBitVec =
      (if s7 then 1#8 else 0#8) + (if s6 then 2#8 else 0#8) +
      (if s5 then 4#8 else 0#8) + (if s4 then 8#8 else 0#8) +
      (if s3 then 16#8 else 0#8) + (if s2 then 32#8 else 0#8) +
      (if s1 then 64#8 else 0#8) + (if s0 then 128#8 else 0#8) := by
    unfold packBoolByte
    simp only [UInt8.toBitVec_or]
    have hif : ∀ (c : Bool) (x y : UInt8), (if c then x else y).toBitVec = if c then x.toBitVec else y.toBitVec := by
      intro c x y; cases c <;> rfl
    simp only [hif, show (0 : UInt8).toBitVec = 0#8 from rfl, show (1 : UInt8).toBitVec = 1#8 from rfl,
      show (2 : UInt8).toBitVec = 2#8 from rfl, show (4 : UInt8).toBitVec = 4#8 from rfl,
      show (8 : UInt8).toBitVec = 8#8 from rfl, show (16 : UInt8).toBitVec = 16#8 from rfl,
      show (32 : UInt8).toBitVec = 32#8 from rfl, show (64 : UInt8).toBitVec = 64#8 from rfl,
      show (128 : UInt8).toBitVec = 128#8 from rfl]
    bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have hifN : ∀ (c : Bool) (n : Nat), n < 256 → (if c then BitVec.ofNat 8 n else 0#8).toNat = if c then n else 0 := by
    intro c n hn; cases c
    · rfl
    · simp only [↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hifLe : ∀ (c : Bool) (n : Nat), (if c = true then n else 0) ≤ n := fun c n => by
    cases c <;> simp
  have b0 := hifLe s0 128; have b1 := hifLe s1 64; have b2 := hifLe s2 32; have b3 := hifLe s3 16
  have b4 := hifLe s4 8; have b5 := hifLe s5 4; have b6 := hifLe s6 2; have b7 := hifLe s7 1
  change (packBoolByte s0 s1 s2 s3 s4 s5 s6 s7).toBitVec.toNat = _
  rw [hnat]
  simp only [BitVec.toNat_add, hifN _ _ (by omega : 1 < 256), hifN _ _ (by omega : 2 < 256),
    hifN _ _ (by omega : 4 < 256), hifN _ _ (by omega : 8 < 256),
    hifN _ _ (by omega : 16 < 256), hifN _ _ (by omega : 32 < 256),
    hifN _ _ (by omega : 64 < 256), hifN _ _ (by omega : 128 < 256)]
  unfold packBoolNat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]

private def bpSBoxNat (n : Nat) : Nat :=
  let r := bpBotBool (bpMidBool (bpTopBool
    ((n / 128) % 2 == 1) ((n / 64) % 2 == 1) ((n / 32) % 2 == 1) ((n / 16) % 2 == 1)
    ((n / 8) % 2 == 1) ((n / 4) % 2 == 1) ((n / 2) % 2 == 1) (n % 2 == 1)))
  packBoolNat r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2

private theorem bpSBoxByte_toNat (b : UInt8) : (bpSBoxByte b).toNat = bpSBoxNat b.toNat := by
  unfold bpSBoxByte bpSBoxNat
  rw [packBoolByte_toNat,
      u8_getLsbD_eq_div_mod b 7, u8_getLsbD_eq_div_mod b 6,
      u8_getLsbD_eq_div_mod b 5, u8_getLsbD_eq_div_mod b 4,
      u8_getLsbD_eq_div_mod b 3, u8_getLsbD_eq_div_mod b 2,
      u8_getLsbD_eq_div_mod b 1, u8_getLsbD_eq_div_mod b 0]
  simp only [show (2 ^ 7 : Nat) = 128 from rfl, show (2 ^ 6 : Nat) = 64 from rfl,
    show (2 ^ 5 : Nat) = 32 from rfl, show (2 ^ 4 : Nat) = 16 from rfl,
    show (2 ^ 3 : Nat) = 8 from rfl, show (2 ^ 2 : Nat) = 4 from rfl,
    show (2 ^ 1 : Nat) = 2 from rfl, show (2 ^ 0 : Nat) = 1 from rfl, Nat.div_one]

set_option maxRecDepth 2000 in
private theorem bpSBoxByte_eq_stdCrypto_all (x : UInt8) :
    bpSBoxByte x = Spec.GoModel.StdCrypto.aesSBox x := by
  have hall : checkListIdx (fun i v => bpSBoxNat i == v.toNat) 0 sboxList = true := by decide
  have h := checkListIdx_aesSBox _ hall x
  rw [← bpSBoxByte_toNat x] at h
  exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (eq_of_beq h))

private theorem stdCrypto_aesXTime_bv (u : UInt8) :
    (UInt8.ofNat (let d := (u.toNat * 2) % 256; if u.toNat ≥ 128 then Nat.xor d 0x1b else d)).toBitVec =
      Spec.AEAD.aegisXTime u.toBitVec := by
  have hall : checkU8Tree
      (fun w =>
        (UInt8.ofNat (let d := (w.toNat * 2) % 256; if w.toNat ≥ 128 then Nat.xor d 0x1b else d)).toBitVec ==
          Spec.AEAD.aegisXTime w.toBitVec) 8 0 = true := by decide
  exact eq_of_beq (forall_u8_of_tree _ hall u)

private def gf256StepBV (a b acc : BitVec 8) : BitVec 8 × BitVec 8 × BitVec 8 :=
  let mask := BitVec.ofNat 8 0 - (b &&& BitVec.ofNat 8 1)
  (Spec.AEAD.aegisXTime a, b >>> 1, acc ^^^ (a &&& mask))

private def gf256StepNat (a b acc : Nat) : Nat × Nat × Nat :=
  let acc' := if b % 2 = 1 then Nat.xor acc a else acc
  let d := (a * 2) % 256
  let a' := if a ≥ 128 then Nat.xor d 0x1b else d
  (a', b / 2, acc')

private theorem gf256Step_equiv (a b acc : Nat) (ha : a < 256) (hb : b < 256) (hacc : acc < 256) :
    let r := gf256StepNat a b acc
    r.1 < 256 ∧ r.2.1 < 256 ∧ r.2.2 < 256 ∧
    BitVec.ofNat 8 r.1 = (gf256StepBV (BitVec.ofNat 8 a) (BitVec.ofNat 8 b) (BitVec.ofNat 8 acc)).1 ∧
    BitVec.ofNat 8 r.2.1 = (gf256StepBV (BitVec.ofNat 8 a) (BitVec.ofNat 8 b) (BitVec.ofNat 8 acc)).2.1 ∧
    BitVec.ofNat 8 r.2.2 = (gf256StepBV (BitVec.ofNat 8 a) (BitVec.ofNat 8 b) (BitVec.ofNat 8 acc)).2.2 := by
  have hxorNat : ∀ x y : Nat, x < 256 → y < 256 →
      Nat.xor x y < 256 ∧ BitVec.ofNat 8 (Nat.xor x y) = BitVec.ofNat 8 x ^^^ BitVec.ofNat 8 y := by
    intro x y hx hy
    have h1 : (BitVec.ofNat 8 x ^^^ BitVec.ofNat 8 y).toNat = Nat.xor x y := by
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; rfl
    refine ⟨h1 ▸ (BitVec.ofNat 8 x ^^^ BitVec.ofNat 8 y).isLt, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h1 ▸ (BitVec.ofNat 8 x ^^^ BitVec.ofNat 8 y).isLt)]
  dsimp only [gf256StepNat, gf256StepBV]
  have ha' : (if a ≥ 128 then Nat.xor ((a * 2) % 256) 27 else (a * 2) % 256) < 256 := by
    by_cases h128 : a ≥ 128
    · simp only [h128, ↓reduceIte]
      exact (hxorNat _ 27 (Nat.mod_lt _ (by omega)) (by omega)).1
    · simp only [h128, ↓reduceIte]; exact Nat.mod_lt _ (by omega)
  have hxt : BitVec.ofNat 8 (if a ≥ 128 then Nat.xor ((a * 2) % 256) 27 else (a * 2) % 256) =
      Spec.AEAD.aegisXTime (BitVec.ofNat 8 a) := by
    have h := stdCrypto_aesXTime_bv (UInt8.ofNat a)
    have hua : (UInt8.ofNat a).toNat = a := by
      rw [UInt8.toNat_ofNat, Nat.mod_eq_of_lt ha]
    have hubv : (UInt8.ofNat a).toBitVec = BitVec.ofNat 8 a := rfl
    rw [hua, hubv] at h
    exact h
  have hb' : BitVec.ofNat 8 (b / 2) = BitVec.ofNat 8 b >>> 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb, Nat.shiftRight_eq_div_pow]
  have haccPair : (if b % 2 = 1 then Nat.xor acc a else acc) < 256 ∧
      BitVec.ofNat 8 (if b % 2 = 1 then Nat.xor acc a else acc) =
        BitVec.ofNat 8 acc ^^^ (BitVec.ofNat 8 a &&& (0#8 - (BitVec.ofNat 8 b &&& 1#8))) := by
    by_cases hodd : b % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hx := hxorNat acc a hacc ha
      refine ⟨hx.1, ?_⟩
      rw [hx.2]
      have hb1 : BitVec.ofNat 8 b &&& 1#8 = 1#8 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        change b &&& 1 = 1
        rw [Nat.and_one_is_mod, hodd]
      rw [hb1]
      generalize BitVec.ofNat 8 acc = accBV; generalize BitVec.ofNat 8 a = aBV
      bv_decide
    · simp only [hodd, ↓reduceIte]
      refine ⟨hacc, ?_⟩
      have heven : b % 2 = 0 := by omega
      have hb0 : BitVec.ofNat 8 b &&& 1#8 = 0#8 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
        change b &&& 1 = 0
        rw [Nat.and_one_is_mod, heven]
      rw [hb0]
      generalize BitVec.ofNat 8 acc = accBV; generalize BitVec.ofNat 8 a = aBV
      bv_decide
  exact ⟨ha', by omega, haccPair.1, hxt, hb', haccPair.2⟩

private def gf256IterBV : Nat → BitVec 8 → BitVec 8 → BitVec 8 → BitVec 8
  | 0, acc, _, _ => acc
  | k + 1, acc, a, b =>
    gf256IterBV k (acc ^^^ (a &&& (0#8 - (b &&& 1#8)))) (Spec.AEAD.aegisXTime a) (b >>> 1)

private def gf256IterNat (a b acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    let acc' := if b % 2 = 1 then Nat.xor acc a else acc
    let d := (a * 2) % 256
    let a' := if a ≥ 128 then Nat.xor d 0x1b else d
    gf256IterNat a' (b / 2) acc' k

private theorem gf256IterBV_zero (acc a b : BitVec 8) : gf256IterBV 0 acc a b = acc := rfl
private theorem gf256IterBV_succ (k : Nat) (acc a b : BitVec 8) :
    gf256IterBV (k + 1) acc a b =
      gf256IterBV k (acc ^^^ (a &&& (0#8 - (b &&& 1#8)))) (Spec.AEAD.aegisXTime a) (b >>> 1) := rfl

private theorem gf256Iter_equiv (n : Nat) :
    ∀ a b acc : Nat, a < 256 → b < 256 → acc < 256 →
      gf256IterNat a b acc n < 256 ∧
      BitVec.ofNat 8 (gf256IterNat a b acc n) =
        gf256IterBV n (BitVec.ofNat 8 acc) (BitVec.ofNat 8 a) (BitVec.ofNat 8 b) := by
  induction n with
  | zero =>
    intro a b acc _ _ hacc
    exact ⟨hacc, rfl⟩
  | succ k ih =>
    intro a b acc ha hb hacc
    rcases gf256Step_equiv a b acc ha hb hacc with ⟨ha', hb', hacc', ea, eb, eacc⟩
    have hstep := ih _ _ _ ha' hb' hacc'
    refine ⟨hstep.1, ?_⟩
    change BitVec.ofNat 8 (gf256IterNat (gf256StepNat a b acc).1 (gf256StepNat a b acc).2.1
      (gf256StepNat a b acc).2.2 k) = _
    rw [hstep.2, ea, eb, eacc]
    rfl

private theorem aesGFMul_eq_gf256Mul (a b : UInt8) :
    Spec.AEAD.aesGFMul a.toBitVec b.toBitVec = (Spec.GoModel.StdCrypto.gf256Mul a b).toBitVec := by
  have hab : a.toBitVec = BitVec.ofNat 8 a.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt a.toBitVec.isLt).symm
  have hbb : b.toBitVec = BitVec.ofNat 8 b.toNat := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt b.toBitVec.isLt).symm
  have hspec : Spec.AEAD.aesGFMul a.toBitVec b.toBitVec = gf256IterBV 8 0#8 a.toBitVec b.toBitVec := rfl
  have hgo : (Spec.GoModel.StdCrypto.gf256Mul a b).toBitVec =
      BitVec.ofNat 8 (gf256IterNat a.toNat b.toNat 0 8) := rfl
  rw [hspec, hgo, hab, hbb]
  exact (gf256Iter_equiv 8 a.toNat b.toNat 0 a.toBitVec.isLt b.toBitVec.isLt (by omega)).2.symm

private theorem gf256IterBV_acc (n : Nat) (acc a b : BitVec 8) :
    gf256IterBV n acc a b = acc ^^^ gf256IterBV n 0#8 a b := by
  induction n generalizing acc a b with
  | zero => simp [gf256IterBV_zero]
  | succ k ih =>
    rw [gf256IterBV_succ, gf256IterBV_succ, ih (acc ^^^ _), ih (0#8 ^^^ _)]
    generalize gf256IterBV k 0#8 (Spec.AEAD.aegisXTime a) (b >>> 1) = r
    bv_decide

private theorem gf256IterBV_xor_left (n : Nat) (a1 a2 b : BitVec 8) :
    gf256IterBV n 0#8 (a1 ^^^ a2) b = gf256IterBV n 0#8 a1 b ^^^ gf256IterBV n 0#8 a2 b := by
  induction n generalizing a1 a2 b with
  | zero => simp [gf256IterBV_zero]
  | succ k ih =>
    rw [gf256IterBV_succ, gf256IterBV_succ, gf256IterBV_succ,
        gf256IterBV_acc k (0#8 ^^^ _), gf256IterBV_acc k (0#8 ^^^ _), gf256IterBV_acc k (0#8 ^^^ _),
        Spec.AEAD.aegisXTime_linear, ih]
    generalize gf256IterBV k 0#8 (Spec.AEAD.aegisXTime a1) (b >>> 1) = r1
    generalize gf256IterBV k 0#8 (Spec.AEAD.aegisXTime a2) (b >>> 1) = r2
    bv_decide

private theorem gf256IterBV_xtime_left (n : Nat) (a b : BitVec 8) :
    gf256IterBV n 0#8 (Spec.AEAD.aegisXTime a) b = Spec.AEAD.aegisXTime (gf256IterBV n 0#8 a b) := by
  induction n generalizing a b with
  | zero => simp [gf256IterBV_zero, Spec.AEAD.aegisXTime_zero]
  | succ k ih =>
    rw [gf256IterBV_succ, gf256IterBV_succ,
        gf256IterBV_acc k (0#8 ^^^ _), gf256IterBV_acc k (0#8 ^^^ _),
        Spec.AEAD.aegisXTime_linear, ih]
    have hmask : ∀ x y : BitVec 8, Spec.AEAD.aegisXTime (0#8 ^^^ (x &&& (0#8 - (y &&& 1#8)))) =
        0#8 ^^^ (Spec.AEAD.aegisXTime x &&& (0#8 - (y &&& 1#8))) := by
      intro x y; unfold Spec.AEAD.aegisXTime; bv_decide
    rw [hmask]

private theorem gf256IterBV_zero_left (n : Nat) (b : BitVec 8) : gf256IterBV n 0#8 0#8 b = 0#8 := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [gf256IterBV_succ, Spec.AEAD.aegisXTime_zero,
        show (0#8 ^^^ (0#8 &&& (0#8 - (b &&& 1#8)))) = 0#8 by bv_decide, ih]

private theorem gf256IterBV_one_left (b : BitVec 8) : gf256IterBV 8 0#8 1#8 b = b := by
  simp only [gf256IterBV_succ, gf256IterBV_zero, Spec.AEAD.aegisXTime]
  bv_decide

private theorem aesGFMul_right_comm (a b c : BitVec 8) :
    Spec.AEAD.aesGFMul (Spec.AEAD.aesGFMul a b) c =
      Spec.AEAD.aesGFMul (Spec.AEAD.aesGFMul a c) b := by
  suffices h : ∀ n acc a b, gf256IterBV 8 0#8 (gf256IterBV n acc a b) c =
      gf256IterBV 8 0#8 acc c ^^^ gf256IterBV n 0#8 (gf256IterBV 8 0#8 a c) b by
    have h1 := h 8 0#8 a b
    rw [gf256IterBV_zero_left] at h1
    change gf256IterBV 8 0#8 (gf256IterBV 8 0#8 a b) c = gf256IterBV 8 0#8 (gf256IterBV 8 0#8 a c) b
    rw [h1]; bv_decide
  intro n
  induction n with
  | zero =>
    intro acc a b
    rw [gf256IterBV_zero, gf256IterBV_zero]; bv_decide
  | succ k ih =>
    intro acc a b
    rw [gf256IterBV_succ k acc a b, gf256IterBV_succ k 0#8 _ b,
        ih, gf256IterBV_xor_left, gf256IterBV_xtime_left,
        gf256IterBV_acc k (0#8 ^^^ _)]
    have hmask : ∀ x y : BitVec 8, gf256IterBV 8 0#8 (x &&& (0#8 - (y &&& 1#8))) c =
        gf256IterBV 8 0#8 x c &&& (0#8 - (y &&& 1#8)) := by
      intro x y
      by_cases h1 : (y &&& 1#8) = 1#8
      · rw [h1]; have hm : (0#8 - 1#8 : BitVec 8) = 0xff#8 := by decide
        rw [hm, show x &&& 0xff#8 = x by bv_decide,
            show gf256IterBV 8 0#8 x c &&& 0xff#8 = gf256IterBV 8 0#8 x c by bv_decide]
      · have h0 : (y &&& 1#8) = 0#8 := by bv_decide
        rw [h0]; have hm : (0#8 - 0#8 : BitVec 8) = 0#8 := by decide
        rw [hm, show x &&& 0#8 = 0#8 by bv_decide, gf256IterBV_zero_left,
            show gf256IterBV 8 0#8 x c &&& 0#8 = 0#8 by bv_decide]
    rw [hmask]
    generalize gf256IterBV 8 0#8 acc c = u
    generalize gf256IterBV 8 0#8 a c &&& (0#8 - (b &&& 1#8)) = v
    generalize gf256IterBV k 0#8 (Spec.AEAD.aegisXTime (gf256IterBV 8 0#8 a c)) (b >>> 1) = w
    bv_decide

private theorem aesGFMul_one_left (a : BitVec 8) : Spec.AEAD.aesGFMul 1#8 a = a :=
  gf256IterBV_one_left a

private theorem aesGFMul_comm (a b : BitVec 8) :
    Spec.AEAD.aesGFMul a b = Spec.AEAD.aesGFMul b a := by
  have h := aesGFMul_right_comm 1#8 a b
  rw [aesGFMul_one_left, aesGFMul_one_left] at h; exact h

private theorem aesGFMul_one_right (a : BitVec 8) : Spec.AEAD.aesGFMul a 1#8 = a := by
  rw [aesGFMul_comm, aesGFMul_one_left]

private theorem aesGFMul_zero_left (a : BitVec 8) : Spec.AEAD.aesGFMul 0#8 a = 0#8 :=
  gf256IterBV_zero_left 8 a

private theorem aesGFMul_assoc (a b c : BitVec 8) :
    Spec.AEAD.aesGFMul (Spec.AEAD.aesGFMul a b) c =
      Spec.AEAD.aesGFMul a (Spec.AEAD.aesGFMul b c) := by
  rw [aesGFMul_right_comm a b c, aesGFMul_comm (Spec.AEAD.aesGFMul a c) b,
      aesGFMul_comm b (Spec.AEAD.aesGFMul a c), aesGFMul_comm a c,
      aesGFMul_right_comm c a b, aesGFMul_comm c b]
  exact aesGFMul_comm (Spec.AEAD.aesGFMul b c) a

private theorem aesGFMul_xor_left (a1 a2 b : BitVec 8) :
    Spec.AEAD.aesGFMul (a1 ^^^ a2) b =
      Spec.AEAD.aesGFMul a1 b ^^^ Spec.AEAD.aesGFMul a2 b :=
  gf256IterBV_xor_left 8 a1 a2 b

private theorem aesGFMul_xor_right (a b1 b2 : BitVec 8) :
    Spec.AEAD.aesGFMul a (b1 ^^^ b2) =
      Spec.AEAD.aesGFMul a b1 ^^^ Spec.AEAD.aesGFMul a b2 := by
  rw [aesGFMul_comm, aesGFMul_xor_left, aesGFMul_comm b1 a, aesGFMul_comm b2 a]

private def gfSq (a : BitVec 8) : BitVec 8 := Spec.AEAD.aesGFMul a a
private theorem gfSq_xor (a b : BitVec 8) : gfSq (a ^^^ b) = gfSq a ^^^ gfSq b := by
  unfold gfSq
  rw [aesGFMul_xor_left, aesGFMul_xor_right, aesGFMul_xor_right, aesGFMul_comm b a]
  generalize Spec.AEAD.aesGFMul a a = u
  generalize Spec.AEAD.aesGFMul a b = v
  generalize Spec.AEAD.aesGFMul b b = w
  bv_decide
private theorem gfSq_zero : gfSq 0#8 = 0#8 := aesGFMul_zero_left 0#8

private def gfSq8 (a : BitVec 8) : BitVec 8 :=
  gfSq (gfSq (gfSq (gfSq (gfSq (gfSq (gfSq (gfSq a)))))))
private theorem gfSq8_xor (a b : BitVec 8) : gfSq8 (a ^^^ b) = gfSq8 a ^^^ gfSq8 b := by
  unfold gfSq8; simp only [gfSq_xor]
private theorem gfSq8_zero : gfSq8 0#8 = 0#8 := by
  unfold gfSq8; simp only [gfSq_zero]

private theorem gfSq8_id (a : BitVec 8) : gfSq8 a = a := by
  have hdecomp : a = (a &&& 1#8) ^^^ (a &&& 2#8) ^^^ (a &&& 4#8) ^^^ (a &&& 8#8) ^^^
                     (a &&& 16#8) ^^^ (a &&& 32#8) ^^^ (a &&& 64#8) ^^^ (a &&& 128#8) := by
    bv_decide
  have hbit : ∀ k : BitVec 8, gfSq8 k = k → (a &&& k = 0#8 ∨ a &&& k = k) →
      gfSq8 (a &&& k) = a &&& k := by
    rintro k hk (h0 | h1)
    · rw [h0, gfSq8_zero]
    · rw [h1, hk]
  have b0 : gfSq8 (a &&& 1#8) = a &&& 1#8 :=
    hbit 1#8 (by decide) (if h : a &&& 1#8 = 0#8 then Or.inl h else Or.inr (by bv_decide))
  have b1 : gfSq8 (a &&& 2#8) = a &&& 2#8 :=
    hbit 2#8 (by decide) (if h : a &&& 2#8 = 0#8 then Or.inl h else Or.inr (by bv_decide))
  have b2 : gfSq8 (a &&& 4#8) = a &&& 4#8 :=
    hbit 4#8 (by decide) (if h : a &&& 4#8 = 0#8 then Or.inl h else Or.inr (by bv_decide))
  have b3 : gfSq8 (a &&& 8#8) = a &&& 8#8 :=
    hbit 8#8 (by decide) (if h : a &&& 8#8 = 0#8 then Or.inl h else Or.inr (by bv_decide))
  have b4 : gfSq8 (a &&& 16#8) = a &&& 16#8 :=
    hbit 16#8 (by decide) (if h : a &&& 16#8 = 0#8 then Or.inl h else Or.inr (by bv_decide))
  have b5 : gfSq8 (a &&& 32#8) = a &&& 32#8 :=
    hbit 32#8 (by decide) (if h : a &&& 32#8 = 0#8 then Or.inl h else Or.inr (by bv_decide))
  have b6 : gfSq8 (a &&& 64#8) = a &&& 64#8 :=
    hbit 64#8 (by decide) (if h : a &&& 64#8 = 0#8 then Or.inl h else Or.inr (by bv_decide))
  have b7 : gfSq8 (a &&& 128#8) = a &&& 128#8 :=
    hbit 128#8 (by decide) (if h : a &&& 128#8 = 0#8 then Or.inl h else Or.inr (by bv_decide))
  have h1 := congrArg gfSq8 hdecomp
  simp only [gfSq8_xor, b0, b1, b2, b3, b4, b5, b6, b7] at h1
  exact h1.trans hdecomp.symm

private def gfPow (x : BitVec 8) : Nat → BitVec 8
  | 0 => 1#8
  | n + 1 => Spec.AEAD.aesGFMul (gfPow x n) x

private theorem gfPow_add (x : BitVec 8) (m n : Nat) :
    gfPow x (m + n) = Spec.AEAD.aesGFMul (gfPow x m) (gfPow x n) := by
  induction n with
  | zero => simp [gfPow, aesGFMul_one_right]
  | succ k ih => rw [Nat.add_succ, gfPow, gfPow, ih, aesGFMul_assoc]

private theorem gfPow_1 (x : BitVec 8) : gfPow x 1 = x := aesGFMul_one_left x

private theorem gfPow_256 (x : BitVec 8) : gfPow x 256 = x := by
  have hsq : ∀ n, gfSq (gfPow x n) = gfPow x (n + n) := fun n => (gfPow_add x n n).symm
  have h1 : gfSq8 (gfPow x 1) = gfPow x 256 := by
    unfold gfSq8
    rw [hsq 1, hsq 2, hsq 4, hsq 8, hsq 16, hsq 32, hsq 64, hsq 128]
  rw [gfPow_1] at h1
  rw [← h1, gfSq8_id]

private theorem aesGFInv_eq_pow254 (x : BitVec 8) : Spec.AEAD.aesGFInv x = gfPow x 254 := by
  have hmul : ∀ m n, Spec.AEAD.aesGFMul (gfPow x m) (gfPow x n) = gfPow x (m + n) :=
    fun m n => (gfPow_add x m n).symm
  have s1 : Spec.AEAD.aesGFInv x =
      (fun x2 => (fun x3 => (fun x6 => (fun x12 => (fun x14 => (fun x15 =>
        (fun x30 => (fun x60 => (fun x120 => (fun x240 => Spec.AEAD.aesGFMul x240 x14)
        (Spec.AEAD.aesGFMul x120 x120)) (Spec.AEAD.aesGFMul x60 x60)) (Spec.AEAD.aesGFMul x30 x30))
        (Spec.AEAD.aesGFMul x15 x15)) (Spec.AEAD.aesGFMul x14 x)) (Spec.AEAD.aesGFMul x12 x2))
        (Spec.AEAD.aesGFMul x6 x6)) (Spec.AEAD.aesGFMul x3 x3)) (Spec.AEAD.aesGFMul x2 x))
      (Spec.AEAD.aesGFMul x x) := rfl
  rw [s1]
  have e2 : Spec.AEAD.aesGFMul x x = gfPow x 2 := by have h := hmul 1 1; rw [gfPow_1] at h; exact h
  have e3 : Spec.AEAD.aesGFMul (gfPow x 2) x = gfPow x 3 := by have h := hmul 2 1; rw [gfPow_1] at h; exact h
  have e6 : Spec.AEAD.aesGFMul (gfPow x 3) (gfPow x 3) = gfPow x 6 := hmul 3 3
  have e12 : Spec.AEAD.aesGFMul (gfPow x 6) (gfPow x 6) = gfPow x 12 := hmul 6 6
  have e14 : Spec.AEAD.aesGFMul (gfPow x 12) (gfPow x 2) = gfPow x 14 := hmul 12 2
  have e15 : Spec.AEAD.aesGFMul (gfPow x 14) x = gfPow x 15 := by have h := hmul 14 1; rw [gfPow_1] at h; exact h
  have e30 : Spec.AEAD.aesGFMul (gfPow x 15) (gfPow x 15) = gfPow x 30 := hmul 15 15
  have e60 : Spec.AEAD.aesGFMul (gfPow x 30) (gfPow x 30) = gfPow x 60 := hmul 30 30
  have e120 : Spec.AEAD.aesGFMul (gfPow x 60) (gfPow x 60) = gfPow x 120 := hmul 60 60
  have e240 : Spec.AEAD.aesGFMul (gfPow x 120) (gfPow x 120) = gfPow x 240 := hmul 120 120
  have e254 : Spec.AEAD.aesGFMul (gfPow x 240) (gfPow x 14) = gfPow x 254 := hmul 240 14
  dsimp only
  rw [e2, e3, e6, e12, e14, e15, e30, e60, e120, e240, e254]

private theorem aesGFInv_eq_of_mul_one (x y : BitVec 8) (h : Spec.AEAD.aesGFMul x y = 1#8) :
    Spec.AEAD.aesGFInv x = y := by
  have hxy2 : Spec.AEAD.aesGFMul (Spec.AEAD.aesGFMul x y) (Spec.AEAD.aesGFMul x y) =
      Spec.AEAD.aesGFMul (Spec.AEAD.aesGFMul x x) (Spec.AEAD.aesGFMul y y) := by
    rw [aesGFMul_assoc x y (Spec.AEAD.aesGFMul x y),
        ← aesGFMul_assoc y x y, aesGFMul_comm y x,
        aesGFMul_assoc x y y, ← aesGFMul_assoc x x (Spec.AEAD.aesGFMul y y)]
  have h256 : Spec.AEAD.aesGFMul (gfPow x 254) (Spec.AEAD.aesGFMul x x) = gfPow x 256 := by
    have e2 : Spec.AEAD.aesGFMul x x = gfPow x 2 := by
      have h1 := (gfPow_add x 1 1).symm; rw [gfPow_1] at h1; exact h1
    rw [e2, ← gfPow_add x 254 2]
  rw [aesGFInv_eq_pow254]
  calc gfPow x 254
      = Spec.AEAD.aesGFMul (gfPow x 254) 1#8 := (aesGFMul_one_right _).symm
    _ = Spec.AEAD.aesGFMul (gfPow x 254) (Spec.AEAD.aesGFMul 1#8 1#8) := by rw [aesGFMul_one_left]
    _ = Spec.AEAD.aesGFMul (gfPow x 254) (Spec.AEAD.aesGFMul (Spec.AEAD.aesGFMul x y) (Spec.AEAD.aesGFMul x y)) := by rw [h]
    _ = Spec.AEAD.aesGFMul (gfPow x 254) (Spec.AEAD.aesGFMul (Spec.AEAD.aesGFMul x x) (Spec.AEAD.aesGFMul y y)) := by rw [hxy2]
    _ = Spec.AEAD.aesGFMul (Spec.AEAD.aesGFMul (gfPow x 254) (Spec.AEAD.aesGFMul x x)) (Spec.AEAD.aesGFMul y y) := (aesGFMul_assoc _ _ _).symm
    _ = Spec.AEAD.aesGFMul (gfPow x 256) (Spec.AEAD.aesGFMul y y) := by rw [h256]
    _ = Spec.AEAD.aesGFMul x (Spec.AEAD.aesGFMul y y) := by rw [gfPow_256]
    _ = Spec.AEAD.aesGFMul (Spec.AEAD.aesGFMul x y) y := (aesGFMul_assoc x y y).symm
    _ = y := by rw [h, aesGFMul_one_left]

private def rotlN (x k : Nat) : Nat := ((x * (2 ^ k)) % 256) + (x / (2 ^ (8 - k)))
private def invAffineN (s : Nat) : Nat :=
  let u := Nat.xor s 0x63
  Nat.xor (Nat.xor (rotlN u 1) (rotlN u 3)) (rotlN u 6)
private def invAffineBV (s : BitVec 8) : BitVec 8 :=
  let u := s ^^^ 0x63#8
  ((u <<< 1) ||| (u >>> 7)) ^^^ ((u <<< 3) ||| (u >>> 5)) ^^^ ((u <<< 6) ||| (u >>> 2))

private theorem invAffineN_toBitVec (s : UInt8) :
    invAffineN s.toNat < 256 ∧ BitVec.ofNat 8 (invAffineN s.toNat) = invAffineBV s.toBitVec := by
  have hxor : ∀ x y : Nat, x < 256 → y < 256 →
      Nat.xor x y < 256 ∧ BitVec.ofNat 8 (Nat.xor x y) = BitVec.ofNat 8 x ^^^ BitVec.ofNat 8 y := by
    intro x y hx hy
    have h1 : (BitVec.ofNat 8 x ^^^ BitVec.ofNat 8 y).toNat = Nat.xor x y := by
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; rfl
    refine ⟨h1 ▸ (BitVec.ofNat 8 x ^^^ BitVec.ofNat 8 y).isLt, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h1 ▸ (BitVec.ofNat 8 x ^^^ BitVec.ofNat 8 y).isLt)]
  have hrot : ∀ (u : BitVec 8) (k : Nat), k = 1 ∨ k = 3 ∨ k = 6 →
      rotlN u.toNat k < 256 ∧ BitVec.ofNat 8 (rotlN u.toNat k) = (u <<< k) ||| (u >>> (8 - k)) := by
    intro u k hk
    have hu := u.isLt
    have hbv : ((u <<< k) ||| (u >>> (8 - k))) = (u <<< k) + (u >>> (8 - k)) := by
      rcases hk with rfl | rfl | rfl <;> bv_decide
    have hlt : rotlN u.toNat k < 256 := by
      unfold rotlN; rcases hk with rfl | rfl | rfl <;> omega
    refine ⟨hlt, ?_⟩
    rw [hbv]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_add, BitVec.toNat_shiftLeft,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    unfold rotlN at hlt ⊢
    rw [Nat.mod_eq_of_lt hlt]
  unfold invAffineN invAffineBV
  have hu := hxor s.toNat 0x63 s.toBitVec.isLt (by omega)
  have hsEq : BitVec.ofNat 8 s.toNat = s.toBitVec := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt s.toBitVec.isLt
  have huEq : BitVec.ofNat 8 (Nat.xor s.toNat 0x63) = s.toBitVec ^^^ 0x63#8 := by
    rw [hu.2, hsEq]
  have huNat : (s.toBitVec ^^^ 0x63#8).toNat = Nat.xor s.toNat 0x63 := by
    rw [← huEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]
  rw [← huNat]
  have r1 := hrot (s.toBitVec ^^^ 0x63#8) 1 (Or.inl rfl)
  have r3 := hrot (s.toBitVec ^^^ 0x63#8) 3 (Or.inr (Or.inl rfl))
  have r6 := hrot (s.toBitVec ^^^ 0x63#8) 6 (Or.inr (Or.inr rfl))
  have x1 := hxor _ _ r1.1 r3.1
  have x2 := hxor _ _ x1.1 r6.1
  refine ⟨x2.1, ?_⟩
  rw [x2.2, x1.2, r1.2, r3.2, r6.2]

private theorem aesSBoxAffine_invAffine (s : BitVec 8) :
    let b := invAffineBV s
    let b1 := (b <<< 1) ||| (b >>> 7)
    let b2 := (b <<< 2) ||| (b >>> 6)
    let b3 := (b <<< 3) ||| (b >>> 5)
    let b4 := (b <<< 4) ||| (b >>> 4)
    b ^^^ b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ BitVec.ofNat 8 0x63 = s := by
  unfold invAffineBV
  bv_decide

set_option maxRecDepth 2000 in
private theorem aesSBoxByte_eq_stdCrypto_all (x : UInt8) :
    Spec.AEAD.aesSBoxByte x.toBitVec = (Spec.GoModel.StdCrypto.aesSBox x).toBitVec := by
  have hall : checkListIdx
      (fun i v => if i == 0 then v.toNat == 0x63 else gf256IterNat i (invAffineN v.toNat) 0 8 == 1)
      0 sboxList = true := by decide
  have h := checkListIdx_aesSBox _ hall x
  by_cases hx0 : x = 0
  · subst hx0; decide
  · have hxN0 : (x.toNat == 0) = false :=
      Bool.eq_false_iff.mpr (fun h0 => hx0 (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (eq_of_beq h0))))
    simp only [hxN0, Bool.false_eq_true, ↓reduceIte] at h
    have hmul1Nat : gf256IterNat x.toNat (invAffineN (Spec.GoModel.StdCrypto.aesSBox x).toNat) 0 8 = 1 :=
      eq_of_beq h
    rcases invAffineN_toBitVec (Spec.GoModel.StdCrypto.aesSBox x) with ⟨hinvLt, hinvBV⟩
    have hmulBV := (gf256Iter_equiv 8 x.toNat (invAffineN (Spec.GoModel.StdCrypto.aesSBox x).toNat) 0
      x.toBitVec.isLt hinvLt (by omega)).2
    have hxBV : BitVec.ofNat 8 x.toNat = x.toBitVec := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.toBitVec.isLt
    rw [hmul1Nat, hxBV, hinvBV] at hmulBV
    have hinvEq : Spec.AEAD.aesGFInv x.toBitVec = invAffineBV (Spec.GoModel.StdCrypto.aesSBox x).toBitVec :=
      aesGFInv_eq_of_mul_one x.toBitVec _ hmulBV.symm
    unfold Spec.AEAD.aesSBoxByte
    rw [hinvEq]
    exact aesSBoxAffine_invAffine (Spec.GoModel.StdCrypto.aesSBox x).toBitVec

private theorem u16_shl_single_bit_getLsbD (v : UInt8) (bitIdx lane pos : Nat)
    (hbit : bitIdx < 8) (hlane : lane < 16) (hpos : pos < 16) :
    (shlU16 (((shrU16 (u8ToU16 v) bitIdx) &&& (1 : UInt16))) lane).toBitVec.getLsbD pos =
      if pos = lane then v.toBitVec.getLsbD bitIdx else false := by
  have hsh : ¬ (lane ≥ 16) := by omega
  have hbsh : ¬ (bitIdx ≥ 16) := by omega
  unfold shlU16 shrU16 u8ToU16
  simp only [hsh, hbsh, ↓reduceIte, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_and,
    UInt16.toBitVec_shiftRight]
  have hmLane : ((UInt16.ofNat lane).toBitVec % 16#16).toNat = lane := by
    rw [BitVec.toNat_umod]
    change (UInt16.ofNat lane).toNat % 16 = lane
    rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt (show lane < 2 ^ 16 by omega)]
    exact Nat.mod_eq_of_lt hlane
  have hmBit : ((UInt16.ofNat bitIdx).toBitVec % 16#16).toNat = bitIdx := by
    rw [BitVec.toNat_umod]
    change (UInt16.ofNat bitIdx).toNat % 16 = bitIdx
    rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt (show bitIdx < 2 ^ 16 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  change ((((v.toUInt16.toBitVec >>> ((UInt16.ofNat bitIdx).toBitVec % 16#16).toNat) &&& 1#16) <<<
      ((UInt16.ofNat lane).toBitVec % 16#16).toNat)).getLsbD pos = _
  rw [hmLane, hmBit, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases heq : pos = lane
  · subst heq
    have hsub : pos - pos = 0 := Nat.sub_self pos
    have h1 : (1#16).getLsbD 0 = true := by decide
    simp only [hpos, decide_true, Nat.lt_irrefl, decide_false, Bool.not_false, Bool.and_true,
      hsub, h1, Nat.add_zero, ↓reduceIte]
    simp only [UInt8.toUInt16, BitVec.getLsbD, UInt8.toNat]
    rfl
  · by_cases hlt : pos < lane
    · simp [hlt, heq]
    · have h0 : (1#16).getLsbD (pos - lane) = false := oneBV_getLsbD_pos 16 (pos - lane) (by omega)
      simp [heq, hlt, h0]

private def sboxPackBody (in_go : Array UInt8) (i : Int) (p : Spec.GoModel.AEGIS256.bitPlanes) :
    Spec.GoModel.AEGIS256.bitPlanes :=
  let v : UInt16 := (u8ToU16 (getArr in_go i))
  let p := (setArr p (7 : Int) ((getArr p (7 : Int)) ||| (shlU16 ((((shrU16 v (0 : Nat))) &&& (1 : UInt16))) (Int.toNat i))))
  let p := (setArr p (6 : Int) ((getArr p (6 : Int)) ||| (shlU16 ((((shrU16 v (1 : Nat))) &&& (1 : UInt16))) (Int.toNat i))))
  let p := (setArr p (5 : Int) ((getArr p (5 : Int)) ||| (shlU16 ((((shrU16 v (2 : Nat))) &&& (1 : UInt16))) (Int.toNat i))))
  let p := (setArr p (4 : Int) ((getArr p (4 : Int)) ||| (shlU16 ((((shrU16 v (3 : Nat))) &&& (1 : UInt16))) (Int.toNat i))))
  let p := (setArr p (3 : Int) ((getArr p (3 : Int)) ||| (shlU16 ((((shrU16 v (4 : Nat))) &&& (1 : UInt16))) (Int.toNat i))))
  let p := (setArr p (2 : Int) ((getArr p (2 : Int)) ||| (shlU16 ((((shrU16 v (5 : Nat))) &&& (1 : UInt16))) (Int.toNat i))))
  let p := (setArr p (1 : Int) ((getArr p (1 : Int)) ||| (shlU16 ((((shrU16 v (6 : Nat))) &&& (1 : UInt16))) (Int.toNat i))))
  let p := (setArr p (0 : Int) ((getArr p (0 : Int)) ||| (shlU16 ((((shrU16 v (7 : Nat))) &&& (1 : UInt16))) (Int.toNat i))))
  p

private theorem sboxPackBody_get (in_go : Array UInt8) (m : Nat)
    (p : Spec.GoModel.AEGIS256.bitPlanes) (hp : p.size = 8) (c : Nat) (hc : c < 8) :
    getArr (sboxPackBody in_go (m : Int) p) (c : Int) =
      getArr p (c : Int) |||
        shlU16 ((shrU16 (u8ToU16 (getArr in_go (m : Int))) (7 - c)) &&& 1) m := by
  unfold sboxPackBody
  have hm : (m : Int).toNat = m := rfl
  let v : UInt16 := u8ToU16 (getArr in_go (m : Int))
  let p7 := setArr p 7 (getArr p 7 ||| shlU16 (shrU16 v 0 &&& 1) (m : Int).toNat)
  let p6 := setArr p7 6 (getArr p7 6 ||| shlU16 (shrU16 v 1 &&& 1) (m : Int).toNat)
  let p5 := setArr p6 5 (getArr p6 5 ||| shlU16 (shrU16 v 2 &&& 1) (m : Int).toNat)
  let p4 := setArr p5 4 (getArr p5 4 ||| shlU16 (shrU16 v 3 &&& 1) (m : Int).toNat)
  let p3 := setArr p4 3 (getArr p4 3 ||| shlU16 (shrU16 v 4 &&& 1) (m : Int).toNat)
  let p2 := setArr p3 2 (getArr p3 2 ||| shlU16 (shrU16 v 5 &&& 1) (m : Int).toNat)
  let p1 := setArr p2 1 (getArr p2 1 ||| shlU16 (shrU16 v 6 &&& 1) (m : Int).toNat)
  let p0 := setArr p1 0 (getArr p1 0 ||| shlU16 (shrU16 v 7 &&& 1) (m : Int).toNat)
  have s7 : p7.size = 8 := by dsimp only [p7]; rw [size_setArr, hp]
  have s6 : p6.size = 8 := by dsimp only [p6]; rw [size_setArr, s7]
  have s5 : p5.size = 8 := by dsimp only [p5]; rw [size_setArr, s6]
  have s4 : p4.size = 8 := by dsimp only [p4]; rw [size_setArr, s5]
  have s3 : p3.size = 8 := by dsimp only [p3]; rw [size_setArr, s4]
  have s2 : p2.size = 8 := by dsimp only [p2]; rw [size_setArr, s3]
  have s1 : p1.size = 8 := by dsimp only [p1]; rw [size_setArr, s2]
  match c with
  | 0 =>
    change getArr p0 0 = _
    dsimp only [p0]; rw [getArr_setArr_same p1 0 _ (by omega) (by omega)]
    dsimp only [p1]; rw [getArr_setArr_ne p2 1 0 _ (by omega)]
    dsimp only [p2]; rw [getArr_setArr_ne p3 2 0 _ (by omega)]
    dsimp only [p3]; rw [getArr_setArr_ne p4 3 0 _ (by omega)]
    dsimp only [p4]; rw [getArr_setArr_ne p5 4 0 _ (by omega)]
    dsimp only [p5]; rw [getArr_setArr_ne p6 5 0 _ (by omega)]
    dsimp only [p6]; rw [getArr_setArr_ne p7 6 0 _ (by omega)]
    dsimp only [p7]; rw [getArr_setArr_ne p 7 0 _ (by omega), hm]; rfl
  | 1 =>
    change getArr p0 1 = _
    dsimp only [p0]; rw [getArr_setArr_ne p1 0 1 _ (by omega)]
    dsimp only [p1]; rw [getArr_setArr_same p2 1 _ (by omega) (by omega)]
    dsimp only [p2]; rw [getArr_setArr_ne p3 2 1 _ (by omega)]
    dsimp only [p3]; rw [getArr_setArr_ne p4 3 1 _ (by omega)]
    dsimp only [p4]; rw [getArr_setArr_ne p5 4 1 _ (by omega)]
    dsimp only [p5]; rw [getArr_setArr_ne p6 5 1 _ (by omega)]
    dsimp only [p6]; rw [getArr_setArr_ne p7 6 1 _ (by omega)]
    dsimp only [p7]; rw [getArr_setArr_ne p 7 1 _ (by omega), hm]; rfl
  | 2 =>
    change getArr p0 2 = _
    dsimp only [p0]; rw [getArr_setArr_ne p1 0 2 _ (by omega)]
    dsimp only [p1]; rw [getArr_setArr_ne p2 1 2 _ (by omega)]
    dsimp only [p2]; rw [getArr_setArr_same p3 2 _ (by omega) (by omega)]
    dsimp only [p3]; rw [getArr_setArr_ne p4 3 2 _ (by omega)]
    dsimp only [p4]; rw [getArr_setArr_ne p5 4 2 _ (by omega)]
    dsimp only [p5]; rw [getArr_setArr_ne p6 5 2 _ (by omega)]
    dsimp only [p6]; rw [getArr_setArr_ne p7 6 2 _ (by omega)]
    dsimp only [p7]; rw [getArr_setArr_ne p 7 2 _ (by omega), hm]; rfl
  | 3 =>
    change getArr p0 3 = _
    dsimp only [p0]; rw [getArr_setArr_ne p1 0 3 _ (by omega)]
    dsimp only [p1]; rw [getArr_setArr_ne p2 1 3 _ (by omega)]
    dsimp only [p2]; rw [getArr_setArr_ne p3 2 3 _ (by omega)]
    dsimp only [p3]; rw [getArr_setArr_same p4 3 _ (by omega) (by omega)]
    dsimp only [p4]; rw [getArr_setArr_ne p5 4 3 _ (by omega)]
    dsimp only [p5]; rw [getArr_setArr_ne p6 5 3 _ (by omega)]
    dsimp only [p6]; rw [getArr_setArr_ne p7 6 3 _ (by omega)]
    dsimp only [p7]; rw [getArr_setArr_ne p 7 3 _ (by omega), hm]; rfl
  | 4 =>
    change getArr p0 4 = _
    dsimp only [p0]; rw [getArr_setArr_ne p1 0 4 _ (by omega)]
    dsimp only [p1]; rw [getArr_setArr_ne p2 1 4 _ (by omega)]
    dsimp only [p2]; rw [getArr_setArr_ne p3 2 4 _ (by omega)]
    dsimp only [p3]; rw [getArr_setArr_ne p4 3 4 _ (by omega)]
    dsimp only [p4]; rw [getArr_setArr_same p5 4 _ (by omega) (by omega)]
    dsimp only [p5]; rw [getArr_setArr_ne p6 5 4 _ (by omega)]
    dsimp only [p6]; rw [getArr_setArr_ne p7 6 4 _ (by omega)]
    dsimp only [p7]; rw [getArr_setArr_ne p 7 4 _ (by omega), hm]; rfl
  | 5 =>
    change getArr p0 5 = _
    dsimp only [p0]; rw [getArr_setArr_ne p1 0 5 _ (by omega)]
    dsimp only [p1]; rw [getArr_setArr_ne p2 1 5 _ (by omega)]
    dsimp only [p2]; rw [getArr_setArr_ne p3 2 5 _ (by omega)]
    dsimp only [p3]; rw [getArr_setArr_ne p4 3 5 _ (by omega)]
    dsimp only [p4]; rw [getArr_setArr_ne p5 4 5 _ (by omega)]
    dsimp only [p5]; rw [getArr_setArr_same p6 5 _ (by omega) (by omega)]
    dsimp only [p6]; rw [getArr_setArr_ne p7 6 5 _ (by omega)]
    dsimp only [p7]; rw [getArr_setArr_ne p 7 5 _ (by omega), hm]; rfl
  | 6 =>
    change getArr p0 6 = _
    dsimp only [p0]; rw [getArr_setArr_ne p1 0 6 _ (by omega)]
    dsimp only [p1]; rw [getArr_setArr_ne p2 1 6 _ (by omega)]
    dsimp only [p2]; rw [getArr_setArr_ne p3 2 6 _ (by omega)]
    dsimp only [p3]; rw [getArr_setArr_ne p4 3 6 _ (by omega)]
    dsimp only [p4]; rw [getArr_setArr_ne p5 4 6 _ (by omega)]
    dsimp only [p5]; rw [getArr_setArr_ne p6 5 6 _ (by omega)]
    dsimp only [p6]; rw [getArr_setArr_same p7 6 _ (by omega) (by omega)]
    dsimp only [p7]; rw [getArr_setArr_ne p 7 6 _ (by omega), hm]; rfl
  | 7 =>
    change getArr p0 7 = _
    dsimp only [p0]; rw [getArr_setArr_ne p1 0 7 _ (by omega)]
    dsimp only [p1]; rw [getArr_setArr_ne p2 1 7 _ (by omega)]
    dsimp only [p2]; rw [getArr_setArr_ne p3 2 7 _ (by omega)]
    dsimp only [p3]; rw [getArr_setArr_ne p4 3 7 _ (by omega)]
    dsimp only [p4]; rw [getArr_setArr_ne p5 4 7 _ (by omega)]
    dsimp only [p5]; rw [getArr_setArr_ne p6 5 7 _ (by omega)]
    dsimp only [p6]; rw [getArr_setArr_ne p7 6 7 _ (by omega)]
    dsimp only [p7]; rw [getArr_setArr_same p 7 _ (by omega) (by omega), hm]; rfl
  | _ + 8 => omega

private theorem sboxPack_loop_inv (in_go : Array UInt8) (n : Nat) (hn : n ≤ 16) :
    let p := forRange (0 : Int) (n : Int) (mkArr 8 (0 : UInt16)) (sboxPackBody in_go)
    p.size = 8 ∧
      ∀ (k lane : Nat), k < 8 → lane < 16 →
        (getArr p (k : Int)).toBitVec.getLsbD lane =
          if lane < n then (getArr in_go (lane : Int)).toBitVec.getLsbD (7 - k) else false := by
  induction n with
  | zero =>
    dsimp only
    rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
    refine ⟨size_mkArr 8 0, fun k lane hk hlane => ?_⟩
    rw [getArr_mkArr 8 0 (k : Int) (by omega) (by omega)]
    have h0 : ¬ (lane < 0) := by omega
    simp only [h0, ↓reduceIte]
    exact BitVec.getLsbD_zero
  | succ m ih =>
    rcases ih (by omega) with ⟨hsz, hinv⟩
    dsimp only
    rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
        forRange_succ 0 (m : Int) _ _ (by omega)]
    let pPrev := forRange 0 (m : Int) (mkArr 8 (0 : UInt16)) (sboxPackBody in_go)
    have hszStep : ∀ (i : Int) (q : Spec.GoModel.AEGIS256.bitPlanes), q.size = 8 →
        (sboxPackBody in_go i q).size = 8 := by
      intro i q hq; unfold sboxPackBody; simp only [size_setArr, hq]
    refine ⟨hszStep _ _ hsz, ?_⟩
    intro k lane hk hlane
    change (getArr (sboxPackBody in_go (m : Int) pPrev) (k : Int)).toBitVec.getLsbD lane = _
    rw [sboxPackBody_get in_go m pPrev hsz k hk, UInt16.toBitVec_or, BitVec.getLsbD_or,
      hinv k lane hk hlane, u16_shl_single_bit_getLsbD _ (7 - k) m lane (by omega) (by omega) hlane]
    by_cases hlm : lane < m
    · have hne : lane ≠ m := by omega
      have hlt1 : lane < m + 1 := by omega
      simp [hlm, hne, hlt1]
    · by_cases heq : lane = m
      · subst heq; simp
      · have hnot : ¬ (lane < m + 1) := by omega
        simp [hlm, heq, hnot]

private theorem sboxPack_lane_bit (in_go : Array UInt8) (k lane : Nat)
    (hk : k < 8) (hlane : lane < 16) :
    (getArr (Spec.GoModel.AEGIS256.sboxPack in_go) (k : Int)).toBitVec.getLsbD lane =
      (getArr in_go (lane : Int)).toBitVec.getLsbD (7 - k) := by
  have h := (sboxPack_loop_inv in_go 16 (Nat.le_refl 16)).2 k lane hk hlane
  simp only [hlane, ↓reduceIte] at h
  exact h

private def projTop (s : Spec.GoModel.AEGIS256.sboxTopState) (lane : Nat) : BpTopBool :=
  { x7 := s.x7.toBitVec.getLsbD lane, y1 := s.y1.toBitVec.getLsbD lane,
    y2 := s.y2.toBitVec.getLsbD lane, y3 := s.y3.toBitVec.getLsbD lane,
    y4 := s.y4.toBitVec.getLsbD lane, y5 := s.y5.toBitVec.getLsbD lane,
    y6 := s.y6.toBitVec.getLsbD lane, y7 := s.y7.toBitVec.getLsbD lane,
    y8 := s.y8.toBitVec.getLsbD lane, y9 := s.y9.toBitVec.getLsbD lane,
    y10 := s.y10.toBitVec.getLsbD lane, y11 := s.y11.toBitVec.getLsbD lane,
    y12 := s.y12.toBitVec.getLsbD lane, y13 := s.y13.toBitVec.getLsbD lane,
    y14 := s.y14.toBitVec.getLsbD lane, y15 := s.y15.toBitVec.getLsbD lane,
    y16 := s.y16.toBitVec.getLsbD lane, y17 := s.y17.toBitVec.getLsbD lane,
    y18 := s.y18.toBitVec.getLsbD lane, y19 := s.y19.toBitVec.getLsbD lane,
    y20 := s.y20.toBitVec.getLsbD lane, y21 := s.y21.toBitVec.getLsbD lane }

private def projMid (m : Spec.GoModel.AEGIS256.sboxMidState) (lane : Nat) : BpMidBool :=
  { z0 := m.z0.toBitVec.getLsbD lane, z1 := m.z1.toBitVec.getLsbD lane,
    z2 := m.z2.toBitVec.getLsbD lane, z3 := m.z3.toBitVec.getLsbD lane,
    z4 := m.z4.toBitVec.getLsbD lane, z5 := m.z5.toBitVec.getLsbD lane,
    z6 := m.z6.toBitVec.getLsbD lane, z7 := m.z7.toBitVec.getLsbD lane,
    z8 := m.z8.toBitVec.getLsbD lane, z9 := m.z9.toBitVec.getLsbD lane,
    z10 := m.z10.toBitVec.getLsbD lane, z11 := m.z11.toBitVec.getLsbD lane,
    z12 := m.z12.toBitVec.getLsbD lane, z13 := m.z13.toBitVec.getLsbD lane,
    z14 := m.z14.toBitVec.getLsbD lane, z15 := m.z15.toBitVec.getLsbD lane,
    z16 := m.z16.toBitVec.getLsbD lane, z17 := m.z17.toBitVec.getLsbD lane }

private theorem u16_xor_lane (u v : UInt16) (lane : Nat) :
    (u ^^^ v).toBitVec.getLsbD lane = xor (u.toBitVec.getLsbD lane) (v.toBitVec.getLsbD lane) := by
  rw [UInt16.toBitVec_xor, BitVec.getLsbD_xor]

private theorem u16_and_lane (u v : UInt16) (lane : Nat) :
    (u &&& v).toBitVec.getLsbD lane = (u.toBitVec.getLsbD lane && v.toBitVec.getLsbD lane) := by
  rw [UInt16.toBitVec_and, BitVec.getLsbD_and]

private theorem u16_not_lane (u : UInt16) (lane : Nat) (hlane : lane < 16) :
    (bitNotU16 u).toBitVec.getLsbD lane = !(u.toBitVec.getLsbD lane) := by
  unfold bitNotU16
  rw [u16_toBitVec_not, BitVec.getLsbD_not]
  simp [hlane]

private theorem sboxTopLinear_lane_proj (p : Spec.GoModel.AEGIS256.bitPlanes) (lane : Nat) :
    projTop (Spec.GoModel.AEGIS256.sboxTopLinear p) lane =
      bpTopBool
        ((getArr p 0).toBitVec.getLsbD lane) ((getArr p 1).toBitVec.getLsbD lane)
        ((getArr p 2).toBitVec.getLsbD lane) ((getArr p 3).toBitVec.getLsbD lane)
        ((getArr p 4).toBitVec.getLsbD lane) ((getArr p 5).toBitVec.getLsbD lane)
        ((getArr p 6).toBitVec.getLsbD lane) ((getArr p 7).toBitVec.getLsbD lane) := by
  unfold Spec.GoModel.AEGIS256.sboxTopLinear projTop bpTopBool
  let x0 := getArr p 0; let x1 := getArr p 1; let x2 := getArr p 2; let x3 := getArr p 3
  let x4 := getArr p 4; let x5 := getArr p 5; let x6 := getArr p 6; let x7 := getArr p 7
  let y14 := x3 ^^^ x5; let y13 := x0 ^^^ x6; let y9 := x0 ^^^ x3; let y8 := x0 ^^^ x5
  let t0 := x1 ^^^ x2; let y1 := t0 ^^^ x7; let y4 := y1 ^^^ x3; let y12 := y13 ^^^ y14
  let y2 := y1 ^^^ x0; let y5 := y1 ^^^ x6; let y3 := y5 ^^^ y8; let t1 := x4 ^^^ y12
  let y15 := t1 ^^^ x5; let y20 := t1 ^^^ x1; let y6 := y15 ^^^ x7; let y10 := y15 ^^^ t0
  let y11 := y20 ^^^ y9; let y7 := x7 ^^^ y11; let y17 := y10 ^^^ y11; let y19 := y10 ^^^ y8
  let y16 := t0 ^^^ y11; let y21 := y13 ^^^ y16; let y18 := x0 ^^^ y16
  let b0 := x0.toBitVec.getLsbD lane; let b1 := x1.toBitVec.getLsbD lane
  let b2 := x2.toBitVec.getLsbD lane; let b3 := x3.toBitVec.getLsbD lane
  let b4 := x4.toBitVec.getLsbD lane; let b5 := x5.toBitVec.getLsbD lane
  let b6 := x6.toBitVec.getLsbD lane; let b7 := x7.toBitVec.getLsbD lane
  let by14 := xor b3 b5; let by13 := xor b0 b6; let by9 := xor b0 b3; let by8 := xor b0 b5
  let bt0 := xor b1 b2; let by1 := xor bt0 b7; let by4 := xor by1 b3; let by12 := xor by13 by14
  let by2 := xor by1 b0; let by5 := xor by1 b6; let by3 := xor by5 by8; let bt1 := xor b4 by12
  let by15 := xor bt1 b5; let by20 := xor bt1 b1; let by6 := xor by15 b7; let by10 := xor by15 bt0
  let by11 := xor by20 by9; let by7 := xor b7 by11; let by17 := xor by10 by11; let by19 := xor by10 by8
  let by16 := xor bt0 by11; let by21 := xor by13 by16; let by18 := xor b0 by16
  have hy14 : y14.toBitVec.getLsbD lane = by14 := u16_xor_lane x3 x5 lane
  have hy13 : y13.toBitVec.getLsbD lane = by13 := u16_xor_lane x0 x6 lane
  have hy9 : y9.toBitVec.getLsbD lane = by9 := u16_xor_lane x0 x3 lane
  have hy8 : y8.toBitVec.getLsbD lane = by8 := u16_xor_lane x0 x5 lane
  have ht0 : t0.toBitVec.getLsbD lane = bt0 := u16_xor_lane x1 x2 lane
  have hy1 : y1.toBitVec.getLsbD lane = by1 := by dsimp only [y1, by1]; rw [u16_xor_lane, ht0]
  have hy4 : y4.toBitVec.getLsbD lane = by4 := by dsimp only [y4, by4]; rw [u16_xor_lane, hy1]
  have hy12 : y12.toBitVec.getLsbD lane = by12 := by dsimp only [y12, by12]; rw [u16_xor_lane, hy13, hy14]
  have hy2 : y2.toBitVec.getLsbD lane = by2 := by dsimp only [y2, by2]; rw [u16_xor_lane, hy1]
  have hy5 : y5.toBitVec.getLsbD lane = by5 := by dsimp only [y5, by5]; rw [u16_xor_lane, hy1]
  have hy3 : y3.toBitVec.getLsbD lane = by3 := by dsimp only [y3, by3]; rw [u16_xor_lane, hy5, hy8]
  have ht1 : t1.toBitVec.getLsbD lane = bt1 := by dsimp only [t1, bt1]; rw [u16_xor_lane, hy12]
  have hy15 : y15.toBitVec.getLsbD lane = by15 := by dsimp only [y15, by15]; rw [u16_xor_lane, ht1]
  have hy20 : y20.toBitVec.getLsbD lane = by20 := by dsimp only [y20, by20]; rw [u16_xor_lane, ht1]
  have hy6 : y6.toBitVec.getLsbD lane = by6 := by dsimp only [y6, by6]; rw [u16_xor_lane, hy15]
  have hy10 : y10.toBitVec.getLsbD lane = by10 := by dsimp only [y10, by10]; rw [u16_xor_lane, hy15, ht0]
  have hy11 : y11.toBitVec.getLsbD lane = by11 := by dsimp only [y11, by11]; rw [u16_xor_lane, hy20, hy9]
  have hy7 : y7.toBitVec.getLsbD lane = by7 := by dsimp only [y7, by7]; rw [u16_xor_lane, hy11]
  have hy17 : y17.toBitVec.getLsbD lane = by17 := by dsimp only [y17, by17]; rw [u16_xor_lane, hy10, hy11]
  have hy19 : y19.toBitVec.getLsbD lane = by19 := by dsimp only [y19, by19]; rw [u16_xor_lane, hy10, hy8]
  have hy16 : y16.toBitVec.getLsbD lane = by16 := by dsimp only [y16, by16]; rw [u16_xor_lane, ht0, hy11]
  have hy21 : y21.toBitVec.getLsbD lane = by21 := by dsimp only [y21, by21]; rw [u16_xor_lane, hy13, hy16]
  have hy18 : y18.toBitVec.getLsbD lane = by18 := by dsimp only [y18, by18]; rw [u16_xor_lane, hy16]
  change BpTopBool.mk (x7.toBitVec.getLsbD lane) (y1.toBitVec.getLsbD lane)
      (y2.toBitVec.getLsbD lane) (y3.toBitVec.getLsbD lane) (y4.toBitVec.getLsbD lane)
      (y5.toBitVec.getLsbD lane) (y6.toBitVec.getLsbD lane) (y7.toBitVec.getLsbD lane)
      (y8.toBitVec.getLsbD lane) (y9.toBitVec.getLsbD lane) (y10.toBitVec.getLsbD lane)
      (y11.toBitVec.getLsbD lane) (y12.toBitVec.getLsbD lane) (y13.toBitVec.getLsbD lane)
      (y14.toBitVec.getLsbD lane) (y15.toBitVec.getLsbD lane) (y16.toBitVec.getLsbD lane)
      (y17.toBitVec.getLsbD lane) (y18.toBitVec.getLsbD lane) (y19.toBitVec.getLsbD lane)
      (y20.toBitVec.getLsbD lane) (y21.toBitVec.getLsbD lane) =
    BpTopBool.mk b7 by1 by2 by3 by4 by5 by6 by7 by8 by9 by10 by11 by12 by13 by14 by15 by16
      by17 by18 by19 by20 by21
  rw [hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12, hy13, hy14, hy15, hy16,
      hy17, hy18, hy19, hy20, hy21]

private theorem sboxMiddleNonlinear_lane_proj (s : Spec.GoModel.AEGIS256.sboxTopState) (lane : Nat) :
    projMid (Spec.GoModel.AEGIS256.sboxMiddleNonlinear s) lane =
      bpMidBool (projTop s lane) := by
  unfold Spec.GoModel.AEGIS256.sboxMiddleNonlinear projMid bpMidBool projTop
  let t2 := s.y12 &&& s.y15
  let t4 := (s.y3 &&& s.y6) ^^^ t2
  let t6 := (s.y4 &&& s.x7) ^^^ t2
  let t7 := s.y13 &&& s.y16
  let t9 := (s.y5 &&& s.y1) ^^^ t7
  let t11 := (s.y2 &&& s.y7) ^^^ t7
  let t12 := s.y9 &&& s.y11
  let t14 := (s.y14 &&& s.y17) ^^^ t12
  let t16 := (s.y8 &&& s.y10) ^^^ t12
  let t21 := (t4 ^^^ t14) ^^^ s.y20
  let t22 := (t6 ^^^ t16) ^^^ s.y19
  let t23 := (t9 ^^^ t14) ^^^ s.y21
  let t24 := (t11 ^^^ t16) ^^^ s.y18
  let t25 := t21 ^^^ t22
  let t26 := t21 &&& t23
  let t27 := t24 ^^^ t26
  let t29 := (t25 &&& t27) ^^^ t22
  let t33 := ((t22 ^^^ t26) &&& (t23 ^^^ t24)) ^^^ t24
  let t36 := t24 &&& (t27 ^^^ t33)
  let t37 := t36 ^^^ (t23 ^^^ t33)
  let t40 := t25 ^^^ (t29 &&& (t27 ^^^ t36))
  let t41 := t40 ^^^ t37
  let t42 := t29 ^^^ t33
  let t43 := t29 ^^^ t40
  let t44 := t33 ^^^ t37
  let t45 := t42 ^^^ t41
  let b2 := s.y12.toBitVec.getLsbD lane && s.y15.toBitVec.getLsbD lane
  let b4 := xor (s.y3.toBitVec.getLsbD lane && s.y6.toBitVec.getLsbD lane) b2
  let b6 := xor (s.y4.toBitVec.getLsbD lane && s.x7.toBitVec.getLsbD lane) b2
  let b7 := s.y13.toBitVec.getLsbD lane && s.y16.toBitVec.getLsbD lane
  let b9 := xor (s.y5.toBitVec.getLsbD lane && s.y1.toBitVec.getLsbD lane) b7
  let b11 := xor (s.y2.toBitVec.getLsbD lane && s.y7.toBitVec.getLsbD lane) b7
  let b12 := s.y9.toBitVec.getLsbD lane && s.y11.toBitVec.getLsbD lane
  let b14 := xor (s.y14.toBitVec.getLsbD lane && s.y17.toBitVec.getLsbD lane) b12
  let b16 := xor (s.y8.toBitVec.getLsbD lane && s.y10.toBitVec.getLsbD lane) b12
  let b21 := xor (xor b4 b14) (s.y20.toBitVec.getLsbD lane)
  let b22 := xor (xor b6 b16) (s.y19.toBitVec.getLsbD lane)
  let b23 := xor (xor b9 b14) (s.y21.toBitVec.getLsbD lane)
  let b24 := xor (xor b11 b16) (s.y18.toBitVec.getLsbD lane)
  let b25 := xor b21 b22
  let b26 := b21 && b23
  let b27 := xor b24 b26
  let b29 := xor (b25 && b27) b22
  let b33 := xor ((xor b22 b26) && (xor b23 b24)) b24
  let b36 := b24 && (xor b27 b33)
  let b37 := xor b36 (xor b23 b33)
  let b40 := xor b25 (b29 && (xor b27 b36))
  let b41 := xor b40 b37
  let b42 := xor b29 b33
  let b43 := xor b29 b40
  let b44 := xor b33 b37
  let b45 := xor b42 b41
  have h2 : t2.toBitVec.getLsbD lane = b2 := u16_and_lane _ _ _
  have h4 : t4.toBitVec.getLsbD lane = b4 := by dsimp only [t4, b4]; rw [u16_xor_lane, u16_and_lane, h2]
  have h6 : t6.toBitVec.getLsbD lane = b6 := by dsimp only [t6, b6]; rw [u16_xor_lane, u16_and_lane, h2]
  have h7 : t7.toBitVec.getLsbD lane = b7 := u16_and_lane _ _ _
  have h9 : t9.toBitVec.getLsbD lane = b9 := by dsimp only [t9, b9]; rw [u16_xor_lane, u16_and_lane, h7]
  have h11 : t11.toBitVec.getLsbD lane = b11 := by dsimp only [t11, b11]; rw [u16_xor_lane, u16_and_lane, h7]
  have h12 : t12.toBitVec.getLsbD lane = b12 := u16_and_lane _ _ _
  have h14 : t14.toBitVec.getLsbD lane = b14 := by dsimp only [t14, b14]; rw [u16_xor_lane, u16_and_lane, h12]
  have h16 : t16.toBitVec.getLsbD lane = b16 := by dsimp only [t16, b16]; rw [u16_xor_lane, u16_and_lane, h12]
  have h21 : t21.toBitVec.getLsbD lane = b21 := by dsimp only [t21, b21]; rw [u16_xor_lane, u16_xor_lane, h4, h14]
  have h22 : t22.toBitVec.getLsbD lane = b22 := by dsimp only [t22, b22]; rw [u16_xor_lane, u16_xor_lane, h6, h16]
  have h23 : t23.toBitVec.getLsbD lane = b23 := by dsimp only [t23, b23]; rw [u16_xor_lane, u16_xor_lane, h9, h14]
  have h24 : t24.toBitVec.getLsbD lane = b24 := by dsimp only [t24, b24]; rw [u16_xor_lane, u16_xor_lane, h11, h16]
  have h25 : t25.toBitVec.getLsbD lane = b25 := by dsimp only [t25, b25]; rw [u16_xor_lane, h21, h22]
  have h26 : t26.toBitVec.getLsbD lane = b26 := by dsimp only [t26, b26]; rw [u16_and_lane, h21, h23]
  have h27 : t27.toBitVec.getLsbD lane = b27 := by dsimp only [t27, b27]; rw [u16_xor_lane, h24, h26]
  have h29 : t29.toBitVec.getLsbD lane = b29 := by dsimp only [t29, b29]; rw [u16_xor_lane, u16_and_lane, h25, h27, h22]
  have h33 : t33.toBitVec.getLsbD lane = b33 := by
    dsimp only [t33, b33]; rw [u16_xor_lane, h24, u16_and_lane, u16_xor_lane, h22, h26, u16_xor_lane, h23, h24]
  have h36 : t36.toBitVec.getLsbD lane = b36 := by
    dsimp only [t36, b36]; rw [u16_and_lane, h24, u16_xor_lane, h27, h33]
  have h37 : t37.toBitVec.getLsbD lane = b37 := by dsimp only [t37, b37]; rw [u16_xor_lane, h36, u16_xor_lane, h23, h33]
  have h40 : t40.toBitVec.getLsbD lane = b40 := by
    dsimp only [t40, b40]; rw [u16_xor_lane, h25, u16_and_lane, h29, u16_xor_lane, h27, h36]
  have h41 : t41.toBitVec.getLsbD lane = b41 := by dsimp only [t41, b41]; rw [u16_xor_lane, h40, h37]
  have h42 : t42.toBitVec.getLsbD lane = b42 := by dsimp only [t42, b42]; rw [u16_xor_lane, h29, h33]
  have h43 : t43.toBitVec.getLsbD lane = b43 := by dsimp only [t43, b43]; rw [u16_xor_lane, h29, h40]
  have h44 : t44.toBitVec.getLsbD lane = b44 := by dsimp only [t44, b44]; rw [u16_xor_lane, h33, h37]
  have h45 : t45.toBitVec.getLsbD lane = b45 := by dsimp only [t45, b45]; rw [u16_xor_lane, h42, h41]
  change BpMidBool.mk
      ((t44 &&& s.y15).toBitVec.getLsbD lane) ((t37 &&& s.y6).toBitVec.getLsbD lane)
      ((t33 &&& s.x7).toBitVec.getLsbD lane) ((t43 &&& s.y16).toBitVec.getLsbD lane)
      ((t40 &&& s.y1).toBitVec.getLsbD lane) ((t29 &&& s.y7).toBitVec.getLsbD lane)
      ((t42 &&& s.y11).toBitVec.getLsbD lane) ((t45 &&& s.y17).toBitVec.getLsbD lane)
      ((t41 &&& s.y10).toBitVec.getLsbD lane) ((t44 &&& s.y12).toBitVec.getLsbD lane)
      ((t37 &&& s.y3).toBitVec.getLsbD lane) ((t33 &&& s.y4).toBitVec.getLsbD lane)
      ((t43 &&& s.y13).toBitVec.getLsbD lane) ((t40 &&& s.y5).toBitVec.getLsbD lane)
      ((t29 &&& s.y2).toBitVec.getLsbD lane) ((t42 &&& s.y9).toBitVec.getLsbD lane)
      ((t45 &&& s.y14).toBitVec.getLsbD lane) ((t41 &&& s.y8).toBitVec.getLsbD lane) =
    BpMidBool.mk
      (b44 && s.y15.toBitVec.getLsbD lane) (b37 && s.y6.toBitVec.getLsbD lane)
      (b33 && s.x7.toBitVec.getLsbD lane) (b43 && s.y16.toBitVec.getLsbD lane)
      (b40 && s.y1.toBitVec.getLsbD lane) (b29 && s.y7.toBitVec.getLsbD lane)
      (b42 && s.y11.toBitVec.getLsbD lane) (b45 && s.y17.toBitVec.getLsbD lane)
      (b41 && s.y10.toBitVec.getLsbD lane) (b44 && s.y12.toBitVec.getLsbD lane)
      (b37 && s.y3.toBitVec.getLsbD lane) (b33 && s.y4.toBitVec.getLsbD lane)
      (b43 && s.y13.toBitVec.getLsbD lane) (b40 && s.y5.toBitVec.getLsbD lane)
      (b29 && s.y2.toBitVec.getLsbD lane) (b42 && s.y9.toBitVec.getLsbD lane)
      (b45 && s.y14.toBitVec.getLsbD lane) (b41 && s.y8.toBitVec.getLsbD lane)
  simp only [u16_and_lane, h29, h33, h37, h40, h41, h42, h43, h44, h45]

private theorem sboxBottomLinear_lane_proj (m : Spec.GoModel.AEGIS256.sboxMidState)
    (lane : Nat) (hlane : lane < 16) :
    let out := Spec.GoModel.AEGIS256.sboxBottomLinear m
    let r := bpBotBool (projMid m lane)
    (getArr out 0).toBitVec.getLsbD lane = r.1 ∧
    (getArr out 1).toBitVec.getLsbD lane = r.2.1 ∧
    (getArr out 2).toBitVec.getLsbD lane = r.2.2.1 ∧
    (getArr out 3).toBitVec.getLsbD lane = r.2.2.2.1 ∧
    (getArr out 4).toBitVec.getLsbD lane = r.2.2.2.2.1 ∧
    (getArr out 5).toBitVec.getLsbD lane = r.2.2.2.2.2.1 ∧
    (getArr out 6).toBitVec.getLsbD lane = r.2.2.2.2.2.2.1 ∧
    (getArr out 7).toBitVec.getLsbD lane = r.2.2.2.2.2.2.2 := by
  dsimp only
  unfold Spec.GoModel.AEGIS256.sboxBottomLinear bpBotBool projMid
  let t46 := m.z15 ^^^ m.z16; let t47 := m.z10 ^^^ m.z11; let t48 := m.z5 ^^^ m.z13
  let t49 := m.z9 ^^^ m.z10; let t50 := m.z2 ^^^ m.z12; let t51 := m.z2 ^^^ m.z5
  let t52 := m.z7 ^^^ m.z8; let t53 := m.z0 ^^^ m.z3; let t54 := m.z6 ^^^ m.z7
  let t55 := m.z16 ^^^ m.z17; let t56 := m.z12 ^^^ t48; let t57 := t50 ^^^ t53
  let t58 := m.z4 ^^^ t46; let t59 := m.z3 ^^^ t54; let t60 := t46 ^^^ t57
  let t61 := m.z14 ^^^ t57; let t62 := t52 ^^^ t58; let t63 := t49 ^^^ t58
  let t64 := m.z4 ^^^ t59; let t65 := t61 ^^^ t62; let t66 := m.z1 ^^^ t63
  let s0 := t59 ^^^ t63; let s6 := bitNotU16 (t56 ^^^ t62); let s7 := bitNotU16 (t48 ^^^ t60)
  let t67 := t64 ^^^ t65; let s3 := t53 ^^^ t66; let s4 := t51 ^^^ t66
  let s5 := t47 ^^^ t65; let s1 := bitNotU16 (t64 ^^^ s3); let s2 := bitNotU16 (t55 ^^^ t67)
  let b46 := xor (m.z15.toBitVec.getLsbD lane) (m.z16.toBitVec.getLsbD lane)
  let b47 := xor (m.z10.toBitVec.getLsbD lane) (m.z11.toBitVec.getLsbD lane)
  let b48 := xor (m.z5.toBitVec.getLsbD lane) (m.z13.toBitVec.getLsbD lane)
  let b49 := xor (m.z9.toBitVec.getLsbD lane) (m.z10.toBitVec.getLsbD lane)
  let b50 := xor (m.z2.toBitVec.getLsbD lane) (m.z12.toBitVec.getLsbD lane)
  let b51 := xor (m.z2.toBitVec.getLsbD lane) (m.z5.toBitVec.getLsbD lane)
  let b52 := xor (m.z7.toBitVec.getLsbD lane) (m.z8.toBitVec.getLsbD lane)
  let b53 := xor (m.z0.toBitVec.getLsbD lane) (m.z3.toBitVec.getLsbD lane)
  let b54 := xor (m.z6.toBitVec.getLsbD lane) (m.z7.toBitVec.getLsbD lane)
  let b55 := xor (m.z16.toBitVec.getLsbD lane) (m.z17.toBitVec.getLsbD lane)
  let b56 := xor (m.z12.toBitVec.getLsbD lane) b48
  let b57 := xor b50 b53; let b58 := xor (m.z4.toBitVec.getLsbD lane) b46
  let b59 := xor (m.z3.toBitVec.getLsbD lane) b54; let b60 := xor b46 b57
  let b61 := xor (m.z14.toBitVec.getLsbD lane) b57; let b62 := xor b52 b58
  let b63 := xor b49 b58; let b64 := xor (m.z4.toBitVec.getLsbD lane) b59
  let b65 := xor b61 b62; let b66 := xor (m.z1.toBitVec.getLsbD lane) b63
  let b67 := xor b64 b65
  have h46 : t46.toBitVec.getLsbD lane = b46 := u16_xor_lane _ _ _
  have h47 : t47.toBitVec.getLsbD lane = b47 := u16_xor_lane _ _ _
  have h48 : t48.toBitVec.getLsbD lane = b48 := u16_xor_lane _ _ _
  have h49 : t49.toBitVec.getLsbD lane = b49 := u16_xor_lane _ _ _
  have h50 : t50.toBitVec.getLsbD lane = b50 := u16_xor_lane _ _ _
  have h51 : t51.toBitVec.getLsbD lane = b51 := u16_xor_lane _ _ _
  have h52 : t52.toBitVec.getLsbD lane = b52 := u16_xor_lane _ _ _
  have h53 : t53.toBitVec.getLsbD lane = b53 := u16_xor_lane _ _ _
  have h54 : t54.toBitVec.getLsbD lane = b54 := u16_xor_lane _ _ _
  have h55 : t55.toBitVec.getLsbD lane = b55 := u16_xor_lane _ _ _
  have h56 : t56.toBitVec.getLsbD lane = b56 := by dsimp only [t56, b56]; rw [u16_xor_lane, h48]
  have h57 : t57.toBitVec.getLsbD lane = b57 := by dsimp only [t57, b57]; rw [u16_xor_lane, h50, h53]
  have h58 : t58.toBitVec.getLsbD lane = b58 := by dsimp only [t58, b58]; rw [u16_xor_lane, h46]
  have h59 : t59.toBitVec.getLsbD lane = b59 := by dsimp only [t59, b59]; rw [u16_xor_lane, h54]
  have h60 : t60.toBitVec.getLsbD lane = b60 := by dsimp only [t60, b60]; rw [u16_xor_lane, h46, h57]
  have h61 : t61.toBitVec.getLsbD lane = b61 := by dsimp only [t61, b61]; rw [u16_xor_lane, h57]
  have h62 : t62.toBitVec.getLsbD lane = b62 := by dsimp only [t62, b62]; rw [u16_xor_lane, h52, h58]
  have h63 : t63.toBitVec.getLsbD lane = b63 := by dsimp only [t63, b63]; rw [u16_xor_lane, h49, h58]
  have h64 : t64.toBitVec.getLsbD lane = b64 := by dsimp only [t64, b64]; rw [u16_xor_lane, h59]
  have h65 : t65.toBitVec.getLsbD lane = b65 := by dsimp only [t65, b65]; rw [u16_xor_lane, h61, h62]
  have h66 : t66.toBitVec.getLsbD lane = b66 := by dsimp only [t66, b66]; rw [u16_xor_lane, h63]
  have h67 : t67.toBitVec.getLsbD lane = b67 := by dsimp only [t67, b67]; rw [u16_xor_lane, h64, h65]
  have hs3 : s3.toBitVec.getLsbD lane = xor b53 b66 := by dsimp only [s3]; rw [u16_xor_lane, h53, h66]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s0.toBitVec.getLsbD lane = xor b59 b63; dsimp only [s0]; rw [u16_xor_lane, h59, h63]
  · change s1.toBitVec.getLsbD lane = !(xor b64 (xor b53 b66)); dsimp only [s1]; rw [u16_not_lane _ lane hlane, u16_xor_lane, h64, hs3]
  · change s2.toBitVec.getLsbD lane = !(xor b55 b67); dsimp only [s2]; rw [u16_not_lane _ lane hlane, u16_xor_lane, h55, h67]
  · change s3.toBitVec.getLsbD lane = xor b53 b66; exact hs3
  · change s4.toBitVec.getLsbD lane = xor b51 b66; dsimp only [s4]; rw [u16_xor_lane, h51, h66]
  · change s5.toBitVec.getLsbD lane = xor b47 b65; dsimp only [s5]; rw [u16_xor_lane, h47, h65]
  · change s6.toBitVec.getLsbD lane = !(xor b56 b62); dsimp only [s6]; rw [u16_not_lane _ lane hlane, u16_xor_lane, h56, h62]
  · change s7.toBitVec.getLsbD lane = !(xor b48 b60); dsimp only [s7]; rw [u16_not_lane _ lane hlane, u16_xor_lane, h48, h60]

private def sboxUnpackBody (s : Spec.GoModel.AEGIS256.bitPlanes) (i : Int) (out : Array UInt8) :
    Array UInt8 :=
  let v : UInt8 := (0 : UInt8)
  let v := (v ||| (shlU8 (u16ToU8 (((shrU16 (getArr s (7 : Int)) (Int.toNat i))) &&& (1 : UInt16))) (0 : Nat)))
  let v := (v ||| (shlU8 (u16ToU8 (((shrU16 (getArr s (6 : Int)) (Int.toNat i))) &&& (1 : UInt16))) (1 : Nat)))
  let v := (v ||| (shlU8 (u16ToU8 (((shrU16 (getArr s (5 : Int)) (Int.toNat i))) &&& (1 : UInt16))) (2 : Nat)))
  let v := (v ||| (shlU8 (u16ToU8 (((shrU16 (getArr s (4 : Int)) (Int.toNat i))) &&& (1 : UInt16))) (3 : Nat)))
  let v := (v ||| (shlU8 (u16ToU8 (((shrU16 (getArr s (3 : Int)) (Int.toNat i))) &&& (1 : UInt16))) (4 : Nat)))
  let v := (v ||| (shlU8 (u16ToU8 (((shrU16 (getArr s (2 : Int)) (Int.toNat i))) &&& (1 : UInt16))) (5 : Nat)))
  let v := (v ||| (shlU8 (u16ToU8 (((shrU16 (getArr s (1 : Int)) (Int.toNat i))) &&& (1 : UInt16))) (6 : Nat)))
  let v := (v ||| (shlU8 (u16ToU8 (((shrU16 (getArr s (0 : Int)) (Int.toNat i))) &&& (1 : UInt16))) (7 : Nat)))
  setArr out i v

private theorem u16_bit_to_u8_shl (w : UInt16) (lane pos : Nat) (hlane : lane < 16) (hpos : pos < 8) :
    shlU8 (u16ToU8 ((shrU16 w lane) &&& 1)) pos =
      if w.toBitVec.getLsbD lane then (1 : UInt8) <<< UInt8.ofNat pos else 0 := by
  have hl : ¬ (lane ≥ 16) := by omega
  have hp : ¬ (pos ≥ 8) := by omega
  unfold shrU16 u16ToU8 shlU8
  simp only [hl, hp, ↓reduceIte]
  have hbit : ((w >>> UInt16.ofNat lane) &&& 1).toUInt8 = if w.toBitVec.getLsbD lane then 1 else 0 := by
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hm : ((UInt16.ofNat lane).toBitVec % 16#16).toNat = lane := by
      rw [BitVec.toNat_umod]
      change (UInt16.ofNat lane).toNat % 16 = lane
      rw [UInt16.toNat_ofNat, Nat.mod_eq_of_lt (show lane < 2 ^ 16 by omega)]
      exact Nat.mod_eq_of_lt hlane
    have hlo : (((w >>> UInt16.ofNat lane) &&& 1).toUInt8.toBitVec).getLsbD j =
        (decide (j < 8) && ((w >>> UInt16.ofNat lane) &&& 1).toBitVec.getLsbD j) := by
      simp only [UInt16.toUInt8, Nat.toUInt8, UInt8.ofNat, BitVec.ofNat, BitVec.getLsbD, UInt16.toNat]
      exact Nat.testBit_mod_two_pow _ 8 j
    rw [hlo, UInt16.toBitVec_and, BitVec.getLsbD_and, UInt16.toBitVec_shiftRight]
    change (decide (j < 8) && ((w.toBitVec >>> ((UInt16.ofNat lane).toBitVec % 16#16).toNat).getLsbD j &&
        (1#16).getLsbD j)) = _
    rw [hm, BitVec.getLsbD_ushiftRight]
    cases j with
    | zero =>
      simp only [hj, decide_true, Nat.add_zero, Bool.true_and]
      have h16 : (1#16).getLsbD 0 = true := by decide
      rw [h16, Bool.and_true]
      cases w.toBitVec.getLsbD lane <;> decide
    | succ k =>
      have h0 : (1#16).getLsbD (k + 1) = false := oneBV_getLsbD_pos 16 (k + 1) (by omega)
      rw [h0, Bool.and_false, Bool.and_false]
      cases w.toBitVec.getLsbD lane
      · simp
      · exact (oneBV_getLsbD_pos 8 (k + 1) (by omega)).symm
  rw [hbit]
  cases w.toBitVec.getLsbD lane
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply UInt8.toBitVec_inj.mp
    rw [UInt8.toBitVec_shiftLeft]
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  · rfl

private theorem sboxUnpack_loop_inv (s : Spec.GoModel.AEGIS256.bitPlanes) (n : Nat) (hn : n ≤ 16) :
    let out := forRange (0 : Int) (n : Int) (mkArr 16 (0 : UInt8)) (sboxUnpackBody s)
    out.size = 16 ∧
      ∀ lane : Nat, lane < n →
        getArr out (lane : Int) =
          packBoolByte
            ((getArr s 0).toBitVec.getLsbD lane) ((getArr s 1).toBitVec.getLsbD lane)
            ((getArr s 2).toBitVec.getLsbD lane) ((getArr s 3).toBitVec.getLsbD lane)
            ((getArr s 4).toBitVec.getLsbD lane) ((getArr s 5).toBitVec.getLsbD lane)
            ((getArr s 6).toBitVec.getLsbD lane) ((getArr s 7).toBitVec.getLsbD lane) := by
  induction n with
  | zero =>
    dsimp only
    rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
    exact ⟨size_mkArr 16 0, fun lane hl => by omega⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨hsz, hinv⟩
    dsimp only
    rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
        forRange_succ 0 (m : Int) _ _ (by omega)]
    let outPrev := forRange 0 (m : Int) (mkArr 16 (0 : UInt8)) (sboxUnpackBody s)
    have hszStep : ∀ (i : Int) (q : Array UInt8), q.size = 16 → (sboxUnpackBody s i q).size = 16 := by
      intro i q hq; unfold sboxUnpackBody; rw [size_setArr, hq]
    refine ⟨hszStep _ _ hsz, ?_⟩
    intro lane hl
    by_cases hlm : lane < m
    · change getArr (sboxUnpackBody s (m : Int) outPrev) (lane : Int) = _
      unfold sboxUnpackBody
      rw [getArr_setArr_ne _ (m : Int) (lane : Int) _ (by omega)]
      exact hinv lane hlm
    · have heq : lane = m := by omega
      subst heq
      change getArr (sboxUnpackBody s (lane : Int) outPrev) (lane : Int) = _
      unfold sboxUnpackBody
      rw [show ((lane : Nat) : Int).toNat = lane from rfl,
          getArr_setArr_same outPrev (lane : Int) _ (by omega) (by dsimp only [outPrev]; rw [hsz]; omega)]
      rw [u16_bit_to_u8_shl _ lane 0 (by omega) (by omega),
          u16_bit_to_u8_shl _ lane 1 (by omega) (by omega),
          u16_bit_to_u8_shl _ lane 2 (by omega) (by omega),
          u16_bit_to_u8_shl _ lane 3 (by omega) (by omega),
          u16_bit_to_u8_shl _ lane 4 (by omega) (by omega),
          u16_bit_to_u8_shl _ lane 5 (by omega) (by omega),
          u16_bit_to_u8_shl _ lane 6 (by omega) (by omega),
          u16_bit_to_u8_shl _ lane 7 (by omega) (by omega)]
      have hz : ∀ x : UInt8, (0 : UInt8) ||| x = x := fun x =>
        UInt8.toBitVec_inj.mp (by rw [UInt8.toBitVec_or, u8_zero_bv]; bv_decide)
      rw [hz]; rfl

-- Theorem 1.1: AEGIS256.xtime refines Spec.AEAD.aegisXTime and FIPS 197 GF(2^8) doubling.
theorem aegis_xtime_refines_spec (b : UInt8) :
    (Spec.GoModel.AEGIS256.xtime b).toBitVec = Spec.AEAD.aegisXTime b.toBitVec ∧
      Spec.GoModel.AEGIS256.xtime b = Spec.GoModel.StdCrypto.gf256Mul 2 b := by
  have h1 : (Spec.GoModel.AEGIS256.xtime b).toBitVec = Spec.AEAD.aegisXTime b.toBitVec := by
    unfold Spec.GoModel.AEGIS256.xtime Spec.GoModel.Kernels.AEGISXTime Spec.AEAD.aegisXTime
      u8ToU16 u16ToU8 shrU16 shlU16
    dsimp only
    have h0 : ¬ (7 ≥ 16) := by decide
    have h1' : ¬ (1 ≥ 16) := by decide
    simp only [h0, h1', ↓reduceIte]
    have htr : ∀ x : UInt16, x.toUInt8.toBitVec = x.toBitVec.truncate 8 := fun x => by
      apply BitVec.eq_of_toNat_eq; simp [UInt16.toUInt8, Nat.toUInt8, UInt8.ofNat, UInt16.toNat]
    have hze : b.toUInt16.toBitVec = b.toBitVec.zeroExtend 16 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans b.toBitVec.isLt (by decide))).symm
    have hsub16 : ∀ x y : UInt16, (x - y).toBitVec = x.toBitVec - y.toBitVec := fun _ _ => rfl
    rw [htr, UInt16.toBitVec_xor, UInt16.toBitVec_and, hsub16, UInt16.toBitVec_shiftLeft,
        UInt16.toBitVec_shiftRight, hze]
    change (((b.toBitVec.zeroExtend 16 <<< ((1#16 : BitVec 16) % 16#16).toNat) ^^^
        (27#16 &&& (0#16 - (b.toBitVec.zeroExtend 16 >>> ((7#16 : BitVec 16) % 16#16).toNat)))).truncate 8) = _
    rw [show ((1#16 : BitVec 16) % 16#16).toNat = 1 by decide,
        show ((7#16 : BitVec 16) % 16#16).toNat = 7 by decide]
  refine ⟨h1, ?_⟩
  apply UInt8.toBitVec_inj.mp
  rw [h1, ← aesGFMul_eq_gf256Mul 2 b]
  have h2 : (2 : UInt8).toBitVec = 2#8 := rfl
  rw [h2, aesGFMul_comm]
  change Spec.AEAD.aegisXTime b.toBitVec = gf256IterBV 8 0#8 b.toBitVec 2#8
  simp only [gf256IterBV_succ, gf256IterBV_zero, Spec.AEAD.aegisXTime]
  bv_decide

#print axioms Spec.Refinement.RootCurveAEAD.aegis_xtime_refines_spec

private theorem bytesToLE128_eq_aesSubBytes (sb st : Array UInt8)
    (hlaneEq : ∀ lane : Nat, lane < 16 →
      getArr sb (lane : Int) = Spec.GoModel.StdCrypto.aesSBox (getArr st (lane : Int))) :
    bytesToLE128 sb = Spec.AEAD.aesSubBytes (bytesToLE128 st) := by
  unfold bytesToLE128 Spec.AEAD.aesSubBytes
  rcases aesGetByte_aesPackBytes
      (getArr st 0).toBitVec (getArr st 1).toBitVec (getArr st 2).toBitVec (getArr st 3).toBitVec
      (getArr st 4).toBitVec (getArr st 5).toBitVec (getArr st 6).toBitVec (getArr st 7).toBitVec
      (getArr st 8).toBitVec (getArr st 9).toBitVec (getArr st 10).toBitVec (getArr st 11).toBitVec
      (getArr st 12).toBitVec (getArr st 13).toBitVec (getArr st 14).toBitVec (getArr st 15).toBitVec
    with ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
  simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1 : Int) = ((1 : Nat) : Int) from rfl,
    show (2 : Int) = ((2 : Nat) : Int) from rfl, show (3 : Int) = ((3 : Nat) : Int) from rfl,
    show (4 : Int) = ((4 : Nat) : Int) from rfl, show (5 : Int) = ((5 : Nat) : Int) from rfl,
    show (6 : Int) = ((6 : Nat) : Int) from rfl, show (7 : Int) = ((7 : Nat) : Int) from rfl,
    show (8 : Int) = ((8 : Nat) : Int) from rfl, show (9 : Int) = ((9 : Nat) : Int) from rfl,
    show (10 : Int) = ((10 : Nat) : Int) from rfl, show (11 : Int) = ((11 : Nat) : Int) from rfl,
    show (12 : Int) = ((12 : Nat) : Int) from rfl, show (13 : Int) = ((13 : Nat) : Int) from rfl,
    show (14 : Int) = ((14 : Nat) : Int) from rfl, show (15 : Int) = ((15 : Nat) : Int) from rfl]
  rw [hlaneEq 0 (by omega), hlaneEq 1 (by omega), hlaneEq 2 (by omega), hlaneEq 3 (by omega),
      hlaneEq 4 (by omega), hlaneEq 5 (by omega), hlaneEq 6 (by omega), hlaneEq 7 (by omega),
      hlaneEq 8 (by omega), hlaneEq 9 (by omega), hlaneEq 10 (by omega), hlaneEq 11 (by omega),
      hlaneEq 12 (by omega), hlaneEq 13 (by omega), hlaneEq 14 (by omega), hlaneEq 15 (by omega)]
  simp only [aesSBoxByte_eq_stdCrypto_all]

-- Theorem 1.2: Full universal 16-byte equivalence of Go's bitsliced Boyar-Peralta S-box
-- against FIPS 197 StdCrypto.aesSubBytes AND independent Spec.AEAD.aesSubBytes.
theorem aegis_aesSBoxBitsliced_refines_fips197 (st : Array UInt8) :
    Spec.GoModel.AEGIS256.aesSBoxBitsliced st = Spec.GoModel.StdCrypto.aesSubBytes st ∧
      bytesToLE128 (Spec.GoModel.AEGIS256.aesSBoxBitsliced st) =
        Spec.AEAD.aesSubBytes (bytesToLE128 st) := by
  let planes := Spec.GoModel.AEGIS256.sboxBottomLinear
    (Spec.GoModel.AEGIS256.sboxMiddleNonlinear
      (Spec.GoModel.AEGIS256.sboxTopLinear (Spec.GoModel.AEGIS256.sboxPack st)))
  have hlaneEq : ∀ lane : Nat, lane < 16 →
      getArr (Spec.GoModel.AEGIS256.aesSBoxBitsliced st) (lane : Int) =
        Spec.GoModel.StdCrypto.aesSBox (getArr st (lane : Int)) := by
    intro lane hlane
    unfold Spec.GoModel.AEGIS256.aesSBoxBitsliced Spec.GoModel.AEGIS256.sboxUnpack
    have hunp := (sboxUnpack_loop_inv planes 16 (Nat.le_refl 16)).2 lane hlane
    change getArr (forRange 0 ((16 : Nat) : Int) (mkArr 16 0) (sboxUnpackBody planes)) (lane : Int) = _
    rw [hunp]
    rcases sboxBottomLinear_lane_proj
      (Spec.GoModel.AEGIS256.sboxMiddleNonlinear
        (Spec.GoModel.AEGIS256.sboxTopLinear (Spec.GoModel.AEGIS256.sboxPack st))) lane hlane with
      ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    rw [c0, c1, c2, c3, c4, c5, c6, c7, sboxMiddleNonlinear_lane_proj, sboxTopLinear_lane_proj]
    have hp0 : (getArr (Spec.GoModel.AEGIS256.sboxPack st) 0).toBitVec.getLsbD lane = (getArr st (lane : Int)).toBitVec.getLsbD 7 := sboxPack_lane_bit st 0 lane (by omega) hlane
    have hp1 : (getArr (Spec.GoModel.AEGIS256.sboxPack st) 1).toBitVec.getLsbD lane = (getArr st (lane : Int)).toBitVec.getLsbD 6 := sboxPack_lane_bit st 1 lane (by omega) hlane
    have hp2 : (getArr (Spec.GoModel.AEGIS256.sboxPack st) 2).toBitVec.getLsbD lane = (getArr st (lane : Int)).toBitVec.getLsbD 5 := sboxPack_lane_bit st 2 lane (by omega) hlane
    have hp3 : (getArr (Spec.GoModel.AEGIS256.sboxPack st) 3).toBitVec.getLsbD lane = (getArr st (lane : Int)).toBitVec.getLsbD 4 := sboxPack_lane_bit st 3 lane (by omega) hlane
    have hp4 : (getArr (Spec.GoModel.AEGIS256.sboxPack st) 4).toBitVec.getLsbD lane = (getArr st (lane : Int)).toBitVec.getLsbD 3 := sboxPack_lane_bit st 4 lane (by omega) hlane
    have hp5 : (getArr (Spec.GoModel.AEGIS256.sboxPack st) 5).toBitVec.getLsbD lane = (getArr st (lane : Int)).toBitVec.getLsbD 2 := sboxPack_lane_bit st 5 lane (by omega) hlane
    have hp6 : (getArr (Spec.GoModel.AEGIS256.sboxPack st) 6).toBitVec.getLsbD lane = (getArr st (lane : Int)).toBitVec.getLsbD 1 := sboxPack_lane_bit st 6 lane (by omega) hlane
    have hp7 : (getArr (Spec.GoModel.AEGIS256.sboxPack st) 7).toBitVec.getLsbD lane = (getArr st (lane : Int)).toBitVec.getLsbD 0 := sboxPack_lane_bit st 7 lane (by omega) hlane
    rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
    exact bpSBoxByte_eq_stdCrypto_all (getArr st (lane : Int))
  have hsz : (Spec.GoModel.AEGIS256.aesSBoxBitsliced st).size = 16 :=
    (sboxUnpack_loop_inv planes 16 (Nat.le_refl 16)).1
  have hStd : Spec.GoModel.AEGIS256.aesSBoxBitsliced st = Spec.GoModel.StdCrypto.aesSubBytes st := by
    rcases array16_getD
        (Spec.GoModel.StdCrypto.aesSBox (st.getD 0 0)) (Spec.GoModel.StdCrypto.aesSBox (st.getD 1 0))
        (Spec.GoModel.StdCrypto.aesSBox (st.getD 2 0)) (Spec.GoModel.StdCrypto.aesSBox (st.getD 3 0))
        (Spec.GoModel.StdCrypto.aesSBox (st.getD 4 0)) (Spec.GoModel.StdCrypto.aesSBox (st.getD 5 0))
        (Spec.GoModel.StdCrypto.aesSBox (st.getD 6 0)) (Spec.GoModel.StdCrypto.aesSBox (st.getD 7 0))
        (Spec.GoModel.StdCrypto.aesSBox (st.getD 8 0)) (Spec.GoModel.StdCrypto.aesSBox (st.getD 9 0))
        (Spec.GoModel.StdCrypto.aesSBox (st.getD 10 0)) (Spec.GoModel.StdCrypto.aesSBox (st.getD 11 0))
        (Spec.GoModel.StdCrypto.aesSBox (st.getD 12 0)) (Spec.GoModel.StdCrypto.aesSBox (st.getD 13 0))
        (Spec.GoModel.StdCrypto.aesSBox (st.getD 14 0)) (Spec.GoModel.StdCrypto.aesSBox (st.getD 15 0)) 0
      with ⟨rsz, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩
    apply array_ext_getArr
    · rw [hsz]; exact rsz.symm
    · intro k hk
      rw [hsz] at hk
      rw [hlaneEq k hk]
      unfold Spec.GoModel.StdCrypto.aesSubBytes
      rw [getArr_ofNat, getArr_ofNat]
      match k with
      | 0 => exact g0.symm | 1 => exact g1.symm | 2 => exact g2.symm | 3 => exact g3.symm
      | 4 => exact g4.symm | 5 => exact g5.symm | 6 => exact g6.symm | 7 => exact g7.symm
      | 8 => exact g8.symm | 9 => exact g9.symm | 10 => exact g10.symm | 11 => exact g11.symm
      | 12 => exact g12.symm | 13 => exact g13.symm | 14 => exact g14.symm | 15 => exact g15.symm
      | _ + 16 => omega
  exact ⟨hStd, bytesToLE128_eq_aesSubBytes _ st hlaneEq⟩

#print axioms Spec.Refinement.RootCurveAEAD.aegis_aesSBoxBitsliced_refines_fips197

private theorem aesShiftRows_setArr_eq (s : Array UInt8) :
    let sr := mkArr 16 (0 : UInt8)
    let sr := setArr sr 0 (getArr s 0); let sr := setArr sr 1 (getArr s 5)
    let sr := setArr sr 2 (getArr s 10); let sr := setArr sr 3 (getArr s 15)
    let sr := setArr sr 4 (getArr s 4); let sr := setArr sr 5 (getArr s 9)
    let sr := setArr sr 6 (getArr s 14); let sr := setArr sr 7 (getArr s 3)
    let sr := setArr sr 8 (getArr s 8); let sr := setArr sr 9 (getArr s 13)
    let sr := setArr sr 10 (getArr s 2); let sr := setArr sr 11 (getArr s 7)
    let sr := setArr sr 12 (getArr s 12); let sr := setArr sr 13 (getArr s 1)
    let sr := setArr sr 14 (getArr s 6); let sr := setArr sr 15 (getArr s 11)
    sr = Spec.GoModel.StdCrypto.aesShiftRows s := by
  dsimp only
  unfold Spec.GoModel.StdCrypto.aesShiftRows
  rcases setArr16_get (mkArr 16 (0 : UInt8)) (size_mkArr 16 0)
      (getArr s 0) (getArr s 5) (getArr s 10) (getArr s 15)
      (getArr s 4) (getArr s 9) (getArr s 14) (getArr s 3)
      (getArr s 8) (getArr s 13) (getArr s 2) (getArr s 7)
      (getArr s 12) (getArr s 1) (getArr s 6) (getArr s 11)
    with ⟨lsz, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩
  rcases array16_getD
      (s.getD 0 0) (s.getD 5 0) (s.getD 10 0) (s.getD 15 0)
      (s.getD 4 0) (s.getD 9 0) (s.getD 14 0) (s.getD 3 0)
      (s.getD 8 0) (s.getD 13 0) (s.getD 2 0) (s.getD 7 0)
      (s.getD 12 0) (s.getD 1 0) (s.getD 6 0) (s.getD 11 0) 0
    with ⟨rsz, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  generalize hL : (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr
    (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr (mkArr 16 (0 : UInt8))
      0 (getArr s 0)) 1 (getArr s 5)) 2 (getArr s 10)) 3 (getArr s 15))
      4 (getArr s 4)) 5 (getArr s 9)) 6 (getArr s 14)) 7 (getArr s 3))
      8 (getArr s 8)) 9 (getArr s 13)) 10 (getArr s 2)) 11 (getArr s 7))
      12 (getArr s 12)) 13 (getArr s 1)) 14 (getArr s 6)) 15 (getArr s 11)) = lhs
  rw [hL] at lsz l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15
  generalize hR : #[s.getD 0 0, s.getD 5 0, s.getD 10 0, s.getD 15 0,
    s.getD 4 0, s.getD 9 0, s.getD 14 0, s.getD 3 0,
    s.getD 8 0, s.getD 13 0, s.getD 2 0, s.getD 7 0,
    s.getD 12 0, s.getD 1 0, s.getD 6 0, s.getD 11 0] = rhs
  rw [hR] at rsz r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
  apply array_ext_getArr
  · rw [lsz, rsz]
  · intro k hk
    rw [lsz] at hk
    rw [getArr_ofNat]
    match k with
    | 0 => exact (l0.trans r0.symm)
    | 1 => exact (l1.trans r1.symm)
    | 2 => exact (l2.trans r2.symm)
    | 3 => exact (l3.trans r3.symm)
    | 4 => exact (l4.trans r4.symm)
    | 5 => exact (l5.trans r5.symm)
    | 6 => exact (l6.trans r6.symm)
    | 7 => exact (l7.trans r7.symm)
    | 8 => exact (l8.trans r8.symm)
    | 9 => exact (l9.trans r9.symm)
    | 10 => exact (l10.trans r10.symm)
    | 11 => exact (l11.trans r11.symm)
    | 12 => exact (l12.trans r12.symm)
    | 13 => exact (l13.trans r13.symm)
    | 14 => exact (l14.trans r14.symm)
    | 15 => exact (l15.trans r15.symm)
    | _ + 16 => omega

private theorem aegis_xtime_eq_stdCrypto (u : UInt8) :
    Spec.GoModel.AEGIS256.xtime u =
      UInt8.ofNat (let d := (u.toNat * 2) % 256; if u.toNat ≥ 128 then Nat.xor d 0x1b else d) := by
  apply UInt8.toBitVec_inj.mp
  rw [(aegis_xtime_refines_spec u).1, stdCrypto_aesXTime_bv]

private theorem aesMixCol_loop_eq (sr rk : Array UInt8) :
    let out := forRange (0 : Int) (4 : Int) (mkArr 16 (0 : UInt8)) (fun (c : Int) out =>
      let i : Int := c * 4
      let a0 := getArr sr i; let a1 := getArr sr (i + 1)
      let a2 := getArr sr (i + 2); let a3 := getArr sr (i + 3)
      let t := a0 ^^^ a1 ^^^ a2 ^^^ a3
      let out := setArr out i (a0 ^^^ t ^^^ Spec.GoModel.AEGIS256.xtime (a0 ^^^ a1) ^^^ getArr rk i)
      let out := setArr out (i + 1) (a1 ^^^ t ^^^ Spec.GoModel.AEGIS256.xtime (a1 ^^^ a2) ^^^ getArr rk (i + 1))
      let out := setArr out (i + 2) (a2 ^^^ t ^^^ Spec.GoModel.AEGIS256.xtime (a2 ^^^ a3) ^^^ getArr rk (i + 2))
      setArr out (i + 3) (a3 ^^^ t ^^^ Spec.GoModel.AEGIS256.xtime (a3 ^^^ a0) ^^^ getArr rk (i + 3)))
    out = Spec.GoModel.StdCrypto.aesAddRoundKey (Spec.GoModel.StdCrypto.aesMixColumns sr) rk := by
  rw [forRange_step 0 4 _ _ (by omega), show (0 : Int) + 1 = 1 from rfl,
      forRange_step 1 4 _ _ (by omega), show (1 : Int) + 1 = 2 from rfl,
      forRange_step 2 4 _ _ (by omega), show (2 : Int) + 1 = 3 from rfl,
      forRange_step 3 4 _ _ (by omega), show (3 : Int) + 1 = 4 from rfl,
      forRange_empty 4 4 _ _ (by omega)]
  dsimp only
  simp only [show (0 : Int) * 4 = 0 from rfl, show (0 : Int) + 1 = 1 from rfl,
    show (0 : Int) + 2 = 2 from rfl, show (0 : Int) + 3 = 3 from rfl,
    show (1 : Int) * 4 = 4 from rfl, show (4 : Int) + 1 = 5 from rfl,
    show (4 : Int) + 2 = 6 from rfl, show (4 : Int) + 3 = 7 from rfl,
    show (2 : Int) * 4 = 8 from rfl, show (8 : Int) + 1 = 9 from rfl,
    show (8 : Int) + 2 = 10 from rfl, show (8 : Int) + 3 = 11 from rfl,
    show (3 : Int) * 4 = 12 from rfl, show (12 : Int) + 1 = 13 from rfl,
    show (12 : Int) + 2 = 14 from rfl, show (12 : Int) + 3 = 15 from rfl]
  rcases setArr16_get (mkArr 16 (0 : UInt8)) (size_mkArr 16 0)
      (getArr sr 0 ^^^ (getArr sr 0 ^^^ getArr sr 1 ^^^ getArr sr 2 ^^^ getArr sr 3) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 0 ^^^ getArr sr 1) ^^^ getArr rk 0)
      (getArr sr 1 ^^^ (getArr sr 0 ^^^ getArr sr 1 ^^^ getArr sr 2 ^^^ getArr sr 3) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 1 ^^^ getArr sr 2) ^^^ getArr rk 1)
      (getArr sr 2 ^^^ (getArr sr 0 ^^^ getArr sr 1 ^^^ getArr sr 2 ^^^ getArr sr 3) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 2 ^^^ getArr sr 3) ^^^ getArr rk 2)
      (getArr sr 3 ^^^ (getArr sr 0 ^^^ getArr sr 1 ^^^ getArr sr 2 ^^^ getArr sr 3) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 3 ^^^ getArr sr 0) ^^^ getArr rk 3)
      (getArr sr 4 ^^^ (getArr sr 4 ^^^ getArr sr 5 ^^^ getArr sr 6 ^^^ getArr sr 7) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 4 ^^^ getArr sr 5) ^^^ getArr rk 4)
      (getArr sr 5 ^^^ (getArr sr 4 ^^^ getArr sr 5 ^^^ getArr sr 6 ^^^ getArr sr 7) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 5 ^^^ getArr sr 6) ^^^ getArr rk 5)
      (getArr sr 6 ^^^ (getArr sr 4 ^^^ getArr sr 5 ^^^ getArr sr 6 ^^^ getArr sr 7) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 6 ^^^ getArr sr 7) ^^^ getArr rk 6)
      (getArr sr 7 ^^^ (getArr sr 4 ^^^ getArr sr 5 ^^^ getArr sr 6 ^^^ getArr sr 7) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 7 ^^^ getArr sr 4) ^^^ getArr rk 7)
      (getArr sr 8 ^^^ (getArr sr 8 ^^^ getArr sr 9 ^^^ getArr sr 10 ^^^ getArr sr 11) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 8 ^^^ getArr sr 9) ^^^ getArr rk 8)
      (getArr sr 9 ^^^ (getArr sr 8 ^^^ getArr sr 9 ^^^ getArr sr 10 ^^^ getArr sr 11) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 9 ^^^ getArr sr 10) ^^^ getArr rk 9)
      (getArr sr 10 ^^^ (getArr sr 8 ^^^ getArr sr 9 ^^^ getArr sr 10 ^^^ getArr sr 11) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 10 ^^^ getArr sr 11) ^^^ getArr rk 10)
      (getArr sr 11 ^^^ (getArr sr 8 ^^^ getArr sr 9 ^^^ getArr sr 10 ^^^ getArr sr 11) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 11 ^^^ getArr sr 8) ^^^ getArr rk 11)
      (getArr sr 12 ^^^ (getArr sr 12 ^^^ getArr sr 13 ^^^ getArr sr 14 ^^^ getArr sr 15) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 12 ^^^ getArr sr 13) ^^^ getArr rk 12)
      (getArr sr 13 ^^^ (getArr sr 12 ^^^ getArr sr 13 ^^^ getArr sr 14 ^^^ getArr sr 15) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 13 ^^^ getArr sr 14) ^^^ getArr rk 13)
      (getArr sr 14 ^^^ (getArr sr 12 ^^^ getArr sr 13 ^^^ getArr sr 14 ^^^ getArr sr 15) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 14 ^^^ getArr sr 15) ^^^ getArr rk 14)
      (getArr sr 15 ^^^ (getArr sr 12 ^^^ getArr sr 13 ^^^ getArr sr 14 ^^^ getArr sr 15) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 15 ^^^ getArr sr 12) ^^^ getArr rk 15)
    with ⟨lsz, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩
  generalize hL : (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr
      (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr (mkArr 16 (0 : UInt8))
      0 (getArr sr 0 ^^^ (getArr sr 0 ^^^ getArr sr 1 ^^^ getArr sr 2 ^^^ getArr sr 3) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 0 ^^^ getArr sr 1) ^^^ getArr rk 0))
      1 (getArr sr 1 ^^^ (getArr sr 0 ^^^ getArr sr 1 ^^^ getArr sr 2 ^^^ getArr sr 3) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 1 ^^^ getArr sr 2) ^^^ getArr rk 1))
      2 (getArr sr 2 ^^^ (getArr sr 0 ^^^ getArr sr 1 ^^^ getArr sr 2 ^^^ getArr sr 3) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 2 ^^^ getArr sr 3) ^^^ getArr rk 2))
      3 (getArr sr 3 ^^^ (getArr sr 0 ^^^ getArr sr 1 ^^^ getArr sr 2 ^^^ getArr sr 3) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 3 ^^^ getArr sr 0) ^^^ getArr rk 3))
      4 (getArr sr 4 ^^^ (getArr sr 4 ^^^ getArr sr 5 ^^^ getArr sr 6 ^^^ getArr sr 7) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 4 ^^^ getArr sr 5) ^^^ getArr rk 4))
      5 (getArr sr 5 ^^^ (getArr sr 4 ^^^ getArr sr 5 ^^^ getArr sr 6 ^^^ getArr sr 7) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 5 ^^^ getArr sr 6) ^^^ getArr rk 5))
      6 (getArr sr 6 ^^^ (getArr sr 4 ^^^ getArr sr 5 ^^^ getArr sr 6 ^^^ getArr sr 7) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 6 ^^^ getArr sr 7) ^^^ getArr rk 6))
      7 (getArr sr 7 ^^^ (getArr sr 4 ^^^ getArr sr 5 ^^^ getArr sr 6 ^^^ getArr sr 7) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 7 ^^^ getArr sr 4) ^^^ getArr rk 7))
      8 (getArr sr 8 ^^^ (getArr sr 8 ^^^ getArr sr 9 ^^^ getArr sr 10 ^^^ getArr sr 11) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 8 ^^^ getArr sr 9) ^^^ getArr rk 8))
      9 (getArr sr 9 ^^^ (getArr sr 8 ^^^ getArr sr 9 ^^^ getArr sr 10 ^^^ getArr sr 11) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 9 ^^^ getArr sr 10) ^^^ getArr rk 9))
      10 (getArr sr 10 ^^^ (getArr sr 8 ^^^ getArr sr 9 ^^^ getArr sr 10 ^^^ getArr sr 11) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 10 ^^^ getArr sr 11) ^^^ getArr rk 10))
      11 (getArr sr 11 ^^^ (getArr sr 8 ^^^ getArr sr 9 ^^^ getArr sr 10 ^^^ getArr sr 11) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 11 ^^^ getArr sr 8) ^^^ getArr rk 11))
      12 (getArr sr 12 ^^^ (getArr sr 12 ^^^ getArr sr 13 ^^^ getArr sr 14 ^^^ getArr sr 15) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 12 ^^^ getArr sr 13) ^^^ getArr rk 12))
      13 (getArr sr 13 ^^^ (getArr sr 12 ^^^ getArr sr 13 ^^^ getArr sr 14 ^^^ getArr sr 15) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 13 ^^^ getArr sr 14) ^^^ getArr rk 13))
      14 (getArr sr 14 ^^^ (getArr sr 12 ^^^ getArr sr 13 ^^^ getArr sr 14 ^^^ getArr sr 15) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 14 ^^^ getArr sr 15) ^^^ getArr rk 14))
      15 (getArr sr 15 ^^^ (getArr sr 12 ^^^ getArr sr 13 ^^^ getArr sr 14 ^^^ getArr sr 15) ^^^ Spec.GoModel.AEGIS256.xtime (getArr sr 15 ^^^ getArr sr 12) ^^^ getArr rk 15)) = lhs
  rw [hL] at lsz l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15
  let mc := Spec.GoModel.StdCrypto.aesMixColumns sr
  unfold Spec.GoModel.StdCrypto.aesAddRoundKey
  rcases array16_getD
      (mc.getD 0 0 ^^^ rk.getD 0 0) (mc.getD 1 0 ^^^ rk.getD 1 0)
      (mc.getD 2 0 ^^^ rk.getD 2 0) (mc.getD 3 0 ^^^ rk.getD 3 0)
      (mc.getD 4 0 ^^^ rk.getD 4 0) (mc.getD 5 0 ^^^ rk.getD 5 0)
      (mc.getD 6 0 ^^^ rk.getD 6 0) (mc.getD 7 0 ^^^ rk.getD 7 0)
      (mc.getD 8 0 ^^^ rk.getD 8 0) (mc.getD 9 0 ^^^ rk.getD 9 0)
      (mc.getD 10 0 ^^^ rk.getD 10 0) (mc.getD 11 0 ^^^ rk.getD 11 0)
      (mc.getD 12 0 ^^^ rk.getD 12 0) (mc.getD 13 0 ^^^ rk.getD 13 0)
      (mc.getD 14 0 ^^^ rk.getD 14 0) (mc.getD 15 0 ^^^ rk.getD 15 0) 0
    with ⟨rsz, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩
  generalize hR : #[mc.getD 0 0 ^^^ rk.getD 0 0, mc.getD 1 0 ^^^ rk.getD 1 0,
      mc.getD 2 0 ^^^ rk.getD 2 0, mc.getD 3 0 ^^^ rk.getD 3 0,
      mc.getD 4 0 ^^^ rk.getD 4 0, mc.getD 5 0 ^^^ rk.getD 5 0,
      mc.getD 6 0 ^^^ rk.getD 6 0, mc.getD 7 0 ^^^ rk.getD 7 0,
      mc.getD 8 0 ^^^ rk.getD 8 0, mc.getD 9 0 ^^^ rk.getD 9 0,
      mc.getD 10 0 ^^^ rk.getD 10 0, mc.getD 11 0 ^^^ rk.getD 11 0,
      mc.getD 12 0 ^^^ rk.getD 12 0, mc.getD 13 0 ^^^ rk.getD 13 0,
      mc.getD 14 0 ^^^ rk.getD 14 0, mc.getD 15 0 ^^^ rk.getD 15 0] = rhs
  rw [hR] at rsz r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15
  apply array_ext_getArr lhs rhs (lsz.trans rsz.symm)
  intro k hk
  rw [lsz] at hk
  rw [getArr_ofNat rhs]
  match k with
  | 0 => change getArr lhs 0 = rhs.getD 0 0; rw [l0, r0, aegis_xtime_eq_stdCrypto]; rfl
  | 1 => change getArr lhs 1 = rhs.getD 1 0; rw [l1, r1, aegis_xtime_eq_stdCrypto]; rfl
  | 2 => change getArr lhs 2 = rhs.getD 2 0; rw [l2, r2, aegis_xtime_eq_stdCrypto]; rfl
  | 3 => change getArr lhs 3 = rhs.getD 3 0; rw [l3, r3, aegis_xtime_eq_stdCrypto]; rfl
  | 4 => change getArr lhs 4 = rhs.getD 4 0; rw [l4, r4, aegis_xtime_eq_stdCrypto]; rfl
  | 5 => change getArr lhs 5 = rhs.getD 5 0; rw [l5, r5, aegis_xtime_eq_stdCrypto]; rfl
  | 6 => change getArr lhs 6 = rhs.getD 6 0; rw [l6, r6, aegis_xtime_eq_stdCrypto]; rfl
  | 7 => change getArr lhs 7 = rhs.getD 7 0; rw [l7, r7, aegis_xtime_eq_stdCrypto]; rfl
  | 8 => change getArr lhs 8 = rhs.getD 8 0; rw [l8, r8, aegis_xtime_eq_stdCrypto]; rfl
  | 9 => change getArr lhs 9 = rhs.getD 9 0; rw [l9, r9, aegis_xtime_eq_stdCrypto]; rfl
  | 10 => change getArr lhs 10 = rhs.getD 10 0; rw [l10, r10, aegis_xtime_eq_stdCrypto]; rfl
  | 11 => change getArr lhs 11 = rhs.getD 11 0; rw [l11, r11, aegis_xtime_eq_stdCrypto]; rfl
  | 12 => change getArr lhs 12 = rhs.getD 12 0; rw [l12, r12, aegis_xtime_eq_stdCrypto]; rfl
  | 13 => change getArr lhs 13 = rhs.getD 13 0; rw [l13, r13, aegis_xtime_eq_stdCrypto]; rfl
  | 14 => change getArr lhs 14 = rhs.getD 14 0; rw [l14, r14, aegis_xtime_eq_stdCrypto]; rfl
  | 15 => change getArr lhs 15 = rhs.getD 15 0; rw [l15, r15, aegis_xtime_eq_stdCrypto]; rfl
  | _ + 16 => omega

private theorem stdCrypto_aesAddRoundKey_bytesToLE128 (st rk : Array UInt8) :
    bytesToLE128 (Spec.GoModel.StdCrypto.aesAddRoundKey st rk) =
      bytesToLE128 st ^^^ bytesToLE128 rk := by
  unfold bytesToLE128 Spec.GoModel.StdCrypto.aesAddRoundKey
  rw [aesPackBytes_xor]
  rcases array16_getD
      (st.getD 0 0 ^^^ rk.getD 0 0) (st.getD 1 0 ^^^ rk.getD 1 0)
      (st.getD 2 0 ^^^ rk.getD 2 0) (st.getD 3 0 ^^^ rk.getD 3 0)
      (st.getD 4 0 ^^^ rk.getD 4 0) (st.getD 5 0 ^^^ rk.getD 5 0)
      (st.getD 6 0 ^^^ rk.getD 6 0) (st.getD 7 0 ^^^ rk.getD 7 0)
      (st.getD 8 0 ^^^ rk.getD 8 0) (st.getD 9 0 ^^^ rk.getD 9 0)
      (st.getD 10 0 ^^^ rk.getD 10 0) (st.getD 11 0 ^^^ rk.getD 11 0)
      (st.getD 12 0 ^^^ rk.getD 12 0) (st.getD 13 0 ^^^ rk.getD 13 0)
      (st.getD 14 0 ^^^ rk.getD 14 0) (st.getD 15 0 ^^^ rk.getD 15 0) 0
    with ⟨_, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩
  let arr := #[st.getD 0 0 ^^^ rk.getD 0 0, st.getD 1 0 ^^^ rk.getD 1 0,
      st.getD 2 0 ^^^ rk.getD 2 0, st.getD 3 0 ^^^ rk.getD 3 0,
      st.getD 4 0 ^^^ rk.getD 4 0, st.getD 5 0 ^^^ rk.getD 5 0,
      st.getD 6 0 ^^^ rk.getD 6 0, st.getD 7 0 ^^^ rk.getD 7 0,
      st.getD 8 0 ^^^ rk.getD 8 0, st.getD 9 0 ^^^ rk.getD 9 0,
      st.getD 10 0 ^^^ rk.getD 10 0, st.getD 11 0 ^^^ rk.getD 11 0,
      st.getD 12 0 ^^^ rk.getD 12 0, st.getD 13 0 ^^^ rk.getD 13 0,
      st.getD 14 0 ^^^ rk.getD 14 0, st.getD 15 0 ^^^ rk.getD 15 0]
  change Spec.AEAD.aesPackBytes
    (arr.getD 0 0).toBitVec (arr.getD 1 0).toBitVec (arr.getD 2 0).toBitVec (arr.getD 3 0).toBitVec
    (arr.getD 4 0).toBitVec (arr.getD 5 0).toBitVec (arr.getD 6 0).toBitVec (arr.getD 7 0).toBitVec
    (arr.getD 8 0).toBitVec (arr.getD 9 0).toBitVec (arr.getD 10 0).toBitVec (arr.getD 11 0).toBitVec
    (arr.getD 12 0).toBitVec (arr.getD 13 0).toBitVec (arr.getD 14 0).toBitVec (arr.getD 15 0).toBitVec = _
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
  simp only [UInt8.toBitVec_xor]
  rfl

private theorem stdCrypto_aesShiftRows_bytesToLE128 (st : Array UInt8) :
    bytesToLE128 (Spec.GoModel.StdCrypto.aesShiftRows st) =
      Spec.AEAD.aesShiftRows (bytesToLE128 st) := by
  unfold bytesToLE128 Spec.GoModel.StdCrypto.aesShiftRows Spec.AEAD.aesShiftRows
  rcases aesGetByte_aesPackBytes
      (getArr st 0).toBitVec (getArr st 1).toBitVec (getArr st 2).toBitVec (getArr st 3).toBitVec
      (getArr st 4).toBitVec (getArr st 5).toBitVec (getArr st 6).toBitVec (getArr st 7).toBitVec
      (getArr st 8).toBitVec (getArr st 9).toBitVec (getArr st 10).toBitVec (getArr st 11).toBitVec
      (getArr st 12).toBitVec (getArr st 13).toBitVec (getArr st 14).toBitVec (getArr st 15).toBitVec
    with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
  rfl

private theorem stdCrypto_aesMixColumns_bytesToLE128 (st : Array UInt8) :
    bytesToLE128 (Spec.GoModel.StdCrypto.aesMixColumns st) =
      Spec.AEAD.aesMixColumns (bytesToLE128 st) := by
  unfold bytesToLE128 Spec.GoModel.StdCrypto.aesMixColumns Spec.AEAD.aesMixColumns Spec.AEAD.aesMixColumn
  rcases aesGetByte_aesPackBytes
      (getArr st 0).toBitVec (getArr st 1).toBitVec (getArr st 2).toBitVec (getArr st 3).toBitVec
      (getArr st 4).toBitVec (getArr st 5).toBitVec (getArr st 6).toBitVec (getArr st 7).toBitVec
      (getArr st 8).toBitVec (getArr st 9).toBitVec (getArr st 10).toBitVec (getArr st 11).toBitVec
      (getArr st 12).toBitVec (getArr st 13).toBitVec (getArr st 14).toBitVec (getArr st 15).toBitVec
    with ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
  rw [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
  have hcol : ∀ a0 a1 a2 a3 : UInt8,
      let t := a0 ^^^ a1 ^^^ a2 ^^^ a3
      let xt := fun u : UInt8 => UInt8.ofNat (let d := (u.toNat * 2) % 256; if u.toNat ≥ 128 then Nat.xor d 0x1b else d)
      let tb := a0.toBitVec ^^^ a1.toBitVec ^^^ a2.toBitVec ^^^ a3.toBitVec
      (a0 ^^^ t ^^^ xt (a0 ^^^ a1)).toBitVec = a0.toBitVec ^^^ tb ^^^ Spec.AEAD.aegisXTime (a0.toBitVec ^^^ a1.toBitVec) ∧
      (a1 ^^^ t ^^^ xt (a1 ^^^ a2)).toBitVec = a1.toBitVec ^^^ tb ^^^ Spec.AEAD.aegisXTime (a1.toBitVec ^^^ a2.toBitVec) ∧
      (a2 ^^^ t ^^^ xt (a2 ^^^ a3)).toBitVec = a2.toBitVec ^^^ tb ^^^ Spec.AEAD.aegisXTime (a2.toBitVec ^^^ a3.toBitVec) ∧
      (a3 ^^^ t ^^^ xt (a3 ^^^ a0)).toBitVec = a3.toBitVec ^^^ tb ^^^ Spec.AEAD.aegisXTime (a3.toBitVec ^^^ a0.toBitVec) := by
    intro a0 a1 a2 a3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [UInt8.toBitVec_xor, stdCrypto_aesXTime_bv]
  rcases hcol (st.getD 0 0) (st.getD 1 0) (st.getD 2 0) (st.getD 3 0) with ⟨c00, c01, c02, c03⟩
  rcases hcol (st.getD 4 0) (st.getD 5 0) (st.getD 6 0) (st.getD 7 0) with ⟨c10, c11, c12, c13⟩
  rcases hcol (st.getD 8 0) (st.getD 9 0) (st.getD 10 0) (st.getD 11 0) with ⟨c20, c21, c22, c23⟩
  rcases hcol (st.getD 12 0) (st.getD 13 0) (st.getD 14 0) (st.getD 15 0) with ⟨c30, c31, c32, c33⟩
  let v0 := st.getD 0 0 ^^^ (st.getD 0 0 ^^^ st.getD 1 0 ^^^ st.getD 2 0 ^^^ st.getD 3 0) ^^^
      UInt8.ofNat (let d := ((st.getD 0 0 ^^^ st.getD 1 0).toNat * 2) % 256; if (st.getD 0 0 ^^^ st.getD 1 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v1 := st.getD 1 0 ^^^ (st.getD 0 0 ^^^ st.getD 1 0 ^^^ st.getD 2 0 ^^^ st.getD 3 0) ^^^
      UInt8.ofNat (let d := ((st.getD 1 0 ^^^ st.getD 2 0).toNat * 2) % 256; if (st.getD 1 0 ^^^ st.getD 2 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v2 := st.getD 2 0 ^^^ (st.getD 0 0 ^^^ st.getD 1 0 ^^^ st.getD 2 0 ^^^ st.getD 3 0) ^^^
      UInt8.ofNat (let d := ((st.getD 2 0 ^^^ st.getD 3 0).toNat * 2) % 256; if (st.getD 2 0 ^^^ st.getD 3 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v3 := st.getD 3 0 ^^^ (st.getD 0 0 ^^^ st.getD 1 0 ^^^ st.getD 2 0 ^^^ st.getD 3 0) ^^^
      UInt8.ofNat (let d := ((st.getD 3 0 ^^^ st.getD 0 0).toNat * 2) % 256; if (st.getD 3 0 ^^^ st.getD 0 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v4 := st.getD 4 0 ^^^ (st.getD 4 0 ^^^ st.getD 5 0 ^^^ st.getD 6 0 ^^^ st.getD 7 0) ^^^
      UInt8.ofNat (let d := ((st.getD 4 0 ^^^ st.getD 5 0).toNat * 2) % 256; if (st.getD 4 0 ^^^ st.getD 5 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v5 := st.getD 5 0 ^^^ (st.getD 4 0 ^^^ st.getD 5 0 ^^^ st.getD 6 0 ^^^ st.getD 7 0) ^^^
      UInt8.ofNat (let d := ((st.getD 5 0 ^^^ st.getD 6 0).toNat * 2) % 256; if (st.getD 5 0 ^^^ st.getD 6 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v6 := st.getD 6 0 ^^^ (st.getD 4 0 ^^^ st.getD 5 0 ^^^ st.getD 6 0 ^^^ st.getD 7 0) ^^^
      UInt8.ofNat (let d := ((st.getD 6 0 ^^^ st.getD 7 0).toNat * 2) % 256; if (st.getD 6 0 ^^^ st.getD 7 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v7 := st.getD 7 0 ^^^ (st.getD 4 0 ^^^ st.getD 5 0 ^^^ st.getD 6 0 ^^^ st.getD 7 0) ^^^
      UInt8.ofNat (let d := ((st.getD 7 0 ^^^ st.getD 4 0).toNat * 2) % 256; if (st.getD 7 0 ^^^ st.getD 4 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v8 := st.getD 8 0 ^^^ (st.getD 8 0 ^^^ st.getD 9 0 ^^^ st.getD 10 0 ^^^ st.getD 11 0) ^^^
      UInt8.ofNat (let d := ((st.getD 8 0 ^^^ st.getD 9 0).toNat * 2) % 256; if (st.getD 8 0 ^^^ st.getD 9 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v9 := st.getD 9 0 ^^^ (st.getD 8 0 ^^^ st.getD 9 0 ^^^ st.getD 10 0 ^^^ st.getD 11 0) ^^^
      UInt8.ofNat (let d := ((st.getD 9 0 ^^^ st.getD 10 0).toNat * 2) % 256; if (st.getD 9 0 ^^^ st.getD 10 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v10 := st.getD 10 0 ^^^ (st.getD 8 0 ^^^ st.getD 9 0 ^^^ st.getD 10 0 ^^^ st.getD 11 0) ^^^
      UInt8.ofNat (let d := ((st.getD 10 0 ^^^ st.getD 11 0).toNat * 2) % 256; if (st.getD 10 0 ^^^ st.getD 11 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v11 := st.getD 11 0 ^^^ (st.getD 8 0 ^^^ st.getD 9 0 ^^^ st.getD 10 0 ^^^ st.getD 11 0) ^^^
      UInt8.ofNat (let d := ((st.getD 11 0 ^^^ st.getD 8 0).toNat * 2) % 256; if (st.getD 11 0 ^^^ st.getD 8 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v12 := st.getD 12 0 ^^^ (st.getD 12 0 ^^^ st.getD 13 0 ^^^ st.getD 14 0 ^^^ st.getD 15 0) ^^^
      UInt8.ofNat (let d := ((st.getD 12 0 ^^^ st.getD 13 0).toNat * 2) % 256; if (st.getD 12 0 ^^^ st.getD 13 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v13 := st.getD 13 0 ^^^ (st.getD 12 0 ^^^ st.getD 13 0 ^^^ st.getD 14 0 ^^^ st.getD 15 0) ^^^
      UInt8.ofNat (let d := ((st.getD 13 0 ^^^ st.getD 14 0).toNat * 2) % 256; if (st.getD 13 0 ^^^ st.getD 14 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v14 := st.getD 14 0 ^^^ (st.getD 12 0 ^^^ st.getD 13 0 ^^^ st.getD 14 0 ^^^ st.getD 15 0) ^^^
      UInt8.ofNat (let d := ((st.getD 14 0 ^^^ st.getD 15 0).toNat * 2) % 256; if (st.getD 14 0 ^^^ st.getD 15 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  let v15 := st.getD 15 0 ^^^ (st.getD 12 0 ^^^ st.getD 13 0 ^^^ st.getD 14 0 ^^^ st.getD 15 0) ^^^
      UInt8.ofNat (let d := ((st.getD 15 0 ^^^ st.getD 12 0).toNat * 2) % 256; if (st.getD 15 0 ^^^ st.getD 12 0).toNat ≥ 128 then Nat.xor d 0x1b else d)
  rcases array16_getD v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 0
    with ⟨_, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15⟩
  let arr := #[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
  change Spec.AEAD.aesPackBytes
    (arr.getD 0 0).toBitVec (arr.getD 1 0).toBitVec (arr.getD 2 0).toBitVec (arr.getD 3 0).toBitVec
    (arr.getD 4 0).toBitVec (arr.getD 5 0).toBitVec (arr.getD 6 0).toBitVec (arr.getD 7 0).toBitVec
    (arr.getD 8 0).toBitVec (arr.getD 9 0).toBitVec (arr.getD 10 0).toBitVec (arr.getD 11 0).toBitVec
    (arr.getD 12 0).toBitVec (arr.getD 13 0).toBitVec (arr.getD 14 0).toBitVec (arr.getD 15 0).toBitVec = _
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
  dsimp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
  rw [c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33]
  rfl

private theorem stdCrypto_postSubBytes_bytesToLE128 (sub rk : Array UInt8) :
    bytesToLE128
        (Spec.GoModel.StdCrypto.aesAddRoundKey
          (Spec.GoModel.StdCrypto.aesMixColumns (Spec.GoModel.StdCrypto.aesShiftRows sub)) rk) =
      Spec.AEAD.aesMixColumns (Spec.AEAD.aesShiftRows (bytesToLE128 sub)) ^^^ bytesToLE128 rk := by
  rw [stdCrypto_aesAddRoundKey_bytesToLE128, stdCrypto_aesMixColumns_bytesToLE128,
      stdCrypto_aesShiftRows_bytesToLE128]

-- Theorem 1.3: Full-state equivalence of AEGIS256.aesRoundBitslice against BOTH
-- FIPS 197 StdCrypto.aesRound AND independent Spec.AEAD.aesRoundConcrete
-- universally across ALL arbitrary 16-byte states and round keys.
theorem aegis_aesRoundBitslice_refines_fips197 (st rk : Array UInt8) :
    Spec.GoModel.AEGIS256.aesRoundBitslice st rk = Spec.GoModel.StdCrypto.aesRound st rk ∧
      bytesToLE128 (Spec.GoModel.AEGIS256.aesRoundBitslice st rk) =
        Spec.AEAD.aesRoundConcrete (bytesToLE128 st) (bytesToLE128 rk) := by
  have hSub := aegis_aesSBoxBitsliced_refines_fips197 st
  have hStd : Spec.GoModel.AEGIS256.aesRoundBitslice st rk = Spec.GoModel.StdCrypto.aesRound st rk := by
    unfold Spec.GoModel.AEGIS256.aesRoundBitslice Spec.GoModel.StdCrypto.aesRound
    rw [hSub.1]
    change (forRange 0 4 (mkArr 16 0) _) = _
    rw [aesShiftRows_setArr_eq (Spec.GoModel.StdCrypto.aesSubBytes st)]
    exact aesMixCol_loop_eq (Spec.GoModel.StdCrypto.aesShiftRows (Spec.GoModel.StdCrypto.aesSubBytes st)) rk
  refine ⟨hStd, ?_⟩
  rw [hStd]
  unfold Spec.GoModel.StdCrypto.aesRound Spec.AEAD.aesRoundConcrete Spec.AEAD.aesRoundUF Spec.AEAD.aesCoreConcrete
  rw [stdCrypto_postSubBytes_bytesToLE128 (Spec.GoModel.StdCrypto.aesSubBytes st) rk, ← hSub.1, hSub.2]

#print axioms Spec.Refinement.RootCurveAEAD.aegis_aesRoundBitslice_refines_fips197

private theorem aegis_xor16_bytesToLE128 (a b : Array UInt8) :
    bytesToLE128 (Spec.GoModel.AEGIS256.xor16 a b) = bytesToLE128 a ^^^ bytesToLE128 b := by
  have hget : ∀ k : Nat, k < 16 →
      getArr (Spec.GoModel.AEGIS256.xor16 a b) (k : Int) =
        getArr a (k : Int) ^^^ getArr b (k : Int) := by
    intro k hk
    have hinv : ∀ n : Nat, n ≤ 16 →
        let out := forRange 0 (n : Int) (mkArr 16 (0 : UInt8))
          (fun i out => setArr out i (getArr a i ^^^ getArr b i))
        out.size = 16 ∧ ∀ j : Nat, j < n →
          getArr out (j : Int) = getArr a (j : Int) ^^^ getArr b (j : Int) := by
      intro n hn
      induction n with
      | zero =>
        dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
        exact ⟨size_mkArr 16 0, fun j hj => by omega⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨hsz, hi⟩
        dsimp only
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
            forRange_succ 0 (m : Int) _ _ (by omega)]
        refine ⟨by rw [size_setArr]; exact hsz, fun j hj => ?_⟩
        by_cases hjm : j < m
        · rw [getArr_setArr_ne _ (m : Int) (j : Int) _ (by omega)]
          exact hi j hjm
        · have heq : j = m := by omega
          subst heq
          rw [getArr_setArr_same _ (j : Int) _ (by omega) (by omega)]
    exact (hinv 16 (Nat.le_refl 16)).2 k hk
  unfold bytesToLE128
  rw [aesPackBytes_xor]
  simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1 : Int) = ((1 : Nat) : Int) from rfl,
    show (2 : Int) = ((2 : Nat) : Int) from rfl, show (3 : Int) = ((3 : Nat) : Int) from rfl,
    show (4 : Int) = ((4 : Nat) : Int) from rfl, show (5 : Int) = ((5 : Nat) : Int) from rfl,
    show (6 : Int) = ((6 : Nat) : Int) from rfl, show (7 : Int) = ((7 : Nat) : Int) from rfl,
    show (8 : Int) = ((8 : Nat) : Int) from rfl, show (9 : Int) = ((9 : Nat) : Int) from rfl,
    show (10 : Int) = ((10 : Nat) : Int) from rfl, show (11 : Int) = ((11 : Nat) : Int) from rfl,
    show (12 : Int) = ((12 : Nat) : Int) from rfl, show (13 : Int) = ((13 : Nat) : Int) from rfl,
    show (14 : Int) = ((14 : Nat) : Int) from rfl, show (15 : Int) = ((15 : Nat) : Int) from rfl]
  rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
      hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
      hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hget 15 (by omega)]
  simp only [UInt8.toBitVec_xor]

private theorem aegis_and16_bytesToLE128 (a b : Array UInt8) :
    bytesToLE128 (Spec.GoModel.AEGIS256.and16 a b) = bytesToLE128 a &&& bytesToLE128 b := by
  have hget : ∀ k : Nat, k < 16 →
      getArr (Spec.GoModel.AEGIS256.and16 a b) (k : Int) =
        getArr a (k : Int) &&& getArr b (k : Int) := by
    intro k hk
    have hinv : ∀ n : Nat, n ≤ 16 →
        let out := forRange 0 (n : Int) (mkArr 16 (0 : UInt8))
          (fun i out => setArr out i (getArr a i &&& getArr b i))
        out.size = 16 ∧ ∀ j : Nat, j < n →
          getArr out (j : Int) = getArr a (j : Int) &&& getArr b (j : Int) := by
      intro n hn
      induction n with
      | zero =>
        dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
        exact ⟨size_mkArr 16 0, fun j hj => by omega⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨hsz, hi⟩
        dsimp only
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
            forRange_succ 0 (m : Int) _ _ (by omega)]
        refine ⟨by rw [size_setArr]; exact hsz, fun j hj => ?_⟩
        by_cases hjm : j < m
        · rw [getArr_setArr_ne _ (m : Int) (j : Int) _ (by omega)]
          exact hi j hjm
        · have heq : j = m := by omega
          subst heq
          rw [getArr_setArr_same _ (j : Int) _ (by omega) (by omega)]
    exact (hinv 16 (Nat.le_refl 16)).2 k hk
  unfold bytesToLE128
  rw [aesPackBytes_and]
  simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1 : Int) = ((1 : Nat) : Int) from rfl,
    show (2 : Int) = ((2 : Nat) : Int) from rfl, show (3 : Int) = ((3 : Nat) : Int) from rfl,
    show (4 : Int) = ((4 : Nat) : Int) from rfl, show (5 : Int) = ((5 : Nat) : Int) from rfl,
    show (6 : Int) = ((6 : Nat) : Int) from rfl, show (7 : Int) = ((7 : Nat) : Int) from rfl,
    show (8 : Int) = ((8 : Nat) : Int) from rfl, show (9 : Int) = ((9 : Nat) : Int) from rfl,
    show (10 : Int) = ((10 : Nat) : Int) from rfl, show (11 : Int) = ((11 : Nat) : Int) from rfl,
    show (12 : Int) = ((12 : Nat) : Int) from rfl, show (13 : Int) = ((13 : Nat) : Int) from rfl,
    show (14 : Int) = ((14 : Nat) : Int) from rfl, show (15 : Int) = ((15 : Nat) : Int) from rfl]
  rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
      hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
      hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hget 15 (by omega)]
  simp only [UInt8.toBitVec_and]

private theorem setArr6_get {α : Type} [Inhabited α] (s : Array α) (hs : s.size = 6)
    (r0 r1 r2 r3 r4 r5 : α) :
    let s' := setArr (setArr (setArr (setArr (setArr (setArr s 5 r5) 4 r4) 3 r3) 2 r2) 1 r1) 0 r0
    s'.size = 6 ∧
      getArr s' 0 = r0 ∧ getArr s' 1 = r1 ∧ getArr s' 2 = r2 ∧
      getArr s' 3 = r3 ∧ getArr s' 4 = r4 ∧ getArr s' 5 = r5 := by
  let s5 := setArr s 5 r5
  let s4 := setArr s5 4 r4
  let s3 := setArr s4 3 r3
  let s2 := setArr s3 2 r2
  let s1 := setArr s2 1 r1
  let s0 := setArr s1 0 r0
  have z5 : s5.size = 6 := by dsimp only [s5]; rw [size_setArr, hs]
  have z4 : s4.size = 6 := by dsimp only [s4]; rw [size_setArr, z5]
  have z3 : s3.size = 6 := by dsimp only [s3]; rw [size_setArr, z4]
  have z2 : s2.size = 6 := by dsimp only [s2]; rw [size_setArr, z3]
  have z1 : s1.size = 6 := by dsimp only [s1]; rw [size_setArr, z2]
  have z0 : s0.size = 6 := by dsimp only [s0]; rw [size_setArr, z1]
  refine ⟨z0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact getArr_setArr_same s1 0 r0 (by omega) (by omega)
  · dsimp only [s0]; rw [getArr_setArr_ne s1 0 1 r0 (by omega)]
    exact getArr_setArr_same s2 1 r1 (by omega) (by omega)
  · dsimp only [s0]; rw [getArr_setArr_ne s1 0 2 r0 (by omega)]
    dsimp only [s1]; rw [getArr_setArr_ne s2 1 2 r1 (by omega)]
    exact getArr_setArr_same s3 2 r2 (by omega) (by omega)
  · dsimp only [s0]; rw [getArr_setArr_ne s1 0 3 r0 (by omega)]
    dsimp only [s1]; rw [getArr_setArr_ne s2 1 3 r1 (by omega)]
    dsimp only [s2]; rw [getArr_setArr_ne s3 2 3 r2 (by omega)]
    exact getArr_setArr_same s4 3 r3 (by omega) (by omega)
  · dsimp only [s0]; rw [getArr_setArr_ne s1 0 4 r0 (by omega)]
    dsimp only [s1]; rw [getArr_setArr_ne s2 1 4 r1 (by omega)]
    dsimp only [s2]; rw [getArr_setArr_ne s3 2 4 r2 (by omega)]
    dsimp only [s3]; rw [getArr_setArr_ne s4 3 4 r3 (by omega)]
    exact getArr_setArr_same s5 4 r4 (by omega) (by omega)
  · dsimp only [s0]; rw [getArr_setArr_ne s1 0 5 r0 (by omega)]
    dsimp only [s1]; rw [getArr_setArr_ne s2 1 5 r1 (by omega)]
    dsimp only [s2]; rw [getArr_setArr_ne s3 2 5 r2 (by omega)]
    dsimp only [s3]; rw [getArr_setArr_ne s4 3 5 r3 (by omega)]
    dsimp only [s4]; rw [getArr_setArr_ne s5 4 5 r4 (by omega)]
    exact getArr_setArr_same s 5 r5 (by omega) (by omega)

-- Theorem 1.4: AEGIS-256 6-block state_update refines Spec.AEAD.aegisUpdateUF
-- instantiated with concrete FIPS 197 AES (Spec.AEAD.aesCoreConcrete) for ALL states and messages.
theorem aegis_state_update_refines_specAEAD (s : Spec.GoModel.AEGIS256.state)
    (hs : s.size = 6) (m : Array UInt8) :
    let s' := Spec.GoModel.AEGIS256.state_update s m
    s'.size = 6 ∧
      (bytesToLE128 (getArr s' 0), bytesToLE128 (getArr s' 1),
       bytesToLE128 (getArr s' 2), bytesToLE128 (getArr s' 3),
       bytesToLE128 (getArr s' 4), bytesToLE128 (getArr s' 5)) =
      Spec.AEAD.aegisUpdateUF Spec.AEAD.aesCoreConcrete
        (bytesToLE128 (getArr s 0)) (bytesToLE128 (getArr s 1))
        (bytesToLE128 (getArr s 2)) (bytesToLE128 (getArr s 3))
        (bytesToLE128 (getArr s 4)) (bytesToLE128 (getArr s 5))
        (bytesToLE128 m) := by
  dsimp only
  unfold Spec.GoModel.AEGIS256.state_update Spec.GoModel.AEGIS256.aegisUpdateArch
    Spec.GoModel.AEGIS256.aegisUpdateBitslice Spec.AEAD.aegisUpdateUF
  dsimp only
  generalize hr5 : Spec.GoModel.AEGIS256.aesRoundBitslice (getArr s 4) (getArr s 5) = r5
  generalize h5 : setArr s 5 r5 = s5
  have hs5_4 : getArr s5 4 = getArr s 4 := by rw [← h5, getArr_setArr_ne s 5 4 r5 (by omega)]
  have hs5_3 : getArr s5 3 = getArr s 3 := by rw [← h5, getArr_setArr_ne s 5 3 r5 (by omega)]
  have hs5_2 : getArr s5 2 = getArr s 2 := by rw [← h5, getArr_setArr_ne s 5 2 r5 (by omega)]
  have hs5_1 : getArr s5 1 = getArr s 1 := by rw [← h5, getArr_setArr_ne s 5 1 r5 (by omega)]
  have hs5_0 : getArr s5 0 = getArr s 0 := by rw [← h5, getArr_setArr_ne s 5 0 r5 (by omega)]
  rw [hs5_3, hs5_4]
  generalize hr4 : Spec.GoModel.AEGIS256.aesRoundBitslice (getArr s 3) (getArr s 4) = r4
  generalize h4 : setArr s5 4 r4 = s4
  have hs4_3 : getArr s4 3 = getArr s 3 := by rw [← h4, getArr_setArr_ne s5 4 3 r4 (by omega), hs5_3]
  have hs4_2 : getArr s4 2 = getArr s 2 := by rw [← h4, getArr_setArr_ne s5 4 2 r4 (by omega), hs5_2]
  have hs4_1 : getArr s4 1 = getArr s 1 := by rw [← h4, getArr_setArr_ne s5 4 1 r4 (by omega), hs5_1]
  have hs4_0 : getArr s4 0 = getArr s 0 := by rw [← h4, getArr_setArr_ne s5 4 0 r4 (by omega), hs5_0]
  rw [hs4_2, hs4_3]
  generalize hr3 : Spec.GoModel.AEGIS256.aesRoundBitslice (getArr s 2) (getArr s 3) = r3
  generalize h3 : setArr s4 3 r3 = s3
  have hs3_2 : getArr s3 2 = getArr s 2 := by rw [← h3, getArr_setArr_ne s4 3 2 r3 (by omega), hs4_2]
  have hs3_1 : getArr s3 1 = getArr s 1 := by rw [← h3, getArr_setArr_ne s4 3 1 r3 (by omega), hs4_1]
  have hs3_0 : getArr s3 0 = getArr s 0 := by rw [← h3, getArr_setArr_ne s4 3 0 r3 (by omega), hs4_0]
  rw [hs3_1, hs3_2]
  generalize hr2 : Spec.GoModel.AEGIS256.aesRoundBitslice (getArr s 1) (getArr s 2) = r2
  generalize h2 : setArr s3 2 r2 = s2
  have hs2_1 : getArr s2 1 = getArr s 1 := by rw [← h2, getArr_setArr_ne s3 2 1 r2 (by omega), hs3_1]
  have hs2_0 : getArr s2 0 = getArr s 0 := by rw [← h2, getArr_setArr_ne s3 2 0 r2 (by omega), hs3_0]
  rw [hs2_0, hs2_1]
  generalize hr1 : Spec.GoModel.AEGIS256.aesRoundBitslice (getArr s 0) (getArr s 1) = r1
  generalize hr0 : Spec.GoModel.AEGIS256.aesRoundBitslice (getArr s 5) (Spec.GoModel.AEGIS256.xor16 (getArr s 0) m) = r0
  rw [← h2, ← h3, ← h4, ← h5]
  rcases setArr6_get s hs r0 r1 r2 r3 r4 r5 with ⟨z0, g0, g1, g2, g3, g4, g5⟩
  refine ⟨z0, ?_⟩
  rw [g0, g1, g2, g3, g4, g5, ← hr0, ← hr1, ← hr2, ← hr3, ← hr4, ← hr5]
  simp only [(aegis_aesRoundBitslice_refines_fips197 _ _).2, aegis_xor16_bytesToLE128,
    Spec.AEAD.aesRoundConcrete_eq_uf]

#print axioms Spec.Refinement.RootCurveAEAD.aegis_state_update_refines_specAEAD

-- Theorem 1.5: AEGIS-256 keystream, next-step keystream non-interference (refining
-- Spec.AEAD.aegisUpdateUF / aegisUpdateUF_tail_msg_indep), and init/finalize layout invariants.
theorem aegis_keystream_and_layout_refines_spec (s : Spec.GoModel.AEGIS256.state)
    (hs : s.size = 6) (key nonce : Array UInt8) (adBits msgBits : UInt64) :
    bytesToLE128 (Spec.GoModel.AEGIS256.state_keystream s) =
      (bytesToLE128 (getArr s 1) ^^^ bytesToLE128 (getArr s 4)) ^^^
      (bytesToLE128 (getArr s 5) ^^^ (bytesToLE128 (getArr s 2) &&& bytesToLE128 (getArr s 3))) ∧
    (Spec.GoModel.AEGIS256.state_init s key nonce).size = 6 ∧
    (Spec.GoModel.AEGIS256.state_finalize256 s adBits msgBits).2.size = 32 ∧
    Spec.GoModel.AEGIS256.validAEGISStateLayout = true ∧
    (∀ m1 m2 : Array UInt8,
      let u1 := Spec.GoModel.AEGIS256.state_update s m1
      let u2 := Spec.GoModel.AEGIS256.state_update s m2
      bytesToLE128 (Spec.GoModel.AEGIS256.state_keystream u1) =
        bytesToLE128 (Spec.GoModel.AEGIS256.state_keystream u2) ∧
      (bytesToLE128 (getArr u1 1), bytesToLE128 (getArr u1 2),
       bytesToLE128 (getArr u1 3), bytesToLE128 (getArr u1 4),
       bytesToLE128 (getArr u1 5)) =
      (Spec.AEAD.aegisUpdateUF Spec.AEAD.aesCoreConcrete
        (bytesToLE128 (getArr s 0)) (bytesToLE128 (getArr s 1))
        (bytesToLE128 (getArr s 2)) (bytesToLE128 (getArr s 3))
        (bytesToLE128 (getArr s 4)) (bytesToLE128 (getArr s 5))
        (bytesToLE128 m2)).2) := by
  have hks : ∀ st : Spec.GoModel.AEGIS256.state,
      bytesToLE128 (Spec.GoModel.AEGIS256.state_keystream st) =
        (bytesToLE128 (getArr st 1) ^^^ bytesToLE128 (getArr st 4)) ^^^
        (bytesToLE128 (getArr st 5) ^^^ (bytesToLE128 (getArr st 2) &&& bytesToLE128 (getArr st 3))) := by
    intro st
    unfold Spec.GoModel.AEGIS256.state_keystream
    rw [aegis_xor16_bytesToLE128, aegis_xor16_bytesToLE128, aegis_xor16_bytesToLE128,
        aegis_and16_bytesToLE128]
  refine ⟨hks s, ?_, ?_, by decide, ?_⟩
  · unfold Spec.GoModel.AEGIS256.state_init
    have hupdSz : ∀ (st : Spec.GoModel.AEGIS256.state) (blk : Array UInt8),
        st.size = 6 → (Spec.GoModel.AEGIS256.state_update st blk).size = 6 :=
      fun st blk h => (aegis_state_update_refines_specAEAD st h blk).1
    have hloopSz : ∀ (k0 k1 k0n0 k1n1 : Array UInt8) (st : Spec.GoModel.AEGIS256.state) (n : Nat),
        st.size = 6 →
        (forRange 0 (n : Int) st (fun _ acc =>
          let acc := Spec.GoModel.AEGIS256.state_update acc k0
          let acc := Spec.GoModel.AEGIS256.state_update acc k1
          let acc := Spec.GoModel.AEGIS256.state_update acc k0n0
          Spec.GoModel.AEGIS256.state_update acc k1n1)).size = 6 := by
      intro k0 k1 k0n0 k1n1 st n hst
      induction n with
      | zero => rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]; exact hst
      | succ m ih =>
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
            forRange_succ 0 (m : Int) _ _ (by omega)]
        exact hupdSz _ _ (hupdSz _ _ (hupdSz _ _ (hupdSz _ _ ih)))
    dsimp only
    apply hloopSz _ _ _ _ _ 4
    simp only [size_setArr, hs]
  · unfold Spec.GoModel.AEGIS256.state_finalize256
    have hszLoop : ∀ (t0 t1 : Array UInt8) (n : Nat),
        (forRange 0 (n : Int) (mkArr 32 (0 : UInt8))
          (fun i tag => setArr (setArr tag i (getArr t0 i)) (16 + i) (getArr t1 i))).size = 32 := by
      intro t0 t1 n
      induction n with
      | zero => rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]; exact size_mkArr 32 0
      | succ m ih =>
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
            forRange_succ 0 (m : Int) _ _ (by omega)]
        simp only [size_setArr, ih]
    dsimp only
    exact hszLoop _ _ 16
  · intro m1 m2
    have h1 := (aegis_state_update_refines_specAEAD s hs m1).2
    have h2 := (aegis_state_update_refines_specAEAD s hs m2).2
    have ht := Spec.AEAD.aegisUpdateUF_tail_msg_indep Spec.AEAD.aesCoreConcrete
      (bytesToLE128 (getArr s 0)) (bytesToLE128 (getArr s 1))
      (bytesToLE128 (getArr s 2)) (bytesToLE128 (getArr s 3))
      (bytesToLE128 (getArr s 4)) (bytesToLE128 (getArr s 5))
      (bytesToLE128 m1) (bytesToLE128 m2)
    have htail1 : (bytesToLE128 (getArr (Spec.GoModel.AEGIS256.state_update s m1) 1),
        bytesToLE128 (getArr (Spec.GoModel.AEGIS256.state_update s m1) 2),
        bytesToLE128 (getArr (Spec.GoModel.AEGIS256.state_update s m1) 3),
        bytesToLE128 (getArr (Spec.GoModel.AEGIS256.state_update s m1) 4),
        bytesToLE128 (getArr (Spec.GoModel.AEGIS256.state_update s m1) 5)) =
      (Spec.AEAD.aegisUpdateUF Spec.AEAD.aesCoreConcrete
        (bytesToLE128 (getArr s 0)) (bytesToLE128 (getArr s 1))
        (bytesToLE128 (getArr s 2)) (bytesToLE128 (getArr s 3))
        (bytesToLE128 (getArr s 4)) (bytesToLE128 (getArr s 5))
        (bytesToLE128 m2)).2 := (congrArg Prod.snd h1).trans ht
    have htailEq := htail1.trans (congrArg Prod.snd h2).symm
    dsimp only at htailEq
    rcases Prod.mk.inj htailEq with ⟨he1, h2345⟩
    rcases Prod.mk.inj h2345 with ⟨he2, h345⟩
    rcases Prod.mk.inj h345 with ⟨he3, h45⟩
    rcases Prod.mk.inj h45 with ⟨he4, he5⟩
    refine ⟨?_, htail1⟩
    rw [hks, hks, he1, he2, he3, he4, he5]

#print axioms Spec.Refinement.RootCurveAEAD.aegis_keystream_and_layout_refines_spec

-- =============================================================================
-- 2. AES-GCM-SIV (RFC 8452): POLYVAL Step/Full Mul/Update, Counter Clamping,
--    Tag Preimage Masking, and 32-Bit LE Counter Increment Refinement
-- =============================================================================

private def u128ToBV128 (u : Spec.GoModel.AESGCMSIV.u128) : BitVec 128 :=
  (u.hi.toBitVec.zeroExtend 128 <<< 64) ||| u.lo.toBitVec.zeroExtend 128

-- Theorem 2.1: Kernels.PolyvalMulStepLo/Hi refines Spec.AEAD and Spec.AESGCMSIV.polyvalMulStep128.
theorem aesgcmsiv_polyvalMulStep_refines_spec (zlo zhi alo ahi bit : UInt64)
    (hb : BitVec.ule bit.toBitVec (BitVec.ofNat 64 1) = true) :
    (Spec.GoModel.Kernels.PolyvalMulStepLo zlo zhi alo ahi bit).toBitVec =
      Spec.AEAD.polyvalMulStepLo zlo.toBitVec zhi.toBitVec alo.toBitVec ahi.toBitVec bit.toBitVec ∧
    (Spec.GoModel.Kernels.PolyvalMulStepHi zlo zhi alo ahi bit).toBitVec =
      Spec.AEAD.polyvalMulStepHi zlo.toBitVec zhi.toBitVec alo.toBitVec ahi.toBitVec bit.toBitVec ∧
    u128ToBV128
      { lo := Spec.GoModel.Kernels.PolyvalMulStepLo zlo zhi alo ahi bit,
        hi := Spec.GoModel.Kernels.PolyvalMulStepHi zlo zhi alo ahi bit } =
      Spec.AESGCMSIV.polyvalMulStep128
        (u128ToBV128 { lo := zlo, hi := zhi })
        (u128ToBV128 { lo := alo, hi := ahi })
        (bit.toBitVec == BitVec.ofNat 64 1) := by
  have hlo : (Spec.GoModel.Kernels.PolyvalMulStepLo zlo zhi alo ahi bit).toBitVec =
      Spec.AEAD.polyvalMulStepLo zlo.toBitVec zhi.toBitVec alo.toBitVec ahi.toBitVec bit.toBitVec := by
    unfold Spec.GoModel.Kernels.PolyvalMulStepLo Spec.AEAD.polyvalMulStepLo
    dsimp only
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_or,
      u64_toBitVec_sub, u64_zero_bv, u64_one_bv]
    rw [u64_shr_nat_toBitVec _ 1 (by omega), u64_shl_nat_toBitVec _ 63 (by omega)]
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, u64_toBitVec_sub, u64_zero_bv, u64_one_bv]
  have hhi : (Spec.GoModel.Kernels.PolyvalMulStepHi zlo zhi alo ahi bit).toBitVec =
      Spec.AEAD.polyvalMulStepHi zlo.toBitVec zhi.toBitVec alo.toBitVec ahi.toBitVec bit.toBitVec := by
    unfold Spec.GoModel.Kernels.PolyvalMulStepHi Spec.AEAD.polyvalMulStepHi Spec.AEAD.polyvalInvXHi
    dsimp only
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, u64_toBitVec_sub,
      u64_zero_bv, u64_one_bv, u64_polyval_bv]
    rw [u64_shr_nat_toBitVec _ 1 (by omega)]
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, u64_toBitVec_sub, u64_zero_bv, u64_one_bv]
  refine ⟨hlo, hhi, ?_⟩
  unfold u128ToBV128
  rw [hlo, hhi]
  have href := Spec.AEAD.polyvalMulStep_eq_ref128 zlo.toBitVec zhi.toBitVec alo.toBitVec ahi.toBitVec
    bit.toBitVec hb
  dsimp only at href
  rw [href]
  unfold Spec.AESGCMSIV.polyvalMulStep128 Spec.AESGCMSIV.polyvalInvX128 Spec.AEAD.polyvalInvXHi
  cases hbeq : (bit.toBitVec == 1#64) <;> simp only [hbeq, ↓reduceIte] <;> bv_decide

#print axioms Spec.Refinement.RootCurveAEAD.aesgcmsiv_polyvalMulStep_refines_spec

private theorem polyvalMulBits_low_congr :
    ∀ (n : Nat) (z a b1 b2 : BitVec 128),
      (∀ i : Nat, i < n → b1.getLsbD i = b2.getLsbD i) →
      Spec.AESGCMSIV.polyvalMulBits n z a b1 = Spec.AESGCMSIV.polyvalMulBits n z a b2
  | 0, _, _, _, _, _ => rfl
  | k + 1, z, a, b1, b2, h => by
    unfold Spec.AESGCMSIV.polyvalMulBits
    dsimp only
    have h0 : b1.getLsbD 0 = b2.getLsbD 0 := h 0 (by omega)
    have hbit : ((b1 &&& 1#128) == 1#128) = ((b2 &&& 1#128) == 1#128) := by
      have hiff : ∀ x : BitVec 128, ((x &&& 1#128) == 1#128) = x.getLsbD 0 := by
        intro x
        cases hq : x.getLsbD 0
        · apply Bool.eq_false_iff.mpr
          intro heq
          have h1 := congrArg (fun v => v.getLsbD 0) (eq_of_beq heq)
          simp only [BitVec.getLsbD_and, hq, Bool.false_and] at h1
          exact (by decide : false ≠ (1#128).getLsbD 0) h1
        · apply beq_iff_eq.mpr
          apply BitVec.eq_of_getLsbD_eq
          intro j hj
          rw [BitVec.getLsbD_and]
          cases j with
          | zero => simp [hq]
          | succ r =>
            rw [oneBV_getLsbD_pos 128 (r + 1) (by omega), Bool.and_false]
      rw [hiff b1, hiff b2, h0]
    rw [hbit]
    apply polyvalMulBits_low_congr k _ a (b1 >>> 1) (b2 >>> 1)
    intro i hi
    simp only [BitVec.getLsbD_ushiftRight]
    exact h (1 + i) (by omega)

private theorem forRange_indep_shift {σ : Type} (body : Int → σ → σ) (hind : ∀ i j s, body i s = body j s)
    (k : Nat) (st : σ) :
    forRange 1 ((k + 1 : Nat) : Int) st body = forRange 0 (k : Int) st body := by
  have haux : ∀ (m : Nat) (i1 i2 : Int) (s : σ),
      forRange i1 (i1 + (m : Int)) s body = forRange i2 (i2 + (m : Int)) s body := by
    intro m
    induction m with
    | zero =>
      intro i1 i2 s
      rw [forRange_empty i1 _ _ _ (by omega), forRange_empty i2 _ _ _ (by omega)]
    | succ r ihr =>
      intro i1 i2 s
      rw [forRange_step i1 _ _ _ (by omega), forRange_step i2 _ _ _ (by omega), hind i1 i2 s]
      have e1 : i1 + ((r + 1 : Nat) : Int) = (i1 + 1) + (r : Int) := by omega
      have e2 : i2 + ((r + 1 : Nat) : Int) = (i2 + 1) + (r : Int) := by omega
      rw [e1, e2]
      exact ihr (i1 + 1) (i2 + 1) (body i2 s)
  have ha := haux k 1 0 st
  have e1 : (1 : Int) + (k : Int) = ((k + 1 : Nat) : Int) := by omega
  have e2 : (0 : Int) + (k : Int) = (k : Int) := by omega
  rw [e1, e2] at ha
  exact ha

private theorem polyvalMulHalf_loop_refines (a : Spec.GoModel.AESGCMSIV.u128) (n : Nat) (hn : n ≤ 64)
    (z : Spec.GoModel.AESGCMSIV.u128) (limb : UInt64) :
    let res := (forRange (0 : Int) (n : Int) (limb, z) fun _ (l, acc) =>
      let bit := l &&& (1 : UInt64)
      let l' := shrU64 l 1
      let nextLo := Spec.GoModel.Kernels.PolyvalMulStepLo acc.lo acc.hi a.lo a.hi bit
      let nextHi := Spec.GoModel.Kernels.PolyvalMulStepHi acc.lo acc.hi a.lo a.hi bit
      (l', { lo := nextLo, hi := nextHi })).2
    u128ToBV128 res =
      Spec.AESGCMSIV.polyvalMulBits n (u128ToBV128 z) (u128ToBV128 a) (limb.toBitVec.zeroExtend 128) := by
  induction n generalizing z limb with
  | zero =>
    dsimp only
    rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
    rfl
  | succ k ih =>
    dsimp only
    rw [forRange_step 0 ((k + 1 : Nat) : Int) _ _ (by omega), show (0 : Int) + 1 = 1 from rfl]
    rw [forRange_indep_shift _ (fun _ _ _ => rfl) k]
    dsimp only
    let bit := limb &&& (1 : UInt64)
    have hble : BitVec.ule bit.toBitVec (BitVec.ofNat 64 1) = true := by
      dsimp only [bit]
      rw [UInt64.toBitVec_and, u64_one_bv]
      bv_decide
    rw [ih (by omega)]
    have hstep := (aesgcmsiv_polyvalMulStep_refines_spec z.lo z.hi a.lo a.hi bit hble).2.2
    have hbitEq : (bit.toBitVec == 1#64) = ((limb.toBitVec.zeroExtend 128 &&& 1#128) == 1#128) := by
      dsimp only [bit]; rw [UInt64.toBitVec_and, u64_one_bv]; bv_decide
    have hshrEq : (shrU64 limb 1).toBitVec.zeroExtend 128 = limb.toBitVec.zeroExtend 128 >>> 1 := by
      rw [u64_shr_nat_toBitVec limb 1 (by omega)]
      bv_decide
    rw [hstep, hbitEq, hshrEq]
    rfl

private theorem getLE64_eq_bytesToLE128_lo_hi (a : Array UInt8) (ha : a.size = 16) :
    (sGetLE64 (subSlice (sliceOf a) 0 8)).toBitVec = (bytesToLE128 a).truncate 64 ∧
    (sGetLE64 (subSlice (sliceOf a) 8 16)).toBitVec = (bytesToLE128 a >>> 64).truncate 64 := by
  unfold sGetLE64 subSlice sliceOf getLE64 bytesToLE128 Spec.AEAD.aesPackBytes
  have hcond1 : 8 ≤ (8 : Int).toNat - (0 : Int).toNat ∧ 0 + (0 : Int).toNat + 8 ≤ a.size := by omega
  have hcond2 : 8 ≤ (16 : Int).toNat - (8 : Int).toNat ∧ 0 + (8 : Int).toNat + 8 ≤ a.size := by omega
  simp only [hcond1, hcond2, and_self, ↓reduceIte, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
    u8_toUInt64_toBitVec]
  have hs8 : ((8#64 : BitVec 64) % 64#64).toNat = 8 := by decide
  have hs16 : ((16#64 : BitVec 64) % 64#64).toNat = 16 := by decide
  have hs24 : ((24#64 : BitVec 64) % 64#64).toNat = 24 := by decide
  have hs32 : ((32#64 : BitVec 64) % 64#64).toNat = 32 := by decide
  have hs40 : ((40#64 : BitVec 64) % 64#64).toNat = 40 := by decide
  have hs48 : ((48#64 : BitVec 64) % 64#64).toNat = 48 := by decide
  have hs56 : ((56#64 : BitVec 64) % 64#64).toNat = 56 := by decide
  have hg : ∀ k : Nat, getArr a (k : Int) = a.getD k 0 := getArr_ofNat a
  change
    ((a.getD 0 0).toBitVec.zeroExtend 64 |||
     (a.getD 1 0).toBitVec.zeroExtend 64 <<< ((8#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 2 0).toBitVec.zeroExtend 64 <<< ((16#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 3 0).toBitVec.zeroExtend 64 <<< ((24#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 4 0).toBitVec.zeroExtend 64 <<< ((32#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 5 0).toBitVec.zeroExtend 64 <<< ((40#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 6 0).toBitVec.zeroExtend 64 <<< ((48#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 7 0).toBitVec.zeroExtend 64 <<< ((56#64 : BitVec 64) % 64#64).toNat) = _ ∧
    ((a.getD 8 0).toBitVec.zeroExtend 64 |||
     (a.getD 9 0).toBitVec.zeroExtend 64 <<< ((8#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 10 0).toBitVec.zeroExtend 64 <<< ((16#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 11 0).toBitVec.zeroExtend 64 <<< ((24#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 12 0).toBitVec.zeroExtend 64 <<< ((32#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 13 0).toBitVec.zeroExtend 64 <<< ((40#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 14 0).toBitVec.zeroExtend 64 <<< ((48#64 : BitVec 64) % 64#64).toNat |||
     (a.getD 15 0).toBitVec.zeroExtend 64 <<< ((56#64 : BitVec 64) % 64#64).toNat) = _
  rw [hs8, hs16, hs24, hs32, hs40, hs48, hs56]
  simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1 : Int) = ((1 : Nat) : Int) from rfl,
    show (2 : Int) = ((2 : Nat) : Int) from rfl, show (3 : Int) = ((3 : Nat) : Int) from rfl,
    show (4 : Int) = ((4 : Nat) : Int) from rfl, show (5 : Int) = ((5 : Nat) : Int) from rfl,
    show (6 : Int) = ((6 : Nat) : Int) from rfl, show (7 : Int) = ((7 : Nat) : Int) from rfl,
    show (8 : Int) = ((8 : Nat) : Int) from rfl, show (9 : Int) = ((9 : Nat) : Int) from rfl,
    show (10 : Int) = ((10 : Nat) : Int) from rfl, show (11 : Int) = ((11 : Nat) : Int) from rfl,
    show (12 : Int) = ((12 : Nat) : Int) from rfl, show (13 : Int) = ((13 : Nat) : Int) from rfl,
    show (14 : Int) = ((14 : Nat) : Int) from rfl, show (15 : Int) = ((15 : Nat) : Int) from rfl, hg]
  generalize (a.getD 0 0).toBitVec = b0; generalize (a.getD 1 0).toBitVec = b1
  generalize (a.getD 2 0).toBitVec = b2; generalize (a.getD 3 0).toBitVec = b3
  generalize (a.getD 4 0).toBitVec = b4; generalize (a.getD 5 0).toBitVec = b5
  generalize (a.getD 6 0).toBitVec = b6; generalize (a.getD 7 0).toBitVec = b7
  generalize (a.getD 8 0).toBitVec = b8; generalize (a.getD 9 0).toBitVec = b9
  generalize (a.getD 10 0).toBitVec = b10; generalize (a.getD 11 0).toBitVec = b11
  generalize (a.getD 12 0).toBitVec = b12; generalize (a.getD 13 0).toBitVec = b13
  generalize (a.getD 14 0).toBitVec = b14; generalize (a.getD 15 0).toBitVec = b15
  constructor <;> bv_decide

private theorem setIfInBounds4_getD (a : Array UInt8) (off : Nat)
    (b0 b1 b2 b3 : UInt8) (h : off + 4 ≤ a.size) :
    let a3 := (((a.setIfInBounds off b0).setIfInBounds (off + 1) b1).setIfInBounds (off + 2) b2).setIfInBounds (off + 3) b3
    a3.size = a.size ∧
    a3.getD off 0 = b0 ∧ a3.getD (off + 1) 0 = b1 ∧
    a3.getD (off + 2) 0 = b2 ∧ a3.getD (off + 3) 0 = b3 ∧
    (∀ j : Nat, (j < off ∨ off + 4 ≤ j) → a3.getD j 0 = a.getD j 0) := by
  dsimp only
  have hg : ∀ (arr : Array UInt8) (k : Nat) (x : UInt8), k < arr.size →
      (arr.setIfInBounds k x).getD k 0 = x := by
    intro arr k x hk
    unfold Array.getD
    have hk1 : k < (arr.setIfInBounds k x).size := by rw [Array.size_setIfInBounds]; exact hk
    rw [dif_pos hk1]; exact Array.getElem_setIfInBounds_self arr x hk1
  have hgn : ∀ (arr : Array UInt8) (i j : Nat) (x : UInt8), i ≠ j →
      (arr.setIfInBounds i x).getD j 0 = arr.getD j 0 := by
    intro arr i j x hne
    unfold Array.getD
    by_cases hj : j < arr.size
    · have hj1 : j < (arr.setIfInBounds i x).size := by rw [Array.size_setIfInBounds]; exact hj
      rw [dif_pos hj1, dif_pos hj]; exact Array.getElem_setIfInBounds_ne arr x hj1 hne
    · have hj1 : ¬ (j < (arr.setIfInBounds i x).size) := by rw [Array.size_setIfInBounds]; exact hj
      rw [dif_neg hj1, dif_neg hj]
  generalize h0 : a.setIfInBounds off b0 = a0
  generalize h1 : a0.setIfInBounds (off + 1) b1 = a1
  generalize h2 : a1.setIfInBounds (off + 2) b2 = a2
  generalize h3 : a2.setIfInBounds (off + 3) b3 = a3
  have s0 : a0.size = a.size := by rw [← h0, Array.size_setIfInBounds]
  have s1 : a1.size = a.size := by rw [← h1, Array.size_setIfInBounds, s0]
  have s2 : a2.size = a.size := by rw [← h2, Array.size_setIfInBounds, s1]
  have s3 : a3.size = a.size := by rw [← h3, Array.size_setIfInBounds, s2]
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h3, hgn a2 _ _ _ (by omega), ← h2, hgn a1 _ _ _ (by omega),
        ← h1, hgn a0 _ _ _ (by omega), ← h0]; exact hg a _ _ (by omega)
  · rw [← h3, hgn a2 _ _ _ (by omega), ← h2, hgn a1 _ _ _ (by omega),
        ← h1]; exact hg a0 _ _ (by omega)
  · rw [← h3, hgn a2 _ _ _ (by omega), ← h2]; exact hg a1 _ _ (by omega)
  · rw [← h3]; exact hg a2 _ _ (by omega)
  · intro j hj
    rw [← h3, hgn a2 _ _ _ (by omega), ← h2, hgn a1 _ _ _ (by omega),
        ← h1, hgn a0 _ _ _ (by omega), ← h0]; exact hgn a _ _ _ (by omega)

private theorem putLE64_getD_range (a : Array UInt8) (off : Nat) (v : UInt64) (h : off + 8 ≤ a.size) :
    (putLE64 a off v).size = a.size ∧
    (putLE64 a off v).getD off 0 = v.toUInt8 ∧
    (putLE64 a off v).getD (off + 1) 0 = (v >>> 8).toUInt8 ∧
    (putLE64 a off v).getD (off + 2) 0 = (v >>> 16).toUInt8 ∧
    (putLE64 a off v).getD (off + 3) 0 = (v >>> 24).toUInt8 ∧
    (putLE64 a off v).getD (off + 4) 0 = (v >>> 32).toUInt8 ∧
    (putLE64 a off v).getD (off + 5) 0 = (v >>> 40).toUInt8 ∧
    (putLE64 a off v).getD (off + 6) 0 = (v >>> 48).toUInt8 ∧
    (putLE64 a off v).getD (off + 7) 0 = (v >>> 56).toUInt8 ∧
    (∀ j : Nat, (j < off ∨ off + 8 ≤ j) → (putLE64 a off v).getD j 0 = a.getD j 0) := by
  unfold putLE64
  dsimp only
  have ha := setIfInBounds4_getD a off v.toUInt8 (v >>> 8).toUInt8 (v >>> 16).toUInt8 (v >>> 24).toUInt8 (by omega)
  dsimp only at ha
  generalize (((a.setIfInBounds off v.toUInt8).setIfInBounds (off + 1) (v >>> 8).toUInt8).setIfInBounds (off + 2) (v >>> 16).toUInt8).setIfInBounds (off + 3) (v >>> 24).toUInt8 = a4 at ha ⊢
  rcases ha with ⟨sa4, ga0, ga1, ga2, ga3, gao⟩
  have hb := setIfInBounds4_getD a4 (off + 4) (v >>> 32).toUInt8 (v >>> 40).toUInt8 (v >>> 48).toUInt8 (v >>> 56).toUInt8 (by omega)
  dsimp only at hb
  rw [show off + 4 + 1 = off + 5 by omega, show off + 4 + 2 = off + 6 by omega,
      show off + 4 + 3 = off + 7 by omega, show off + 4 + 4 = off + 8 by omega] at hb
  generalize (((a4.setIfInBounds (off + 4) (v >>> 32).toUInt8).setIfInBounds (off + 5) (v >>> 40).toUInt8).setIfInBounds (off + 6) (v >>> 48).toUInt8).setIfInBounds (off + 7) (v >>> 56).toUInt8 = a8 at hb ⊢
  rcases hb with ⟨sa8, gb4, gb5, gb6, gb7, gbo⟩
  exact ⟨by rw [sa8, sa4],
    by rw [gbo off (by omega), ga0],
    by rw [gbo (off + 1) (by omega), ga1],
    by rw [gbo (off + 2) (by omega), ga2],
    by rw [gbo (off + 3) (by omega), ga3],
    gb4, gb5, gb6, gb7,
    fun j hj => by rw [gbo j (by omega), gao j (by omega)]⟩

private theorem bytesToLE128_eq_getD (a : Array UInt8) :
    bytesToLE128 a =
      Spec.AEAD.aesPackBytes
        (a.getD 0 0).toBitVec (a.getD 1 0).toBitVec (a.getD 2 0).toBitVec (a.getD 3 0).toBitVec
        (a.getD 4 0).toBitVec (a.getD 5 0).toBitVec (a.getD 6 0).toBitVec (a.getD 7 0).toBitVec
        (a.getD 8 0).toBitVec (a.getD 9 0).toBitVec (a.getD 10 0).toBitVec (a.getD 11 0).toBitVec
        (a.getD 12 0).toBitVec (a.getD 13 0).toBitVec (a.getD 14 0).toBitVec (a.getD 15 0).toBitVec := by
  unfold bytesToLE128; rfl

private theorem sPutLE64_subSlice_data (a : Array UInt8) (lo hi : Int) (v : UInt64)
    (hlen : 8 ≤ hi.toNat - lo.toNat) (hsz : lo.toNat + 8 ≤ a.size) :
    (sPutLE64 (subSlice (sliceOf a) lo hi) v).data = putLE64 a lo.toNat v := by
  unfold sPutLE64 subSlice sliceOf
  have hc : 8 ≤ hi.toNat - lo.toNat ∧ lo.toNat + 8 ≤ a.size := ⟨hlen, hsz⟩
  simp only [Nat.zero_add, hc, and_self, ↓reduceIte]

private theorem putLE64_pair_bytesToLE128 (lo hi : UInt64) :
    let out := mkArr 16 (0 : UInt8)
    let out1 := (sPutLE64 (subSlice (sliceOf out) 0 8) lo).data
    let out2 := (sPutLE64 (subSlice (sliceOf out1) 8 16) hi).data
    out2.size = 16 ∧
      bytesToLE128 out2 = (hi.toBitVec.zeroExtend 128 <<< 64) ||| lo.toBitVec.zeroExtend 128 := by
  dsimp only
  have hs0 : (mkArr 16 (0 : UInt8)).size = 16 := size_mkArr 16 0
  rw [sPutLE64_subSlice_data (mkArr 16 (0 : UInt8)) 0 8 lo (by omega) (by rw [hs0]; omega)]
  rcases putLE64_getD_range (mkArr 16 (0 : UInt8)) 0 lo (by omega) with
    ⟨sz1, g0, g1, g2, g3, g4, g5, g6, g7, _⟩
  let out1 := putLE64 (mkArr 16 (0 : UInt8)) 0 lo
  have hs1 : out1.size = 16 := by dsimp only [out1]; rw [sz1, hs0]
  change (sPutLE64 (subSlice (sliceOf out1) 8 16) hi).data.size = 16 ∧
      bytesToLE128 (sPutLE64 (subSlice (sliceOf out1) 8 16) hi).data = _
  rw [sPutLE64_subSlice_data out1 8 16 hi (by omega) (by rw [hs1]; omega)]
  rcases putLE64_getD_range out1 8 hi (by rw [hs1]; omega) with
    ⟨sz2, g8, g9, g10, g11, g12, g13, g14, g15, gpre⟩
  refine ⟨by change (putLE64 out1 8 hi).size = 16; rw [sz2, hs1], ?_⟩
  change bytesToLE128 (putLE64 out1 8 hi) = _
  rw [bytesToLE128_eq_getD]
  unfold Spec.AEAD.aesPackBytes
  rw [gpre 0 (Or.inl (by omega)), gpre 1 (Or.inl (by omega)), gpre 2 (Or.inl (by omega)),
      gpre 3 (Or.inl (by omega)), gpre 4 (Or.inl (by omega)), gpre 5 (Or.inl (by omega)),
      gpre 6 (Or.inl (by omega)), gpre 7 (Or.inl (by omega))]
  rw [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]
  have hlo0 : lo.toUInt8.toBitVec = lo.toBitVec.truncate 8 := by
    apply BitVec.eq_of_toNat_eq; simp [UInt64.toUInt8, Nat.toUInt8, UInt8.ofNat, UInt64.toNat]
  have hhi0 : hi.toUInt8.toBitVec = hi.toBitVec.truncate 8 := by
    apply BitVec.eq_of_toNat_eq; simp [UInt64.toUInt8, Nat.toUInt8, UInt8.ofNat, UInt64.toNat]
  have hbyte : ∀ (x : UInt64) (s : UInt64), (x >>> s).toUInt8.toBitVec =
      (x.toBitVec >>> (s.toBitVec % 64#64).toNat).truncate 8 := by
    intro x s
    apply BitVec.eq_of_toNat_eq
    simp only [UInt64.toUInt8, Nat.toUInt8, UInt8.ofNat, BitVec.toNat_ofNat, UInt64.toNat,
      UInt64.toBitVec_shiftRight, BitVec.toNat_setWidth]
    rfl
  have hs8 : ((8#64 : BitVec 64) % 64#64).toNat = 8 := by decide
  have hs16 : ((16#64 : BitVec 64) % 64#64).toNat = 16 := by decide
  have hs24 : ((24#64 : BitVec 64) % 64#64).toNat = 24 := by decide
  have hs32 : ((32#64 : BitVec 64) % 64#64).toNat = 32 := by decide
  have hs40 : ((40#64 : BitVec 64) % 64#64).toNat = 40 := by decide
  have hs48 : ((48#64 : BitVec 64) % 64#64).toNat = 48 := by decide
  have hs56 : ((56#64 : BitVec 64) % 64#64).toNat = 56 := by decide
  rw [hlo0, hhi0]
  simp only [hbyte]
  change (lo.toBitVec.truncate 8).zeroExtend 128 |||
         ((lo.toBitVec >>> ((8#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 8 |||
         ((lo.toBitVec >>> ((16#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 16 |||
         ((lo.toBitVec >>> ((24#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 24 |||
         ((lo.toBitVec >>> ((32#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 32 |||
         ((lo.toBitVec >>> ((40#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 40 |||
         ((lo.toBitVec >>> ((48#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 48 |||
         ((lo.toBitVec >>> ((56#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 56 |||
         (hi.toBitVec.truncate 8).zeroExtend 128 <<< 64 |||
         ((hi.toBitVec >>> ((8#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 72 |||
         ((hi.toBitVec >>> ((16#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 80 |||
         ((hi.toBitVec >>> ((24#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 88 |||
         ((hi.toBitVec >>> ((32#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 96 |||
         ((hi.toBitVec >>> ((40#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 104 |||
         ((hi.toBitVec >>> ((48#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 112 |||
         ((hi.toBitVec >>> ((56#64 : BitVec 64) % 64#64).toNat).truncate 8).zeroExtend 128 <<< 120 = _
  rw [hs8, hs16, hs24, hs32, hs40, hs48, hs56]
  bv_decide

-- Theorem 2.2: Full 128-bit AESGCMSIV.polyvalMul refines Spec.AESGCMSIV.polyvalMul128 universally.
theorem aesgcmsiv_polyvalMul_refines_spec (a b : Array UInt8) (ha : a.size = 16) (hb : b.size = 16) :
    (Spec.GoModel.AESGCMSIV.polyvalMul a b).size = 16 ∧
      bytesToLE128 (Spec.GoModel.AESGCMSIV.polyvalMul a b) =
        Spec.AESGCMSIV.polyvalMul128 (bytesToLE128 a) (bytesToLE128 b) := by
  unfold Spec.GoModel.AESGCMSIV.polyvalMul Spec.GoModel.AESGCMSIV.polyvalMulHalf
  dsimp only
  have hpair := putLE64_pair_bytesToLE128
  refine ⟨(hpair _ _).1, ?_⟩
  rw [(hpair _ _).2]
  change u128ToBV128 _ = _
  have hp64 := fun (z : Spec.GoModel.AESGCMSIV.u128) (limb : UInt64) =>
    polyvalMulHalf_loop_refines
      { lo := sGetLE64 (subSlice (sliceOf a) 0 8), hi := sGetLE64 (subSlice (sliceOf a) 8 16) }
      64 (Nat.le_refl 64) z limb
  dsimp only at hp64
  rw [show ((64 : Nat) : Int) = 64 from rfl] at hp64
  rw [hp64, hp64]
  rcases getLE64_eq_bytesToLE128_lo_hi a ha with ⟨haLo, haHi⟩
  rcases getLE64_eq_bytesToLE128_lo_hi b hb with ⟨hbLo, hbHi⟩
  have haEq : u128ToBV128 { lo := sGetLE64 (subSlice (sliceOf a) 0 8),
                            hi := sGetLE64 (subSlice (sliceOf a) 8 16) } = bytesToLE128 a := by
    unfold u128ToBV128; rw [haLo, haHi]; bv_decide
  have hz0 : u128ToBV128 ({} : Spec.GoModel.AESGCMSIV.u128) = BitVec.ofNat 128 0 := by
    unfold u128ToBV128; decide
  have hbHiEq : (sGetLE64 (subSlice (sliceOf b) 8 16)).toBitVec.zeroExtend 128 =
      bytesToLE128 b >>> 64 := by
    rw [hbHi]; bv_decide
  rw [haEq, hz0, hbHiEq, hbLo]
  have hlow64 : Spec.AESGCMSIV.polyvalMulBits 64 0#128 (bytesToLE128 a)
      (((bytesToLE128 b).truncate 64).zeroExtend 128) =
      Spec.AESGCMSIV.polyvalMulBits 64 0#128 (bytesToLE128 a) (bytesToLE128 b) := by
    apply polyvalMulBits_low_congr
    intro i hi
    simp [BitVec.getLsbD_setWidth, hi, show i < 128 by omega]
  rw [hlow64]
  unfold Spec.AESGCMSIV.polyvalMul128
  change _ = Spec.AESGCMSIV.polyvalMulBits (64 + 64) _ _ _
  rw [Spec.AESGCMSIV.polyvalMulBits_add]

#print axioms Spec.Refinement.RootCurveAEAD.aesgcmsiv_polyvalMul_refines_spec

-- Theorem 2.3: AESGCMSIV.polyvalState_updateBlock refines Spec.AESGCMSIV.polyvalUpdateBlock128.
theorem aesgcmsiv_polyvalUpdateBlock_refines_spec (p : Spec.GoModel.AESGCMSIV.polyvalState)
    (hh : p.h.size = 16) (hs : p.s.size = 16) (blk : Array UInt8) :
    let p' := Spec.GoModel.AESGCMSIV.polyvalState_updateBlock p blk
    p'.s.size = 16 ∧
      bytesToLE128 p'.s =
        Spec.AESGCMSIV.polyvalUpdateBlock128 (bytesToLE128 p.h) (bytesToLE128 p.s) (bytesToLE128 blk) := by
  have hxor : (Spec.GoModel.AESGCMSIV.xorBlock16 p.s blk).size = 16 ∧
      bytesToLE128 (Spec.GoModel.AESGCMSIV.xorBlock16 p.s blk) = bytesToLE128 p.s ^^^ bytesToLE128 blk := by
    have hinv : ∀ n : Nat, n ≤ 16 →
        let out := forRange 0 (n : Int) p.s (fun i dst => setArr dst i (getArr dst i ^^^ getArr blk i))
        out.size = 16 ∧
          (∀ j : Nat, j < n → getArr out (j : Int) = getArr p.s (j : Int) ^^^ getArr blk (j : Int)) ∧
          (∀ j : Nat, n ≤ j → getArr out (j : Int) = getArr p.s (j : Int)) := by
      intro n hn
      induction n with
      | zero =>
        dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
        exact ⟨hs, fun j hj => by omega, fun _ _ => rfl⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨hsz, hlt, hge⟩
        dsimp only
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
            forRange_succ 0 (m : Int) _ _ (by omega)]
        refine ⟨by rw [size_setArr]; exact hsz, ?_, ?_⟩
        · intro j hj
          by_cases hjm : j < m
          · rw [getArr_setArr_ne _ (m : Int) (j : Int) _ (by omega)]
            exact hlt j hjm
          · have heq : j = m := by omega
            subst heq
            rw [getArr_setArr_same _ (j : Int) _ (by omega) (by omega), hge j (Nat.le_refl j)]
        · intro j hj
          rw [getArr_setArr_ne _ (m : Int) (j : Int) _ (by omega)]
          exact hge j (by omega)
    rcases hinv 16 (Nat.le_refl 16) with ⟨hsz, hget, _⟩
    rw [show ((16 : Nat) : Int) = 16 from rfl] at hsz hget
    refine ⟨hsz, ?_⟩
    unfold bytesToLE128 Spec.GoModel.AESGCMSIV.xorBlock16
    rw [aesPackBytes_xor]
    generalize (forRange 0 16 p.s fun i dst => setArr dst i (getArr dst i ^^^ getArr blk i)) = xout at hget ⊢
    simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1 : Int) = ((1 : Nat) : Int) from rfl,
      show (2 : Int) = ((2 : Nat) : Int) from rfl, show (3 : Int) = ((3 : Nat) : Int) from rfl,
      show (4 : Int) = ((4 : Nat) : Int) from rfl, show (5 : Int) = ((5 : Nat) : Int) from rfl,
      show (6 : Int) = ((6 : Nat) : Int) from rfl, show (7 : Int) = ((7 : Nat) : Int) from rfl,
      show (8 : Int) = ((8 : Nat) : Int) from rfl, show (9 : Int) = ((9 : Nat) : Int) from rfl,
      show (10 : Int) = ((10 : Nat) : Int) from rfl, show (11 : Int) = ((11 : Nat) : Int) from rfl,
      show (12 : Int) = ((12 : Nat) : Int) from rfl, show (13 : Int) = ((13 : Nat) : Int) from rfl,
      show (14 : Int) = ((14 : Nat) : Int) from rfl, show (15 : Int) = ((15 : Nat) : Int) from rfl]
    rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
        hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
        hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
        hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hget 15 (by omega)]
    simp only [UInt8.toBitVec_xor]
  dsimp only
  unfold Spec.GoModel.AESGCMSIV.polyvalState_updateBlock Spec.AESGCMSIV.polyvalUpdateBlock128
  dsimp only
  have hmul := aesgcmsiv_polyvalMul_refines_spec (Spec.GoModel.AESGCMSIV.xorBlock16 p.s blk) p.h hxor.1 hh
  rw [hxor.2] at hmul
  exact hmul

#print axioms Spec.Refinement.RootCurveAEAD.aesgcmsiv_polyvalUpdateBlock_refines_spec

-- Theorem 2.4: Counter-block bit-31 clamping, tag preimage masking, and AES input domain separation.
theorem aesgcmsiv_counterBlock_and_tagMask_refines_spec
    (ctr tag s polyvalOut nonce : Array UInt8)
    (hctr : ctr.size = 16) (hs : s.size = 16) :
    bytesToLE128 (Spec.GoModel.AESGCMSIV.gcmsivInitCounterBlock ctr tag) =
      Spec.AESGCMSIV.gcmsivInitCounter128 (bytesToLE128 tag) ∧
    bytesToLE128 (Spec.GoModel.AESGCMSIV.gcmsivMaskTagPreimage s polyvalOut nonce) =
      Spec.AESGCMSIV.gcmsivMaskTag128 (bytesToLE128 polyvalOut) (bytesToLE96 nonce) ∧
    bytesToLE128 (Spec.GoModel.AESGCMSIV.gcmsivMaskTagPreimage s polyvalOut nonce) ≠
      bytesToLE128 (Spec.GoModel.AESGCMSIV.gcmsivInitCounterBlock ctr tag) := by
  have hbitHi : ∀ b : UInt8, (u8 (128 + remInt (u8ToInt b) 128)).toBitVec = b.toBitVec ||| 0x80#8 := by
    intro b
    have hall : checkU8Tree
        (fun u => (u8 (128 + remInt (u8ToInt u) 128)).toBitVec == (u.toBitVec ||| 0x80#8)) 8 0 = true := by
      decide
    exact eq_of_beq (forall_u8_of_tree _ hall b)
  have hbitLo : ∀ b : UInt8, (u8 (remInt (u8ToInt b) 128)).toBitVec = b.toBitVec &&& 0x7f#8 := by
    intro b
    have hall : checkU8Tree
        (fun u => (u8 (remInt (u8ToInt u) 128)).toBitVec == (u.toBitVec &&& 0x7f#8)) 8 0 = true := by
      decide
    exact eq_of_beq (forall_u8_of_tree _ hall b)
  have hInit : bytesToLE128 (Spec.GoModel.AESGCMSIV.gcmsivInitCounterBlock ctr tag) =
      Spec.AESGCMSIV.gcmsivInitCounter128 (bytesToLE128 tag) := by
    have hcopy : ∀ n : Nat, n ≤ 15 →
        let out := forRange 0 (n : Int) ctr (fun i c => setArr c i (getArr tag i))
        out.size = 16 ∧ ∀ j : Nat, j < n → getArr out (j : Int) = getArr tag (j : Int) := by
      intro n hn
      induction n with
      | zero =>
        dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
        exact ⟨hctr, fun j hj => by omega⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨hsz, hget⟩
        dsimp only
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
            forRange_succ 0 (m : Int) _ _ (by omega)]
        refine ⟨by rw [size_setArr]; exact hsz, fun j hj => ?_⟩
        by_cases hjm : j < m
        · rw [getArr_setArr_ne _ (m : Int) (j : Int) _ (by omega)]; exact hget j hjm
        · have heq : j = m := by omega
          subst heq; rw [getArr_setArr_same _ (j : Int) _ (by omega) (by omega)]
    rcases hcopy 15 (Nat.le_refl 15) with ⟨hsz, hget⟩
    rw [show ((15 : Nat) : Int) = 15 from rfl] at hsz hget
    unfold Spec.GoModel.AESGCMSIV.gcmsivInitCounterBlock bytesToLE128 Spec.AESGCMSIV.gcmsivInitCounter128
      Spec.AESGCMSIV.bit127Mask Spec.AEAD.aesPackBytes
    dsimp only
    rw [getArr_setArr_same _ 15 _ (by omega) (by rw [hsz]; omega)]
    simp only [getArr_setArr_ne _ 15 0 _ (by omega), getArr_setArr_ne _ 15 1 _ (by omega),
      getArr_setArr_ne _ 15 2 _ (by omega), getArr_setArr_ne _ 15 3 _ (by omega),
      getArr_setArr_ne _ 15 4 _ (by omega), getArr_setArr_ne _ 15 5 _ (by omega),
      getArr_setArr_ne _ 15 6 _ (by omega), getArr_setArr_ne _ 15 7 _ (by omega),
      getArr_setArr_ne _ 15 8 _ (by omega), getArr_setArr_ne _ 15 9 _ (by omega),
      getArr_setArr_ne _ 15 10 _ (by omega), getArr_setArr_ne _ 15 11 _ (by omega),
      getArr_setArr_ne _ 15 12 _ (by omega), getArr_setArr_ne _ 15 13 _ (by omega),
      getArr_setArr_ne _ 15 14 _ (by omega)]
    generalize (forRange 0 15 ctr fun i c => setArr c i (getArr tag i)) = cout at hget ⊢
    simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1 : Int) = ((1 : Nat) : Int) from rfl,
      show (2 : Int) = ((2 : Nat) : Int) from rfl, show (3 : Int) = ((3 : Nat) : Int) from rfl,
      show (4 : Int) = ((4 : Nat) : Int) from rfl, show (5 : Int) = ((5 : Nat) : Int) from rfl,
      show (6 : Int) = ((6 : Nat) : Int) from rfl, show (7 : Int) = ((7 : Nat) : Int) from rfl,
      show (8 : Int) = ((8 : Nat) : Int) from rfl, show (9 : Int) = ((9 : Nat) : Int) from rfl,
      show (10 : Int) = ((10 : Nat) : Int) from rfl, show (11 : Int) = ((11 : Nat) : Int) from rfl,
      show (12 : Int) = ((12 : Nat) : Int) from rfl, show (13 : Int) = ((13 : Nat) : Int) from rfl,
      show (14 : Int) = ((14 : Nat) : Int) from rfl]
    rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
        hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
        hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
        hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hbitHi]
    generalize ((getArr tag ((0 : Nat) : Int)).toBitVec.zeroExtend 128 |||
        ((getArr tag ((1 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 8) |||
        ((getArr tag ((2 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 16) |||
        ((getArr tag ((3 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 24) |||
        ((getArr tag ((4 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 32) |||
        ((getArr tag ((5 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 40) |||
        ((getArr tag ((6 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 48) |||
        ((getArr tag ((7 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 56) |||
        ((getArr tag ((8 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 64) |||
        ((getArr tag ((9 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 72) |||
        ((getArr tag ((10 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 80) |||
        ((getArr tag ((11 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 88) |||
        ((getArr tag ((12 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 96) |||
        ((getArr tag ((13 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 104) |||
        ((getArr tag ((14 : Nat) : Int)).toBitVec.zeroExtend 128 <<< 112)) = lo15
    generalize (getArr tag 15).toBitVec = t15
    bv_decide
  have hMask : bytesToLE128 (Spec.GoModel.AESGCMSIV.gcmsivMaskTagPreimage s polyvalOut nonce) =
      Spec.AESGCMSIV.gcmsivMaskTag128 (bytesToLE128 polyvalOut) (bytesToLE96 nonce) := by
    have hcopy : ∀ n : Nat, n ≤ 12 →
        let out := forRange 0 (n : Int) s (fun i dst => setArr dst i (getArr polyvalOut i ^^^ getArr nonce i))
        out.size = 16 ∧ ∀ j : Nat, j < n → getArr out (j : Int) = getArr polyvalOut (j : Int) ^^^ getArr nonce (j : Int) := by
      intro n hn
      induction n with
      | zero =>
        dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
        exact ⟨hs, fun j hj => by omega⟩
      | succ m ih =>
        rcases ih (by omega) with ⟨hsz, hget⟩
        dsimp only
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
            forRange_succ 0 (m : Int) _ _ (by omega)]
        refine ⟨by rw [size_setArr]; exact hsz, fun j hj => ?_⟩
        by_cases hjm : j < m
        · rw [getArr_setArr_ne _ (m : Int) (j : Int) _ (by omega)]; exact hget j hjm
        · have heq : j = m := by omega
          subst heq; rw [getArr_setArr_same _ (j : Int) _ (by omega) (by omega)]
    rcases hcopy 12 (Nat.le_refl 12) with ⟨hsz, hget⟩
    rw [show ((12 : Nat) : Int) = 12 from rfl] at hsz hget
    unfold Spec.GoModel.AESGCMSIV.gcmsivMaskTagPreimage bytesToLE128 bytesToLE96
      Spec.AESGCMSIV.gcmsivMaskTag128 Spec.AESGCMSIV.clearBit127Mask Spec.AESGCMSIV.bit127Mask
      Spec.AEAD.aesPackBytes
    dsimp only
    rw [getArr_setArr_same _ 15 _ (by omega) (by simp [size_setArr, hsz])]
    rw [getArr_setArr_ne _ 15 14 _ (by omega), getArr_setArr_same _ 14 _ (by omega) (by simp [size_setArr, hsz])]
    rw [getArr_setArr_ne _ 15 13 _ (by omega), getArr_setArr_ne _ 14 13 _ (by omega),
        getArr_setArr_same _ 13 _ (by omega) (by simp [size_setArr, hsz])]
    rw [getArr_setArr_ne _ 15 12 _ (by omega), getArr_setArr_ne _ 14 12 _ (by omega),
        getArr_setArr_ne _ 13 12 _ (by omega), getArr_setArr_same _ 12 _ (by omega) (by simp [size_setArr, hsz])]
    have hlo : ∀ k : Nat, k < 12 →
        getArr (setArr (setArr (setArr (setArr (forRange 0 12 s
          (fun i dst => setArr dst i (getArr polyvalOut i ^^^ getArr nonce i)))
          12 (getArr polyvalOut 12)) 13 (getArr polyvalOut 13)) 14 (getArr polyvalOut 14))
          15 (u8 (remInt (u8ToInt (getArr polyvalOut 15)) 128))) (k : Int) =
        getArr polyvalOut (k : Int) ^^^ getArr nonce (k : Int) := by
      intro k hk
      rw [getArr_setArr_ne _ 15 (k : Int) _ (by omega),
          getArr_setArr_ne _ 14 (k : Int) _ (by omega),
          getArr_setArr_ne _ 13 (k : Int) _ (by omega),
          getArr_setArr_ne _ 12 (k : Int) _ (by omega)]
      exact hget k hk
    generalize (setArr (setArr (setArr (setArr (forRange 0 12 s
          (fun i dst => setArr dst i (getArr polyvalOut i ^^^ getArr nonce i)))
          12 (getArr polyvalOut 12)) 13 (getArr polyvalOut 13)) 14 (getArr polyvalOut 14))
          15 (u8 (remInt (u8ToInt (getArr polyvalOut 15)) 128))) = mout at hlo ⊢
    simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1 : Int) = ((1 : Nat) : Int) from rfl,
      show (2 : Int) = ((2 : Nat) : Int) from rfl, show (3 : Int) = ((3 : Nat) : Int) from rfl,
      show (4 : Int) = ((4 : Nat) : Int) from rfl, show (5 : Int) = ((5 : Nat) : Int) from rfl,
      show (6 : Int) = ((6 : Nat) : Int) from rfl, show (7 : Int) = ((7 : Nat) : Int) from rfl,
      show (8 : Int) = ((8 : Nat) : Int) from rfl, show (9 : Int) = ((9 : Nat) : Int) from rfl,
      show (10 : Int) = ((10 : Nat) : Int) from rfl, show (11 : Int) = ((11 : Nat) : Int) from rfl]
    rw [hlo 0 (by omega), hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega),
        hlo 4 (by omega), hlo 5 (by omega), hlo 6 (by omega), hlo 7 (by omega),
        hlo 8 (by omega), hlo 9 (by omega), hlo 10 (by omega), hlo 11 (by omega), hbitLo]
    simp only [UInt8.toBitVec_xor]
    generalize (getArr polyvalOut ((0 : Nat) : Int)).toBitVec = p0; generalize (getArr polyvalOut ((1 : Nat) : Int)).toBitVec = p1
    generalize (getArr polyvalOut ((2 : Nat) : Int)).toBitVec = p2; generalize (getArr polyvalOut ((3 : Nat) : Int)).toBitVec = p3
    generalize (getArr polyvalOut ((4 : Nat) : Int)).toBitVec = p4; generalize (getArr polyvalOut ((5 : Nat) : Int)).toBitVec = p5
    generalize (getArr polyvalOut ((6 : Nat) : Int)).toBitVec = p6; generalize (getArr polyvalOut ((7 : Nat) : Int)).toBitVec = p7
    generalize (getArr polyvalOut ((8 : Nat) : Int)).toBitVec = p8; generalize (getArr polyvalOut ((9 : Nat) : Int)).toBitVec = p9
    generalize (getArr polyvalOut ((10 : Nat) : Int)).toBitVec = p10; generalize (getArr polyvalOut ((11 : Nat) : Int)).toBitVec = p11
    generalize (getArr polyvalOut 12).toBitVec = p12; generalize (getArr polyvalOut 13).toBitVec = p13
    generalize (getArr polyvalOut 14).toBitVec = p14; generalize (getArr polyvalOut 15).toBitVec = p15
    generalize (getArr nonce ((0 : Nat) : Int)).toBitVec = n0; generalize (getArr nonce ((1 : Nat) : Int)).toBitVec = n1
    generalize (getArr nonce ((2 : Nat) : Int)).toBitVec = n2; generalize (getArr nonce ((3 : Nat) : Int)).toBitVec = n3
    generalize (getArr nonce ((4 : Nat) : Int)).toBitVec = n4; generalize (getArr nonce ((5 : Nat) : Int)).toBitVec = n5
    generalize (getArr nonce ((6 : Nat) : Int)).toBitVec = n6; generalize (getArr nonce ((7 : Nat) : Int)).toBitVec = n7
    generalize (getArr nonce ((8 : Nat) : Int)).toBitVec = n8; generalize (getArr nonce ((9 : Nat) : Int)).toBitVec = n9
    generalize (getArr nonce ((10 : Nat) : Int)).toBitVec = n10; generalize (getArr nonce ((11 : Nat) : Int)).toBitVec = n11
    bv_decide
  refine ⟨hInit, hMask, ?_⟩
  rw [hInit, hMask]
  exact Spec.AESGCMSIV.gcmsiv_domain_separation_tag_vs_counter
    (bytesToLE128 polyvalOut) (bytesToLE128 tag) (bytesToLE96 nonce)

#print axioms Spec.Refinement.RootCurveAEAD.aesgcmsiv_counterBlock_and_tagMask_refines_spec

private theorem aesPackBytes_incLow32 (b0 b1 b2 b3 c0 c1 c2 c3 : BitVec 8)
    (b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8)
    (hlo : (c0.zeroExtend 32 ||| (c1.zeroExtend 32 <<< 8) ||| (c2.zeroExtend 32 <<< 16) ||| (c3.zeroExtend 32 <<< 24)) =
           (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)) + 1#32) :
    Spec.AEAD.aesPackBytes c0 c1 c2 c3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =
      Spec.AESGCMSIV.gcmsivIncCounter128
        (Spec.AEAD.aesPackBytes b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) := by
  have hsplit : ∀ (x0 x1 x2 x3 : BitVec 8) (hi : BitVec 128),
      hi &&& 0xFFFFFFFF#128 = 0#128 →
      (x0.zeroExtend 128 ||| (x1.zeroExtend 128 <<< 8) ||| (x2.zeroExtend 128 <<< 16) ||| (x3.zeroExtend 128 <<< 24) ||| hi) =
        ((x0.zeroExtend 32 ||| (x1.zeroExtend 32 <<< 8) ||| (x2.zeroExtend 32 <<< 16) ||| (x3.zeroExtend 32 <<< 24)).zeroExtend 128) ||| hi := by
    intro x0 x1 x2 x3 hi _
    have h1 : (x0.zeroExtend 128 ||| (x1.zeroExtend 128 <<< 8) ||| (x2.zeroExtend 128 <<< 16) ||| (x3.zeroExtend 128 <<< 24)) =
        (x0.zeroExtend 32 ||| (x1.zeroExtend 32 <<< 8) ||| (x2.zeroExtend 32 <<< 16) ||| (x3.zeroExtend 32 <<< 24)).zeroExtend 128 := by
      bv_decide
    rw [h1]
  have hpack : ∀ x0 x1 x2 x3 : BitVec 8,
      Spec.AEAD.aesPackBytes x0 x1 x2 x3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =
        ((x0.zeroExtend 32 ||| (x1.zeroExtend 32 <<< 8) ||| (x2.zeroExtend 32 <<< 16) ||| (x3.zeroExtend 32 <<< 24)).zeroExtend 128) |||
        ((b4.zeroExtend 128 <<< 32) ||| (b5.zeroExtend 128 <<< 40) ||| (b6.zeroExtend 128 <<< 48) ||| (b7.zeroExtend 128 <<< 56) |||
         (b8.zeroExtend 128 <<< 64) ||| (b9.zeroExtend 128 <<< 72) ||| (b10.zeroExtend 128 <<< 80) ||| (b11.zeroExtend 128 <<< 88) |||
         (b12.zeroExtend 128 <<< 96) ||| (b13.zeroExtend 128 <<< 104) ||| (b14.zeroExtend 128 <<< 112) ||| (b15.zeroExtend 128 <<< 120)) := by
    intro x0 x1 x2 x3
    unfold Spec.AEAD.aesPackBytes
    bv_decide
  let hi : BitVec 128 :=
    (b4.zeroExtend 128 <<< 32) ||| (b5.zeroExtend 128 <<< 40) ||| (b6.zeroExtend 128 <<< 48) ||| (b7.zeroExtend 128 <<< 56) |||
    (b8.zeroExtend 128 <<< 64) ||| (b9.zeroExtend 128 <<< 72) ||| (b10.zeroExtend 128 <<< 80) ||| (b11.zeroExtend 128 <<< 88) |||
    (b12.zeroExtend 128 <<< 96) ||| (b13.zeroExtend 128 <<< 104) ||| (b14.zeroExtend 128 <<< 112) ||| (b15.zeroExtend 128 <<< 120)
  have hhiZero : hi &&& 0xFFFFFFFF#128 = 0#128 := by
    dsimp only [hi]; bv_decide
  rw [hpack c0 c1 c2 c3, hpack b0 b1 b2 b3, hlo]
  unfold Spec.AESGCMSIV.gcmsivIncCounter128
  generalize (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) ||| (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)) = lo32
  change (lo32 + 1#32).zeroExtend 128 ||| hi = (lo32.zeroExtend 128 ||| hi) &&& _ ||| _
  bv_decide

-- Theorem 2.5: 32-bit LE counter increment refines Spec.AESGCMSIV.gcmsivIncCounter128
-- (including 32-bit wraparound preserving bytes 4..15 and clamped bit 127).
theorem aesgcmsiv_incCounterLE32_refines_spec (ctr : Array UInt8) (hctr : ctr.size = 16) :
    bytesToLE128 (Spec.GoModel.AESGCMSIV.incCounterLE32 ctr) =
      Spec.AESGCMSIV.gcmsivIncCounter128 (bytesToLE128 ctr) := by
  have hltU8 : ∀ x : UInt8, x < (255 : UInt8) ↔ BitVec.ult x.toBitVec 255#8 = true := by
    intro x
    constructor
    · intro h; exact decide_eq_true (Nat.lt_of_lt_of_le (UInt8.lt_iff_toNat_lt.mp h) (Nat.le_refl _))
    · intro h; exact UInt8.lt_iff_toNat_lt.mpr (of_decide_eq_true h)
  unfold Spec.GoModel.AESGCMSIV.incCounterLE32 Spec.GoModel.AESGCMSIV.gcmsivIncCounterLE32
  by_cases h0 : getArr ctr 0 < (255 : UInt8)
  · simp only [h0, decide_true, ↓reduceIte]
    unfold bytesToLE128
    rw [getArr_setArr_same _ 0 _ (by omega) (by omega)]
    simp only [getArr_setArr_ne _ 0 1 _ (by omega), getArr_setArr_ne _ 0 2 _ (by omega),
      getArr_setArr_ne _ 0 3 _ (by omega), getArr_setArr_ne _ 0 4 _ (by omega),
      getArr_setArr_ne _ 0 5 _ (by omega), getArr_setArr_ne _ 0 6 _ (by omega),
      getArr_setArr_ne _ 0 7 _ (by omega), getArr_setArr_ne _ 0 8 _ (by omega),
      getArr_setArr_ne _ 0 9 _ (by omega), getArr_setArr_ne _ 0 10 _ (by omega),
      getArr_setArr_ne _ 0 11 _ (by omega), getArr_setArr_ne _ 0 12 _ (by omega),
      getArr_setArr_ne _ 0 13 _ (by omega), getArr_setArr_ne _ 0 14 _ (by omega),
      getArr_setArr_ne _ 0 15 _ (by omega), u8_toBitVec_add, u8_one_bv]
    apply aesPackBytes_incLow32
    have h0' := (hltU8 _).mp h0
    generalize (getArr ctr 0).toBitVec = b0 at h0' ⊢
    generalize (getArr ctr 1).toBitVec = b1
    generalize (getArr ctr 2).toBitVec = b2
    generalize (getArr ctr 3).toBitVec = b3
    bv_decide
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h0eq : (getArr ctr 0).toBitVec = 255#8 := by
      have hn : ¬ (BitVec.ult (getArr ctr 0).toBitVec 255#8 = true) := fun h => h0 ((hltU8 _).mpr h)
      generalize (getArr ctr 0).toBitVec = b0 at hn ⊢; bv_decide
    rw [getArr_setArr_ne _ 0 1 _ (by omega)]
    by_cases h1 : getArr ctr 1 < (255 : UInt8)
    · simp only [h1, decide_true, ↓reduceIte]
      unfold bytesToLE128
      rw [getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega),
          getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, hctr])]
      simp only [getArr_setArr_ne _ 1 2 _ (by omega), getArr_setArr_ne _ 0 2 _ (by omega),
        getArr_setArr_ne _ 1 3 _ (by omega), getArr_setArr_ne _ 0 3 _ (by omega),
        getArr_setArr_ne _ 1 4 _ (by omega), getArr_setArr_ne _ 0 4 _ (by omega),
        getArr_setArr_ne _ 1 5 _ (by omega), getArr_setArr_ne _ 0 5 _ (by omega),
        getArr_setArr_ne _ 1 6 _ (by omega), getArr_setArr_ne _ 0 6 _ (by omega),
        getArr_setArr_ne _ 1 7 _ (by omega), getArr_setArr_ne _ 0 7 _ (by omega),
        getArr_setArr_ne _ 1 8 _ (by omega), getArr_setArr_ne _ 0 8 _ (by omega),
        getArr_setArr_ne _ 1 9 _ (by omega), getArr_setArr_ne _ 0 9 _ (by omega),
        getArr_setArr_ne _ 1 10 _ (by omega), getArr_setArr_ne _ 0 10 _ (by omega),
        getArr_setArr_ne _ 1 11 _ (by omega), getArr_setArr_ne _ 0 11 _ (by omega),
        getArr_setArr_ne _ 1 12 _ (by omega), getArr_setArr_ne _ 0 12 _ (by omega),
        getArr_setArr_ne _ 1 13 _ (by omega), getArr_setArr_ne _ 0 13 _ (by omega),
        getArr_setArr_ne _ 1 14 _ (by omega), getArr_setArr_ne _ 0 14 _ (by omega),
        getArr_setArr_ne _ 1 15 _ (by omega), getArr_setArr_ne _ 0 15 _ (by omega),
        u8_toBitVec_add, u8_zero_bv, u8_one_bv]
      apply aesPackBytes_incLow32
      have h1' := (hltU8 _).mp h1
      rw [h0eq]
      generalize (getArr ctr 1).toBitVec = b1 at h1' ⊢
      generalize (getArr ctr 2).toBitVec = b2
      generalize (getArr ctr 3).toBitVec = b3
      bv_decide
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h1eq : (getArr ctr 1).toBitVec = 255#8 := by
        have hn : ¬ (BitVec.ult (getArr ctr 1).toBitVec 255#8 = true) := fun h => h1 ((hltU8 _).mpr h)
        generalize (getArr ctr 1).toBitVec = b1 at hn ⊢; bv_decide
      rw [getArr_setArr_ne _ 1 2 _ (by omega), getArr_setArr_ne _ 0 2 _ (by omega)]
      by_cases h2 : getArr ctr 2 < (255 : UInt8)
      · simp only [h2, decide_true, ↓reduceIte]
        unfold bytesToLE128
        rw [getArr_setArr_ne _ 2 0 _ (by omega), getArr_setArr_ne _ 1 0 _ (by omega),
            getArr_setArr_same _ 0 _ (by omega) (by omega),
            getArr_setArr_ne _ 2 1 _ (by omega),
            getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, hctr]),
            getArr_setArr_same _ 2 _ (by omega) (by simp [size_setArr, hctr])]
        simp only [getArr_setArr_ne _ 2 3 _ (by omega), getArr_setArr_ne _ 1 3 _ (by omega), getArr_setArr_ne _ 0 3 _ (by omega),
          getArr_setArr_ne _ 2 4 _ (by omega), getArr_setArr_ne _ 1 4 _ (by omega), getArr_setArr_ne _ 0 4 _ (by omega),
          getArr_setArr_ne _ 2 5 _ (by omega), getArr_setArr_ne _ 1 5 _ (by omega), getArr_setArr_ne _ 0 5 _ (by omega),
          getArr_setArr_ne _ 2 6 _ (by omega), getArr_setArr_ne _ 1 6 _ (by omega), getArr_setArr_ne _ 0 6 _ (by omega),
          getArr_setArr_ne _ 2 7 _ (by omega), getArr_setArr_ne _ 1 7 _ (by omega), getArr_setArr_ne _ 0 7 _ (by omega),
          getArr_setArr_ne _ 2 8 _ (by omega), getArr_setArr_ne _ 1 8 _ (by omega), getArr_setArr_ne _ 0 8 _ (by omega),
          getArr_setArr_ne _ 2 9 _ (by omega), getArr_setArr_ne _ 1 9 _ (by omega), getArr_setArr_ne _ 0 9 _ (by omega),
          getArr_setArr_ne _ 2 10 _ (by omega), getArr_setArr_ne _ 1 10 _ (by omega), getArr_setArr_ne _ 0 10 _ (by omega),
          getArr_setArr_ne _ 2 11 _ (by omega), getArr_setArr_ne _ 1 11 _ (by omega), getArr_setArr_ne _ 0 11 _ (by omega),
          getArr_setArr_ne _ 2 12 _ (by omega), getArr_setArr_ne _ 1 12 _ (by omega), getArr_setArr_ne _ 0 12 _ (by omega),
          getArr_setArr_ne _ 2 13 _ (by omega), getArr_setArr_ne _ 1 13 _ (by omega), getArr_setArr_ne _ 0 13 _ (by omega),
          getArr_setArr_ne _ 2 14 _ (by omega), getArr_setArr_ne _ 1 14 _ (by omega), getArr_setArr_ne _ 0 14 _ (by omega),
          getArr_setArr_ne _ 2 15 _ (by omega), getArr_setArr_ne _ 1 15 _ (by omega), getArr_setArr_ne _ 0 15 _ (by omega),
          u8_toBitVec_add, u8_zero_bv, u8_one_bv]
        apply aesPackBytes_incLow32
        have h2' := (hltU8 _).mp h2
        rw [h0eq, h1eq]
        generalize (getArr ctr 2).toBitVec = b2 at h2' ⊢
        generalize (getArr ctr 3).toBitVec = b3
        bv_decide
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        have h2eq : (getArr ctr 2).toBitVec = 255#8 := by
          have hn : ¬ (BitVec.ult (getArr ctr 2).toBitVec 255#8 = true) := fun h => h2 ((hltU8 _).mpr h)
          generalize (getArr ctr 2).toBitVec = b2 at hn ⊢; bv_decide
        rw [getArr_setArr_ne _ 2 3 _ (by omega), getArr_setArr_ne _ 1 3 _ (by omega),
            getArr_setArr_ne _ 0 3 _ (by omega)]
        by_cases h3 : getArr ctr 3 < (255 : UInt8)
        · simp only [h3, decide_true, ↓reduceIte]
          unfold bytesToLE128
          rw [getArr_setArr_ne _ 3 0 _ (by omega), getArr_setArr_ne _ 2 0 _ (by omega),
              getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega),
              getArr_setArr_ne _ 3 1 _ (by omega), getArr_setArr_ne _ 2 1 _ (by omega),
              getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, hctr]),
              getArr_setArr_ne _ 3 2 _ (by omega),
              getArr_setArr_same _ 2 _ (by omega) (by simp [size_setArr, hctr]),
              getArr_setArr_same _ 3 _ (by omega) (by simp [size_setArr, hctr])]
          simp only [getArr_setArr_ne _ 3 4 _ (by omega), getArr_setArr_ne _ 2 4 _ (by omega), getArr_setArr_ne _ 1 4 _ (by omega), getArr_setArr_ne _ 0 4 _ (by omega),
            getArr_setArr_ne _ 3 5 _ (by omega), getArr_setArr_ne _ 2 5 _ (by omega), getArr_setArr_ne _ 1 5 _ (by omega), getArr_setArr_ne _ 0 5 _ (by omega),
            getArr_setArr_ne _ 3 6 _ (by omega), getArr_setArr_ne _ 2 6 _ (by omega), getArr_setArr_ne _ 1 6 _ (by omega), getArr_setArr_ne _ 0 6 _ (by omega),
            getArr_setArr_ne _ 3 7 _ (by omega), getArr_setArr_ne _ 2 7 _ (by omega), getArr_setArr_ne _ 1 7 _ (by omega), getArr_setArr_ne _ 0 7 _ (by omega),
            getArr_setArr_ne _ 3 8 _ (by omega), getArr_setArr_ne _ 2 8 _ (by omega), getArr_setArr_ne _ 1 8 _ (by omega), getArr_setArr_ne _ 0 8 _ (by omega),
            getArr_setArr_ne _ 3 9 _ (by omega), getArr_setArr_ne _ 2 9 _ (by omega), getArr_setArr_ne _ 1 9 _ (by omega), getArr_setArr_ne _ 0 9 _ (by omega),
            getArr_setArr_ne _ 3 10 _ (by omega), getArr_setArr_ne _ 2 10 _ (by omega), getArr_setArr_ne _ 1 10 _ (by omega), getArr_setArr_ne _ 0 10 _ (by omega),
            getArr_setArr_ne _ 3 11 _ (by omega), getArr_setArr_ne _ 2 11 _ (by omega), getArr_setArr_ne _ 1 11 _ (by omega), getArr_setArr_ne _ 0 11 _ (by omega),
            getArr_setArr_ne _ 3 12 _ (by omega), getArr_setArr_ne _ 2 12 _ (by omega), getArr_setArr_ne _ 1 12 _ (by omega), getArr_setArr_ne _ 0 12 _ (by omega),
            getArr_setArr_ne _ 3 13 _ (by omega), getArr_setArr_ne _ 2 13 _ (by omega), getArr_setArr_ne _ 1 13 _ (by omega), getArr_setArr_ne _ 0 13 _ (by omega),
            getArr_setArr_ne _ 3 14 _ (by omega), getArr_setArr_ne _ 2 14 _ (by omega), getArr_setArr_ne _ 1 14 _ (by omega), getArr_setArr_ne _ 0 14 _ (by omega),
            getArr_setArr_ne _ 3 15 _ (by omega), getArr_setArr_ne _ 2 15 _ (by omega), getArr_setArr_ne _ 1 15 _ (by omega), getArr_setArr_ne _ 0 15 _ (by omega),
            u8_toBitVec_add, u8_zero_bv, u8_one_bv]
          apply aesPackBytes_incLow32
          have h3' := (hltU8 _).mp h3
          rw [h0eq, h1eq, h2eq]
          generalize (getArr ctr 3).toBitVec = b3 at h3' ⊢
          bv_decide
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h3eq : (getArr ctr 3).toBitVec = 255#8 := by
            have hn : ¬ (BitVec.ult (getArr ctr 3).toBitVec 255#8 = true) := fun h => h3 ((hltU8 _).mpr h)
            generalize (getArr ctr 3).toBitVec = b3 at hn ⊢; bv_decide
          unfold bytesToLE128
          rw [getArr_setArr_ne _ 3 0 _ (by omega), getArr_setArr_ne _ 2 0 _ (by omega),
              getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega),
              getArr_setArr_ne _ 3 1 _ (by omega), getArr_setArr_ne _ 2 1 _ (by omega),
              getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, hctr]),
              getArr_setArr_ne _ 3 2 _ (by omega),
              getArr_setArr_same _ 2 _ (by omega) (by simp [size_setArr, hctr]),
              getArr_setArr_same _ 3 _ (by omega) (by simp [size_setArr, hctr])]
          simp only [getArr_setArr_ne _ 3 4 _ (by omega), getArr_setArr_ne _ 2 4 _ (by omega), getArr_setArr_ne _ 1 4 _ (by omega), getArr_setArr_ne _ 0 4 _ (by omega),
            getArr_setArr_ne _ 3 5 _ (by omega), getArr_setArr_ne _ 2 5 _ (by omega), getArr_setArr_ne _ 1 5 _ (by omega), getArr_setArr_ne _ 0 5 _ (by omega),
            getArr_setArr_ne _ 3 6 _ (by omega), getArr_setArr_ne _ 2 6 _ (by omega), getArr_setArr_ne _ 1 6 _ (by omega), getArr_setArr_ne _ 0 6 _ (by omega),
            getArr_setArr_ne _ 3 7 _ (by omega), getArr_setArr_ne _ 2 7 _ (by omega), getArr_setArr_ne _ 1 7 _ (by omega), getArr_setArr_ne _ 0 7 _ (by omega),
            getArr_setArr_ne _ 3 8 _ (by omega), getArr_setArr_ne _ 2 8 _ (by omega), getArr_setArr_ne _ 1 8 _ (by omega), getArr_setArr_ne _ 0 8 _ (by omega),
            getArr_setArr_ne _ 3 9 _ (by omega), getArr_setArr_ne _ 2 9 _ (by omega), getArr_setArr_ne _ 1 9 _ (by omega), getArr_setArr_ne _ 0 9 _ (by omega),
            getArr_setArr_ne _ 3 10 _ (by omega), getArr_setArr_ne _ 2 10 _ (by omega), getArr_setArr_ne _ 1 10 _ (by omega), getArr_setArr_ne _ 0 10 _ (by omega),
            getArr_setArr_ne _ 3 11 _ (by omega), getArr_setArr_ne _ 2 11 _ (by omega), getArr_setArr_ne _ 1 11 _ (by omega), getArr_setArr_ne _ 0 11 _ (by omega),
            getArr_setArr_ne _ 3 12 _ (by omega), getArr_setArr_ne _ 2 12 _ (by omega), getArr_setArr_ne _ 1 12 _ (by omega), getArr_setArr_ne _ 0 12 _ (by omega),
            getArr_setArr_ne _ 3 13 _ (by omega), getArr_setArr_ne _ 2 13 _ (by omega), getArr_setArr_ne _ 1 13 _ (by omega), getArr_setArr_ne _ 0 13 _ (by omega),
            getArr_setArr_ne _ 3 14 _ (by omega), getArr_setArr_ne _ 2 14 _ (by omega), getArr_setArr_ne _ 1 14 _ (by omega), getArr_setArr_ne _ 0 14 _ (by omega),
            getArr_setArr_ne _ 3 15 _ (by omega), getArr_setArr_ne _ 2 15 _ (by omega), getArr_setArr_ne _ 1 15 _ (by omega), getArr_setArr_ne _ 0 15 _ (by omega),
            u8_zero_bv]
          apply aesPackBytes_incLow32
          rw [h0eq, h1eq, h2eq, h3eq]
          bv_decide

#print axioms Spec.Refinement.RootCurveAEAD.aesgcmsiv_incCounterLE32_refines_spec

-- =============================================================================
-- 3. XAES-256-GCM (C2SP): CMAC K1 GF(2^128) Doubling & KDF Block Refinement
-- =============================================================================

-- Theorem 3.1: XAES256GCM.cmacDeriveK1 refines Spec.BoxProtocols.gf128Double for ALL 16-byte inputs.
theorem xaes_cmacDeriveK1_refines_spec (k1 l : Array UInt8) (hk1 : k1.size = 16) :
    bytesToBE128 (Spec.GoModel.XAES256GCM.cmacDeriveK1 k1 l) =
      Spec.BoxProtocols.gf128Double (bytesToBE128 l) := by
  have hloop : ∀ n : Nat, n ≤ 15 →
      let out := forRange 0 (n : Int) k1 (fun i acc =>
        setArr acc i (shlU8 (getArr l i) 1 ||| shrU8 (getArr l (i + 1)) 7))
      out.size = 16 ∧ ∀ j : Nat, j < n →
        getArr out (j : Int) = shlU8 (getArr l (j : Int)) 1 ||| shrU8 (getArr l ((j + 1 : Nat) : Int)) 7 := by
    intro n hn
    induction n with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      exact ⟨hk1, fun j hj => by omega⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨hsz, hget⟩
      dsimp only
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
          forRange_succ 0 (m : Int) _ _ (by omega)]
      refine ⟨by rw [size_setArr]; exact hsz, fun j hj => ?_⟩
      by_cases hjm : j < m
      · rw [getArr_setArr_ne _ (m : Int) (j : Int) _ (by omega)]; exact hget j hjm
      · have heq : j = m := by omega
        subst heq; rw [getArr_setArr_same _ (j : Int) _ (by omega) (by omega)]
        rw [show (j : Int) + 1 = ((j + 1 : Nat) : Int) by omega]
  rcases hloop 15 (Nat.le_refl 15) with ⟨hsz, hget⟩
  rw [show ((15 : Nat) : Int) = 15 from rfl] at hsz hget
  unfold Spec.GoModel.XAES256GCM.cmacDeriveK1 bytesToBE128 Spec.BoxProtocols.gf128Double
  dsimp only
  rw [getArr_setArr_same _ 15 _ (by omega) (by rw [hsz]; omega)]
  simp only [getArr_setArr_ne _ 15 0 _ (by omega), getArr_setArr_ne _ 15 1 _ (by omega),
    getArr_setArr_ne _ 15 2 _ (by omega), getArr_setArr_ne _ 15 3 _ (by omega),
    getArr_setArr_ne _ 15 4 _ (by omega), getArr_setArr_ne _ 15 5 _ (by omega),
    getArr_setArr_ne _ 15 6 _ (by omega), getArr_setArr_ne _ 15 7 _ (by omega),
    getArr_setArr_ne _ 15 8 _ (by omega), getArr_setArr_ne _ 15 9 _ (by omega),
    getArr_setArr_ne _ 15 10 _ (by omega), getArr_setArr_ne _ 15 11 _ (by omega),
    getArr_setArr_ne _ 15 12 _ (by omega), getArr_setArr_ne _ 15 13 _ (by omega),
    getArr_setArr_ne _ 15 14 _ (by omega)]
  generalize (forRange 0 15 k1 fun i acc =>
    setArr acc i (shlU8 (getArr l i) 1 ||| shrU8 (getArr l (i + 1)) 7)) = k1out at hget ⊢
  simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1 : Int) = ((1 : Nat) : Int) from rfl,
    show (2 : Int) = ((2 : Nat) : Int) from rfl, show (3 : Int) = ((3 : Nat) : Int) from rfl,
    show (4 : Int) = ((4 : Nat) : Int) from rfl, show (5 : Int) = ((5 : Nat) : Int) from rfl,
    show (6 : Int) = ((6 : Nat) : Int) from rfl, show (7 : Int) = ((7 : Nat) : Int) from rfl,
    show (8 : Int) = ((8 : Nat) : Int) from rfl, show (9 : Int) = ((9 : Nat) : Int) from rfl,
    show (10 : Int) = ((10 : Nat) : Int) from rfl, show (11 : Int) = ((11 : Nat) : Int) from rfl,
    show (12 : Int) = ((12 : Nat) : Int) from rfl, show (13 : Int) = ((13 : Nat) : Int) from rfl,
    show (14 : Int) = ((14 : Nat) : Int) from rfl]
  rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
      hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
      hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
      hget 12 (by omega), hget 13 (by omega), hget 14 (by omega)]
  have h135 : (135 : UInt8).toBitVec = 135#8 := rfl
  simp only [show ((15 : Nat) : Int) = 15 from rfl, UInt8.toBitVec_or, UInt8.toBitVec_xor,
    UInt8.toBitVec_and, u8_toBitVec_sub, u8_zero_bv, h135]
  simp only [u8_shl_nat_toBitVec _ 1 (by omega), u8_shr_nat_toBitVec _ 7 (by omega)]
  generalize (getArr l ((0 : Nat) : Int)).toBitVec = l0; generalize (getArr l ((1 : Nat) : Int)).toBitVec = l1
  generalize (getArr l ((2 : Nat) : Int)).toBitVec = l2; generalize (getArr l ((3 : Nat) : Int)).toBitVec = l3
  generalize (getArr l ((4 : Nat) : Int)).toBitVec = l4; generalize (getArr l ((5 : Nat) : Int)).toBitVec = l5
  generalize (getArr l ((6 : Nat) : Int)).toBitVec = l6; generalize (getArr l ((7 : Nat) : Int)).toBitVec = l7
  generalize (getArr l ((8 : Nat) : Int)).toBitVec = l8; generalize (getArr l ((9 : Nat) : Int)).toBitVec = l9
  generalize (getArr l ((10 : Nat) : Int)).toBitVec = l10; generalize (getArr l ((11 : Nat) : Int)).toBitVec = l11
  generalize (getArr l ((12 : Nat) : Int)).toBitVec = l12; generalize (getArr l ((13 : Nat) : Int)).toBitVec = l13
  generalize (getArr l ((14 : Nat) : Int)).toBitVec = l14; generalize (getArr l 15).toBitVec = l15
  bv_decide

#print axioms Spec.Refinement.RootCurveAEAD.xaes_cmacDeriveK1_refines_spec

-- Theorem 3.2: XAES256GCM.xaesPrepareKDFBlocks refines Spec.BoxProtocols.xaesKDFBlock1/2
-- and produces strictly distinct KDF input blocks for all keys and 96-bit prefixes.
theorem xaes_prepareKDFBlocks_refines_spec (m1 m2 k1 n1 : Array UInt8)
    (hm1 : m1.size = 16) (hm2 : m2.size = 16) :
    let res := Spec.GoModel.XAES256GCM.xaesPrepareKDFBlocks m1 m2 k1 n1
    bytesToBE128 res.1 = Spec.BoxProtocols.xaesKDFBlock1 (bytesToBE128 k1) (bytesToBE96 n1) ∧
    bytesToBE128 res.2 = Spec.BoxProtocols.xaesKDFBlock2 (bytesToBE128 k1) (bytesToBE96 n1) ∧
    res.1 ≠ res.2 := by
  have hloop : ∀ (a1 a2 : Array UInt8), a1.size = 16 → a2.size = 16 →
      ∀ n : Nat, n ≤ 12 →
      let out := forRange 0 (n : Int) (a1, a2) (fun i (p1, p2) =>
        let b := getArr n1 i
        let k := getArr k1 (4 + i)
        (setArr p1 (4 + i) (b ^^^ k), setArr p2 (4 + i) (b ^^^ k)))
      out.1.size = 16 ∧ out.2.size = 16 ∧
      (∀ j : Nat, j < 4 → getArr out.1 (j : Int) = getArr a1 (j : Int) ∧
                          getArr out.2 (j : Int) = getArr a2 (j : Int)) ∧
      (∀ j : Nat, j < n → getArr out.1 ((4 + j : Nat) : Int) = getArr n1 (j : Int) ^^^ getArr k1 ((4 + j : Nat) : Int) ∧
                          getArr out.2 ((4 + j : Nat) : Int) = getArr n1 (j : Int) ^^^ getArr k1 ((4 + j : Nat) : Int)) := by
    intro a1 a2 ha1 ha2 n hn
    induction n with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      exact ⟨ha1, ha2, fun _ _ => ⟨rfl, rfl⟩, fun j hj => by omega⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨s1, s2, hpre, htail⟩
      dsimp only
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
          forRange_succ 0 (m : Int) _ _ (by omega)]
      refine ⟨by rw [size_setArr]; exact s1, by rw [size_setArr]; exact s2, ?_, ?_⟩
      · intro j hj
        rw [getArr_setArr_ne _ (4 + (m : Int)) (j : Int) _ (by omega),
            getArr_setArr_ne _ (4 + (m : Int)) (j : Int) _ (by omega)]
        exact hpre j hj
      · intro j hj
        by_cases hjm : j < m
        · rw [getArr_setArr_ne _ (4 + (m : Int)) ((4 + j : Nat) : Int) _ (by omega),
              getArr_setArr_ne _ (4 + (m : Int)) ((4 + j : Nat) : Int) _ (by omega)]
          exact htail j hjm
        · have heq : j = m := by omega
          subst heq
          have hi : (4 : Int) + (j : Int) = ((4 + j : Nat) : Int) := by omega
          rw [hi, getArr_setArr_same _ ((4 + j : Nat) : Int) _ (by omega) (by rw [s1]; omega),
              getArr_setArr_same _ ((4 + j : Nat) : Int) _ (by omega) (by rw [s2]; omega)]
          exact ⟨rfl, rfl⟩
  dsimp only
  unfold Spec.GoModel.XAES256GCM.xaesPrepareKDFBlocks
  dsimp only
  have ha1 : (setArr (setArr (setArr (setArr m1 0 (0 ^^^ getArr k1 0)) 1 (1 ^^^ getArr k1 1))
      2 (88 ^^^ getArr k1 2)) 3 (0 ^^^ getArr k1 3)).size = 16 := by simp [size_setArr, hm1]
  have ha2 : (setArr (setArr (setArr (setArr m2 0 (0 ^^^ getArr k1 0)) 1 (2 ^^^ getArr k1 1))
      2 (88 ^^^ getArr k1 2)) 3 (0 ^^^ getArr k1 3)).size = 16 := by simp [size_setArr, hm2]
  rcases hloop _ _ ha1 ha2 12 (Nat.le_refl 12) with ⟨_, _, hpre, htail⟩
  rw [show ((12 : Nat) : Int) = 12 from rfl] at hpre htail
  have h1 : bytesToBE128 (forRange 0 12
      (setArr (setArr (setArr (setArr m1 0 (0 ^^^ getArr k1 0)) 1 (1 ^^^ getArr k1 1)) 2 (88 ^^^ getArr k1 2)) 3 (0 ^^^ getArr k1 3),
       setArr (setArr (setArr (setArr m2 0 (0 ^^^ getArr k1 0)) 1 (2 ^^^ getArr k1 1)) 2 (88 ^^^ getArr k1 2)) 3 (0 ^^^ getArr k1 3))
      (fun i (p1, p2) => let b := getArr n1 i; let k := getArr k1 (4 + i);
        (setArr p1 (4 + i) (b ^^^ k), setArr p2 (4 + i) (b ^^^ k)))).1 =
      Spec.BoxProtocols.xaesKDFBlock1 (bytesToBE128 k1) (bytesToBE96 n1) := by
    have hp0 := (hpre 0 (by omega)).1; have hp1 := (hpre 1 (by omega)).1
    have hp2 := (hpre 2 (by omega)).1; have hp3 := (hpre 3 (by omega)).1
    have ht0 := (htail 0 (by omega)).1; have ht1 := (htail 1 (by omega)).1
    have ht2 := (htail 2 (by omega)).1; have ht3 := (htail 3 (by omega)).1
    have ht4 := (htail 4 (by omega)).1; have ht5 := (htail 5 (by omega)).1
    have ht6 := (htail 6 (by omega)).1; have ht7 := (htail 7 (by omega)).1
    have ht8 := (htail 8 (by omega)).1; have ht9 := (htail 9 (by omega)).1
    have ht10 := (htail 10 (by omega)).1; have ht11 := (htail 11 (by omega)).1
    change getArr _ 0 = getArr _ 0 at hp0; change getArr _ 1 = getArr _ 1 at hp1
    change getArr _ 2 = getArr _ 2 at hp2; change getArr _ 3 = getArr _ 3 at hp3
    change getArr _ 4 = getArr n1 0 ^^^ getArr k1 4 at ht0
    change getArr _ 5 = getArr n1 1 ^^^ getArr k1 5 at ht1
    change getArr _ 6 = getArr n1 2 ^^^ getArr k1 6 at ht2
    change getArr _ 7 = getArr n1 3 ^^^ getArr k1 7 at ht3
    change getArr _ 8 = getArr n1 4 ^^^ getArr k1 8 at ht4
    change getArr _ 9 = getArr n1 5 ^^^ getArr k1 9 at ht5
    change getArr _ 10 = getArr n1 6 ^^^ getArr k1 10 at ht6
    change getArr _ 11 = getArr n1 7 ^^^ getArr k1 11 at ht7
    change getArr _ 12 = getArr n1 8 ^^^ getArr k1 12 at ht8
    change getArr _ 13 = getArr n1 9 ^^^ getArr k1 13 at ht9
    change getArr _ 14 = getArr n1 10 ^^^ getArr k1 14 at ht10
    change getArr _ 15 = getArr n1 11 ^^^ getArr k1 15 at ht11
    unfold bytesToBE128 bytesToBE96 Spec.BoxProtocols.xaesKDFBlock1
    rw [hp0, hp1, hp2, hp3, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11]
    rw [getArr_setArr_ne _ 3 0 _ (by omega), getArr_setArr_ne _ 2 0 _ (by omega),
        getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega),
        getArr_setArr_ne _ 3 1 _ (by omega), getArr_setArr_ne _ 2 1 _ (by omega),
        getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, hm1]),
        getArr_setArr_ne _ 3 2 _ (by omega),
        getArr_setArr_same _ 2 _ (by omega) (by simp [size_setArr, hm1]),
        getArr_setArr_same _ 3 _ (by omega) (by simp [size_setArr, hm1])]
    have h88 : (88 : UInt8).toBitVec = 88#8 := rfl
    simp only [UInt8.toBitVec_xor, u8_zero_bv, u8_one_bv, h88]
    generalize (getArr k1 0).toBitVec = k0; generalize (getArr k1 1).toBitVec = k1b
    generalize (getArr k1 2).toBitVec = k2; generalize (getArr k1 3).toBitVec = k3
    generalize (getArr k1 4).toBitVec = k4; generalize (getArr k1 5).toBitVec = k5
    generalize (getArr k1 6).toBitVec = k6; generalize (getArr k1 7).toBitVec = k7
    generalize (getArr k1 8).toBitVec = k8; generalize (getArr k1 9).toBitVec = k9
    generalize (getArr k1 10).toBitVec = k10; generalize (getArr k1 11).toBitVec = k11
    generalize (getArr k1 12).toBitVec = k12; generalize (getArr k1 13).toBitVec = k13
    generalize (getArr k1 14).toBitVec = k14; generalize (getArr k1 15).toBitVec = k15
    generalize (getArr n1 0).toBitVec = n0; generalize (getArr n1 1).toBitVec = n1b
    generalize (getArr n1 2).toBitVec = n2; generalize (getArr n1 3).toBitVec = n3
    generalize (getArr n1 4).toBitVec = n4; generalize (getArr n1 5).toBitVec = n5
    generalize (getArr n1 6).toBitVec = n6; generalize (getArr n1 7).toBitVec = n7
    generalize (getArr n1 8).toBitVec = n8; generalize (getArr n1 9).toBitVec = n9
    generalize (getArr n1 10).toBitVec = n10; generalize (getArr n1 11).toBitVec = n11
    bv_decide
  have h2 : bytesToBE128 (forRange 0 12
      (setArr (setArr (setArr (setArr m1 0 (0 ^^^ getArr k1 0)) 1 (1 ^^^ getArr k1 1)) 2 (88 ^^^ getArr k1 2)) 3 (0 ^^^ getArr k1 3),
       setArr (setArr (setArr (setArr m2 0 (0 ^^^ getArr k1 0)) 1 (2 ^^^ getArr k1 1)) 2 (88 ^^^ getArr k1 2)) 3 (0 ^^^ getArr k1 3))
      (fun i (p1, p2) => let b := getArr n1 i; let k := getArr k1 (4 + i);
        (setArr p1 (4 + i) (b ^^^ k), setArr p2 (4 + i) (b ^^^ k)))).2 =
      Spec.BoxProtocols.xaesKDFBlock2 (bytesToBE128 k1) (bytesToBE96 n1) := by
    have hp0 := (hpre 0 (by omega)).2; have hp1 := (hpre 1 (by omega)).2
    have hp2 := (hpre 2 (by omega)).2; have hp3 := (hpre 3 (by omega)).2
    have ht0 := (htail 0 (by omega)).2; have ht1 := (htail 1 (by omega)).2
    have ht2 := (htail 2 (by omega)).2; have ht3 := (htail 3 (by omega)).2
    have ht4 := (htail 4 (by omega)).2; have ht5 := (htail 5 (by omega)).2
    have ht6 := (htail 6 (by omega)).2; have ht7 := (htail 7 (by omega)).2
    have ht8 := (htail 8 (by omega)).2; have ht9 := (htail 9 (by omega)).2
    have ht10 := (htail 10 (by omega)).2; have ht11 := (htail 11 (by omega)).2
    change getArr _ 0 = getArr _ 0 at hp0; change getArr _ 1 = getArr _ 1 at hp1
    change getArr _ 2 = getArr _ 2 at hp2; change getArr _ 3 = getArr _ 3 at hp3
    change getArr _ 4 = getArr n1 0 ^^^ getArr k1 4 at ht0
    change getArr _ 5 = getArr n1 1 ^^^ getArr k1 5 at ht1
    change getArr _ 6 = getArr n1 2 ^^^ getArr k1 6 at ht2
    change getArr _ 7 = getArr n1 3 ^^^ getArr k1 7 at ht3
    change getArr _ 8 = getArr n1 4 ^^^ getArr k1 8 at ht4
    change getArr _ 9 = getArr n1 5 ^^^ getArr k1 9 at ht5
    change getArr _ 10 = getArr n1 6 ^^^ getArr k1 10 at ht6
    change getArr _ 11 = getArr n1 7 ^^^ getArr k1 11 at ht7
    change getArr _ 12 = getArr n1 8 ^^^ getArr k1 12 at ht8
    change getArr _ 13 = getArr n1 9 ^^^ getArr k1 13 at ht9
    change getArr _ 14 = getArr n1 10 ^^^ getArr k1 14 at ht10
    change getArr _ 15 = getArr n1 11 ^^^ getArr k1 15 at ht11
    unfold bytesToBE128 bytesToBE96 Spec.BoxProtocols.xaesKDFBlock2
    rw [hp0, hp1, hp2, hp3, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11]
    rw [getArr_setArr_ne _ 3 0 _ (by omega), getArr_setArr_ne _ 2 0 _ (by omega),
        getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega),
        getArr_setArr_ne _ 3 1 _ (by omega), getArr_setArr_ne _ 2 1 _ (by omega),
        getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, hm2]),
        getArr_setArr_ne _ 3 2 _ (by omega),
        getArr_setArr_same _ 2 _ (by omega) (by simp [size_setArr, hm2]),
        getArr_setArr_same _ 3 _ (by omega) (by simp [size_setArr, hm2])]
    have h2b : (2 : UInt8).toBitVec = 2#8 := rfl
    have h88 : (88 : UInt8).toBitVec = 88#8 := rfl
    simp only [UInt8.toBitVec_xor, u8_zero_bv, h2b, h88]
    generalize (getArr k1 0).toBitVec = k0; generalize (getArr k1 1).toBitVec = k1b
    generalize (getArr k1 2).toBitVec = k2; generalize (getArr k1 3).toBitVec = k3
    generalize (getArr k1 4).toBitVec = k4; generalize (getArr k1 5).toBitVec = k5
    generalize (getArr k1 6).toBitVec = k6; generalize (getArr k1 7).toBitVec = k7
    generalize (getArr k1 8).toBitVec = k8; generalize (getArr k1 9).toBitVec = k9
    generalize (getArr k1 10).toBitVec = k10; generalize (getArr k1 11).toBitVec = k11
    generalize (getArr k1 12).toBitVec = k12; generalize (getArr k1 13).toBitVec = k13
    generalize (getArr k1 14).toBitVec = k14; generalize (getArr k1 15).toBitVec = k15
    generalize (getArr n1 0).toBitVec = n0; generalize (getArr n1 1).toBitVec = n1b
    generalize (getArr n1 2).toBitVec = n2; generalize (getArr n1 3).toBitVec = n3
    generalize (getArr n1 4).toBitVec = n4; generalize (getArr n1 5).toBitVec = n5
    generalize (getArr n1 6).toBitVec = n6; generalize (getArr n1 7).toBitVec = n7
    generalize (getArr n1 8).toBitVec = n8; generalize (getArr n1 9).toBitVec = n9
    generalize (getArr n1 10).toBitVec = n10; generalize (getArr n1 11).toBitVec = n11
    bv_decide
  refine ⟨h1, h2, ?_⟩
  intro heq
  have hbv := congrArg bytesToBE128 heq
  rw [h1, h2] at hbv
  exact (Spec.BoxProtocols.xaesKDFBlocks_distinct (bytesToBE128 k1) (bytesToBE96 n1)).1 hbv

#print axioms Spec.Refinement.RootCurveAEAD.xaes_prepareKDFBlocks_refines_spec

-- =============================================================================
-- 4. X448 (RFC 7748): Scalar Clamping, CSwap, Goldilocks Field & Ladder Refinement
-- =============================================================================

private theorem subtle_isNonZeroU32_u8 (swap : UInt8) :
    Spec.GoModel.SubtleExt.IsNonZeroU32 (u8ToU32 swap) = if swap == 0 then 0 else 1 := by
  have hall : checkU8Tree
      (fun u => Spec.GoModel.SubtleExt.IsNonZeroU32 (u8ToU32 u) == (if u == 0 then 0 else 1))
      8 0 = true := by
    decide
  exact eq_of_beq (forall_u8_of_tree _ hall swap)

-- Theorem 4.1: X448.x448ClampScalarCopy refines Spec.X448.x448ClampLow/High and preserves bytes 1..54.
theorem x448_clampScalarCopy_refines_spec (dst src : Array UInt8) (hdst : dst.size = 56) :
    let out := Spec.GoModel.X448.x448ClampScalarCopy dst src
    out.size = 56 ∧
      (getArr out 0).toBitVec = Spec.X448.x448ClampLow (getArr src 0).toBitVec ∧
      (getArr out 55).toBitVec = Spec.X448.x448ClampHigh (getArr src 55).toBitVec ∧
      ((getArr out 0).toBitVec &&& BitVec.ofNat 8 0x03) = BitVec.ofNat 8 0 ∧
      ((getArr out 55).toBitVec &&& BitVec.ofNat 8 0x80) = BitVec.ofNat 8 0x80 ∧
      ∀ k : Nat, 1 ≤ k → k < 55 → getArr out (k : Int) = getArr src (k : Int) := by
  have hcopy : ∀ n : Nat, n ≤ 54 →
      let mid := forRange 1 (1 + (n : Int)) dst (fun i d => setArr d i (getArr src i))
      mid.size = 56 ∧ ∀ k : Nat, 1 ≤ k → k < 1 + n → getArr mid (k : Int) = getArr src (k : Int) := by
    intro n hn
    induction n with
    | zero =>
      dsimp only; rw [show (1 : Int) + ((0 : Nat) : Int) = 1 from rfl, forRange_empty 1 1 _ _ (by omega)]
      exact ⟨hdst, fun k hk1 hk2 => by omega⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨hsz, hget⟩
      dsimp only
      rw [show (1 : Int) + ((m + 1 : Nat) : Int) = (1 + (m : Int)) + 1 by omega,
          forRange_succ 1 (1 + (m : Int)) _ _ (by omega)]
      refine ⟨by rw [size_setArr]; exact hsz, fun k hk1 hk2 => ?_⟩
      by_cases hkm : k < 1 + m
      · rw [getArr_setArr_ne _ (1 + (m : Int)) (k : Int) _ (by omega)]
        exact hget k hk1 hkm
      · have heq : (k : Int) = 1 + (m : Int) := by omega
        rw [heq, getArr_setArr_same _ (1 + (m : Int)) _ (by omega) (by omega)]
  rcases hcopy 54 (Nat.le_refl 54) with ⟨hsz, hmid⟩
  have h55 : (1 : Int) + ((54 : Nat) : Int) = 55 := rfl
  rw [h55] at hsz hmid
  dsimp only
  unfold Spec.GoModel.X448.x448ClampScalarCopy Spec.GoModel.Kernels.X448ClampLow
    Spec.GoModel.Kernels.X448ClampHigh
  dsimp only
  have hc0 : (getArr src 0 &&& (252 : UInt8)).toBitVec = Spec.X448.x448ClampLow (getArr src 0).toBitVec := by
    unfold Spec.X448.x448ClampLow; rw [UInt8.toBitVec_and]; rfl
  have hc55 : (getArr src 55 ||| (128 : UInt8)).toBitVec = Spec.X448.x448ClampHigh (getArr src 55).toBitVec := by
    unfold Spec.X448.x448ClampHigh; rw [UInt8.toBitVec_or]; rfl
  refine ⟨by simp only [size_setArr, hsz], ?_, ?_, ?_, ?_, ?_⟩
  · rw [getArr_setArr_ne _ 55 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega), hc0]
  · rw [getArr_setArr_same _ 55 _ (by omega) (by simp [size_setArr, hsz]), hc55]
  · rw [getArr_setArr_ne _ 55 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega), hc0]
    exact (Spec.X448.x448ClampLow_spec _).1
  · rw [getArr_setArr_same _ 55 _ (by omega) (by simp [size_setArr, hsz]), hc55]
    exact (Spec.X448.x448ClampHigh_spec _).1
  · intro k hk1 hk55
    rw [getArr_setArr_ne _ 55 (k : Int) _ (by omega),
        getArr_setArr_ne _ 0 (k : Int) _ (by omega)]
    exact hmid k hk1 hk55

#print axioms Spec.Refinement.RootCurveAEAD.x448_clampScalarCopy_refines_spec

-- Theorem 4.2: Kernels.X448CSwapLimb and X448.feCSwap refine Spec.X448.x448CSwapStep.
theorem x448_feCSwap_refines_spec (swap : UInt8) (a b : Spec.GoModel.X448.fieldElem)
    (ha : a.size = 8) (hb : b.size = 8) :
    (∀ x y s : UInt64,
      (Spec.GoModel.Kernels.X448CSwapLimb x y s).toBitVec =
        Spec.X448.x448CSwapStep x.toBitVec y.toBitVec s.toBitVec) ∧
    (Spec.GoModel.X448.feCSwap swap a b = if swap == 0 then (a, b) else (b, a)) := by
  have hlimb : ∀ x y s : UInt64,
      (Spec.GoModel.Kernels.X448CSwapLimb x y s).toBitVec =
        Spec.X448.x448CSwapStep x.toBitVec y.toBitVec s.toBitVec := by
    intro x y s
    unfold Spec.GoModel.Kernels.X448CSwapLimb Spec.X448.x448CSwapStep
    dsimp only
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, u64_toBitVec_sub]
    rfl
  refine ⟨hlimb, ?_⟩
  unfold Spec.GoModel.X448.feCSwap
  rw [subtle_isNonZeroU32_u8]
  have hloop : ∀ (s : UInt64) (n : Nat), n ≤ 8 →
      let res := forRange 0 (n : Int) (a, b) (fun i (p, q) =>
        let ai := getArr p i; let bi := getArr q i
        (setArr p i (Spec.GoModel.Kernels.X448CSwapLimb ai bi s),
         setArr q i (Spec.GoModel.Kernels.X448CSwapLimb bi ai s)))
      res.1.size = 8 ∧ res.2.size = 8 ∧
      (∀ k : Nat, k < n →
        getArr res.1 (k : Int) = Spec.GoModel.Kernels.X448CSwapLimb (getArr a (k : Int)) (getArr b (k : Int)) s ∧
        getArr res.2 (k : Int) = Spec.GoModel.Kernels.X448CSwapLimb (getArr b (k : Int)) (getArr a (k : Int)) s) ∧
      (∀ k : Nat, n ≤ k → getArr res.1 (k : Int) = getArr a (k : Int) ∧
                          getArr res.2 (k : Int) = getArr b (k : Int)) := by
    intro s n hn
    induction n with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      exact ⟨ha, hb, fun k hk => by omega, fun _ _ => ⟨rfl, rfl⟩⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨s1, s2, hlt, hge⟩
      dsimp only
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
          forRange_succ 0 (m : Int) _ _ (by omega)]
      refine ⟨by rw [size_setArr]; exact s1, by rw [size_setArr]; exact s2, ?_, ?_⟩
      · intro k hk
        by_cases hkm : k < m
        · rw [getArr_setArr_ne _ (m : Int) (k : Int) _ (by omega),
              getArr_setArr_ne _ (m : Int) (k : Int) _ (by omega)]
          exact hlt k hkm
        · have heq : k = m := by omega
          subst heq
          rw [getArr_setArr_same _ (k : Int) _ (by omega) (by rw [s1]; omega),
              getArr_setArr_same _ (k : Int) _ (by omega) (by rw [s2]; omega),
              (hge k (Nat.le_refl k)).1, (hge k (Nat.le_refl k)).2]
          exact ⟨rfl, rfl⟩
      · intro k hk
        rw [getArr_setArr_ne _ (m : Int) (k : Int) _ (by omega),
            getArr_setArr_ne _ (m : Int) (k : Int) _ (by omega)]
        exact hge k (by omega)
  dsimp only
  cases hsw : (swap == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hloop (u8ToU64 1) 8 (Nat.le_refl 8) with ⟨s1, s2, hget, _⟩
    rw [show ((8 : Nat) : Int) = 8 from rfl] at s1 s2 hget
    generalize (forRange 0 8 (a, b) fun i x =>
      (setArr x.fst i (Spec.GoModel.Kernels.X448CSwapLimb (getArr x.fst i) (getArr x.snd i) (u8ToU64 1)),
       setArr x.snd i (Spec.GoModel.Kernels.X448CSwapLimb (getArr x.snd i) (getArr x.fst i) (u8ToU64 1)))) = r at s1 s2 hget ⊢
    apply Prod.ext
    · apply array_ext_getArr r.1 b (by rw [s1, hb])
      intro k hk; rw [s1] at hk
      rw [(hget k hk).1]; apply UInt64.toBitVec_inj.mp; rw [hlimb]
      exact Spec.X448.x448CSwapStep_one _ _
    · apply array_ext_getArr r.2 a (by rw [s2, ha])
      intro k hk; rw [s2] at hk
      rw [(hget k hk).2]; apply UInt64.toBitVec_inj.mp; rw [hlimb]
      exact Spec.X448.x448CSwapStep_one _ _
  · simp only [↓reduceIte]
    rcases hloop (u8ToU64 0) 8 (Nat.le_refl 8) with ⟨s1, s2, hget, _⟩
    rw [show ((8 : Nat) : Int) = 8 from rfl] at s1 s2 hget
    generalize (forRange 0 8 (a, b) fun i x =>
      (setArr x.fst i (Spec.GoModel.Kernels.X448CSwapLimb (getArr x.fst i) (getArr x.snd i) (u8ToU64 0)),
       setArr x.snd i (Spec.GoModel.Kernels.X448CSwapLimb (getArr x.snd i) (getArr x.fst i) (u8ToU64 0)))) = r at s1 s2 hget ⊢
    apply Prod.ext
    · apply array_ext_getArr r.1 a (by rw [s1, ha])
      intro k hk; rw [s1] at hk
      rw [(hget k hk).1]; apply UInt64.toBitVec_inj.mp; rw [hlimb]
      exact Spec.X448.x448CSwapStep_zero _ _
    · apply array_ext_getArr r.2 b (by rw [s2, hb])
      intro k hk; rw [s2] at hk
      rw [(hget k hk).2]; apply UInt64.toBitVec_inj.mp; rw [hlimb]
      exact Spec.X448.x448CSwapStep_zero _ _

#print axioms Spec.Refinement.RootCurveAEAD.x448_feCSwap_refines_spec

-- Goldilocks 8-limb evaluation bridge to Spec.X448.evalFe8
def feLimbsToInt (a : Array UInt64) : Fin 8 → Int :=
  fun i => ((getArr a (i.val : Int)).toNat : Int)

private theorem u64_toNat_lt (u : UInt64) : u.toNat < 2 ^ 64 := u.toBitVec.isLt

private theorem u64_and_mask56_eq_mod (x : UInt64) :
    ((x &&& (72057594037927935 : UInt64)).toNat : Int) = (x.toNat : Int) % Spec.X448.x448Base56 ∧
    ((shrU64 x 56).toNat : Int) = (x.toNat : Int) / Spec.X448.x448Base56 ∧
    (x &&& (72057594037927935 : UInt64)).toNat < 2 ^ 56 ∧
    (shrU64 x 56).toNat < 2 ^ 8 := by
  have hxlt : x.toNat < 2 ^ 64 := u64_toNat_lt x
  have hmask : (x &&& (72057594037927935 : UInt64)).toNat = x.toNat % 2 ^ 56 := by
    have hbits : ∀ i : Fin 64, (72057594037927935#64).getLsbD i.val = decide (i.val < 56) := by
      decide
    have hbv : x.toBitVec &&& (72057594037927935#64) = (x.toBitVec.setWidth 56).setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hbits ⟨i, hi⟩]
      by_cases h56 : i < 56 <;> simp [h56, hi]
    have hnat := congrArg BitVec.toNat hbv
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))] at hnat
    exact hnat
  have hshr : (shrU64 x 56).toNat = x.toNat / 2 ^ 56 := by
    have hbv := u64_shr_nat_toBitVec x 56 (by omega)
    have hnat := congrArg BitVec.toNat hbv
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnat
    exact hnat
  have hbase : Spec.X448.x448Base56 = ((2 ^ 56 : Nat) : Int) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmask, hbase]; rfl
  · rw [hshr, hbase]; rfl
  · rw [hmask]; exact Nat.mod_lt _ (by decide)
  · rw [hshr]; omega

private def x448CarryLoopStep (dst : Array UInt64) : UInt64 × Array UInt64 :=
  let c := shrU64 (getArr dst 0) 56
  let dst := setArr dst 0 (getArr dst 0 &&& 72057594037927935)
  forRange 1 8 (c, dst) (fun i (c, dst) =>
    let v := getArr dst i + c
    (shrU64 v 56, setArr dst i (v &&& 72057594037927935)))

private def x448CarryWrappedPass (dst : Array UInt64) : Array UInt64 :=
  let pair := x448CarryLoopStep dst
  let dst := setArr pair.2 0 (getArr pair.2 0 + pair.1)
  setArr dst 4 (getArr dst 4 + pair.1)

private theorem setArr8_get {α : Type} [Inhabited α] (dst : Array α) (hdst : dst.size = 8)
    (v0 v1 v2 v3 v4 v5 v6 v7 : α) :
    let out := setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr dst 0 v0) 1 v1) 2 v2) 3 v3) 4 v4) 5 v5) 6 v6) 7 v7
    out.size = 8 ∧
      getArr out 0 = v0 ∧ getArr out 1 = v1 ∧ getArr out 2 = v2 ∧ getArr out 3 = v3 ∧
      getArr out 4 = v4 ∧ getArr out 5 = v5 ∧ getArr out 6 = v6 ∧ getArr out 7 = v7 := by
  let d0 := setArr dst 0 v0; let d1 := setArr d0 1 v1; let d2 := setArr d1 2 v2; let d3 := setArr d2 3 v3
  let d4 := setArr d3 4 v4; let d5 := setArr d4 5 v5; let d6 := setArr d5 6 v6; let d7 := setArr d6 7 v7
  have s0 : d0.size = 8 := by dsimp only [d0]; rw [size_setArr, hdst]
  have s1 : d1.size = 8 := by dsimp only [d1]; rw [size_setArr, s0]
  have s2 : d2.size = 8 := by dsimp only [d2]; rw [size_setArr, s1]
  have s3 : d3.size = 8 := by dsimp only [d3]; rw [size_setArr, s2]
  have s4 : d4.size = 8 := by dsimp only [d4]; rw [size_setArr, s3]
  have s5 : d5.size = 8 := by dsimp only [d5]; rw [size_setArr, s4]
  have s6 : d6.size = 8 := by dsimp only [d6]; rw [size_setArr, s5]
  have s7 : d7.size = 8 := by dsimp only [d7]; rw [size_setArr, s6]
  refine ⟨s7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [d7]; rw [getArr_setArr_ne d6 7 0 _ (by omega)]
    dsimp only [d6]; rw [getArr_setArr_ne d5 6 0 _ (by omega)]
    dsimp only [d5]; rw [getArr_setArr_ne d4 5 0 _ (by omega)]
    dsimp only [d4]; rw [getArr_setArr_ne d3 4 0 _ (by omega)]
    dsimp only [d3]; rw [getArr_setArr_ne d2 3 0 _ (by omega)]
    dsimp only [d2]; rw [getArr_setArr_ne d1 2 0 _ (by omega)]
    dsimp only [d1]; rw [getArr_setArr_ne d0 1 0 _ (by omega)]
    exact getArr_setArr_same dst 0 v0 (by omega) (by omega)
  · dsimp only [d7]; rw [getArr_setArr_ne d6 7 1 _ (by omega)]
    dsimp only [d6]; rw [getArr_setArr_ne d5 6 1 _ (by omega)]
    dsimp only [d5]; rw [getArr_setArr_ne d4 5 1 _ (by omega)]
    dsimp only [d4]; rw [getArr_setArr_ne d3 4 1 _ (by omega)]
    dsimp only [d3]; rw [getArr_setArr_ne d2 3 1 _ (by omega)]
    dsimp only [d2]; rw [getArr_setArr_ne d1 2 1 _ (by omega)]
    exact getArr_setArr_same d0 1 v1 (by omega) (by omega)
  · dsimp only [d7]; rw [getArr_setArr_ne d6 7 2 _ (by omega)]
    dsimp only [d6]; rw [getArr_setArr_ne d5 6 2 _ (by omega)]
    dsimp only [d5]; rw [getArr_setArr_ne d4 5 2 _ (by omega)]
    dsimp only [d4]; rw [getArr_setArr_ne d3 4 2 _ (by omega)]
    dsimp only [d3]; rw [getArr_setArr_ne d2 3 2 _ (by omega)]
    exact getArr_setArr_same d1 2 v2 (by omega) (by omega)
  · dsimp only [d7]; rw [getArr_setArr_ne d6 7 3 _ (by omega)]
    dsimp only [d6]; rw [getArr_setArr_ne d5 6 3 _ (by omega)]
    dsimp only [d5]; rw [getArr_setArr_ne d4 5 3 _ (by omega)]
    dsimp only [d4]; rw [getArr_setArr_ne d3 4 3 _ (by omega)]
    exact getArr_setArr_same d2 3 v3 (by omega) (by omega)
  · dsimp only [d7]; rw [getArr_setArr_ne d6 7 4 _ (by omega)]
    dsimp only [d6]; rw [getArr_setArr_ne d5 6 4 _ (by omega)]
    dsimp only [d5]; rw [getArr_setArr_ne d4 5 4 _ (by omega)]
    exact getArr_setArr_same d3 4 v4 (by omega) (by omega)
  · dsimp only [d7]; rw [getArr_setArr_ne d6 7 5 _ (by omega)]
    dsimp only [d6]; rw [getArr_setArr_ne d5 6 5 _ (by omega)]
    exact getArr_setArr_same d4 5 v5 (by omega) (by omega)
  · dsimp only [d7]; rw [getArr_setArr_ne d6 7 6 _ (by omega)]
    exact getArr_setArr_same d5 6 v6 (by omega) (by omega)
  · exact getArr_setArr_same d6 7 v7 (by omega) (by omega)

def feBounded (a : Array UInt64) (B : Nat) : Prop :=
  a.size = 8 ∧ ∀ k : Nat, k < 8 → (getArr a (k : Int)).toNat < B

private theorem evalFe8_feLimbsToInt (a : Array UInt64) :
    Spec.X448.evalFe8 (feLimbsToInt a) =
      ((getArr a 0).toNat : Int) +
      ((getArr a 1).toNat : Int) * Spec.X448.x448Base56 +
      ((getArr a 2).toNat : Int) * Spec.X448.x448Base56 ^ 2 +
      ((getArr a 3).toNat : Int) * Spec.X448.x448Base56 ^ 3 +
      Spec.X448.x448Phi * (
        ((getArr a 4).toNat : Int) +
        ((getArr a 5).toNat : Int) * Spec.X448.x448Base56 +
        ((getArr a 6).toNat : Int) * Spec.X448.x448Base56 ^ 2 +
        ((getArr a 7).toNat : Int) * Spec.X448.x448Base56 ^ 3) := rfl

private def x448CarryVal (a : Array UInt64) : Nat → Nat
  | 0 => (getArr a ((0 : Nat) : Int)).toNat
  | k + 1 => (getArr a ((k + 1 : Nat) : Int)).toNat + x448CarryVal a k / 2 ^ 56

private theorem x448CarryVal_bound (a : Array UInt64)
    (hbound : ∀ k : Nat, k < 8 → (getArr a (k : Int)).toNat < 2 ^ 62) :
    ∀ k : Nat, k < 8 → x448CarryVal a k / 2 ^ 56 < 2 ^ 7 := by
  intro k
  induction k with
  | zero => intro _; unfold x448CarryVal; have := hbound 0 (by omega); omega
  | succ r ih =>
    intro hr
    have hprev := ih (by omega)
    have hbr := hbound (r + 1) hr
    unfold x448CarryVal; omega

private theorem x448CarryLoopStep_exact (a : Array UInt64) (ha : a.size = 8)
    (hbound : ∀ k : Nat, k < 8 → (getArr a (k : Int)).toNat < 2 ^ 62) :
    let pair := x448CarryLoopStep a
    pair.2.size = 8 ∧
    pair.1.toNat = x448CarryVal a 7 / 2 ^ 56 ∧
    (∀ k : Nat, k < 8 → (getArr pair.2 (k : Int)).toNat = x448CarryVal a k % 2 ^ 56) := by
  have hmod : ∀ u : UInt64, (u &&& 72057594037927935).toNat = u.toNat % 2 ^ 56 := fun u => by
    have h := (u64_and_mask56_eq_mod u).1; unfold Spec.X448.x448Base56 at h; omega
  have hdiv : ∀ u : UInt64, (shrU64 u 56).toNat = u.toNat / 2 ^ 56 := fun u => by
    have h := (u64_and_mask56_eq_mod u).2.1; unfold Spec.X448.x448Base56 at h; omega
  have hadd : ∀ u v : UInt64, u.toNat + v.toNat < 2 ^ 64 → (u + v).toNat = u.toNat + v.toNat :=
    fun u v huv => by rw [UInt64.toNat_add, Nat.mod_eq_of_lt huv]
  dsimp only
  unfold x448CarryLoopStep
  let stepFn := fun (i : Int) (st : UInt64 × Array UInt64) =>
    let v : UInt64 := getArr st.2 i + st.1
    let d : Array UInt64 := setArr st.2 i (v &&& 72057594037927935)
    let c : UInt64 := shrU64 v 56
    (c, d)
  let initPair : UInt64 × Array UInt64 :=
    (shrU64 (getArr a 0) 56, setArr a 0 (getArr a 0 &&& 72057594037927935))
  have hLoop : ∀ m : Nat, 1 ≤ m → m ≤ 8 →
      let st := forRange 1 (m : Int) initPair stepFn
      st.2.size = 8 ∧
      st.1.toNat = x448CarryVal a (m - 1) / 2 ^ 56 ∧
      (∀ k : Nat, k < m → (getArr st.2 (k : Int)).toNat = x448CarryVal a k % 2 ^ 56) ∧
      (∀ k : Nat, m ≤ k → k < 8 → getArr st.2 (k : Int) = getArr a (k : Int)) := by
    intro m hm1 hm8
    induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        dsimp only
        rw [show ((1 : Nat) : Int) = 1 from rfl, forRange_empty 1 1 _ _ (by omega)]
        refine ⟨by dsimp only [initPair]; rw [size_setArr, ha],
                by dsimp only [initPair]; unfold x448CarryVal; exact hdiv _, ?_, ?_⟩
        · intro k hk
          have hk0 : k = 0 := by omega
          subst hk0; dsimp only [initPair]; unfold x448CarryVal
          rw [show ((0 : Nat) : Int) = 0 from rfl, getArr_setArr_same a 0 _ (by omega) (by omega), hmod]
        · intro k hk1 _
          dsimp only [initPair]; rw [getArr_setArr_ne a 0 (k : Int) _ (by omega)]
      | succ p =>
        rcases ih (by omega) (by omega) with ⟨hsz, hc, hlt, hge⟩
        dsimp only
        rw [show ((p + 2 : Nat) : Int) = ((p + 1 : Nat) : Int) + 1 by omega,
            forRange_succ 1 ((p + 1 : Nat) : Int) _ _ (by omega)]
        let prev := forRange 1 ((p + 1 : Nat) : Int) initPair stepFn
        have hprevSz : prev.2.size = 8 := hsz
        have hprevB : prev.1.toNat < 2 ^ 7 := by
          change (forRange 1 ((p + 1 : Nat) : Int) initPair stepFn).1.toNat < _
          rw [hc]; exact x448CarryVal_bound a hbound p (by omega)
        have hgetP : getArr prev.2 ((p + 1 : Nat) : Int) = getArr a ((p + 1 : Nat) : Int) :=
          hge (p + 1) (Nat.le_refl _) (by omega)
        have haP : (getArr a ((p + 1 : Nat) : Int)).toNat < 2 ^ 62 := hbound (p + 1) (by omega)
        have hvNat : (getArr prev.2 ((p + 1 : Nat) : Int) + prev.1).toNat = x448CarryVal a (p + 1) := by
          rw [hgetP, hadd _ _ (by omega), hc]; rfl
        refine ⟨by dsimp only [stepFn]; rw [size_setArr]; exact hsz,
                by dsimp only [stepFn]; rw [hdiv, hvNat]; rfl, ?_, ?_⟩
        · intro k hk
          dsimp only [stepFn]
          by_cases hkp : k < p + 1
          · rw [getArr_setArr_ne _ ((p + 1 : Nat) : Int) (k : Int) _ (by omega)]
            exact hlt k hkp
          · have heq : k = p + 1 := by omega
            subst heq
            rw [getArr_setArr_same prev.2 ((p + 1 : Nat) : Int) _ (by omega) (by rw [hprevSz]; omega),
                hmod, hvNat]
        · intro k hk1 hk8
          dsimp only [stepFn]
          rw [getArr_setArr_ne _ ((p + 1 : Nat) : Int) (k : Int) _ (by omega)]
          exact hge k (by omega) hk8
  rcases hLoop 8 (by omega) (Nat.le_refl 8) with ⟨sd7, hc7, hlt, _⟩
  rw [show ((8 : Nat) : Int) = 8 from rfl] at sd7 hc7 hlt
  exact ⟨sd7, hc7, hlt⟩

private theorem x448CarryWrappedPass_refines (a : Array UInt64) (ha : a.size = 8)
    (hbound : ∀ k : Nat, k < 8 → (getArr a (k : Int)).toNat < 2 ^ 62) :
    (x448CarryWrappedPass a).size = 8 ∧
    feLimbsToInt (x448CarryWrappedPass a) = Spec.X448.feCarryPassSpec (feLimbsToInt a) ∧
    (∀ k : Nat, k < 8 → (getArr (x448CarryWrappedPass a) (k : Int)).toNat <
      if k = 0 ∨ k = 4 then 2 ^ 56 + 2 ^ 7 else 2 ^ 56) := by
  rcases x448CarryLoopStep_exact a ha hbound with ⟨hsz, hc7, hgetL⟩
  have hc7b : (x448CarryLoopStep a).1.toNat < 2 ^ 7 := by
    rw [hc7]; exact x448CarryVal_bound a hbound 7 (by omega)
  have hg0b : (getArr (x448CarryLoopStep a).2 0).toNat < 2 ^ 56 := by
    change (getArr (x448CarryLoopStep a).2 ((0 : Nat) : Int)).toNat < _
    rw [hgetL 0 (by omega)]; exact Nat.mod_lt _ (by decide)
  have hg4b : (getArr (x448CarryLoopStep a).2 4).toNat < 2 ^ 56 := by
    change (getArr (x448CarryLoopStep a).2 ((4 : Nat) : Int)).toNat < _
    rw [hgetL 4 (by omega)]; exact Nat.mod_lt _ (by decide)
  have hadd0 : (getArr (x448CarryLoopStep a).2 0 + (x448CarryLoopStep a).1).toNat =
      (getArr (x448CarryLoopStep a).2 0).toNat + (x448CarryLoopStep a).1.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hadd4 : (getArr (setArr (x448CarryLoopStep a).2 0 (getArr (x448CarryLoopStep a).2 0 + (x448CarryLoopStep a).1)) 4 + (x448CarryLoopStep a).1).toNat =
      (getArr (x448CarryLoopStep a).2 4).toNat + (x448CarryLoopStep a).1.toNat := by
    rw [getArr_setArr_ne _ 0 4 _ (by omega), UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hg0 : getArr (x448CarryWrappedPass a) 0 =
      getArr (x448CarryLoopStep a).2 0 + (x448CarryLoopStep a).1 := by
    unfold x448CarryWrappedPass; dsimp only
    rw [getArr_setArr_ne _ 4 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega)]
  have hg4 : getArr (x448CarryWrappedPass a) 4 =
      getArr (setArr (x448CarryLoopStep a).2 0 (getArr (x448CarryLoopStep a).2 0 + (x448CarryLoopStep a).1)) 4 + (x448CarryLoopStep a).1 := by
    unfold x448CarryWrappedPass; dsimp only
    exact getArr_setArr_same _ 4 _ (by omega) (by rw [size_setArr, hsz]; omega)
  have hgo : ∀ k : Nat, k ≠ 0 → k ≠ 4 →
      getArr (x448CarryWrappedPass a) (k : Int) = getArr (x448CarryLoopStep a).2 (k : Int) := by
    intro k hk0 hk4
    unfold x448CarryWrappedPass; dsimp only
    rw [getArr_setArr_ne _ 4 (k : Int) _ (by omega), getArr_setArr_ne _ 0 (k : Int) _ (by omega)]
  have hszW : (x448CarryWrappedPass a).size = 8 := by
    unfold x448CarryWrappedPass; dsimp only; rw [size_setArr, size_setArr, hsz]
  have hB56 : Spec.X448.x448Base56 = ((2 ^ 56 : Nat) : Int) := rfl
  refine ⟨hszW, ?_, ?_⟩
  · funext ⟨k, hk⟩
    unfold Spec.X448.feCarryPassSpec
    rw [hB56]
    have hfl0 : feLimbsToInt a 0 = ((getArr a 0).toNat : Int) := rfl
    have hfl1 : feLimbsToInt a 1 = ((getArr a 1).toNat : Int) := rfl
    have hfl2 : feLimbsToInt a 2 = ((getArr a 2).toNat : Int) := rfl
    have hfl3 : feLimbsToInt a 3 = ((getArr a 3).toNat : Int) := rfl
    have hfl4 : feLimbsToInt a 4 = ((getArr a 4).toNat : Int) := rfl
    have hfl5 : feLimbsToInt a 5 = ((getArr a 5).toNat : Int) := rfl
    have hfl6 : feLimbsToInt a 6 = ((getArr a 6).toNat : Int) := rfl
    have hfl7 : feLimbsToInt a 7 = ((getArr a 7).toNat : Int) := rfl
    rw [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7]
    match k with
    | 0 =>
      change ((getArr (x448CarryWrappedPass a) 0).toNat : Int) = _
      rw [hg0, hadd0]
      change (((getArr (x448CarryLoopStep a).2 ((0 : Nat) : Int)).toNat + (x448CarryLoopStep a).1.toNat : Nat) : Int) = _
      rw [hgetL 0 (by omega), hc7]
      unfold x448CarryVal
      simp only [Int.ofNat_add, Int.ofNat_ediv, Int.ofNat_emod]; rfl
    | 1 =>
      change ((getArr (x448CarryWrappedPass a) ((1 : Nat) : Int)).toNat : Int) = _
      rw [hgo 1 (by omega) (by omega), hgetL 1 (by omega)]
      unfold x448CarryVal
      simp only [Int.ofNat_add, Int.ofNat_ediv, Int.ofNat_emod]; rfl
    | 2 =>
      change ((getArr (x448CarryWrappedPass a) ((2 : Nat) : Int)).toNat : Int) = _
      rw [hgo 2 (by omega) (by omega), hgetL 2 (by omega)]
      unfold x448CarryVal
      simp only [Int.ofNat_add, Int.ofNat_ediv, Int.ofNat_emod]; rfl
    | 3 =>
      change ((getArr (x448CarryWrappedPass a) ((3 : Nat) : Int)).toNat : Int) = _
      rw [hgo 3 (by omega) (by omega), hgetL 3 (by omega)]
      unfold x448CarryVal
      simp only [Int.ofNat_add, Int.ofNat_ediv, Int.ofNat_emod]; rfl
    | 4 =>
      change ((getArr (x448CarryWrappedPass a) 4).toNat : Int) = _
      rw [hg4, hadd4]
      change (((getArr (x448CarryLoopStep a).2 ((4 : Nat) : Int)).toNat + (x448CarryLoopStep a).1.toNat : Nat) : Int) = _
      rw [hgetL 4 (by omega), hc7]
      unfold x448CarryVal
      simp only [Int.ofNat_add, Int.ofNat_ediv, Int.ofNat_emod]; rfl
    | 5 =>
      change ((getArr (x448CarryWrappedPass a) ((5 : Nat) : Int)).toNat : Int) = _
      rw [hgo 5 (by omega) (by omega), hgetL 5 (by omega)]
      unfold x448CarryVal
      simp only [Int.ofNat_add, Int.ofNat_ediv, Int.ofNat_emod]; rfl
    | 6 =>
      change ((getArr (x448CarryWrappedPass a) ((6 : Nat) : Int)).toNat : Int) = _
      rw [hgo 6 (by omega) (by omega), hgetL 6 (by omega)]
      unfold x448CarryVal
      simp only [Int.ofNat_add, Int.ofNat_ediv, Int.ofNat_emod]; rfl
    | 7 =>
      change ((getArr (x448CarryWrappedPass a) ((7 : Nat) : Int)).toNat : Int) = _
      rw [hgo 7 (by omega) (by omega), hgetL 7 (by omega)]
      unfold x448CarryVal
      simp only [Int.ofNat_add, Int.ofNat_ediv, Int.ofNat_emod]; rfl
    | _ + 8 => omega
  · intro k hk
    by_cases h0 : k = 0
    · subst h0; simp only [true_or, ↓reduceIte]
      change (getArr (x448CarryWrappedPass a) 0).toNat < _; rw [hg0, hadd0]; omega
    · by_cases h4 : k = 4
      · subst h4; simp only [or_true, ↓reduceIte]
        change (getArr (x448CarryWrappedPass a) 4).toNat < _; rw [hg4, hadd4]; omega
      · simp only [h0, h4, or_self, ↓reduceIte]
        rw [hgo k h0 h4, hgetL k hk]; exact Nat.mod_lt _ (by decide)

private theorem x448CarryVal_le1 (a : Array UInt64)
    (hb : ∀ k : Nat, k < 8 → (getArr a (k : Int)).toNat < if k = 0 ∨ k = 4 then 2 ^ 56 + 2 ^ 7 else 2 ^ 56) :
    ∀ k : Nat, k < 8 → x448CarryVal a k / 2 ^ 56 ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro _; unfold x448CarryVal
    have h0 := hb 0 (by omega); simp only [true_or, ↓reduceIte] at h0; omega
  | succ r ih =>
    intro hr
    have hp := ih (by omega)
    have hbr' : (getArr a ((r + 1 : Nat) : Int)).toNat < 2 ^ 56 + 2 ^ 7 := by
      by_cases h4 : r + 1 = 4
      · have h := hb 4 (by omega); simp only [or_true, ↓reduceIte] at h; rw [h4]; exact h
      · have h := hb (r + 1) hr; simp only [show ¬ (r + 1 = 0 ∨ r + 1 = 4) by omega, ↓reduceIte] at h; omega
    unfold x448CarryVal; omega

private theorem x448CarryVal_zero_of_lt (a : Array UInt64)
    (hb : ∀ k : Nat, k < 8 → (getArr a (k : Int)).toNat < 2 ^ 56) :
    ∀ k : Nat, k < 8 → x448CarryVal a k / 2 ^ 56 = 0 := by
  intro k
  induction k with
  | zero =>
    intro _; unfold x448CarryVal; have h0 := hb 0 (by omega); omega
  | succ r ih =>
    intro hr
    have hp := ih (by omega)
    have hbr := hb (r + 1) hr
    unfold x448CarryVal; omega

private theorem x448CarryWeak_refines (x : Array UInt64) (hx : x.size = 8)
    (hxb : ∀ k : Nat, k < 8 → (getArr x (k : Int)).toNat < 2 ^ 62) :
    feBounded (Spec.GoModel.Kernels.X448CarryWeak x) (2 ^ 56) ∧
    Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.Kernels.X448CarryWeak x)) % Spec.X448.x448P =
      Spec.X448.evalFe8 (feLimbsToInt x) % Spec.X448.x448P := by
  unfold Spec.GoModel.Kernels.X448CarryWeak
  rw [forRange_step 0 2 _ _ (by omega), show (0 : Int) + 1 = 1 from rfl,
      forRange_step 1 2 _ _ (by omega), show (1 : Int) + 1 = 2 from rfl,
      forRange_empty 2 2 _ _ (by omega)]
  dsimp only
  change feBounded (x448CarryLoopStep (x448CarryWrappedPass (x448CarryWrappedPass x))).2 (2 ^ 56) ∧
    Spec.X448.evalFe8 (feLimbsToInt (x448CarryLoopStep (x448CarryWrappedPass (x448CarryWrappedPass x))).2) % _ = _
  rcases x448CarryWrappedPass_refines x hx hxb with ⟨s1, eq1, p1b⟩
  generalize hy1 : x448CarryWrappedPass x = y1 at s1 eq1 p1b ⊢
  have hy1b : ∀ k : Nat, k < 8 → (getArr y1 (k : Int)).toNat < 2 ^ 62 := fun k hk => by
    have h := p1b k hk
    by_cases hc : k = 0 ∨ k = 4 <;> simp only [hc, ↓reduceIte] at h <;> omega
  rcases x448CarryWrappedPass_refines y1 s1 hy1b with ⟨s2, eq2, p2b⟩
  rcases x448CarryLoopStep_exact y1 s1 hy1b with ⟨s2', c7p2, y2s⟩
  generalize hy2 : x448CarryWrappedPass y1 = y2 at s2 eq2 p2b ⊢
  have hy2b : ∀ k : Nat, k < 8 → (getArr y2 (k : Int)).toNat < 2 ^ 62 := fun k hk => by
    have h := p2b k hk
    by_cases hc : k = 0 ∨ k = 4 <;> simp only [hc, ↓reduceIte] at h <;> omega
  rcases x448CarryLoopStep_exact y2 s2 hy2b with ⟨s3, c7p3, y3s⟩
  have hc7p2_le1 : (x448CarryLoopStep y1).1.toNat ≤ 1 := by
    rw [c7p2]; exact x448CarryVal_le1 y1 p1b 7 (by omega)
  have hy2s0_lt : (getArr (x448CarryLoopStep y1).2 0).toNat < 2 ^ 56 := by
    change (getArr (x448CarryLoopStep y1).2 ((0 : Nat) : Int)).toNat < _
    rw [y2s 0 (by omega)]; exact Nat.mod_lt _ (by decide)
  have hy2s4_lt : (getArr (x448CarryLoopStep y1).2 4).toNat < 2 ^ 56 := by
    change (getArr (x448CarryLoopStep y1).2 ((4 : Nat) : Int)).toNat < _
    rw [y2s 4 (by omega)]; exact Nat.mod_lt _ (by decide)
  have hy2_0 : (getArr y2 0).toNat = (getArr (x448CarryLoopStep y1).2 0).toNat + (x448CarryLoopStep y1).1.toNat := by
    rw [← hy2]; unfold x448CarryWrappedPass; dsimp only
    rw [getArr_setArr_ne _ 4 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega),
        UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hy2_4 : (getArr y2 4).toNat = (getArr (x448CarryLoopStep y1).2 4).toNat + (x448CarryLoopStep y1).1.toNat := by
    rw [← hy2]; unfold x448CarryWrappedPass; dsimp only
    rw [getArr_setArr_same _ 4 _ (by omega) (by rw [size_setArr, s2']; omega),
        getArr_setArr_ne _ 0 4 _ (by omega), UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hy2_7eq : (getArr y2 7).toNat = (getArr (x448CarryLoopStep y1).2 7).toNat := by
    rw [← hy2]; unfold x448CarryWrappedPass; dsimp only
    rw [getArr_setArr_ne _ 4 7 _ (by omega), getArr_setArr_ne _ 0 7 _ (by omega)]
  have hc7p3_zero : (x448CarryLoopStep y2).1 = 0 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    change (x448CarryLoopStep y2).1.toNat = 0
    rw [c7p3]
    by_cases hc0 : (x448CarryLoopStep y1).1.toNat = 0
    · apply x448CarryVal_zero_of_lt y2 _ 7 (by omega)
      intro k hk
      by_cases h0 : k = 0
      · subst h0; change (getArr y2 0).toNat < _; omega
      · by_cases h4 : k = 4
        · subst h4; change (getArr y2 4).toNat < _; omega
        · have h := p2b k hk; simp only [h0, h4, or_self, ↓reduceIte] at h; exact h
    · have hk7_1 : x448CarryVal y1 7 / 2 ^ 56 = 1 := by rw [← c7p2]; omega
      have hk6_le1 : x448CarryVal y1 6 / 2 ^ 56 ≤ 1 := x448CarryVal_le1 y1 p1b 6 (by omega)
      have hy1_7 : (getArr y1 ((7 : Nat) : Int)).toNat < 2 ^ 56 := by
        have h := p1b 7 (by omega); simp only [show ¬ (7 = 0 ∨ 7 = 4) by omega, ↓reduceIte] at h; exact h
      have hv7_eq : x448CarryVal y1 7 = 2 ^ 56 := by
        change ((getArr y1 ((7 : Nat) : Int)).toNat + x448CarryVal y1 6 / 2 ^ 56) / 2 ^ 56 = 1 at hk7_1
        change (getArr y1 ((7 : Nat) : Int)).toNat + x448CarryVal y1 6 / 2 ^ 56 = 2 ^ 56
        omega
      have hy2_7z : (getArr y2 7).toNat = 0 := by
        rw [hy2_7eq]
        change (getArr (x448CarryLoopStep y1).2 ((7 : Nat) : Int)).toNat = 0
        rw [y2s 7 (by omega), hv7_eq, Nat.mod_self]
      have hj6_le1 : x448CarryVal y2 6 / 2 ^ 56 ≤ 1 := x448CarryVal_le1 y2 p2b 6 (by omega)
      change ((getArr y2 7).toNat + x448CarryVal y2 6 / 2 ^ 56) / 2 ^ 56 = 0
      rw [hy2_7z]; omega
  have hu0 : ∀ u : UInt64, u + 0 = u := fun u =>
    UInt64.toBitVec_inj.mp (by rw [u64_toBitVec_add, u64_zero_bv, BitVec.add_zero])
  have hp3Eq : (x448CarryLoopStep y2).2 = x448CarryWrappedPass y2 := by
    apply array_ext_getArr
    · unfold x448CarryWrappedPass; dsimp only; rw [size_setArr, size_setArr]
    · intro k hk
      rw [s3] at hk
      unfold x448CarryWrappedPass; dsimp only
      rw [hc7p3_zero]
      by_cases h0 : k = 0
      · subst h0
        rw [show ((0 : Nat) : Int) = 0 from rfl,
            getArr_setArr_ne _ 4 0 _ (by omega), getArr_setArr_same _ 0 _ (by omega) (by omega), hu0]
      · by_cases h4 : k = 4
        · subst h4
          rw [show ((4 : Nat) : Int) = 4 from rfl,
              getArr_setArr_same _ 4 _ (by omega) (by rw [size_setArr, s3]; omega),
              getArr_setArr_ne _ 0 4 _ (by omega), hu0]
        · rw [getArr_setArr_ne _ 4 (k : Int) _ (by omega),
              getArr_setArr_ne _ 0 (k : Int) _ (by omega)]
  refine ⟨⟨s3, fun k hk => by rw [y3s k hk]; exact Nat.mod_lt _ (by decide)⟩, ?_⟩
  have eq3 := (x448CarryWrappedPass_refines y2 s2 hy2b).2.1
  rw [hp3Eq, eq3, Spec.X448.x448CarryPassSpec_mod_p, eq2, Spec.X448.x448CarryPassSpec_mod_p,
      eq1, Spec.X448.x448CarryPassSpec_mod_p]

private theorem x448_feAdd_refines (dst a b : Array UInt64) (hdst : dst.size = 8)
    (ha : ∀ k : Nat, k < 8 → (getArr a (k : Int)).toNat < 2 ^ 56)
    (hb : ∀ k : Nat, k < 8 → (getArr b (k : Int)).toNat < 2 ^ 56) :
    feBounded (Spec.GoModel.X448.feAdd dst a b) (2 ^ 56) ∧
    Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.X448.feAdd dst a b)) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) + Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P := by
  unfold Spec.GoModel.X448.feAdd
  dsimp only
  have haddLoop : ∀ n : Nat, n ≤ 8 →
      let r := forRange 0 (n : Int) dst (fun i d => setArr d i (getArr a i + getArr b i))
      r.size = 8 ∧ ∀ k : Nat, k < n → getArr r (k : Int) = getArr a (k : Int) + getArr b (k : Int) := by
    intro n hn
    induction n with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      exact ⟨hdst, fun k hk => by omega⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨hsz, hget⟩
      dsimp only
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
          forRange_succ 0 (m : Int) _ _ (by omega)]
      refine ⟨by rw [size_setArr]; exact hsz, fun k hk => ?_⟩
      by_cases hkm : k < m
      · rw [getArr_setArr_ne _ (m : Int) (k : Int) _ (by omega)]; exact hget k hkm
      · have heq : k = m := by omega
        subst heq; rw [getArr_setArr_same _ (k : Int) _ (by omega) (by omega)]
  rcases haddLoop 8 (Nat.le_refl 8) with ⟨hsz, hget⟩
  rw [show ((8 : Nat) : Int) = 8 from rfl] at hsz hget
  have hlt : ∀ k : Nat, k < 8 →
      (getArr (forRange 0 8 dst (fun i d => setArr d i (getArr a i + getArr b i))) (k : Int)).toNat < 2 ^ 62 := by
    intro k hk
    rw [hget k hk, UInt64.toNat_add, Nat.mod_eq_of_lt (by have := ha k hk; have := hb k hk; omega)]
    have := ha k hk; have := hb k hk; omega
  rcases x448CarryWeak_refines _ hsz hlt with ⟨hbnd, hmod⟩
  refine ⟨hbnd, ?_⟩
  rw [hmod]
  have heq : feLimbsToInt (forRange 0 8 dst (fun i d => setArr d i (getArr a i + getArr b i))) =
      Spec.X448.feAddSpec (feLimbsToInt a) (feLimbsToInt b) := by
    funext ⟨k, hk⟩
    unfold feLimbsToInt Spec.X448.feAddSpec
    dsimp only
    rw [hget k hk, UInt64.toNat_add, Nat.mod_eq_of_lt (by have := ha k hk; have := hb k hk; omega)]
    omega
  rw [heq]
  exact Spec.X448.x448FeAddSpec_mod_p (feLimbsToInt a) (feLimbsToInt b)

private theorem x448_feSub_refines (dst a b : Array UInt64) (hdst : dst.size = 8)
    (ha : ∀ k : Nat, k < 8 → (getArr a (k : Int)).toNat < 2 ^ 56)
    (hb : ∀ k : Nat, k < 8 → (getArr b (k : Int)).toNat < 2 ^ 56) :
    feBounded (Spec.GoModel.X448.feSub dst a b) (2 ^ 56) ∧
    Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.X448.feSub dst a b)) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) - Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P := by
  unfold Spec.GoModel.X448.feSub
  dsimp only
  rcases setArr8_get dst hdst
      (getArr a 0 + 144115188075855870 - getArr b 0)
      (getArr a 1 + 144115188075855870 - getArr b 1)
      (getArr a 2 + 144115188075855870 - getArr b 2)
      (getArr a 3 + 144115188075855870 - getArr b 3)
      (getArr a 4 + 144115188075855868 - getArr b 4)
      (getArr a 5 + 144115188075855870 - getArr b 5)
      (getArr a 6 + 144115188075855870 - getArr b 6)
      (getArr a 7 + 144115188075855870 - getArr b 7)
    with ⟨hszSub, sg0, sg1, sg2, sg3, sg4, sg5, sg6, sg7⟩
  generalize (setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr dst
      0 (getArr a 0 + 144115188075855870 - getArr b 0))
      1 (getArr a 1 + 144115188075855870 - getArr b 1))
      2 (getArr a 2 + 144115188075855870 - getArr b 2))
      3 (getArr a 3 + 144115188075855870 - getArr b 3))
      4 (getArr a 4 + 144115188075855868 - getArr b 4))
      5 (getArr a 5 + 144115188075855870 - getArr b 5))
      6 (getArr a 6 + 144115188075855870 - getArr b 6))
      7 (getArr a 7 + 144115188075855870 - getArr b 7)) = subArr at hszSub sg0 sg1 sg2 sg3 sg4 sg5 sg6 sg7 ⊢
  have hc4 : (144115188075855868 : UInt64).toNat = 144115188075855868 := rfl
  have hcO : (144115188075855870 : UInt64).toNat = 144115188075855870 := rfl
  have hsubVal : ∀ (x y c : UInt64), x.toNat < 2 ^ 56 → y.toNat < 2 ^ 56 →
      y.toNat ≤ c.toNat → c.toNat < 2 ^ 58 →
      (x + c - y).toNat = x.toNat + c.toNat - y.toNat ∧
      ((x + c - y).toNat : Int) = (x.toNat : Int) + (c.toNat : Int) - (y.toNat : Int) ∧
      (x + c - y).toNat < 2 ^ 62 := by
    intro x y c hx hy hyc hc
    have hadd : (x + c).toNat = x.toNat + c.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have hsub : (x + c - y).toNat = x.toNat + c.toNat - y.toNat := by
      rw [UInt64.toNat_sub, hadd]
      have h1 : (2 ^ 64 - y.toNat + (x.toNat + c.toNat)) % 2 ^ 64 =
          (2 ^ 64 + (x.toNat + c.toNat - y.toNat)) % 2 ^ 64 := by
        congr 1; omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    refine ⟨hsub, ?_, by omega⟩
    rw [hsub]; omega
  have hgetSub : ∀ k : Nat, k < 8 →
      getArr subArr (k : Int) =
        getArr a (k : Int) + (if k = 4 then 144115188075855868 else 144115188075855870) - getArr b (k : Int) := by
    intro k hk
    match k with
    | 0 => exact sg0 | 1 => exact sg1 | 2 => exact sg2 | 3 => exact sg3
    | 4 => exact sg4 | 5 => exact sg5 | 6 => exact sg6 | 7 => exact sg7
    | _ + 8 => omega
  have ha4 : (getArr a 4).toNat < 2 ^ 56 := ha 4 (by omega)
  have hb4 : (getArr b 4).toNat < 2 ^ 56 := hb 4 (by omega)
  have hltSub : ∀ k : Nat, k < 8 → (getArr subArr (k : Int)).toNat < 2 ^ 62 := by
    intro k hk
    rw [hgetSub k hk]
    by_cases h4 : k = 4
    · subst h4; simp only [↓reduceIte]
      exact (hsubVal (getArr a 4) (getArr b 4) 144115188075855868
        ha4 hb4 (by rw [hc4]; omega) (by rw [hc4]; omega)).2.2
    · simp only [h4, ↓reduceIte]
      exact (hsubVal (getArr a (k : Int)) (getArr b (k : Int)) 144115188075855870
        (ha k hk) (hb k hk) (by have := hb k hk; rw [hcO]; omega) (by rw [hcO]; omega)).2.2
  rcases x448CarryWeak_refines subArr hszSub hltSub with ⟨hbnd, hmod⟩
  refine ⟨hbnd, ?_⟩
  rw [hmod]
  have heqSub : feLimbsToInt subArr = Spec.X448.feSubSpec (feLimbsToInt a) (feLimbsToInt b) := by
    funext ⟨k, hk⟩
    have hO : ∀ j : Nat, j < 8 → j ≠ 4 →
        ((getArr subArr (j : Int)).toNat : Int) =
          ((getArr a (j : Int)).toNat : Int) + 2 * (Spec.X448.x448Base56 - 1) - ((getArr b (j : Int)).toNat : Int) := by
      intro j hj hne
      rw [hgetSub j hj, if_neg hne]
      have hs := (hsubVal (getArr a (j : Int)) (getArr b (j : Int)) 144115188075855870
        (ha j hj) (hb j hj) (by have := hb j hj; rw [hcO]; omega) (by rw [hcO]; omega)).2.1
      unfold Spec.X448.x448Base56; rw [hs, hcO]; omega
    have h4eq : ((getArr subArr 4).toNat : Int) =
        ((getArr a 4).toNat : Int) + 2 * (Spec.X448.x448Base56 - 2) - ((getArr b 4).toNat : Int) := by
      rw [sg4]
      have hs := (hsubVal (getArr a 4) (getArr b 4) 144115188075855868
        ha4 hb4 (by rw [hc4]; omega) (by rw [hc4]; omega)).2.1
      unfold Spec.X448.x448Base56; rw [hs, hc4]; omega
    match k with
    | 0 => exact hO 0 (by omega) (by omega)
    | 1 => exact hO 1 (by omega) (by omega)
    | 2 => exact hO 2 (by omega) (by omega)
    | 3 => exact hO 3 (by omega) (by omega)
    | 4 => exact h4eq
    | 5 => exact hO 5 (by omega) (by omega)
    | 6 => exact hO 6 (by omega) (by omega)
    | 7 => exact hO 7 (by omega) (by omega)
    | _ + 8 => omega
  rw [heqSub]
  exact Spec.X448.x448FeSubSpec_mod_p (feLimbsToInt a) (feLimbsToInt b)

-- Theorem 4.3: Kernels.X448CarryWeak, X448.feAdd, and X448.feSub preserve Goldilocks field value mod p,
-- refining Spec.X448.feAddSpec / feSubSpec / feCarryPassSpec.
theorem x448_feAdd_feSub_refines_spec (dst a b : Spec.GoModel.X448.fieldElem)
    (hdst : dst.size = 8)
    (ha : ∀ k : Nat, k < 8 → (getArr a (k : Int)).toNat < 2 ^ 56)
    (hb : ∀ k : Nat, k < 8 → (getArr b (k : Int)).toNat < 2 ^ 56) :
    Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.X448.feAdd dst a b)) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) + Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P ∧
    Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.X448.feSub dst a b)) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) - Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P :=
  ⟨(x448_feAdd_refines dst a b hdst ha hb).2, (x448_feSub_refines dst a b hdst ha hb).2⟩

#print axioms Spec.Refinement.RootCurveAEAD.x448_feAdd_feSub_refines_spec

-- Theorem 4.4: X448 ladder schedule step invariants and all-zero shared-secret rejection refinement.
theorem x448_ladderSchedule_and_reject_refines_spec (st : Spec.GoModel.X448.x448LadderSchedule)
    (b : Nat → BitVec 8) :
    Spec.GoModel.X448.validX448LadderSchedule Spec.GoModel.X448.initX448LadderSchedule = true ∧
    (Spec.GoModel.X448.validX448LadderSchedule st = true →
      0 < st.remaining.toInt →
      let r := Spec.GoModel.X448.stepX448LadderSchedule st
      r.2.2.2.2 = true ∧
      Spec.GoModel.X448.validX448LadderSchedule r.1 = true ∧
      r.1.remaining.toInt = st.remaining.toInt - 1 ∧
      r.2.2.1 * 8 + r.2.2.2.1 = r.2.1 ∧
      0 ≤ r.2.2.1 ∧ r.2.2.1 < 56 ∧ 0 ≤ r.2.2.2.1 ∧ r.2.2.2.1 < 8) ∧
    (Spec.GoModel.X448.x448AcceptSharedSecret (Spec.X448.x448AllZeroMask b == BitVec.ofNat 8 0) = false ↔
      ∀ i : Nat, i < 56 → b i = BitVec.ofNat 8 0) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hval hpos
    have i32_le : ∀ a b : Int32, a ≤ b ↔ a.toInt ≤ b.toInt := by
      intro a b
      change a.toBitVec.sle b.toBitVec = true ↔ a.toBitVec.toInt ≤ b.toBitVec.toInt
      simp [BitVec.sle]
    have i32_sub : ∀ a b : Int32, (a - b).toInt = (a.toInt - b.toInt).bmod (2 ^ 32) :=
      fun a b => BitVec.toInt_sub
    unfold Spec.GoModel.X448.validX448LadderSchedule at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    have hrem0 : (0 : Int32).toInt ≤ st.remaining.toInt := (i32_le _ _).mp hval.1.1
    have hrem448 : st.remaining.toInt ≤ (448 : Int32).toInt := (i32_le _ _).mp hval.1.2
    have h0v : (0 : Int32).toInt = 0 := rfl
    have h1v : (1 : Int32).toInt = 1 := rfl
    have h448v : (448 : Int32).toInt = 448 := rfl
    rw [h0v] at hrem0; rw [h448v] at hrem448
    have hsub1 : (st.remaining - (1 : Int32)).toInt = st.remaining.toInt - 1 := by
      rw [i32_sub, h1v]; unfold Int.bmod
      rw [show ((2 ^ 32 : Nat) : Int) = 4294967296 from rfl]
      dsimp only
      omega
    have hnext : st.nextBit.toInt = st.remaining.toInt - 1 := by
      have h := congrArg Int32.toInt hval.2
      rw [hsub1] at h; exact h
    have hremNotLe : ¬ (st.remaining ≤ (0 : Int32)) := by
      intro hle
      have := (i32_le _ _).mp hle
      rw [h0v] at this; omega
    have hv : Spec.GoModel.X448.validX448LadderSchedule st = true := by
      unfold Spec.GoModel.X448.validX448LadderSchedule
      simp [hval.1.1, hval.1.2, hval.2]
    dsimp only
    unfold Spec.GoModel.X448.stepX448LadderSchedule Spec.GoModel.X448.x448LadderBitIndex i32ToInt
    simp only [hv, hremNotLe, Bool.not_true, decide_false, Bool.or_false, ↓reduceIte]
    have hb0 : ¬ (st.nextBit.toInt < 0) := by omega
    have hb448 : ¬ (448 ≤ st.nextBit.toInt) := by omega
    simp only [hb0, hb448, decide_false, Bool.or_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    have hnextValid : Spec.GoModel.X448.validX448LadderSchedule
        { nextBit := st.nextBit - 1, remaining := st.remaining - 1 } = true := by
      unfold Spec.GoModel.X448.validX448LadderSchedule
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨(i32_le _ _).mpr (by rw [hsub1, h0v]; omega),
               (i32_le _ _).mpr (by rw [hsub1, h448v]; omega)⟩, ?_⟩
      rw [hval.2]
    unfold divInt remInt
    have h8ne : ¬ ((8 : Int) == 0) = true := by decide
    simp only [h8ne, Bool.false_eq_true, ↓reduceIte]
    have hdm : Int.tdiv st.nextBit.toInt 8 * 8 + Int.tmod st.nextBit.toInt 8 = st.nextBit.toInt ∧
        0 ≤ Int.tdiv st.nextBit.toInt 8 ∧ Int.tdiv st.nextBit.toInt 8 < 56 ∧
        0 ≤ Int.tmod st.nextBit.toInt 8 ∧ Int.tmod st.nextBit.toInt 8 < 8 := by
      cases hn : st.nextBit.toInt with
      | ofNat k =>
        have hk : k < 448 := by rw [Int.ofNat_eq_coe] at hn; omega
        change ((k / 8 : Nat) : Int) * 8 + ((k % 8 : Nat) : Int) = (k : Int) ∧
          0 ≤ ((k / 8 : Nat) : Int) ∧ ((k / 8 : Nat) : Int) < 56 ∧
          0 ≤ ((k % 8 : Nat) : Int) ∧ ((k % 8 : Nat) : Int) < 8
        omega
      | negSucc k => omega
    exact ⟨trivial, hnextValid, hsub1, hdm.1, hdm.2.1, hdm.2.2.1, hdm.2.2.2.1, hdm.2.2.2.2⟩
  · unfold Spec.GoModel.X448.x448AcceptSharedSecret
    rw [Bool.not_eq_false', beq_iff_eq]
    exact Spec.X448.x448AllZeroMask_zero_iff b

#print axioms Spec.Refinement.RootCurveAEAD.x448_ladderSchedule_and_reject_refines_spec

-- =============================================================================
-- 5. Ed448 (RFC 8032): Conditional Move, Window Mask, Projective Identity/Torsion
--    Group Laws, and Signature Verification Gate Refinement
-- =============================================================================

private theorem ed448_feCMov_refines (a b : Spec.GoModel.Ed448.fieldElem) (cond : UInt8)
    (ha : a.size = 8) (hb : b.size = 8) :
    Spec.GoModel.Ed448.feCMov a b cond = if cond == 0 then a else b := by
  have hlimb : ∀ d s c : UInt64,
      (Spec.GoModel.Kernels.Ed448FeCMovLimb d s c).toBitVec =
        Spec.Ed448.ed448FeCMovLimb d.toBitVec s.toBitVec c.toBitVec := by
    intro d s c
    unfold Spec.GoModel.Kernels.Ed448FeCMovLimb Spec.Ed448.ed448FeCMovLimb bitNotU64
    dsimp only
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, u64_toBitVec_sub, u64_toBitVec_not]
    rfl
  unfold Spec.GoModel.Ed448.feCMov
  rw [subtle_isNonZeroU32_u8]
  have hloop : ∀ (c : UInt64) (n : Nat), n ≤ 8 →
      let out := forRange 0 (n : Int) a (fun i d =>
        setArr d i (Spec.GoModel.Kernels.Ed448FeCMovLimb (getArr d i) (getArr b i) c))
      out.size = 8 ∧
      (∀ k : Nat, k < n → getArr out (k : Int) =
        Spec.GoModel.Kernels.Ed448FeCMovLimb (getArr a (k : Int)) (getArr b (k : Int)) c) ∧
      (∀ k : Nat, n ≤ k → getArr out (k : Int) = getArr a (k : Int)) := by
    intro c n hn
    induction n with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      exact ⟨ha, fun k hk => by omega, fun _ _ => rfl⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨hsz, hlt, hge⟩
      dsimp only
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega,
          forRange_succ 0 (m : Int) _ _ (by omega)]
      refine ⟨by rw [size_setArr]; exact hsz, ?_, ?_⟩
      · intro k hk
        by_cases hkm : k < m
        · rw [getArr_setArr_ne _ (m : Int) (k : Int) _ (by omega)]; exact hlt k hkm
        · have heq : k = m := by omega
          subst heq
          rw [getArr_setArr_same _ (k : Int) _ (by omega) (by omega), hge k (Nat.le_refl k)]
      · intro k hk
        rw [getArr_setArr_ne _ (m : Int) (k : Int) _ (by omega)]
        exact hge k (by omega)
  dsimp only
  cases hc : (cond == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hloop (u8ToU64 1) 8 (Nat.le_refl 8) with ⟨hsz, hget, _⟩
    rw [show ((8 : Nat) : Int) = 8 from rfl] at hsz hget
    generalize (forRange 0 8 a fun i d =>
      setArr d i (Spec.GoModel.Kernels.Ed448FeCMovLimb (getArr d i) (getArr b i) (u8ToU64 1))) = r at hsz hget ⊢
    apply array_ext_getArr r b (by rw [hsz, hb])
    intro k hk; rw [hsz] at hk
    rw [hget k hk]; apply UInt64.toBitVec_inj.mp; rw [hlimb]
    exact Spec.Ed448.ed448FeCMovLimb_one _ _
  · simp only [↓reduceIte]
    rcases hloop (u8ToU64 0) 8 (Nat.le_refl 8) with ⟨hsz, hget, _⟩
    rw [show ((8 : Nat) : Int) = 8 from rfl] at hsz hget
    generalize (forRange 0 8 a fun i d =>
      setArr d i (Spec.GoModel.Kernels.Ed448FeCMovLimb (getArr d i) (getArr b i) (u8ToU64 0))) = r at hsz hget ⊢
    apply array_ext_getArr r a (by rw [hsz, ha])
    intro k hk; rw [hsz] at hk
    rw [hget k hk]; apply UInt64.toBitVec_inj.mp; rw [hlimb]
    exact Spec.Ed448.ed448FeCMovLimb_zero _ _

-- Theorem 5.1: Kernels.Ed448FeCMovLimb, Ed448.FeCMov, Ed448.PointCMov, and
-- Kernels.Ed448WindowSelectMask refine Spec.Ed448.ed448FeCMovLimb & ed448WindowSelectMask.
theorem ed448_cmov_and_windowMask_refines_spec
    (dst src : Spec.GoModel.Ed448.ProjPoint) (cond : UInt8)
    (hd : dst.x.size = 8 ∧ dst.y.size = 8 ∧ dst.z.size = 8)
    (hs : src.x.size = 8 ∧ src.y.size = 8 ∧ src.z.size = 8)
    (nibble idx : UInt8) :
    (∀ d s c : UInt64,
      (Spec.GoModel.Kernels.Ed448FeCMovLimb d s c).toBitVec =
        Spec.Ed448.ed448FeCMovLimb d.toBitVec s.toBitVec c.toBitVec) ∧
    (Spec.GoModel.Kernels.Ed448WindowSelectMask nibble idx).toBitVec =
      Spec.Ed448.ed448WindowSelectMask nibble.toBitVec idx.toBitVec ∧
    Spec.GoModel.Ed448.PointCMov dst src cond = if cond == 0 then dst else src := by
  have hlimb : ∀ d s c : UInt64,
      (Spec.GoModel.Kernels.Ed448FeCMovLimb d s c).toBitVec =
        Spec.Ed448.ed448FeCMovLimb d.toBitVec s.toBitVec c.toBitVec := by
    intro d s c
    unfold Spec.GoModel.Kernels.Ed448FeCMovLimb Spec.Ed448.ed448FeCMovLimb bitNotU64
    dsimp only
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, u64_toBitVec_sub, u64_toBitVec_not]
    rfl
  have hwin : (Spec.GoModel.Kernels.Ed448WindowSelectMask nibble idx).toBitVec =
      Spec.Ed448.ed448WindowSelectMask nibble.toBitVec idx.toBitVec := by
    unfold Spec.GoModel.Kernels.Ed448WindowSelectMask Spec.Ed448.ed448WindowSelectMask u8ToU64
    dsimp only
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_or, u64_toBitVec_sub, u64_zero_bv, u64_one_bv]
    rw [u64_shr_nat_toBitVec _ 63 (by omega)]
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_or, u64_toBitVec_sub, u64_zero_bv, u8_toUInt64_toBitVec]
  refine ⟨hlimb, hwin, ?_⟩
  unfold Spec.GoModel.Ed448.PointCMov Spec.GoModel.Ed448.pointCMov
  dsimp only
  rw [ed448_feCMov_refines dst.x src.x cond hd.1 hs.1,
      ed448_feCMov_refines dst.y src.y cond hd.2.1 hs.2.1,
      ed448_feCMov_refines dst.z src.z cond hd.2.2 hs.2.2]
  cases cond == 0 <;> rfl

#print axioms Spec.Refinement.RootCurveAEAD.ed448_cmov_and_windowMask_refines_spec

def evalEdProjPoint (p : Spec.GoModel.Ed448.ProjPoint) : Int × Int × Int :=
  (Spec.X448.evalFe8 (feLimbsToInt p.x),
   Spec.X448.evalFe8 (feLimbsToInt p.y),
   Spec.X448.evalFe8 (feLimbsToInt p.z))

-- Theorem 5.2: Ed448.PointIdentity refines Spec.Ed448.ed448ProjId and satisfies onEd448Proj.
theorem ed448_pointIdentity_refines_spec (p : Spec.GoModel.Ed448.ProjPoint)
    (hp : p.x.size = 8 ∧ p.y.size = 8 ∧ p.z.size = 8) :
    let idP := Spec.GoModel.Ed448.PointIdentity p
    evalEdProjPoint idP = Spec.Ed448.ed448ProjId ∧
      Spec.Ed448.onEd448Proj (evalEdProjPoint idP) ∧
      Spec.Ed448.ed448ProjValid (evalEdProjPoint idP) := by
  have hzero : ∀ a : Array UInt64, a.size = 8 →
      Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.Ed448.feZero a)) = 0 := by
    intro a ha
    unfold Spec.GoModel.Ed448.feZero
    dsimp only
    rcases setArr8_get a ha (0 : UInt64) 0 0 0 0 0 0 0 with ⟨_, h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [evalFe8_feLimbsToInt, h0, h1, h2, h3, h4, h5, h6, h7]; decide
  have hone : ∀ a : Array UInt64, a.size = 8 →
      Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.Ed448.feOne a)) = 1 := by
    intro a ha
    unfold Spec.GoModel.Ed448.feOne
    dsimp only
    rcases setArr8_get a ha (1 : UInt64) 0 0 0 0 0 0 0 with ⟨_, h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [evalFe8_feLimbsToInt, h0, h1, h2, h3, h4, h5, h6, h7]; decide
  have heq : evalEdProjPoint (Spec.GoModel.Ed448.PointIdentity p) = Spec.Ed448.ed448ProjId := by
    unfold evalEdProjPoint Spec.GoModel.Ed448.PointIdentity Spec.GoModel.Ed448.pointIdentity
      Spec.Ed448.ed448ProjId
    dsimp only
    rw [hzero p.x hp.1, hone p.y hp.2.1, hone p.z hp.2.2]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; exact Spec.Ed448.ed448ProjId_on_curve.1
  · rw [heq]; exact Spec.Ed448.ed448ProjId_on_curve.2

#print axioms Spec.Refinement.RootCurveAEAD.ed448_pointIdentity_refines_spec

-- Fast universal Goldilocks field and Edwards448 projective arithmetic refinement lemmas.
private def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

private theorem sumRange_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ k : Nat, k < n → f k = g k) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumRange
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

private theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih => unfold sumRange; dsimp only; rw [ih]; omega

private theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun k => c * f k) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => unfold sumRange; dsimp only; rw [ih, Int.mul_add]

private theorem sumRange_split (n m : Nat) (f : Nat → Int) :
    sumRange (n + m) f = sumRange n f + sumRange m (fun j => f (n + j)) := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.add_succ]
    change sumRange (n + k) f + f (n + k) = sumRange n f + (sumRange k (fun j => f (n + j)) + f (n + k))
    rw [ih]; omega

private theorem sumRange_update (n idx : Nat) (f g : Nat → Int) (hidx : idx < n)
    (hrest : ∀ k : Nat, k < n → k ≠ idx → g k = f k) :
    sumRange n g = sumRange n f + (g idx - f idx) := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold sumRange
    by_cases heq : idx = m
    · rw [heq, sumRange_congr m g f (fun k hk => hrest k (by omega) (by omega))]
      omega
    · rw [ih (by omega) (fun k hk hne => hrest k (by omega) hne), hrest m (by omega) (by omega)]
      omega

private theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

private theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumRange_succ, ih, Int.add_zero]

private theorem int_pow_one (x : Int) : x ^ 1 = x := by
  rw [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem int_pow_add_local (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp [Int.pow_zero, Int.mul_one]
  | succ k ih => rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

private theorem evalFe8_eq_sumRange (a : Array UInt64) :
    Spec.X448.evalFe8 (feLimbsToInt a) =
      sumRange 8 (fun k => ((getArr a (k : Int)).toNat : Int) * Spec.X448.x448Base56 ^ k) := by
  rw [Spec.X448.x448EvalFe8_radix56]
  dsimp only [sumRange, feLimbsToInt]
  rw [Int.pow_zero, Int.mul_one, int_pow_one]
  simp only [show ((0 : Fin 8).val : Int) = 0 from rfl, show ((1 : Fin 8).val : Int) = 1 from rfl,
    show ((2 : Fin 8).val : Int) = 2 from rfl, show ((3 : Fin 8).val : Int) = 3 from rfl,
    show ((4 : Fin 8).val : Int) = 4 from rfl, show ((5 : Fin 8).val : Int) = 5 from rfl,
    show ((6 : Fin 8).val : Int) = 6 from rfl, show ((7 : Fin 8).val : Int) = 7 from rfl,
    show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl,
    show ((2 : Nat) : Int) = 2 from rfl, show ((3 : Nat) : Int) = 3 from rfl,
    show ((4 : Nat) : Int) = 4 from rfl, show ((5 : Nat) : Int) = 5 from rfl,
    show ((6 : Nat) : Int) = 6 from rfl, show ((7 : Nat) : Int) = 7 from rfl]
  omega

private theorem base56_pow8_mod :
    Spec.X448.x448Base56 ^ 8 = Spec.X448.x448P + (Spec.X448.x448Base56 ^ 4 + 1) := by
  have h4 : Spec.X448.x448Base56 ^ 4 = Spec.X448.x448Phi := by
    simp only [Spec.X448.x448Phi, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h8 : Spec.X448.x448Base56 ^ 8 = Spec.X448.x448Phi * Spec.X448.x448Phi := by
    rw [show (8 : Nat) = 4 + 4 from rfl, int_pow_add_local, h4]
  rw [h8, h4, Spec.X448.x448Goldilocks_identities.2.1]

private theorem base56_pow12_mod :
    Spec.X448.x448Base56 ^ 12 =
      Spec.X448.x448P * (Spec.X448.x448Phi + 1) + (2 * Spec.X448.x448Base56 ^ 4 + 1) := by
  have h4 : Spec.X448.x448Base56 ^ 4 = Spec.X448.x448Phi := by
    simp only [Spec.X448.x448Phi, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h12 : Spec.X448.x448Base56 ^ 12 = Spec.X448.x448Phi * (Spec.X448.x448Phi * Spec.X448.x448Phi) := by
    rw [show (12 : Nat) = 4 + (4 + 4) from rfl, int_pow_add_local, int_pow_add_local, h4]
  rw [h12, h4, Spec.X448.x448Goldilocks_identities.2.2.1]

private theorem base56_pow8_add_r (r : Nat) :
    Spec.X448.x448Base56 ^ (8 + r) =
      (Spec.X448.x448Base56 ^ r + Spec.X448.x448Base56 ^ (4 + r)) +
      Spec.X448.x448P * Spec.X448.x448Base56 ^ r := by
  rw [int_pow_add_local Spec.X448.x448Base56 8 r, base56_pow8_mod,
      int_pow_add_local Spec.X448.x448Base56 4 r, Int.add_mul, Int.add_mul, Int.one_mul]
  omega

private theorem base56_pow12_add_r (r : Nat) :
    Spec.X448.x448Base56 ^ (12 + r) =
      (Spec.X448.x448Base56 ^ r + 2 * Spec.X448.x448Base56 ^ (4 + r)) +
      Spec.X448.x448P * ((Spec.X448.x448Phi + 1) * Spec.X448.x448Base56 ^ r) := by
  rw [int_pow_add_local Spec.X448.x448Base56 12 r, base56_pow12_mod,
      int_pow_add_local Spec.X448.x448Base56 4 r, Int.add_mul, Int.add_mul, Int.one_mul,
      Int.mul_assoc, Int.mul_assoc]
  omega

private def val128 (pHi pLo : Array UInt64) (k : Nat) : Nat :=
  (getArr pHi (k : Int)).toNat * 2 ^ 64 + (getArr pLo (k : Int)).toNat

private theorem mul64_val (x y : UInt64) :
    (mul64 x y).1.toNat * 2 ^ 64 + (mul64 x y).2.toNat = x.toNat * y.toNat := by
  unfold mul64; dsimp only
  have hlt : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_lt_of_lt (u64_toNat_lt x) (u64_toNat_lt y)
  have hhi : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hlt
  rw [UInt64.toNat_ofNat, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hhi,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.mul_comm _ (2 ^ 64), Nat.div_add_mod]

private theorem add128_val (aHi aLo bHi bLo : UInt64)
    (h : aHi.toNat * 2 ^ 64 + aLo.toNat + (bHi.toNat * 2 ^ 64 + bLo.toNat) < 2 ^ 128) :
    (add64 aHi bHi (add64 aLo bLo 0).2).1.toNat * 2 ^ 64 + (add64 aLo bLo 0).1.toNat =
      aHi.toNat * 2 ^ 64 + aLo.toNat + (bHi.toNat * 2 ^ 64 + bLo.toNat) := by
  dsimp only [add64]
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have haLo := u64_toNat_lt aLo; have hbLo := u64_toNat_lt bLo
  have hcLt : (aLo.toNat + bLo.toNat + 0) / 2 ^ 64 < 2 ^ 64 := by omega
  have hsumHi : aHi.toNat + bHi.toNat + (aLo.toNat + bLo.toNat + 0) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [h0, UInt64.toNat_ofNat, UInt64.toNat_ofNat, UInt64.toNat_ofNat,
      Nat.mod_eq_of_lt hcLt, Nat.mod_eq_of_lt hsumHi,
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  omega

private theorem x448CarryStep_val (lo hi carry : UInt64) (hhi : hi.toNat < 2 ^ 55) :
    (Spec.GoModel.Kernels.X448CarryStep lo hi carry).toNat * 2 ^ 56 +
      ((lo + carry) &&& 72057594037927935).toNat =
    hi.toNat * 2 ^ 64 + lo.toNat + carry.toNat := by
  have hbv : ((Spec.GoModel.Kernels.X448CarryStep lo hi carry).toBitVec.zeroExtend 128 <<< 56) +
      ((lo + carry) &&& 72057594037927935).toBitVec.zeroExtend 128 =
      (hi.toBitVec.zeroExtend 128 <<< 64) + lo.toBitVec.zeroExtend 128 + carry.toBitVec.zeroExtend 128 := by
    unfold Spec.GoModel.Kernels.X448CarryStep bitNotU64
    dsimp only
    have hult : BitVec.ult hi.toBitVec (BitVec.ofNat 64 (2 ^ 55)) = true :=
      decide_eq_true (show hi.toNat < (BitVec.ofNat 64 (2 ^ 55)).toNat from hhi)
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, u64_toBitVec_add, u64_toBitVec_not,
      u64_shr_nat_toBitVec _ 63 (by omega), u64_shr_nat_toBitVec _ 56 (by omega),
      u64_shl_nat_toBitVec _ 8 (by omega)]
    have hmask : (72057594037927935 : UInt64).toBitVec = 72057594037927935#64 := rfl
    rw [hmask]
    generalize lo.toBitVec = loB; generalize hi.toBitVec = hiB at hult ⊢; generalize carry.toBitVec = cB
    bv_decide
  have hnat := congrArg BitVec.toNat hbv
  have hlo := u64_toNat_lt lo; have hc := u64_toNat_lt carry
  have hcs := u64_toNat_lt (Spec.GoModel.Kernels.X448CarryStep lo hi carry)
  have hm := (u64_and_mask56_eq_mod (lo + carry)).2.2.1
  have hze : ∀ u : UInt64, (u.toBitVec.zeroExtend 128).toNat = u.toNat := fun u => by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans u.toBitVec.isLt (by decide))]; rfl
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hze] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hnat
  exact hnat

private def x448MulInnerStep (a b : Array UInt64) (i : Int) :
    Int → Array UInt64 × Array UInt64 → Array UInt64 × Array UInt64 :=
  fun (j : Int) (pHi, pLo) =>
    let (_r50, _r51) := mul64 (getArr a i) (getArr b j)
    let (_r52, _r53) := add64 (getArr pLo (i + j)) _r51 0
    let pLo := setArr pLo (i + j) _r52
    let (_r54, _r55) := add64 (getArr pHi (i + j)) _r50 _r53
    let pHi := setArr pHi (i + j) _r54
    (pHi, pLo)

private def x448MulOuterStep (a b : Array UInt64) :
    Int → Array UInt64 × Array UInt64 → Array UInt64 × Array UInt64 :=
  fun (i : Int) (pHi, pLo) =>
    let (pHi, pLo) := forRange (0 : Int) (8 : Int) (pHi, pLo) (x448MulInnerStep a b i)
    (pHi, pLo)

private def x448MulFold1Step :
    Int → Array UInt64 × Array UInt64 → Array UInt64 × Array UInt64 :=
  fun (r : Int) (pHi, pLo) =>
    let sLo := getArr pLo ((8 : Int) + r)
    let sHi := getArr pHi ((8 : Int) + r)
    let (_r58, _r59) := add64 (getArr pLo r) sLo 0
    let pLo := setArr pLo r _r58
    let (_r60, _r61) := add64 (getArr pHi r) sHi _r59
    let pHi := setArr pHi r _r60
    let (_r62, _r63) := add64 (getArr pLo ((4 : Int) + r)) sLo 0
    let pLo := setArr pLo ((4 : Int) + r) _r62
    let (_r64, _r65) := add64 (getArr pHi ((4 : Int) + r)) sHi _r63
    let pHi := setArr pHi ((4 : Int) + r) _r64
    (pHi, pLo)

private def x448MulFold2Step :
    Int → Array UInt64 × Array UInt64 → Array UInt64 × Array UInt64 :=
  fun (r : Int) (pHi, pLo) =>
    let sLo := getArr pLo ((12 : Int) + r)
    let sHi := getArr pHi ((12 : Int) + r)
    let (_r68, _r69) := add64 (getArr pLo r) sLo 0
    let pLo := setArr pLo r _r68
    let (_r70, _r71) := add64 (getArr pHi r) sHi _r69
    let pHi := setArr pHi r _r70
    let (_r72, _r73) := add64 (getArr pLo ((4 : Int) + r)) sLo 0
    let pLo := setArr pLo ((4 : Int) + r) _r72
    let (_r74, _r75) := add64 (getArr pHi ((4 : Int) + r)) sHi _r73
    let pHi := setArr pHi ((4 : Int) + r) _r74
    let (_r76, _r77) := add64 (getArr pLo ((4 : Int) + r)) sLo 0
    let pLo := setArr pLo ((4 : Int) + r) _r76
    let (_r78, _r79) := add64 (getArr pHi ((4 : Int) + r)) sHi _r77
    let pHi := setArr pHi ((4 : Int) + r) _r78
    (pHi, pLo)

private def x448MulCarryStep (pHi pLo : Array UInt64) :
    Int → UInt64 × Array UInt64 → UInt64 × Array UInt64 :=
  fun (i : Int) (carry, dst) =>
    let lo := getArr pLo i
    let hi := getArr pHi i
    let sumLo := lo + carry
    let dst := setArr dst i (sumLo &&& 72057594037927935)
    let carry := Spec.GoModel.Kernels.X448CarryStep lo hi carry
    (carry, dst)

private theorem forRange_eq_of_fn {α : Type} (lo hi : Int) (init : α)
    (f g : Int → α → α) (h : ∀ i x, f i x = g i x) :
    forRange lo hi init f = forRange lo hi init g := by
  have hfg : f = g := by funext i x; exact h i x
  rw [hfg]

private theorem x448FeMulPureGo_eq (dst a b : Array UInt64) :
    Spec.GoModel.Kernels.X448FeMulPureGo dst a b =
      let st1 := forRange (0 : Int) (8 : Int) (mkArr 15 0, mkArr 15 0) (x448MulOuterStep a b)
      let st2 := forRange (0 : Int) (4 : Int) st1 x448MulFold1Step
      let st3 := forRange (0 : Int) (3 : Int) st2 x448MulFold2Step
      let st4 := forRange (0 : Int) (8 : Int) (0, dst) (x448MulCarryStep st3.1 st3.2)
      let d0 := setArr st4.2 0 (getArr st4.2 0 + st4.1)
      let d1 := setArr d0 4 (getArr d0 4 + st4.1)
      Spec.GoModel.Kernels.X448CarryWeak d1 := by
  unfold Spec.GoModel.Kernels.X448FeMulPureGo
  dsimp only
  rw [forRange_eq_of_fn 0 8 (mkArr 15 (0 : UInt64), mkArr 15 (0 : UInt64)) _ (x448MulOuterStep a b) (fun i x => by
    rcases x with ⟨pHi, pLo⟩
    unfold x448MulOuterStep; dsimp only
    rw [forRange_eq_of_fn 0 8 (pHi, pLo) _ (x448MulInnerStep a b i) (fun j y => by
      rcases y with ⟨pHi', pLo'⟩
      unfold x448MulInnerStep; dsimp only)])]
  generalize forRange (0 : Int) (8 : Int) (mkArr 15 (0 : UInt64), mkArr 15 (0 : UInt64)) (x448MulOuterStep a b) = st1
  rcases st1 with ⟨pHi1, pLo1⟩; dsimp only
  rw [forRange_eq_of_fn 0 4 (pHi1, pLo1) _ x448MulFold1Step (fun r x => by
    rcases x with ⟨pHi, pLo⟩
    unfold x448MulFold1Step; dsimp only)]
  generalize forRange (0 : Int) (4 : Int) (pHi1, pLo1) x448MulFold1Step = st2
  rcases st2 with ⟨pHi2, pLo2⟩; dsimp only
  rw [forRange_eq_of_fn 0 3 (pHi2, pLo2) _ x448MulFold2Step (fun r x => by
    rcases x with ⟨pHi, pLo⟩
    unfold x448MulFold2Step; dsimp only)]
  generalize forRange (0 : Int) (3 : Int) (pHi2, pLo2) x448MulFold2Step = st3
  rcases st3 with ⟨pHi3, pLo3⟩; dsimp only
  rw [forRange_eq_of_fn 0 8 ((0 : UInt64), dst) _ (x448MulCarryStep pHi3 pLo3) (fun i x => by
    rcases x with ⟨carry, d⟩
    unfold x448MulCarryStep; rfl)]

private theorem x448Mul_loop1 (a b : Array UInt64)
    (ha : feBounded a (2 ^ 56)) (hb : feBounded b (2 ^ 56)) :
    let st := forRange (0 : Int) (8 : Int) (mkArr 15 0, mkArr 15 0) (x448MulOuterStep a b)
    st.1.size = 15 ∧ st.2.size = 15 ∧
    (∀ k : Nat, k < 15 → val128 st.1 st.2 k ≤ 8 * 2 ^ 112) ∧
    sumRange 15 (fun k => (val128 st.1 st.2 k : Int) * Spec.X448.x448Base56 ^ k) =
      Spec.X448.evalFe8 (feLimbsToInt a) * Spec.X448.evalFe8 (feLimbsToInt b) := by
  have hInner : ∀ (i : Nat), i < 8 →
      ∀ (pHi0 pLo0 : Array UInt64),
        pHi0.size = 15 → pLo0.size = 15 →
        (∀ k : Nat, k < 15 → val128 pHi0 pLo0 k ≤ i * 2 ^ 112) →
      ∀ (m : Nat), m ≤ 8 →
        let st := forRange 0 (m : Int) (pHi0, pLo0) (x448MulInnerStep a b (i : Int))
        st.1.size = 15 ∧ st.2.size = 15 ∧
        (∀ k : Nat, k < 15 → val128 st.1 st.2 k ≤ i * 2 ^ 112 + (if i ≤ k ∧ k < i + m then 2 ^ 112 else 0)) ∧
        sumRange 15 (fun k => (val128 st.1 st.2 k : Int) * Spec.X448.x448Base56 ^ k) =
          sumRange 15 (fun k => (val128 pHi0 pLo0 k : Int) * Spec.X448.x448Base56 ^ k) +
          ((getArr a (i : Int)).toNat : Int) * Spec.X448.x448Base56 ^ i *
            sumRange m (fun j => ((getArr b (j : Int)).toNat : Int) * Spec.X448.x448Base56 ^ j) := by
    intro i hi pHi0 pLo0 hs1 hs2 hb0 m hm
    induction m with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      refine ⟨hs1, hs2, ?_, ?_⟩
      · intro k hk; rw [if_neg (by omega), Nat.add_zero]; exact hb0 k hk
      · rw [sumRange, Int.mul_zero, Int.add_zero]
    | succ r ihr =>
      rcases ihr (by omega) with ⟨s1, s2, hbr, hsum⟩
      dsimp only
      rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega, forRange_succ 0 (r : Int) _ _ (by omega)]
      generalize forRange 0 (r : Int) (pHi0, pLo0) (x448MulInnerStep a b (i : Int)) = prev at s1 s2 hbr hsum ⊢
      rcases prev with ⟨pHi, pLo⟩; dsimp only at s1 s2 hbr hsum ⊢
      have hidx : (i : Int) + (r : Int) = ((i + r : Nat) : Int) := by omega
      have hprevLt : val128 pHi pLo (i + r) ≤ i * 2 ^ 112 := by
        have h := hbr (i + r) (by omega)
        rw [if_neg (by omega), Nat.add_zero] at h
        exact h
      have hai : (getArr a (i : Int)).toNat < 2 ^ 56 := ha.2 i hi
      have hbr' : (getArr b (r : Int)).toNat < 2 ^ 56 := hb.2 r (by omega)
      have hprodLt : (getArr a (i : Int)).toNat * (getArr b (r : Int)).toNat < 2 ^ 112 := by
        rw [show (112 : Nat) = 56 + 56 from rfl, Nat.pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt hai hbr'
      have hmul := mul64_val (getArr a (i : Int)) (getArr b (r : Int))
      have hsumLt : (getArr pHi ((i + r : Nat) : Int)).toNat * 2 ^ 64 +
          (getArr pLo ((i + r : Nat) : Int)).toNat +
          ((mul64 (getArr a (i : Int)) (getArr b (r : Int))).1.toNat * 2 ^ 64 +
           (mul64 (getArr a (i : Int)) (getArr b (r : Int))).2.toNat) < 2 ^ 128 := by
        change val128 pHi pLo (i + r) + _ < 2 ^ 128; rw [hmul]; omega
      have hadd := add128_val _ _ _ _ hsumLt
      have hstepEq : x448MulInnerStep a b (i : Int) (r : Int) (pHi, pLo) =
          (setArr pHi ((i + r : Nat) : Int)
              (add64 (getArr pHi ((i + r : Nat) : Int))
                (mul64 (getArr a (i : Int)) (getArr b (r : Int))).1
                (add64 (getArr pLo ((i + r : Nat) : Int))
                  (mul64 (getArr a (i : Int)) (getArr b (r : Int))).2 0).2).1,
           setArr pLo ((i + r : Nat) : Int)
              (add64 (getArr pLo ((i + r : Nat) : Int))
                (mul64 (getArr a (i : Int)) (getArr b (r : Int))).2 0).1) := by
        unfold x448MulInnerStep; dsimp only; rw [hidx]
      rw [hstepEq]; dsimp only
      have hvalSame : val128
          (setArr pHi ((i + r : Nat) : Int)
              (add64 (getArr pHi ((i + r : Nat) : Int))
                (mul64 (getArr a (i : Int)) (getArr b (r : Int))).1
                (add64 (getArr pLo ((i + r : Nat) : Int))
                  (mul64 (getArr a (i : Int)) (getArr b (r : Int))).2 0).2).1)
          (setArr pLo ((i + r : Nat) : Int)
              (add64 (getArr pLo ((i + r : Nat) : Int))
                (mul64 (getArr a (i : Int)) (getArr b (r : Int))).2 0).1) (i + r) =
          val128 pHi pLo (i + r) + (getArr a (i : Int)).toNat * (getArr b (r : Int)).toNat := by
        unfold val128
        rw [getArr_setArr_same pHi ((i + r : Nat) : Int) _ (by omega) (by omega),
            getArr_setArr_same pLo ((i + r : Nat) : Int) _ (by omega) (by omega),
            hadd, hmul]
      have hvalNe : ∀ k : Nat, k ≠ i + r →
          val128
            (setArr pHi ((i + r : Nat) : Int)
                (add64 (getArr pHi ((i + r : Nat) : Int))
                  (mul64 (getArr a (i : Int)) (getArr b (r : Int))).1
                  (add64 (getArr pLo ((i + r : Nat) : Int))
                    (mul64 (getArr a (i : Int)) (getArr b (r : Int))).2 0).2).1)
            (setArr pLo ((i + r : Nat) : Int)
                (add64 (getArr pLo ((i + r : Nat) : Int))
                  (mul64 (getArr a (i : Int)) (getArr b (r : Int))).2 0).1) k =
          val128 pHi pLo k := by
        intro k hne; unfold val128
        rw [getArr_setArr_ne pHi ((i + r : Nat) : Int) (k : Int) _ (by omega),
            getArr_setArr_ne pLo ((i + r : Nat) : Int) (k : Int) _ (by omega)]
      refine ⟨by rw [size_setArr, s1], by rw [size_setArr, s2], ?_, ?_⟩
      · intro k hk
        by_cases hkeq : k = i + r
        · subst hkeq; rw [hvalSame, if_pos (by omega)]; omega
        · rw [hvalNe k hkeq]
          have h := hbr k hk
          by_cases hin : i ≤ k ∧ k < i + r
          · rw [if_pos hin] at h; rw [if_pos (by omega)]; exact h
          · rw [if_neg hin, Nat.add_zero] at h; rw [if_neg (by omega), Nat.add_zero]; exact h
      · rw [sumRange_update 15 (i + r) (fun k => (val128 pHi pLo k : Int) * Spec.X448.x448Base56 ^ k) _ (by omega)
          (fun k _ hne => by rw [hvalNe k hne]), hvalSame, hsum, sumRange_succ r]
        have hpow : Spec.X448.x448Base56 ^ (i + r) = Spec.X448.x448Base56 ^ i * Spec.X448.x448Base56 ^ r :=
          int_pow_add_local Spec.X448.x448Base56 i r
        have hcast : ((val128 pHi pLo (i + r) + (getArr a (i : Int)).toNat * (getArr b (r : Int)).toNat : Nat) : Int) =
            (val128 pHi pLo (i + r) : Int) + ((getArr a (i : Int)).toNat : Int) * ((getArr b (r : Int)).toNat : Int) := by
          rw [Int.ofNat_add, Int.ofNat_mul]
        rw [hcast, Int.add_mul, hpow, Int.mul_add]
        have hterm : ((getArr a (i : Int)).toNat : Int) * ((getArr b (r : Int)).toNat : Int) *
            (Spec.X448.x448Base56 ^ i * Spec.X448.x448Base56 ^ r) =
            ((getArr a (i : Int)).toNat : Int) * Spec.X448.x448Base56 ^ i *
            (((getArr b (r : Int)).toNat : Int) * Spec.X448.x448Base56 ^ r) := by ac_rfl
        rw [hterm]; omega
  have hOuter : ∀ m : Nat, m ≤ 8 →
      let st := forRange 0 (m : Int) (mkArr 15 0, mkArr 15 0) (x448MulOuterStep a b)
      st.1.size = 15 ∧ st.2.size = 15 ∧
      (∀ k : Nat, k < 15 → val128 st.1 st.2 k ≤ m * 2 ^ 112) ∧
      sumRange 15 (fun k => (val128 st.1 st.2 k : Int) * Spec.X448.x448Base56 ^ k) =
        sumRange m (fun i => ((getArr a (i : Int)).toNat : Int) * Spec.X448.x448Base56 ^ i) *
        Spec.X448.evalFe8 (feLimbsToInt b) := by
    intro m hm
    induction m with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      have h0v : ∀ k : Nat, k < 15 → val128 (mkArr 15 0) (mkArr 15 0) k = 0 := by
        intro k hk; unfold val128
        rw [getArr_mkArr 15 0 (k : Int) (by omega) (by omega)]; rfl
      refine ⟨size_mkArr 15 0, size_mkArr 15 0, fun k hk => by rw [h0v k hk]; omega, ?_⟩
      rw [sumRange_congr 15 _ (fun _ => 0) (fun k hk => by rw [h0v k hk]; simp),
          sumRange_zero_fn, sumRange, Int.zero_mul]
    | succ r ihr =>
      rcases ihr (by omega) with ⟨s1, s2, hbr, hsum⟩
      dsimp only
      rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega, forRange_succ 0 (r : Int) _ _ (by omega)]
      generalize forRange 0 (r : Int) (mkArr 15 (0 : UInt64), mkArr 15 (0 : UInt64)) (x448MulOuterStep a b) = prev at s1 s2 hbr hsum ⊢
      rcases prev with ⟨pHi, pLo⟩; dsimp only at s1 s2 hbr hsum ⊢
      have hstep : x448MulOuterStep a b (r : Int) (pHi, pLo) =
          forRange (0 : Int) (8 : Int) (pHi, pLo) (x448MulInnerStep a b (r : Int)) := by
        unfold x448MulOuterStep; dsimp only
      rw [hstep]
      rcases hInner r (by omega) pHi pLo s1 s2 hbr 8 (Nat.le_refl 8) with ⟨s1', s2', hb', hsum'⟩
      rw [show ((8 : Nat) : Int) = 8 from rfl] at s1' s2' hb' hsum'
      refine ⟨s1', s2', ?_, ?_⟩
      · intro k hk
        have h := hb' k hk
        by_cases hin : r ≤ k ∧ k < r + 8
        · rw [if_pos hin] at h; omega
        · rw [if_neg hin, Nat.add_zero] at h; omega
      · rw [hsum', hsum, ← evalFe8_eq_sumRange b, sumRange_succ, Int.add_mul]
  rcases hOuter 8 (Nat.le_refl 8) with ⟨s1, s2, hb1, hsum1⟩
  rw [show ((8 : Nat) : Int) = 8 from rfl] at s1 s2 hb1 hsum1
  rw [← evalFe8_eq_sumRange a] at hsum1
  exact ⟨s1, s2, hb1, hsum1⟩

private theorem x448Mul_loop2 (pHi1 pLo1 : Array UInt64)
    (s1_1 : pHi1.size = 15) (s2_1 : pLo1.size = 15)
    (hb1 : ∀ k : Nat, k < 15 → val128 pHi1 pLo1 k ≤ 8 * 2 ^ 112) :
    let st := forRange (0 : Int) (4 : Int) (pHi1, pLo1) x448MulFold1Step
    st.1.size = 15 ∧ st.2.size = 15 ∧
    (∀ k : Nat, k < 8 → val128 st.1 st.2 k ≤ 16 * 2 ^ 112) ∧
    (∀ k : Nat, 8 ≤ k → k < 15 → val128 st.1 st.2 k = val128 pHi1 pLo1 k) ∧
    sumRange 8 (fun k => (val128 st.1 st.2 k : Int) * Spec.X448.x448Base56 ^ k) % Spec.X448.x448P =
      (sumRange 8 (fun k => (val128 pHi1 pLo1 k : Int) * Spec.X448.x448Base56 ^ k) +
       sumRange 4 (fun r => (val128 pHi1 pLo1 (8 + r) : Int) * Spec.X448.x448Base56 ^ (8 + r))) % Spec.X448.x448P := by
  have hFold1 : ∀ m : Nat, m ≤ 4 →
      let st := forRange 0 (m : Int) (pHi1, pLo1) x448MulFold1Step
      st.1.size = 15 ∧ st.2.size = 15 ∧
      (∀ k : Nat, k < 15 → val128 st.1 st.2 k ≤
        (if k < m ∨ (4 ≤ k ∧ k < 4 + m) then 16 * 2 ^ 112 else 8 * 2 ^ 112)) ∧
      (∀ k : Nat, 8 ≤ k → k < 15 → val128 st.1 st.2 k = val128 pHi1 pLo1 k) ∧
      sumRange 8 (fun k => (val128 st.1 st.2 k : Int) * Spec.X448.x448Base56 ^ k) % Spec.X448.x448P =
        (sumRange 8 (fun k => (val128 pHi1 pLo1 k : Int) * Spec.X448.x448Base56 ^ k) +
         sumRange m (fun r => (val128 pHi1 pLo1 (8 + r) : Int) * Spec.X448.x448Base56 ^ (8 + r))) % Spec.X448.x448P := by
    intro m hm
    induction m with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      refine ⟨s1_1, s2_1, ?_, fun _ _ _ => rfl, by rw [sumRange, Int.add_zero]⟩
      intro k hk; rw [if_neg (by omega)]; exact hb1 k hk
    | succ r ihr =>
      rcases ihr (by omega) with ⟨fs1, fs2, fhb, ftail, fsum⟩
      dsimp only
      rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega, forRange_succ 0 (r : Int) _ _ (by omega)]
      generalize forRange 0 (r : Int) (pHi1, pLo1) x448MulFold1Step = prev at fs1 fs2 fhb ftail fsum ⊢
      rcases prev with ⟨pHi, pLo⟩; dsimp only at fs1 fs2 fhb ftail fsum ⊢
      have h8r : (8 : Int) + (r : Int) = ((8 + r : Nat) : Int) := by omega
      have h4r : (4 : Int) + (r : Int) = ((4 + r : Nat) : Int) := by omega
      have hpr : val128 pHi pLo r ≤ 8 * 2 ^ 112 := by
        have h := fhb r (by omega); rw [if_neg (by omega)] at h; exact h
      have hp4r : val128 pHi pLo (4 + r) ≤ 8 * 2 ^ 112 := by
        have h := fhb (4 + r) (by omega); rw [if_neg (by omega)] at h; exact h
      have hp8r : val128 pHi pLo (8 + r) ≤ 8 * 2 ^ 112 := by
        have h := fhb (8 + r) (by omega); rw [if_neg (by omega)] at h; exact h
      have hadd1 := add128_val (getArr pHi (r : Int)) (getArr pLo (r : Int))
        (getArr pHi ((8 + r : Nat) : Int)) (getArr pLo ((8 + r : Nat) : Int))
        (by change val128 pHi pLo r + val128 pHi pLo (8 + r) < 2 ^ 128; omega)
      have hadd2 := add128_val (getArr pHi ((4 + r : Nat) : Int)) (getArr pLo ((4 + r : Nat) : Int))
        (getArr pHi ((8 + r : Nat) : Int)) (getArr pLo ((8 + r : Nat) : Int))
        (by change val128 pHi pLo (4 + r) + val128 pHi pLo (8 + r) < 2 ^ 128; omega)
      have hvr : val128 (x448MulFold1Step (r : Int) (pHi, pLo)).1 (x448MulFold1Step (r : Int) (pHi, pLo)).2 r =
          val128 pHi pLo r + val128 pHi pLo (8 + r) := by
        unfold val128 x448MulFold1Step; dsimp only
        rw [h8r, h4r, getArr_setArr_ne _ ((4 + r : Nat) : Int) (r : Int) _ (by omega),
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (r : Int) _ (by omega),
            getArr_setArr_same pHi (r : Int) _ (by omega) (by omega),
            getArr_setArr_same pLo (r : Int) _ (by omega) (by omega)]
        exact hadd1
      have hv4r : val128 (x448MulFold1Step (r : Int) (pHi, pLo)).1 (x448MulFold1Step (r : Int) (pHi, pLo)).2 (4 + r) =
          val128 pHi pLo (4 + r) + val128 pHi pLo (8 + r) := by
        unfold val128 x448MulFold1Step; dsimp only
        rw [h8r, h4r,
            getArr_setArr_same _ ((4 + r : Nat) : Int) _ (by omega) (by rw [size_setArr, fs1]; omega),
            getArr_setArr_same _ ((4 + r : Nat) : Int) _ (by omega) (by rw [size_setArr, fs2]; omega),
            getArr_setArr_ne pHi (r : Int) ((4 + r : Nat) : Int) _ (by omega),
            getArr_setArr_ne pLo (r : Int) ((4 + r : Nat) : Int) _ (by omega)]
        exact hadd2
      have hvOther : ∀ k : Nat, k ≠ r → k ≠ 4 + r →
          val128 (x448MulFold1Step (r : Int) (pHi, pLo)).1 (x448MulFold1Step (r : Int) (pHi, pLo)).2 k =
          val128 pHi pLo k := by
        intro k hk1 hk2; unfold val128 x448MulFold1Step; dsimp only
        rw [h4r, getArr_setArr_ne _ ((4 + r : Nat) : Int) (k : Int) _ (by omega),
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (k : Int) _ (by omega),
            getArr_setArr_ne pHi (r : Int) (k : Int) _ (by omega),
            getArr_setArr_ne pLo (r : Int) (k : Int) _ (by omega)]
      refine ⟨by unfold x448MulFold1Step; dsimp only; rw [size_setArr, size_setArr, fs1],
              by unfold x448MulFold1Step; dsimp only; rw [size_setArr, size_setArr, fs2], ?_, ?_, ?_⟩
      · intro k hk
        by_cases h1 : k = r
        · subst h1; rw [hvr, if_pos (by omega)]; omega
        · by_cases h2 : k = 4 + r
          · subst h2; rw [hv4r, if_pos (by omega)]; omega
          · rw [hvOther k h1 h2]
            have h := fhb k hk
            by_cases hin : k < r ∨ 4 ≤ k ∧ k < 4 + r
            · rw [if_pos hin] at h; rw [if_pos (by omega)]; exact h
            · rw [if_neg hin] at h; rw [if_neg (by omega)]; exact h
      · intro k hk1 hk2; rw [hvOther k (by omega) (by omega)]; exact ftail k hk1 hk2
      · let fNext := fun k =>
          (val128 (x448MulFold1Step (r : Int) (pHi, pLo)).1 (x448MulFold1Step (r : Int) (pHi, pLo)).2 k : Int) *
          Spec.X448.x448Base56 ^ k
        let fMid := fun k =>
          if k = r then
            (val128 (x448MulFold1Step (r : Int) (pHi, pLo)).1 (x448MulFold1Step (r : Int) (pHi, pLo)).2 r : Int) *
            Spec.X448.x448Base56 ^ r
          else (val128 pHi pLo k : Int) * Spec.X448.x448Base56 ^ k
        have hstep1 : sumRange 8 fNext = sumRange 8 fMid + (fNext (4 + r) - fMid (4 + r)) :=
          sumRange_update 8 (4 + r) fMid fNext (by omega) (fun k _ hne => by
            dsimp only [fMid, fNext]; by_cases hkr : k = r
            · subst hkr; rw [if_pos rfl]
            · rw [if_neg hkr, hvOther k hkr hne])
        have hstep2 : sumRange 8 fMid =
            sumRange 8 (fun k => (val128 pHi pLo k : Int) * Spec.X448.x448Base56 ^ k) +
            (fMid r - (val128 pHi pLo r : Int) * Spec.X448.x448Base56 ^ r) :=
          sumRange_update 8 r (fun k => (val128 pHi pLo k : Int) * Spec.X448.x448Base56 ^ k) fMid (by omega)
            (fun k _ hne => by dsimp only [fMid]; rw [if_neg hne])
        have hdiff : sumRange 8 fNext =
            sumRange 8 (fun k => (val128 pHi pLo k : Int) * Spec.X448.x448Base56 ^ k) +
            (val128 pHi1 pLo1 (8 + r) : Int) * (Spec.X448.x448Base56 ^ r + Spec.X448.x448Base56 ^ (4 + r)) := by
          rw [hstep1, hstep2]; dsimp only [fNext, fMid]
          rw [if_pos rfl, if_neg (by omega), hvr, hv4r, ftail (8 + r) (by omega) (by omega),
              Int.ofNat_add, Int.ofNat_add, Int.add_mul, Int.add_mul, Int.mul_add]
          omega
        have hmodStep :
            ((val128 pHi1 pLo1 (8 + r) : Int) *
              (Spec.X448.x448Base56 ^ r + Spec.X448.x448Base56 ^ (4 + r))) % Spec.X448.x448P =
            ((val128 pHi1 pLo1 (8 + r) : Int) * Spec.X448.x448Base56 ^ (8 + r)) % Spec.X448.x448P := by
          have hEq : (val128 pHi1 pLo1 (8 + r) : Int) * Spec.X448.x448Base56 ^ (8 + r) =
              (val128 pHi1 pLo1 (8 + r) : Int) * (Spec.X448.x448Base56 ^ r + Spec.X448.x448Base56 ^ (4 + r)) +
              Spec.X448.x448P * ((val128 pHi1 pLo1 (8 + r) : Int) * Spec.X448.x448Base56 ^ r) := by
            rw [base56_pow8_add_r r, Int.mul_add]
            have hP : (val128 pHi1 pLo1 (8 + r) : Int) * (Spec.X448.x448P * Spec.X448.x448Base56 ^ r) =
                Spec.X448.x448P * ((val128 pHi1 pLo1 (8 + r) : Int) * Spec.X448.x448Base56 ^ r) := by ac_rfl
            rw [hP]
          rw [hEq, Int.add_mul_emod_self_left]
        change sumRange 8 fNext % Spec.X448.x448P = _
        rw [hdiff, Int.add_emod, fsum, hmodStep, ← Int.add_emod, Int.add_assoc, ← sumRange_succ]
  rcases hFold1 4 (Nat.le_refl 4) with ⟨s1, s2, hb, htail, hsum⟩
  rw [show ((4 : Nat) : Int) = 4 from rfl] at s1 s2 hb htail hsum
  refine ⟨s1, s2, fun k hk => ?_, htail, hsum⟩
  have h := hb k (by omega); rw [if_pos (by omega)] at h; exact h

private theorem x448Mul_loop3 (pHi1 pLo1 pHi2 pLo2 : Array UInt64)
    (s1_2 : pHi2.size = 15) (s2_2 : pLo2.size = 15)
    (hb1 : ∀ k : Nat, k < 15 → val128 pHi1 pLo1 k ≤ 8 * 2 ^ 112)
    (hb2 : ∀ k : Nat, k < 8 → val128 pHi2 pLo2 k ≤ 16 * 2 ^ 112)
    (htail2 : ∀ k : Nat, 8 ≤ k → k < 15 → val128 pHi2 pLo2 k = val128 pHi1 pLo1 k) :
    let st := forRange (0 : Int) (3 : Int) (pHi2, pLo2) x448MulFold2Step
    st.1.size = 15 ∧ st.2.size = 15 ∧
    (∀ k : Nat, k < 7 → val128 st.1 st.2 k ≤ 32 * 2 ^ 112) ∧
    val128 st.1 st.2 7 ≤ 16 * 2 ^ 112 ∧
    sumRange 8 (fun k => (val128 st.1 st.2 k : Int) * Spec.X448.x448Base56 ^ k) % Spec.X448.x448P =
      (sumRange 8 (fun k => (val128 pHi2 pLo2 k : Int) * Spec.X448.x448Base56 ^ k) +
       sumRange 3 (fun r => (val128 pHi1 pLo1 (12 + r) : Int) * Spec.X448.x448Base56 ^ (12 + r))) % Spec.X448.x448P := by
  have hFold2 : ∀ m : Nat, m ≤ 3 →
      let st := forRange 0 (m : Int) (pHi2, pLo2) x448MulFold2Step
      st.1.size = 15 ∧ st.2.size = 15 ∧
      (∀ k : Nat, k < 7 → val128 st.1 st.2 k ≤
        (if k < m ∨ (4 ≤ k ∧ k < 4 + m) then 32 * 2 ^ 112 else 16 * 2 ^ 112)) ∧
      val128 st.1 st.2 7 ≤ 16 * 2 ^ 112 ∧
      (∀ k : Nat, 12 ≤ k → k < 15 → val128 st.1 st.2 k = val128 pHi1 pLo1 k) ∧
      sumRange 8 (fun k => (val128 st.1 st.2 k : Int) * Spec.X448.x448Base56 ^ k) % Spec.X448.x448P =
        (sumRange 8 (fun k => (val128 pHi2 pLo2 k : Int) * Spec.X448.x448Base56 ^ k) +
         sumRange m (fun r => (val128 pHi1 pLo1 (12 + r) : Int) * Spec.X448.x448Base56 ^ (12 + r))) % Spec.X448.x448P := by
    intro m hm
    induction m with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      refine ⟨s1_2, s2_2, fun k hk => by rw [if_neg (by omega)]; exact hb2 k (by omega),
              hb2 7 (by omega), fun k hk1 hk2 => htail2 k (by omega) hk2, by rw [sumRange, Int.add_zero]⟩
    | succ r ihr =>
      rcases ihr (by omega) with ⟨fs1, fs2, fhb, fhb7, ftail, fsum⟩
      dsimp only
      rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega, forRange_succ 0 (r : Int) _ _ (by omega)]
      generalize forRange 0 (r : Int) (pHi2, pLo2) x448MulFold2Step = prev at fs1 fs2 fhb fhb7 ftail fsum ⊢
      rcases prev with ⟨pHi, pLo⟩; dsimp only at fs1 fs2 fhb fhb7 ftail fsum ⊢
      have h12r : (12 : Int) + (r : Int) = ((12 + r : Nat) : Int) := by omega
      have h4r : (4 : Int) + (r : Int) = ((4 + r : Nat) : Int) := by omega
      have hpr : val128 pHi pLo r ≤ 16 * 2 ^ 112 := by
        have h := fhb r (by omega); rw [if_neg (by omega)] at h; exact h
      have hp4r : val128 pHi pLo (4 + r) ≤ 16 * 2 ^ 112 := by
        have h := fhb (4 + r) (by omega); rw [if_neg (by omega)] at h; exact h
      have hp12r : val128 pHi pLo (12 + r) ≤ 8 * 2 ^ 112 := by
        rw [ftail (12 + r) (by omega) (by omega)]; exact hb1 (12 + r) (by omega)
      have hadd1 := add128_val (getArr pHi (r : Int)) (getArr pLo (r : Int))
        (getArr pHi ((12 + r : Nat) : Int)) (getArr pLo ((12 + r : Nat) : Int))
        (by change val128 pHi pLo r + val128 pHi pLo (12 + r) < 2 ^ 128; omega)
      have hadd2 := add128_val (getArr pHi ((4 + r : Nat) : Int)) (getArr pLo ((4 + r : Nat) : Int))
        (getArr pHi ((12 + r : Nat) : Int)) (getArr pLo ((12 + r : Nat) : Int))
        (by change val128 pHi pLo (4 + r) + val128 pHi pLo (12 + r) < 2 ^ 128; omega)
      have hadd3 := add128_val
        (add64 (getArr pHi ((4 + r : Nat) : Int)) (getArr pHi ((12 + r : Nat) : Int))
          (add64 (getArr pLo ((4 + r : Nat) : Int)) (getArr pLo ((12 + r : Nat) : Int)) 0).2).1
        (add64 (getArr pLo ((4 + r : Nat) : Int)) (getArr pLo ((12 + r : Nat) : Int)) 0).1
        (getArr pHi ((12 + r : Nat) : Int)) (getArr pLo ((12 + r : Nat) : Int))
        (by rw [hadd2]; change val128 pHi pLo (4 + r) + val128 pHi pLo (12 + r) + val128 pHi pLo (12 + r) < 2 ^ 128; omega)
      have hvr : val128 (x448MulFold2Step (r : Int) (pHi, pLo)).1 (x448MulFold2Step (r : Int) (pHi, pLo)).2 r =
          val128 pHi pLo r + val128 pHi pLo (12 + r) := by
        unfold val128 x448MulFold2Step; dsimp only
        rw [h12r, h4r,
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (r : Int) _ (by omega),
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (r : Int) _ (by omega),
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (r : Int) _ (by omega),
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (r : Int) _ (by omega),
            getArr_setArr_same pHi (r : Int) _ (by omega) (by omega),
            getArr_setArr_same pLo (r : Int) _ (by omega) (by omega)]
        exact hadd1
      have hv4r : val128 (x448MulFold2Step (r : Int) (pHi, pLo)).1 (x448MulFold2Step (r : Int) (pHi, pLo)).2 (4 + r) =
          val128 pHi pLo (4 + r) + 2 * val128 pHi pLo (12 + r) := by
        unfold val128 x448MulFold2Step; dsimp only
        rw [h12r, h4r,
            getArr_setArr_same _ ((4 + r : Nat) : Int) _ (by omega) (by simp only [size_setArr, fs1, fs2]; omega),
            getArr_setArr_same _ ((4 + r : Nat) : Int) _ (by omega) (by simp only [size_setArr, fs1, fs2]; omega),
            getArr_setArr_same _ ((4 + r : Nat) : Int) _ (by omega) (by simp only [size_setArr, fs1, fs2]; omega),
            getArr_setArr_same _ ((4 + r : Nat) : Int) _ (by omega) (by simp only [size_setArr, fs1, fs2]; omega),
            getArr_setArr_ne pHi (r : Int) ((4 + r : Nat) : Int) _ (by omega),
            getArr_setArr_ne pLo (r : Int) ((4 + r : Nat) : Int) _ (by omega)]
        rw [hadd3, hadd2]; omega
      have hvOther : ∀ k : Nat, k ≠ r → k ≠ 4 + r →
          val128 (x448MulFold2Step (r : Int) (pHi, pLo)).1 (x448MulFold2Step (r : Int) (pHi, pLo)).2 k =
          val128 pHi pLo k := by
        intro k hk1 hk2; unfold val128 x448MulFold2Step; dsimp only
        rw [h4r,
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (k : Int) _ (by omega),
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (k : Int) _ (by omega),
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (k : Int) _ (by omega),
            getArr_setArr_ne _ ((4 + r : Nat) : Int) (k : Int) _ (by omega),
            getArr_setArr_ne pHi (r : Int) (k : Int) _ (by omega),
            getArr_setArr_ne pLo (r : Int) (k : Int) _ (by omega)]
      refine ⟨by unfold x448MulFold2Step; dsimp only; rw [size_setArr, size_setArr, size_setArr, fs1],
              by unfold x448MulFold2Step; dsimp only; rw [size_setArr, size_setArr, size_setArr, fs2], ?_, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h1 : k = r
        · subst h1; rw [hvr, if_pos (by omega)]; omega
        · by_cases h2 : k = 4 + r
          · subst h2; rw [hv4r, if_pos (by omega)]; omega
          · rw [hvOther k h1 h2]
            have h := fhb k hk
            by_cases hin : k < r ∨ 4 ≤ k ∧ k < 4 + r
            · rw [if_pos hin] at h; rw [if_pos (by omega)]; exact h
            · rw [if_neg hin] at h; rw [if_neg (by omega)]; exact h
      · rw [hvOther 7 (by omega) (by omega)]; exact fhb7
      · intro k hk1 hk2; rw [hvOther k (by omega) (by omega)]; exact ftail k hk1 hk2
      · let fNext := fun k =>
          (val128 (x448MulFold2Step (r : Int) (pHi, pLo)).1 (x448MulFold2Step (r : Int) (pHi, pLo)).2 k : Int) *
          Spec.X448.x448Base56 ^ k
        let fMid := fun k =>
          if k = r then
            (val128 (x448MulFold2Step (r : Int) (pHi, pLo)).1 (x448MulFold2Step (r : Int) (pHi, pLo)).2 r : Int) *
            Spec.X448.x448Base56 ^ r
          else (val128 pHi pLo k : Int) * Spec.X448.x448Base56 ^ k
        have hstep1 : sumRange 8 fNext = sumRange 8 fMid + (fNext (4 + r) - fMid (4 + r)) :=
          sumRange_update 8 (4 + r) fMid fNext (by omega) (fun k _ hne => by
            dsimp only [fMid, fNext]; by_cases hkr : k = r
            · subst hkr; rw [if_pos rfl]
            · rw [if_neg hkr, hvOther k hkr hne])
        have hstep2 : sumRange 8 fMid =
            sumRange 8 (fun k => (val128 pHi pLo k : Int) * Spec.X448.x448Base56 ^ k) +
            (fMid r - (val128 pHi pLo r : Int) * Spec.X448.x448Base56 ^ r) :=
          sumRange_update 8 r (fun k => (val128 pHi pLo k : Int) * Spec.X448.x448Base56 ^ k) fMid (by omega)
            (fun k _ hne => by dsimp only [fMid]; rw [if_neg hne])
        have hdiff : sumRange 8 fNext =
            sumRange 8 (fun k => (val128 pHi pLo k : Int) * Spec.X448.x448Base56 ^ k) +
            (val128 pHi1 pLo1 (12 + r) : Int) * (Spec.X448.x448Base56 ^ r + 2 * Spec.X448.x448Base56 ^ (4 + r)) := by
          rw [hstep1, hstep2]; dsimp only [fNext, fMid]
          rw [if_pos rfl, if_neg (by omega), hvr, hv4r, ftail (12 + r) (by omega) (by omega),
              Int.ofNat_add, Int.ofNat_add, Int.ofNat_mul, Int.add_mul, Int.add_mul, Int.mul_add]
          have h2assoc : (2 * (val128 pHi1 pLo1 (12 + r) : Int)) * Spec.X448.x448Base56 ^ (4 + r) =
              (val128 pHi1 pLo1 (12 + r) : Int) * (2 * Spec.X448.x448Base56 ^ (4 + r)) := by ac_rfl
          rw [show ((2 : Nat) : Int) = 2 from rfl, h2assoc]; omega
        have hmodStep :
            ((val128 pHi1 pLo1 (12 + r) : Int) *
              (Spec.X448.x448Base56 ^ r + 2 * Spec.X448.x448Base56 ^ (4 + r))) % Spec.X448.x448P =
            ((val128 pHi1 pLo1 (12 + r) : Int) * Spec.X448.x448Base56 ^ (12 + r)) % Spec.X448.x448P := by
          have hEq : (val128 pHi1 pLo1 (12 + r) : Int) * Spec.X448.x448Base56 ^ (12 + r) =
              (val128 pHi1 pLo1 (12 + r) : Int) * (Spec.X448.x448Base56 ^ r + 2 * Spec.X448.x448Base56 ^ (4 + r)) +
              Spec.X448.x448P * ((val128 pHi1 pLo1 (12 + r) : Int) *
                ((Spec.X448.x448Phi + 1) * Spec.X448.x448Base56 ^ r)) := by
            rw [base56_pow12_add_r r, Int.mul_add]
            have hP : (val128 pHi1 pLo1 (12 + r) : Int) *
                  (Spec.X448.x448P * ((Spec.X448.x448Phi + 1) * Spec.X448.x448Base56 ^ r)) =
                Spec.X448.x448P * ((val128 pHi1 pLo1 (12 + r) : Int) *
                  ((Spec.X448.x448Phi + 1) * Spec.X448.x448Base56 ^ r)) := by ac_rfl
            rw [hP]
          rw [hEq, Int.add_mul_emod_self_left]
        change sumRange 8 fNext % Spec.X448.x448P = _
        rw [hdiff, Int.add_emod, fsum, hmodStep, ← Int.add_emod, Int.add_assoc, ← sumRange_succ]
  rcases hFold2 3 (Nat.le_refl 3) with ⟨s1, s2, hb, hb7, _, hsum⟩
  rw [show ((3 : Nat) : Int) = 3 from rfl] at s1 s2 hb hb7 hsum
  refine ⟨s1, s2, fun k hk => ?_, hb7, hsum⟩
  have h := hb k hk
  by_cases hin : k < 3 ∨ 4 ≤ k ∧ k < 4 + 3
  · rw [if_pos hin] at h; exact h
  · rw [if_neg hin] at h; omega

private theorem x448Mul_loop4 (dst pHi3 pLo3 : Array UInt64) (hdst : dst.size = 8)
    (hb3 : ∀ k : Nat, k < 7 → val128 pHi3 pLo3 k ≤ 32 * 2 ^ 112)
    (hb3_7 : val128 pHi3 pLo3 7 ≤ 16 * 2 ^ 112) :
    let st := forRange (0 : Int) (8 : Int) (0, dst) (x448MulCarryStep pHi3 pLo3)
    st.2.size = 8 ∧ st.1.toNat ≤ 16 * 2 ^ 56 + 33 ∧
    (∀ k : Nat, k < 8 → (getArr st.2 (k : Int)).toNat < 2 ^ 56) ∧
    sumRange 8 (fun k => ((getArr st.2 (k : Int)).toNat : Int) * Spec.X448.x448Base56 ^ k) +
      (st.1.toNat : Int) * Spec.X448.x448Base56 ^ 8 =
      sumRange 8 (fun k => (val128 pHi3 pLo3 k : Int) * Spec.X448.x448Base56 ^ k) := by
  have hCarry : ∀ m : Nat, m ≤ 8 →
      let st := forRange 0 (m : Int) (0, dst) (x448MulCarryStep pHi3 pLo3)
      st.2.size = 8 ∧
      st.1.toNat ≤ (if m = 8 then 16 * 2 ^ 56 + 33 else 33 * 2 ^ 56) ∧
      (∀ k : Nat, k < m → (getArr st.2 (k : Int)).toNat < 2 ^ 56) ∧
      sumRange m (fun k => ((getArr st.2 (k : Int)).toNat : Int) * Spec.X448.x448Base56 ^ k) +
        (st.1.toNat : Int) * Spec.X448.x448Base56 ^ m =
        sumRange m (fun k => (val128 pHi3 pLo3 k : Int) * Spec.X448.x448Base56 ^ k) := by
    intro m hm
    induction m with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      refine ⟨hdst, by simp, fun k hk => by omega, by simp [sumRange]⟩
    | succ r ihr =>
      rcases ihr (by omega) with ⟨csz, hcb, hdb, csum⟩
      dsimp only
      rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega, forRange_succ 0 (r : Int) _ _ (by omega)]
      generalize forRange 0 (r : Int) ((0 : UInt64), dst) (x448MulCarryStep pHi3 pLo3) = prev at csz hcb hdb csum ⊢
      rcases prev with ⟨cPrev, dPrev⟩; dsimp only at csz hcb hdb csum ⊢
      rw [if_neg (by omega)] at hcb
      have hvBound : val128 pHi3 pLo3 r ≤ (if r = 7 then 16 * 2 ^ 112 else 32 * 2 ^ 112) := by
        by_cases h7 : r = 7
        · subst h7; rw [if_pos rfl]; exact hb3_7
        · rw [if_neg h7]; exact hb3 r (by omega)
      have hhiLt : (getArr pHi3 (r : Int)).toNat < 2 ^ 55 := by
        unfold val128 at hvBound
        by_cases h7 : r = 7
        · rw [if_pos h7] at hvBound; omega
        · rw [if_neg h7] at hvBound; omega
      have hstep := x448CarryStep_val (getArr pLo3 (r : Int)) (getArr pHi3 (r : Int)) cPrev hhiLt
      have hlimLt := (u64_and_mask56_eq_mod (getArr pLo3 (r : Int) + cPrev)).2.2.1
      unfold x448MulCarryStep; dsimp only
      refine ⟨by rw [size_setArr, csz], ?_, ?_, ?_⟩
      · by_cases h7 : r = 7
        · subst h7; rw [if_pos rfl] at hvBound ⊢; unfold val128 at hvBound; omega
        · rw [if_neg h7] at hvBound; rw [if_neg (by omega)]; unfold val128 at hvBound; omega
      · intro k hk
        by_cases hkr : k < r
        · rw [getArr_setArr_ne dPrev (r : Int) (k : Int) _ (by omega)]; exact hdb k hkr
        · have heq : k = r := by omega
          subst heq; rw [getArr_setArr_same dPrev (k : Int) _ (by omega) (by omega)]; exact hlimLt
      · rw [sumRange_succ, sumRange_succ]
        have hcongr : sumRange r (fun k => ((getArr (setArr dPrev (r : Int) ((getArr pLo3 (r : Int) + cPrev) &&& 72057594037927935)) (k : Int)).toNat : Int) * Spec.X448.x448Base56 ^ k) =
            sumRange r (fun k => ((getArr dPrev (k : Int)).toNat : Int) * Spec.X448.x448Base56 ^ k) :=
          sumRange_congr r _ _ (fun k hk => by rw [getArr_setArr_ne dPrev (r : Int) (k : Int) _ (by omega)])
        rw [hcongr, getArr_setArr_same dPrev (r : Int) _ (by omega) (by omega), Int.pow_succ]
        have hstepI : ((Spec.GoModel.Kernels.X448CarryStep (getArr pLo3 (r : Int)) (getArr pHi3 (r : Int)) cPrev).toNat : Int) * Spec.X448.x448Base56 +
            (((getArr pLo3 (r : Int) + cPrev) &&& 72057594037927935).toNat : Int) =
            (val128 pHi3 pLo3 r : Int) + (cPrev.toNat : Int) := by
          unfold val128 Spec.X448.x448Base56; omega
        have hmulB : ((Spec.GoModel.Kernels.X448CarryStep (getArr pLo3 (r : Int)) (getArr pHi3 (r : Int)) cPrev).toNat : Int) * (Spec.X448.x448Base56 ^ r * Spec.X448.x448Base56) +
            (((getArr pLo3 (r : Int) + cPrev) &&& 72057594037927935).toNat : Int) * Spec.X448.x448Base56 ^ r =
            (val128 pHi3 pLo3 r : Int) * Spec.X448.x448Base56 ^ r + (cPrev.toNat : Int) * Spec.X448.x448Base56 ^ r := by
          have h1 : ((Spec.GoModel.Kernels.X448CarryStep (getArr pLo3 (r : Int)) (getArr pHi3 (r : Int)) cPrev).toNat : Int) * (Spec.X448.x448Base56 ^ r * Spec.X448.x448Base56) =
              (((Spec.GoModel.Kernels.X448CarryStep (getArr pLo3 (r : Int)) (getArr pHi3 (r : Int)) cPrev).toNat : Int) * Spec.X448.x448Base56) * Spec.X448.x448Base56 ^ r := by ac_rfl
          rw [h1, ← Int.add_mul, hstepI, Int.add_mul]
        omega
  rcases hCarry 8 (Nat.le_refl 8) with ⟨csz8, hcb8, hdb8, csum8⟩
  rw [show ((8 : Nat) : Int) = 8 from rfl] at csz8 hcb8 hdb8 csum8
  rw [if_pos rfl] at hcb8
  exact ⟨csz8, hcb8, hdb8, csum8⟩

private theorem x448FeMulPureGo_refines (dst a b : Array UInt64) (hdst : dst.size = 8)
    (ha : feBounded a (2 ^ 56)) (hb : feBounded b (2 ^ 56)) :
    feBounded (Spec.GoModel.Kernels.X448FeMulPureGo dst a b) (2 ^ 56) ∧
    Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.Kernels.X448FeMulPureGo dst a b)) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) * Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P := by
  rw [x448FeMulPureGo_eq]; dsimp only
  have h1 := x448Mul_loop1 a b ha hb
  generalize forRange (0 : Int) (8 : Int) (mkArr 15 (0 : UInt64), mkArr 15 (0 : UInt64)) (x448MulOuterStep a b) = st1 at h1 ⊢
  rcases st1 with ⟨pHi1, pLo1⟩; rcases h1 with ⟨s1_1, s2_1, hb1, hsum1⟩
  dsimp only at s1_1 s2_1 hb1 hsum1 ⊢
  have h2 := x448Mul_loop2 pHi1 pLo1 s1_1 s2_1 hb1
  generalize forRange (0 : Int) (4 : Int) (pHi1, pLo1) x448MulFold1Step = st2 at h2 ⊢
  rcases st2 with ⟨pHi2, pLo2⟩; rcases h2 with ⟨s1_2, s2_2, hb2, htail2, hsum2⟩
  dsimp only at s1_2 s2_2 hb2 htail2 hsum2 ⊢
  have h3 := x448Mul_loop3 pHi1 pLo1 pHi2 pLo2 s1_2 s2_2 hb1 hb2 htail2
  generalize forRange (0 : Int) (3 : Int) (pHi2, pLo2) x448MulFold2Step = st3 at h3 ⊢
  rcases st3 with ⟨pHi3, pLo3⟩; rcases h3 with ⟨_, _, hb3, hb3_7, hsum3⟩
  dsimp only at hb3 hb3_7 hsum3 ⊢
  have hst3Mod : sumRange 8 (fun k => (val128 pHi3 pLo3 k : Int) * Spec.X448.x448Base56 ^ k) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) * Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P := by
    rw [hsum3, Int.add_emod, hsum2, ← Int.add_emod,
        ← sumRange_split 8 4 (fun k => (val128 pHi1 pLo1 k : Int) * Spec.X448.x448Base56 ^ k),
        ← sumRange_split 12 3 (fun k => (val128 pHi1 pLo1 k : Int) * Spec.X448.x448Base56 ^ k), hsum1]
  have h4 := x448Mul_loop4 dst pHi3 pLo3 hdst hb3 hb3_7
  generalize forRange (0 : Int) (8 : Int) ((0 : UInt64), dst) (x448MulCarryStep pHi3 pLo3) = st4 at h4 ⊢
  rcases st4 with ⟨carry4, dst4⟩; rcases h4 with ⟨csz8, hcb8, hdb8, csum8⟩
  dsimp only at csz8 hcb8 hdb8 csum8 ⊢
  have hd0Lt : (getArr dst4 0).toNat < 2 ^ 56 := hdb8 0 (by omega)
  have hd4Lt : (getArr dst4 4).toNat < 2 ^ 56 := hdb8 4 (by omega)
  have haddW0 : (getArr dst4 0 + carry4).toNat = (getArr dst4 0).toNat + carry4.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have haddW4 : (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4).toNat =
      (getArr dst4 4).toNat + carry4.toNat := by
    rw [getArr_setArr_ne dst4 0 4 _ (by omega), UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hg0 : getArr (setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
      (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4)) 0 = getArr dst4 0 + carry4 := by
    rw [getArr_setArr_ne _ 4 0 _ (by omega), getArr_setArr_same dst4 0 _ (by omega) (by omega)]
  have hg4 : getArr (setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
      (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4)) 4 =
      getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4 :=
    getArr_setArr_same _ 4 _ (by omega) (by rw [size_setArr, csz8]; omega)
  have hgo : ∀ k : Nat, k ≠ 0 → k ≠ 4 →
      getArr (setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
        (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4)) (k : Int) = getArr dst4 (k : Int) := by
    intro k h0 h4
    rw [getArr_setArr_ne _ 4 (k : Int) _ (by omega), getArr_setArr_ne dst4 0 (k : Int) _ (by omega)]
  have hszW : (setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
      (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4)).size = 8 := by
    rw [size_setArr, size_setArr, csz8]
  generalize setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
      (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4) = dW at hg0 hg4 hgo hszW ⊢
  have hbndW : ∀ k : Nat, k < 8 → (getArr dW (k : Int)).toNat < 2 ^ 62 := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0; rw [show ((0 : Nat) : Int) = 0 from rfl, hg0, haddW0]; omega
    · by_cases h4 : k = 4
      · subst h4; rw [show ((4 : Nat) : Int) = 4 from rfl, hg4, haddW4]; omega
      · rw [hgo k h0 h4]; have := hdb8 k hk; omega
  have hevalW : Spec.X448.evalFe8 (feLimbsToInt dW) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) * Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P := by
    have hdiff : Spec.X448.evalFe8 (feLimbsToInt dW) =
        Spec.X448.evalFe8 (feLimbsToInt dst4) + (carry4.toNat : Int) * (Spec.X448.x448Base56 ^ 4 + 1) := by
      rw [evalFe8_feLimbsToInt, evalFe8_feLimbsToInt]
      have h4phi : Spec.X448.x448Base56 ^ 4 = Spec.X448.x448Phi := by
        simp only [Spec.X448.x448Phi, Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hg0, hg4, haddW0, haddW4, h4phi]
      rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, hgo 1 (by omega) (by omega),
          show (2 : Int) = ((2 : Nat) : Int) from rfl, hgo 2 (by omega) (by omega),
          show (3 : Int) = ((3 : Nat) : Int) from rfl, hgo 3 (by omega) (by omega),
          show (5 : Int) = ((5 : Nat) : Int) from rfl, hgo 5 (by omega) (by omega),
          show (6 : Int) = ((6 : Nat) : Int) from rfl, hgo 6 (by omega) (by omega),
          show (7 : Int) = ((7 : Nat) : Int) from rfl, hgo 7 (by omega) (by omega)]
      simp only [Int.ofNat_add, Int.mul_add, Int.add_mul, Int.mul_one]
      have hcomm : Spec.X448.x448Phi * (carry4.toNat : Int) = (carry4.toNat : Int) * Spec.X448.x448Phi :=
        Int.mul_comm _ _
      rw [hcomm]; omega
    have hE : Spec.X448.evalFe8 (feLimbsToInt dst4) + (carry4.toNat : Int) * Spec.X448.x448Base56 ^ 8 =
        (Spec.X448.evalFe8 (feLimbsToInt dst4) + (carry4.toNat : Int) * (Spec.X448.x448Base56 ^ 4 + 1)) +
        Spec.X448.x448P * (carry4.toNat : Int) := by
      rw [base56_pow8_mod, Int.mul_add]
      have hcommP : (carry4.toNat : Int) * Spec.X448.x448P = Spec.X448.x448P * (carry4.toNat : Int) :=
        Int.mul_comm _ _
      rw [hcommP]; omega
    rw [hdiff, ← hst3Mod, ← csum8, ← evalFe8_eq_sumRange dst4, hE, Int.add_mul_emod_self_left]
  rcases x448CarryWeak_refines dW hszW hbndW with ⟨hbnd, hmod⟩
  exact ⟨hbnd, by rw [hmod, hevalW]⟩

private def ed448MulSmallStep (a : Array UInt64) (c : UInt64) :
    Int → UInt64 × Array UInt64 → UInt64 × Array UInt64 :=
  fun (i : Int) (carry, dst) =>
    let (_r105, _r106) := mul64 (getArr a i) c
    let (_r107, _r108) := add64 _r106 carry 0
    let hi := _r105 + _r108
    let dst := setArr dst i (_r107 &&& 72057594037927935)
    let carry := shrU64 _r107 56 ||| shlU64 hi 8
    (carry, dst)

private theorem ed448_feMulSmall_eq (dst a : Array UInt64) (c : UInt64) :
    Spec.GoModel.Ed448.feMulSmall dst a c =
      let st := forRange (0 : Int) (8 : Int) (0, dst) (ed448MulSmallStep a c)
      let d0 := setArr st.2 0 (getArr st.2 0 + st.1)
      let d1 := setArr d0 4 (getArr d0 4 + st.1)
      Spec.GoModel.Kernels.X448CarryWeak d1 := by
  unfold Spec.GoModel.Ed448.feMulSmall; dsimp only
  rw [forRange_eq_of_fn 0 8 ((0 : UInt64), dst) _ (ed448MulSmallStep a c) (fun i x => by
    rcases x with ⟨carry, d⟩
    unfold ed448MulSmallStep; dsimp only)]

private theorem ed448_feMulSmall_refines (dst a : Array UInt64) (c : UInt64)
    (hdst : dst.size = 8) (ha : feBounded a (2 ^ 56)) (hc : c.toNat < 2 ^ 16) :
    feBounded (Spec.GoModel.Ed448.feMulSmall dst a c) (2 ^ 56) ∧
    Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.Ed448.feMulSmall dst a c)) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) * (c.toNat : Int)) % Spec.X448.x448P := by
  have hcarryCombine : ∀ lo hi : UInt64, hi.toNat < 2 ^ 16 →
      (shrU64 lo 56 ||| shlU64 hi 8).toNat * 2 ^ 56 + (lo &&& 72057594037927935).toNat =
      hi.toNat * 2 ^ 64 + lo.toNat := by
    intro lo hi hhi
    have hbv : ((shrU64 lo 56 ||| shlU64 hi 8).toBitVec.zeroExtend 128 <<< 56) +
        (lo &&& 72057594037927935).toBitVec.zeroExtend 128 =
        (hi.toBitVec.zeroExtend 128 <<< 64) + lo.toBitVec.zeroExtend 128 := by
      have hult : BitVec.ult hi.toBitVec (BitVec.ofNat 64 (2 ^ 16)) = true :=
        decide_eq_true (show hi.toNat < (BitVec.ofNat 64 (2 ^ 16)).toNat from hhi)
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and,
        u64_shr_nat_toBitVec _ 56 (by omega), u64_shl_nat_toBitVec _ 8 (by omega)]
      have hmask : (72057594037927935 : UInt64).toBitVec = 72057594037927935#64 := rfl
      rw [hmask]
      generalize lo.toBitVec = loB; generalize hi.toBitVec = hiB at hult ⊢
      bv_decide
    have hnat := congrArg BitVec.toNat hbv
    have hze : ∀ u : UInt64, (u.toBitVec.zeroExtend 128).toNat = u.toNat := fun u => by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans u.toBitVec.isLt (by decide))]; rfl
    have hlo := u64_toNat_lt lo
    have hcs := u64_toNat_lt (shrU64 lo 56 ||| shlU64 hi 8)
    have hm := (u64_and_mask56_eq_mod lo).2.2.1
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hze] at hnat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    exact hnat
  have hLoop : ∀ m : Nat, m ≤ 8 →
      let st := forRange 0 (m : Int) (0, dst) (ed448MulSmallStep a c)
      st.2.size = 8 ∧ st.1.toNat < 2 ^ 17 ∧
      (∀ k : Nat, k < m → (getArr st.2 (k : Int)).toNat < 2 ^ 56) ∧
      sumRange m (fun k => ((getArr st.2 (k : Int)).toNat : Int) * Spec.X448.x448Base56 ^ k) +
        (st.1.toNat : Int) * Spec.X448.x448Base56 ^ m =
        sumRange m (fun k => ((getArr a (k : Int)).toNat : Int) * Spec.X448.x448Base56 ^ k) * (c.toNat : Int) := by
    intro m hm
    induction m with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      refine ⟨hdst, show (0 : UInt64).toNat < 2 ^ 17 from by decide, fun k hk => by omega, by simp [sumRange]⟩
    | succ r ihr =>
      rcases ihr (by omega) with ⟨csz, hcb, hdb, csum⟩
      dsimp only
      rw [show ((r + 1 : Nat) : Int) = (r : Int) + 1 by omega, forRange_succ 0 (r : Int) _ _ (by omega)]
      generalize forRange 0 (r : Int) ((0 : UInt64), dst) (ed448MulSmallStep a c) = prev at csz hcb hdb csum ⊢
      rcases prev with ⟨cPrev, dPrev⟩; dsimp only at csz hcb hdb csum ⊢
      have har : (getArr a (r : Int)).toNat < 2 ^ 56 := ha.2 r (by omega)
      have hmul := mul64_val (getArr a (r : Int)) c
      have hprodLt : (getArr a (r : Int)).toNat * c.toNat < 2 ^ 72 := by
        rw [show (72 : Nat) = 56 + 16 from rfl, Nat.pow_add]
        exact Nat.mul_lt_mul_of_lt_of_lt har hc
      unfold ed448MulSmallStep; dsimp only
      generalize mul64 (getArr a (r : Int)) c = mp at hmul ⊢
      rcases mp with ⟨hi0, lo0⟩; dsimp only at hmul ⊢
      have hhi0Lt : hi0.toNat < 2 ^ 8 := by omega
      have hlo1 : (add64 lo0 cPrev 0).1.toNat + (add64 lo0 cPrev 0).2.toNat * 2 ^ 64 = lo0.toNat + cPrev.toNat ∧
          (add64 lo0 cPrev 0).2.toNat ≤ 1 := by
        dsimp only [add64]
        have h0 : (0 : UInt64).toNat = 0 := rfl
        have hlo0 := u64_toNat_lt lo0
        have hdivLt : (lo0.toNat + cPrev.toNat + 0) / 2 ^ 64 < 2 ^ 64 := by omega
        rw [h0, UInt64.toNat_ofNat, UInt64.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
            Nat.mod_eq_of_lt hdivLt]
        omega
      generalize add64 lo0 cPrev 0 = ap at hlo1 ⊢
      rcases ap with ⟨lo1, k1⟩; dsimp only at hlo1 ⊢
      have hhi1 : (hi0 + k1).toNat = hi0.toNat + k1.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have hcomb := hcarryCombine lo1 (hi0 + k1) (by omega)
      have htot : (shrU64 lo1 56 ||| shlU64 (hi0 + k1) 8).toNat * 2 ^ 56 +
          (lo1 &&& 72057594037927935).toNat = (getArr a (r : Int)).toNat * c.toNat + cPrev.toNat := by
        rw [hcomb, hhi1]; omega
      have hlimLt := (u64_and_mask56_eq_mod lo1).2.2.1
      refine ⟨by rw [size_setArr, csz], by omega, ?_, ?_⟩
      · intro k hk
        by_cases hkr : k < r
        · rw [getArr_setArr_ne dPrev (r : Int) (k : Int) _ (by omega)]; exact hdb k hkr
        · have heq : k = r := by omega
          subst heq; rw [getArr_setArr_same dPrev (k : Int) _ (by omega) (by omega)]; exact hlimLt
      · rw [sumRange_succ, sumRange_succ]
        have hcongr : sumRange r (fun k => ((getArr (setArr dPrev (r : Int) (lo1 &&& 72057594037927935)) (k : Int)).toNat : Int) * Spec.X448.x448Base56 ^ k) =
            sumRange r (fun k => ((getArr dPrev (k : Int)).toNat : Int) * Spec.X448.x448Base56 ^ k) :=
          sumRange_congr r _ _ (fun k hk => by rw [getArr_setArr_ne dPrev (r : Int) (k : Int) _ (by omega)])
        rw [hcongr, getArr_setArr_same dPrev (r : Int) _ (by omega) (by omega), Int.pow_succ, Int.add_mul]
        have htotI : ((shrU64 lo1 56 ||| shlU64 (hi0 + k1) 8).toNat : Int) * Spec.X448.x448Base56 +
            ((lo1 &&& 72057594037927935).toNat : Int) =
            ((getArr a (r : Int)).toNat : Int) * (c.toNat : Int) + (cPrev.toNat : Int) := by
          unfold Spec.X448.x448Base56
          have hcast : (((getArr a (r : Int)).toNat * c.toNat : Nat) : Int) =
              ((getArr a (r : Int)).toNat : Int) * (c.toNat : Int) := Int.ofNat_mul _ _
          omega
        have hmulB : ((shrU64 lo1 56 ||| shlU64 (hi0 + k1) 8).toNat : Int) * (Spec.X448.x448Base56 ^ r * Spec.X448.x448Base56) +
            ((lo1 &&& 72057594037927935).toNat : Int) * Spec.X448.x448Base56 ^ r =
            ((getArr a (r : Int)).toNat : Int) * Spec.X448.x448Base56 ^ r * (c.toNat : Int) +
            (cPrev.toNat : Int) * Spec.X448.x448Base56 ^ r := by
          have h1 : ((shrU64 lo1 56 ||| shlU64 (hi0 + k1) 8).toNat : Int) * (Spec.X448.x448Base56 ^ r * Spec.X448.x448Base56) =
              (((shrU64 lo1 56 ||| shlU64 (hi0 + k1) 8).toNat : Int) * Spec.X448.x448Base56) * Spec.X448.x448Base56 ^ r := by ac_rfl
          have h2 : (((getArr a (r : Int)).toNat : Int) * (c.toNat : Int)) * Spec.X448.x448Base56 ^ r =
              ((getArr a (r : Int)).toNat : Int) * Spec.X448.x448Base56 ^ r * (c.toNat : Int) := by ac_rfl
          rw [h1, ← Int.add_mul, htotI, Int.add_mul, h2]
        omega
  rw [ed448_feMulSmall_eq]; dsimp only
  have h8 := hLoop 8 (Nat.le_refl 8)
  rw [show ((8 : Nat) : Int) = 8 from rfl] at h8
  generalize forRange (0 : Int) (8 : Int) ((0 : UInt64), dst) (ed448MulSmallStep a c) = st4 at h8 ⊢
  rcases st4 with ⟨carry4, dst4⟩; rcases h8 with ⟨csz8, hcb8, hdb8, csum8⟩
  dsimp only at csz8 hcb8 hdb8 csum8 ⊢
  rw [← evalFe8_eq_sumRange a] at csum8
  have hd0Lt : (getArr dst4 0).toNat < 2 ^ 56 := hdb8 0 (by omega)
  have hd4Lt : (getArr dst4 4).toNat < 2 ^ 56 := hdb8 4 (by omega)
  have haddW0 : (getArr dst4 0 + carry4).toNat = (getArr dst4 0).toNat + carry4.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have haddW4 : (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4).toNat =
      (getArr dst4 4).toNat + carry4.toNat := by
    rw [getArr_setArr_ne dst4 0 4 _ (by omega), UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hg0 : getArr (setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
      (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4)) 0 = getArr dst4 0 + carry4 := by
    rw [getArr_setArr_ne _ 4 0 _ (by omega), getArr_setArr_same dst4 0 _ (by omega) (by omega)]
  have hg4 : getArr (setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
      (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4)) 4 =
      getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4 :=
    getArr_setArr_same _ 4 _ (by omega) (by rw [size_setArr, csz8]; omega)
  have hgo : ∀ k : Nat, k ≠ 0 → k ≠ 4 →
      getArr (setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
        (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4)) (k : Int) = getArr dst4 (k : Int) := by
    intro k h0 h4
    rw [getArr_setArr_ne _ 4 (k : Int) _ (by omega), getArr_setArr_ne dst4 0 (k : Int) _ (by omega)]
  have hszW : (setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
      (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4)).size = 8 := by
    rw [size_setArr, size_setArr, csz8]
  generalize setArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4
      (getArr (setArr dst4 0 (getArr dst4 0 + carry4)) 4 + carry4) = dW at hg0 hg4 hgo hszW ⊢
  have hbndW : ∀ k : Nat, k < 8 → (getArr dW (k : Int)).toNat < 2 ^ 62 := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0; rw [show ((0 : Nat) : Int) = 0 from rfl, hg0, haddW0]; omega
    · by_cases h4 : k = 4
      · subst h4; rw [show ((4 : Nat) : Int) = 4 from rfl, hg4, haddW4]; omega
      · rw [hgo k h0 h4]; have := hdb8 k hk; omega
  have hevalW : Spec.X448.evalFe8 (feLimbsToInt dW) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) * (c.toNat : Int)) % Spec.X448.x448P := by
    have hdiff : Spec.X448.evalFe8 (feLimbsToInt dW) =
        Spec.X448.evalFe8 (feLimbsToInt dst4) + (carry4.toNat : Int) * (Spec.X448.x448Base56 ^ 4 + 1) := by
      rw [evalFe8_feLimbsToInt, evalFe8_feLimbsToInt]
      have h4phi : Spec.X448.x448Base56 ^ 4 = Spec.X448.x448Phi := by
        simp only [Spec.X448.x448Phi, Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hg0, hg4, haddW0, haddW4, h4phi]
      rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, hgo 1 (by omega) (by omega),
          show (2 : Int) = ((2 : Nat) : Int) from rfl, hgo 2 (by omega) (by omega),
          show (3 : Int) = ((3 : Nat) : Int) from rfl, hgo 3 (by omega) (by omega),
          show (5 : Int) = ((5 : Nat) : Int) from rfl, hgo 5 (by omega) (by omega),
          show (6 : Int) = ((6 : Nat) : Int) from rfl, hgo 6 (by omega) (by omega),
          show (7 : Int) = ((7 : Nat) : Int) from rfl, hgo 7 (by omega) (by omega)]
      simp only [Int.ofNat_add, Int.mul_add, Int.add_mul, Int.mul_one]
      have hcomm : Spec.X448.x448Phi * (carry4.toNat : Int) = (carry4.toNat : Int) * Spec.X448.x448Phi :=
        Int.mul_comm _ _
      rw [hcomm]; omega
    have hE : Spec.X448.evalFe8 (feLimbsToInt dst4) + (carry4.toNat : Int) * Spec.X448.x448Base56 ^ 8 =
        (Spec.X448.evalFe8 (feLimbsToInt dst4) + (carry4.toNat : Int) * (Spec.X448.x448Base56 ^ 4 + 1)) +
        Spec.X448.x448P * (carry4.toNat : Int) := by
      rw [base56_pow8_mod, Int.mul_add]
      have hcommP : (carry4.toNat : Int) * Spec.X448.x448P = Spec.X448.x448P * (carry4.toNat : Int) :=
        Int.mul_comm _ _
      rw [hcommP]; omega
    rw [hdiff, ← csum8, ← evalFe8_eq_sumRange dst4, hE, Int.add_mul_emod_self_left]
  rcases x448CarryWeak_refines dW hszW hbndW with ⟨hbnd, hmod⟩
  exact ⟨hbnd, by rw [hmod, hevalW]⟩

private theorem block4_bounds (a0 a1 a2 a3 B : Int) (hB : 0 < B)
    (h0 : 0 ≤ a0 ∧ a0 < B) (h1 : 0 ≤ a1 ∧ a1 < B)
    (h2 : 0 ≤ a2 ∧ a2 < B) (h3 : 0 ≤ a3 ∧ a3 < B) :
    0 ≤ a0 + a1 * B + a2 * B ^ 2 + a3 * B ^ 3 ∧
    a0 + a1 * B + a2 * B ^ 2 + a3 * B ^ 3 < B ^ 4 := by
  have hB0 : 0 ≤ B := Int.le_of_lt hB
  have hB2 : 0 ≤ B ^ 2 := by rw [Int.pow_succ, int_pow_one]; exact Int.mul_nonneg hB0 hB0
  have hB3 : 0 ≤ B ^ 3 := by rw [Int.pow_succ]; exact Int.mul_nonneg hB2 hB0
  have m1 := Int.mul_nonneg h1.1 hB0
  have m2 := Int.mul_nonneg h2.1 hB2
  have m3 := Int.mul_nonneg h3.1 hB3
  have s1 := Int.mul_le_mul_of_nonneg_right (show a1 ≤ B - 1 by omega) hB0
  have s2 := Int.mul_le_mul_of_nonneg_right (show a2 ≤ B - 1 by omega) hB2
  have s3 := Int.mul_le_mul_of_nonneg_right (show a3 ≤ B - 1 by omega) hB3
  have e1 : (B - 1) * B = B ^ 2 - B := by rw [Int.pow_succ, int_pow_one, Int.sub_mul, Int.one_mul]
  have e2 : (B - 1) * B ^ 2 = B ^ 3 - B ^ 2 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm B (B ^ 2), ← Int.pow_succ]
  have e3 : (B - 1) * B ^ 3 = B ^ 4 - B ^ 3 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm B (B ^ 3), ← Int.pow_succ]
  omega

private theorem block4_zero (a0 a1 a2 a3 B : Int) (hB : 0 < B)
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (heq : a0 + a1 * B + a2 * B ^ 2 + a3 * B ^ 3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have hB0 : 0 ≤ B := Int.le_of_lt hB
  have hB2p : 0 < B ^ 2 := by rw [Int.pow_succ, int_pow_one]; exact Int.mul_pos hB hB
  have hB3p : 0 < B ^ 3 := by rw [Int.pow_succ]; exact Int.mul_pos hB2p hB
  have m1 := Int.mul_nonneg h1 hB0
  have m2 := Int.mul_nonneg h2 (Int.le_of_lt hB2p)
  have m3 := Int.mul_nonneg h3 (Int.le_of_lt hB3p)
  have z0 : a0 = 0 := by omega
  have z1 : a1 * B = 0 := by omega
  have z2 : a2 * B ^ 2 = 0 := by omega
  have z3 : a3 * B ^ 3 = 0 := by omega
  have za1 : a1 = 0 := by
    by_cases hz : a1 = 0
    · exact hz
    · exfalso; have hp := Int.mul_pos (show 0 < a1 by omega) hB; omega
  have za2 : a2 = 0 := by
    by_cases hz : a2 = 0
    · exact hz
    · exfalso; have hp := Int.mul_pos (show 0 < a2 by omega) hB2p; omega
  have za3 : a3 = 0 := by
    by_cases hz : a3 = 0
    · exact hz
    · exfalso; have hp := Int.mul_pos (show 0 < a3 by omega) hB3p; omega
  exact ⟨z0, za1, za2, za3⟩

private theorem evalFe8_bounded_range (a : Array UInt64) (ha : feBounded a (2 ^ 56)) :
    0 ≤ Spec.X448.evalFe8 (feLimbsToInt a) ∧
    Spec.X448.evalFe8 (feLimbsToInt a) < Spec.X448.x448Base56 ^ 8 := by
  have hB : 0 < Spec.X448.x448Base56 := by decide
  have hBInt : ∀ k : Nat, k < 8 →
      0 ≤ ((getArr a (k : Int)).toNat : Int) ∧ ((getArr a (k : Int)).toNat : Int) < Spec.X448.x448Base56 := by
    intro k hk
    have hlt := ha.2 k hk
    have hBeq : Spec.X448.x448Base56 = ((2 ^ 56 : Nat) : Int) := rfl
    rw [hBeq]; omega
  have hlo := block4_bounds
    ((getArr a 0).toNat : Int) ((getArr a 1).toNat : Int)
    ((getArr a 2).toNat : Int) ((getArr a 3).toNat : Int) Spec.X448.x448Base56 hB
    (hBInt 0 (by omega)) (hBInt 1 (by omega)) (hBInt 2 (by omega)) (hBInt 3 (by omega))
  have hhi := block4_bounds
    ((getArr a 4).toNat : Int) ((getArr a 5).toNat : Int)
    ((getArr a 6).toNat : Int) ((getArr a 7).toNat : Int) Spec.X448.x448Base56 hB
    (hBInt 4 (by omega)) (hBInt 5 (by omega)) (hBInt 6 (by omega)) (hBInt 7 (by omega))
  have h4 : Spec.X448.x448Phi = Spec.X448.x448Base56 ^ 4 := by
    simp only [Spec.X448.x448Phi, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have h8 : Spec.X448.x448Base56 ^ 8 = Spec.X448.x448Base56 ^ 4 * Spec.X448.x448Base56 ^ 4 :=
    int_pow_add_local Spec.X448.x448Base56 4 4
  have hB4p : 0 < Spec.X448.x448Base56 ^ 4 := by omega
  have hB40 : 0 ≤ Spec.X448.x448Base56 ^ 4 := Int.le_of_lt hB4p
  rw [evalFe8_feLimbsToInt, h4]
  generalize ((getArr a 0).toNat : Int) + ((getArr a 1).toNat : Int) * Spec.X448.x448Base56 +
    ((getArr a 2).toNat : Int) * Spec.X448.x448Base56 ^ 2 +
    ((getArr a 3).toNat : Int) * Spec.X448.x448Base56 ^ 3 = lo at hlo ⊢
  generalize ((getArr a 4).toNat : Int) + ((getArr a 5).toNat : Int) * Spec.X448.x448Base56 +
    ((getArr a 6).toNat : Int) * Spec.X448.x448Base56 ^ 2 +
    ((getArr a 7).toNat : Int) * Spec.X448.x448Base56 ^ 3 = hi at hhi ⊢
  have hm := Int.mul_nonneg hB40 hhi.1
  have hup := Int.mul_le_mul_of_nonneg_left (show hi ≤ Spec.X448.x448Base56 ^ 4 - 1 by omega) hB40
  have hexp : Spec.X448.x448Base56 ^ 4 * (Spec.X448.x448Base56 ^ 4 - 1) =
      Spec.X448.x448Base56 ^ 8 - Spec.X448.x448Base56 ^ 4 := by
    rw [Int.mul_sub, Int.mul_one, ← h8]
  omega

private theorem evalFe8_zero_iff_limbs_zero (a : Array UInt64) (ha : feBounded a (2 ^ 56)) :
    Spec.X448.evalFe8 (feLimbsToInt a) = 0 ↔ ∀ k : Nat, k < 8 → getArr a (k : Int) = 0 := by
  have hB : 0 < Spec.X448.x448Base56 := by decide
  have hBInt : ∀ k : Nat, k < 8 →
      0 ≤ ((getArr a (k : Int)).toNat : Int) ∧ ((getArr a (k : Int)).toNat : Int) < Spec.X448.x448Base56 := by
    intro k hk
    have hlt := ha.2 k hk
    have hBeq : Spec.X448.x448Base56 = ((2 ^ 56 : Nat) : Int) := rfl
    rw [hBeq]; omega
  have hu0 : ∀ u : UInt64, (u.toNat : Int) = 0 → u = 0 := fun u h => by
    apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    change u.toNat = 0; omega
  constructor
  · intro heq
    rw [evalFe8_feLimbsToInt] at heq
    have h4 : Spec.X448.x448Phi = Spec.X448.x448Base56 ^ 4 := by
      simp only [Spec.X448.x448Phi, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [h4] at heq
    have hlo := block4_bounds
      ((getArr a 0).toNat : Int) ((getArr a 1).toNat : Int)
      ((getArr a 2).toNat : Int) ((getArr a 3).toNat : Int) Spec.X448.x448Base56 hB
      (hBInt 0 (by omega)) (hBInt 1 (by omega)) (hBInt 2 (by omega)) (hBInt 3 (by omega))
    have hhi := block4_bounds
      ((getArr a 4).toNat : Int) ((getArr a 5).toNat : Int)
      ((getArr a 6).toNat : Int) ((getArr a 7).toNat : Int) Spec.X448.x448Base56 hB
      (hBInt 4 (by omega)) (hBInt 5 (by omega)) (hBInt 6 (by omega)) (hBInt 7 (by omega))
    have hB4p : 0 < Spec.X448.x448Base56 ^ 4 := by omega
    have hlo0 : ((getArr a 0).toNat : Int) + ((getArr a 1).toNat : Int) * Spec.X448.x448Base56 +
        ((getArr a 2).toNat : Int) * Spec.X448.x448Base56 ^ 2 +
        ((getArr a 3).toNat : Int) * Spec.X448.x448Base56 ^ 3 = 0 ∧
        ((getArr a 4).toNat : Int) + ((getArr a 5).toNat : Int) * Spec.X448.x448Base56 +
        ((getArr a 6).toNat : Int) * Spec.X448.x448Base56 ^ 2 +
        ((getArr a 7).toNat : Int) * Spec.X448.x448Base56 ^ 3 = 0 := by
      generalize ((getArr a 0).toNat : Int) + ((getArr a 1).toNat : Int) * Spec.X448.x448Base56 +
        ((getArr a 2).toNat : Int) * Spec.X448.x448Base56 ^ 2 +
        ((getArr a 3).toNat : Int) * Spec.X448.x448Base56 ^ 3 = lo at hlo heq ⊢
      generalize ((getArr a 4).toNat : Int) + ((getArr a 5).toNat : Int) * Spec.X448.x448Base56 +
        ((getArr a 6).toNat : Int) * Spec.X448.x448Base56 ^ 2 +
        ((getArr a 7).toNat : Int) * Spec.X448.x448Base56 ^ 3 = hi at hhi heq ⊢
      have hmul0 := Int.mul_nonneg (Int.le_of_lt hB4p) hhi.1
      have hloZ : lo = 0 := by omega
      have hhiZ : hi = 0 := by
        by_cases hz : hi = 0
        · exact hz
        · exfalso; have hp := Int.mul_pos hB4p (show 0 < hi by omega); omega
      exact ⟨hloZ, hhiZ⟩
    rcases block4_zero _ _ _ _ Spec.X448.x448Base56 hB (hBInt 0 (by omega)).1 (hBInt 1 (by omega)).1
        (hBInt 2 (by omega)).1 (hBInt 3 (by omega)).1 hlo0.1 with ⟨z0, z1, z2, z3⟩
    rcases block4_zero _ _ _ _ Spec.X448.x448Base56 hB (hBInt 4 (by omega)).1 (hBInt 5 (by omega)).1
        (hBInt 6 (by omega)).1 (hBInt 7 (by omega)).1 hlo0.2 with ⟨z4, z5, z6, z7⟩
    intro k hk
    match k with
    | 0 => exact hu0 _ z0
    | 1 => exact hu0 _ z1
    | 2 => exact hu0 _ z2
    | 3 => exact hu0 _ z3
    | 4 => exact hu0 _ z4
    | 5 => exact hu0 _ z5
    | 6 => exact hu0 _ z6
    | 7 => exact hu0 _ z7
    | _ + 8 => omega
  · intro hall
    rw [evalFe8_feLimbsToInt]
    have z0 : getArr a 0 = 0 := hall 0 (by omega)
    have z1 : getArr a 1 = 0 := hall 1 (by omega)
    have z2 : getArr a 2 = 0 := hall 2 (by omega)
    have z3 : getArr a 3 = 0 := hall 3 (by omega)
    have z4 : getArr a 4 = 0 := hall 4 (by omega)
    have z5 : getArr a 5 = 0 := hall 5 (by omega)
    have z6 : getArr a 6 = 0 := hall 6 (by omega)
    have z7 : getArr a 7 = 0 := hall 7 (by omega)
    rw [z0, z1, z2, z3, z4, z5, z6, z7]; decide

private theorem ed448_feCanonicalize_refines (a : Array UInt64) (ha : feBounded a (2 ^ 62)) :
    feBounded (Spec.GoModel.Ed448.feCanonicalize a) (2 ^ 56) ∧
    Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.Ed448.feCanonicalize a)) =
      Spec.X448.evalFe8 (feLimbsToInt a) % Spec.X448.x448P := by
  rcases x448CarryWeak_refines a ha.1 ha.2 with ⟨hdBnd, hdMod⟩
  unfold Spec.GoModel.Ed448.feCanonicalize
  dsimp only
  generalize Spec.GoModel.Kernels.X448CarryWeak a = d at hdBnd hdMod ⊢
  rw [forRange_step 1 4 _ _ (by omega), show (1 : Int) + 1 = 2 from rfl,
      forRange_step 2 4 _ _ (by omega), show (2 : Int) + 1 = 3 from rfl,
      forRange_step 3 4 _ _ (by omega), show (3 : Int) + 1 = 4 from rfl,
      forRange_empty 4 4 _ _ (by omega)]
  dsimp only
  rw [forRange_step 5 8 _ _ (by omega), show (5 : Int) + 1 = 6 from rfl,
      forRange_step 6 8 _ _ (by omega), show (6 : Int) + 1 = 7 from rfl,
      forRange_step 7 8 _ _ (by omega), show (7 : Int) + 1 = 8 from rfl,
      forRange_empty 8 8 _ _ (by omega)]
  dsimp only
  have hmod : ∀ u : UInt64, (u &&& 72057594037927935).toNat = u.toNat % 2 ^ 56 := fun u => by
    have h := (u64_and_mask56_eq_mod u).1; unfold Spec.X448.x448Base56 at h; omega
  have hdiv : ∀ u : UInt64, (shrU64 u 56).toNat = u.toNat / 2 ^ 56 := fun u => by
    have h := (u64_and_mask56_eq_mod u).2.1; unfold Spec.X448.x448Base56 at h; omega
  have hadd : ∀ u v : UInt64, u.toNat + v.toNat < 2 ^ 64 → (u + v).toNat = u.toNat + v.toNat :=
    fun u v huv => by rw [UInt64.toNat_add, Nat.mod_eq_of_lt huv]
  have hd0 : (getArr d 0).toNat < 2 ^ 56 := hdBnd.2 0 (by omega)
  have hd1 : (getArr d 1).toNat < 2 ^ 56 := hdBnd.2 1 (by omega)
  have hd2 : (getArr d 2).toNat < 2 ^ 56 := hdBnd.2 2 (by omega)
  have hd3 : (getArr d 3).toNat < 2 ^ 56 := hdBnd.2 3 (by omega)
  have hd4 : (getArr d 4).toNat < 2 ^ 56 := hdBnd.2 4 (by omega)
  have hd5 : (getArr d 5).toNat < 2 ^ 56 := hdBnd.2 5 (by omega)
  have hd6 : (getArr d 6).toNat < 2 ^ 56 := hdBnd.2 6 (by omega)
  have hd7 : (getArr d 7).toNat < 2 ^ 56 := hdBnd.2 7 (by omega)
  have h1Nat : (1 : UInt64).toNat = 1 := rfl
  have ev0 : (getArr d 0 + 1).toNat = (getArr d 0).toNat + 1 := by rw [hadd _ _ (by rw [h1Nat]; omega), h1Nat]
  generalize getArr d 0 + 1 = v0u at ev0 ⊢
  have ec0 : (shrU64 v0u 56).toNat = v0u.toNat / 2 ^ 56 := hdiv _
  generalize shrU64 v0u 56 = c0u at ec0 ⊢
  have bc0 : c0u.toNat ≤ 1 := by rw [ec0, ev0]; omega
  have ev1 : (getArr d 1 + c0u).toNat = (getArr d 1).toNat + c0u.toNat := hadd _ _ (by omega)
  generalize getArr d 1 + c0u = v1u at ev1 ⊢
  have ec1 : (shrU64 v1u 56).toNat = v1u.toNat / 2 ^ 56 := hdiv _
  generalize shrU64 v1u 56 = c1u at ec1 ⊢
  have bc1 : c1u.toNat ≤ 1 := by rw [ec1, ev1]; omega
  have ev2 : (getArr d 2 + c1u).toNat = (getArr d 2).toNat + c1u.toNat := hadd _ _ (by omega)
  generalize getArr d 2 + c1u = v2u at ev2 ⊢
  have ec2 : (shrU64 v2u 56).toNat = v2u.toNat / 2 ^ 56 := hdiv _
  generalize shrU64 v2u 56 = c2u at ec2 ⊢
  have bc2 : c2u.toNat ≤ 1 := by rw [ec2, ev2]; omega
  have ev3 : (getArr d 3 + c2u).toNat = (getArr d 3).toNat + c2u.toNat := hadd _ _ (by omega)
  generalize getArr d 3 + c2u = v3u at ev3 ⊢
  have ec3 : (shrU64 v3u 56).toNat = v3u.toNat / 2 ^ 56 := hdiv _
  generalize shrU64 v3u 56 = c3u at ec3 ⊢
  have bc3 : c3u.toNat ≤ 1 := by rw [ec3, ev3]; omega
  have ev4a : (getArr d 4 + c3u).toNat = (getArr d 4).toNat + c3u.toNat := hadd _ _ (by omega)
  have ev4 : (getArr d 4 + c3u + 1).toNat = (getArr d 4).toNat + c3u.toNat + 1 := by
    rw [hadd _ _ (by rw [ev4a, h1Nat]; omega), ev4a, h1Nat]
  generalize getArr d 4 + c3u + 1 = v4u at ev4 ⊢
  have ec4 : (shrU64 v4u 56).toNat = v4u.toNat / 2 ^ 56 := hdiv _
  generalize shrU64 v4u 56 = c4u at ec4 ⊢
  have bc4 : c4u.toNat ≤ 1 := by rw [ec4, ev4]; omega
  have ev5 : (getArr d 5 + c4u).toNat = (getArr d 5).toNat + c4u.toNat := hadd _ _ (by omega)
  generalize getArr d 5 + c4u = v5u at ev5 ⊢
  have ec5 : (shrU64 v5u 56).toNat = v5u.toNat / 2 ^ 56 := hdiv _
  generalize shrU64 v5u 56 = c5u at ec5 ⊢
  have bc5 : c5u.toNat ≤ 1 := by rw [ec5, ev5]; omega
  have ev6 : (getArr d 6 + c5u).toNat = (getArr d 6).toNat + c5u.toNat := hadd _ _ (by omega)
  generalize getArr d 6 + c5u = v6u at ev6 ⊢
  have ec6 : (shrU64 v6u 56).toNat = v6u.toNat / 2 ^ 56 := hdiv _
  generalize shrU64 v6u 56 = c6u at ec6 ⊢
  have bc6 : c6u.toNat ≤ 1 := by rw [ec6, ev6]; omega
  have ev7 : (getArr d 7 + c6u).toNat = (getArr d 7).toNat + c6u.toNat := hadd _ _ (by omega)
  generalize getArr d 7 + c6u = v7u at ev7 ⊢
  have ec7 : (shrU64 v7u 56).toNat = v7u.toNat / 2 ^ 56 := hdiv _
  generalize shrU64 v7u 56 = c7u at ec7 ⊢
  have bc7 : c7u.toNat ≤ 1 := by rw [ec7, ev7]; omega
  rcases setArr8_get (mkArr 8 (0 : UInt64)) (size_mkArr 8 0)
      (v0u &&& 72057594037927935) (v1u &&& 72057594037927935)
      (v2u &&& 72057594037927935) (v3u &&& 72057594037927935)
      (v4u &&& 72057594037927935) (v5u &&& 72057594037927935)
      (v6u &&& 72057594037927935) (v7u &&& 72057594037927935)
    with ⟨htSz, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7⟩
  generalize setArr (setArr (setArr (setArr (setArr (setArr (setArr (setArr (mkArr 8 (0 : UInt64))
      0 (v0u &&& 72057594037927935)) 1 (v1u &&& 72057594037927935))
      2 (v2u &&& 72057594037927935)) 3 (v3u &&& 72057594037927935))
      4 (v4u &&& 72057594037927935)) 5 (v5u &&& 72057594037927935))
      6 (v6u &&& 72057594037927935)) 7 (v7u &&& 72057594037927935) = tArr at htSz ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ⊢
  have htBnd : feBounded tArr (2 ^ 56) := by
    refine ⟨htSz, fun k hk => ?_⟩
    match k with
    | 0 => change (getArr tArr 0).toNat < _; rw [ht0, hmod]; exact Nat.mod_lt _ (by decide)
    | 1 => change (getArr tArr 1).toNat < _; rw [ht1, hmod]; exact Nat.mod_lt _ (by decide)
    | 2 => change (getArr tArr 2).toNat < _; rw [ht2, hmod]; exact Nat.mod_lt _ (by decide)
    | 3 => change (getArr tArr 3).toNat < _; rw [ht3, hmod]; exact Nat.mod_lt _ (by decide)
    | 4 => change (getArr tArr 4).toNat < _; rw [ht4, hmod]; exact Nat.mod_lt _ (by decide)
    | 5 => change (getArr tArr 5).toNat < _; rw [ht5, hmod]; exact Nat.mod_lt _ (by decide)
    | 6 => change (getArr tArr 6).toNat < _; rw [ht6, hmod]; exact Nat.mod_lt _ (by decide)
    | 7 => change (getArr tArr 7).toNat < _; rw [ht7, hmod]; exact Nat.mod_lt _ (by decide)
    | _ + 8 => omega
  have htEq : Spec.X448.evalFe8 (feLimbsToInt tArr) + (c7u.toNat : Int) * Spec.X448.x448Base56 ^ 8 =
      Spec.X448.evalFe8 (feLimbsToInt d) + (Spec.X448.x448Base56 ^ 4 + 1) := by
    have hdm : ∀ n : Nat, ((n % 2 ^ 56 : Nat) : Int) + ((n / 2 ^ 56 : Nat) : Int) * Spec.X448.x448Base56 = (n : Int) := by
      intro n
      have h := Nat.mod_add_div n (2 ^ 56)
      have hB : Spec.X448.x448Base56 = ((2 ^ 56 : Nat) : Int) := rfl
      rw [hB, Int.mul_comm]; omega
    have hstep : ∀ (v c0 c1 dVal : Nat) (k : Nat),
        v = dVal + c0 → c1 = v / 2 ^ 56 →
        ((v % 2 ^ 56 : Nat) : Int) * Spec.X448.x448Base56 ^ k +
          (c1 : Int) * Spec.X448.x448Base56 ^ (k + 1) =
        (dVal : Int) * Spec.X448.x448Base56 ^ k + (c0 : Int) * Spec.X448.x448Base56 ^ k := by
      intro v c0 c1 dVal k hv hc
      have h := congrArg (fun x => x * Spec.X448.x448Base56 ^ k) (hdm v)
      dsimp only at h
      have hcomm : (c1 : Int) * Spec.X448.x448Base56 * Spec.X448.x448Base56 ^ k =
          (c1 : Int) * Spec.X448.x448Base56 ^ (k + 1) := by
        rw [Int.pow_succ, Int.mul_assoc, Int.mul_comm Spec.X448.x448Base56 (Spec.X448.x448Base56 ^ k)]
      rw [← hc, Int.add_mul, hcomm] at h
      rw [h, hv, Int.ofNat_add, Int.add_mul]
    have s0 : ((v0u.toNat % 2 ^ 56 : Nat) : Int) + (c0u.toNat : Int) * Spec.X448.x448Base56 =
        ((getArr d 0).toNat : Int) + 1 := by
      rw [ec0, hdm, ev0]; omega
    have s1 := hstep v1u.toNat c0u.toNat c1u.toNat (getArr d 1).toNat 1 ev1 ec1
    rw [int_pow_one, show (1 + 1 : Nat) = 2 from rfl] at s1
    have s2 := hstep v2u.toNat c1u.toNat c2u.toNat (getArr d 2).toNat 2 ev2 ec2
    rw [show (2 + 1 : Nat) = 3 from rfl] at s2
    have s3 := hstep v3u.toNat c2u.toNat c3u.toNat (getArr d 3).toNat 3 ev3 ec3
    rw [show (3 + 1 : Nat) = 4 from rfl] at s3
    have s4 := hstep v4u.toNat (c3u.toNat + 1) c4u.toNat (getArr d 4).toNat 4 (by omega) ec4
    rw [Int.ofNat_add, Int.ofNat_one, Int.add_mul, Int.one_mul, show (4 + 1 : Nat) = 5 from rfl] at s4
    have s5 := hstep v5u.toNat c4u.toNat c5u.toNat (getArr d 5).toNat 5 ev5 ec5
    rw [show (5 + 1 : Nat) = 6 from rfl] at s5
    have s6 := hstep v6u.toNat c5u.toNat c6u.toNat (getArr d 6).toNat 6 ev6 ec6
    rw [show (6 + 1 : Nat) = 7 from rfl] at s6
    have s7 := hstep v7u.toNat c6u.toNat c7u.toNat (getArr d 7).toNat 7 ev7 ec7
    rw [show (7 + 1 : Nat) = 8 from rfl] at s7
    rw [evalFe8_eq_sumRange tArr, evalFe8_eq_sumRange d]
    dsimp only [sumRange]
    rw [Int.pow_zero, Int.mul_one, int_pow_one]
    simp only [show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl,
      show ((2 : Nat) : Int) = 2 from rfl, show ((3 : Nat) : Int) = 3 from rfl,
      show ((4 : Nat) : Int) = 4 from rfl, show ((5 : Nat) : Int) = 5 from rfl,
      show ((6 : Nat) : Int) = 6 from rfl, show ((7 : Nat) : Int) = 7 from rfl,
      ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, hmod]
    omega
  have hdRange := evalFe8_bounded_range d hdBnd
  have htRange := evalFe8_bounded_range tArr htBnd
  have hPdef : Spec.X448.x448Base56 ^ 8 = Spec.X448.x448P + (Spec.X448.x448Base56 ^ 4 + 1) := base56_pow8_mod
  have hc7Cases : c7u.toNat = 0 ∨ c7u.toNat = 1 := by omega
  have hselLoop : ∀ (mask : UInt64) (n : Nat), n ≤ 8 →
      let out := forRange 0 (n : Int) d (fun i dst =>
        setArr dst i ((getArr tArr i &&& mask) ||| (getArr dst i &&& bitNotU64 mask)))
      out.size = 8 ∧
      (∀ k : Nat, k < n → getArr out (k : Int) =
        (getArr tArr (k : Int) &&& mask) ||| (getArr d (k : Int) &&& bitNotU64 mask)) ∧
      (∀ k : Nat, n ≤ k → getArr out (k : Int) = getArr d (k : Int)) := by
    intro mask n hn
    induction n with
    | zero =>
      dsimp only; rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      exact ⟨hdBnd.1, fun k hk => by omega, fun _ _ => rfl⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨osz, olt, oge⟩
      dsimp only
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, forRange_succ 0 (m : Int) _ _ (by omega)]
      refine ⟨by rw [size_setArr]; exact osz, ?_, ?_⟩
      · intro k hk
        by_cases hkm : k < m
        · rw [getArr_setArr_ne _ (m : Int) (k : Int) _ (by omega)]; exact olt k hkm
        · have heq : k = m := by omega
          subst heq; rw [getArr_setArr_same _ (k : Int) _ (by omega) (by omega), oge k (Nat.le_refl k)]
      · intro k hk
        rw [getArr_setArr_ne _ (m : Int) (k : Int) _ (by omega)]; exact oge k (by omega)
  have hPpos : 0 < Spec.X448.x448P := by decide
  have hc7_zero_of_lt : Spec.X448.evalFe8 (feLimbsToInt d) < Spec.X448.x448P → c7u.toNat = 0 := by
    intro hltP
    rcases hc7Cases with h0 | h1
    · exact h0
    · rw [h1, Int.ofNat_one, Int.one_mul] at htEq; omega
  have hc7_one_of_ge : ¬ Spec.X448.evalFe8 (feLimbsToInt d) < Spec.X448.x448P → c7u.toNat = 1 := by
    intro hgeP
    rcases hc7Cases with h0 | h1
    · rw [h0, Int.ofNat_zero, Int.zero_mul, Int.add_zero] at htEq; omega
    · exact h1
  have hselEq : forRange 0 8 d (fun i dst =>
      setArr dst i ((getArr tArr i &&& ((0 : UInt64) - c7u)) |||
                    (getArr dst i &&& bitNotU64 ((0 : UInt64) - c7u)))) =
      if Spec.X448.evalFe8 (feLimbsToInt d) < Spec.X448.x448P then d else tArr := by
    rcases hselLoop ((0 : UInt64) - c7u) 8 (Nat.le_refl 8) with ⟨osz, oget, _⟩
    rw [show ((8 : Nat) : Int) = 8 from rfl] at osz oget
    by_cases hltP : Spec.X448.evalFe8 (feLimbsToInt d) < Spec.X448.x448P
    · rw [if_pos hltP]
      have hc0 : c7u = 0 := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        exact hc7_zero_of_lt hltP
      apply array_ext_getArr _ d (by rw [osz, hdBnd.1])
      intro k hk; rw [osz] at hk; rw [oget k hk, hc0]
      apply UInt64.toBitVec_inj.mp
      unfold bitNotU64
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, u64_toBitVec_sub, u64_toBitVec_not, u64_zero_bv]
      bv_decide
    · rw [if_neg hltP]
      have hc1 : c7u = 1 := by
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
        exact hc7_one_of_ge hltP
      apply array_ext_getArr _ tArr (by rw [osz, htSz])
      intro k hk; rw [osz] at hk; rw [oget k hk, hc1]
      apply UInt64.toBitVec_inj.mp
      unfold bitNotU64
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, u64_toBitVec_sub, u64_toBitVec_not, u64_zero_bv, u64_one_bv]
      bv_decide
  rw [hselEq, ← hdMod]
  by_cases hltP : Spec.X448.evalFe8 (feLimbsToInt d) < Spec.X448.x448P
  · rw [if_pos hltP]
    exact ⟨hdBnd, (Int.emod_eq_of_lt hdRange.1 hltP).symm⟩
  · rw [if_neg hltP]
    have hc1 := hc7_one_of_ge hltP
    have htVal : Spec.X448.evalFe8 (feLimbsToInt tArr) = Spec.X448.evalFe8 (feLimbsToInt d) - Spec.X448.x448P := by
      rw [hc1, Int.ofNat_one, Int.one_mul] at htEq; omega
    have hlt2P : Spec.X448.evalFe8 (feLimbsToInt d) - Spec.X448.x448P < Spec.X448.x448P := by
      have : Spec.X448.x448Base56 ^ 4 + 1 < Spec.X448.x448P := by decide
      omega
    refine ⟨htBnd, ?_⟩
    have hmodEq : Spec.X448.evalFe8 (feLimbsToInt d) % Spec.X448.x448P =
        Spec.X448.evalFe8 (feLimbsToInt tArr) := by
      rw [show Spec.X448.evalFe8 (feLimbsToInt d) =
            Spec.X448.evalFe8 (feLimbsToInt tArr) + Spec.X448.x448P * 1 by omega,
          Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    exact hmodEq.symm

private theorem ed448_feIsZero_refines (a : Array UInt64) (ha : feBounded a (2 ^ 62)) :
    Spec.GoModel.Ed448.feIsZero a =
      if Spec.X448.evalFe8 (feLimbsToInt a) % Spec.X448.x448P = 0 then 1 else 0 := by
  unfold Spec.GoModel.Ed448.feIsZero
  dsimp only
  rcases ed448_feCanonicalize_refines a ha with ⟨hcBnd, hcEq⟩
  generalize Spec.GoModel.Ed448.feCanonicalize a = t at hcBnd hcEq ⊢
  have hloop : ∀ n : Nat, n ≤ 8 →
      (forRange 0 (n : Int) (0 : UInt64) (fun i acc => acc ||| getArr t i) = 0 ↔
       ∀ k : Nat, k < n → getArr t (k : Int) = 0) := by
    intro n hn
    induction n with
    | zero =>
      rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      exact ⟨fun _ k hk => by omega, fun _ => rfl⟩
    | succ m ih =>
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, forRange_succ 0 (m : Int) _ _ (by omega)]
      have hor0 : ∀ x y : UInt64, x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
        intro x y; constructor
        · intro h
          have hbv := congrArg UInt64.toBitVec h
          rw [UInt64.toBitVec_or, u64_zero_bv] at hbv
          exact ⟨UInt64.toBitVec_inj.mp (by rw [u64_zero_bv]; generalize x.toBitVec = xb at hbv ⊢; generalize y.toBitVec = yb at hbv; bv_decide),
                 UInt64.toBitVec_inj.mp (by rw [u64_zero_bv]; generalize x.toBitVec = xb at hbv; generalize y.toBitVec = yb at hbv ⊢; bv_decide)⟩
        · rintro ⟨rfl, rfl⟩; decide
      rw [hor0, ih (by omega)]
      constructor
      · rintro ⟨hpre, hlast⟩ k hk
        by_cases hkm : k < m
        · exact hpre k hkm
        · have heq : k = m := by omega
          subst heq; exact hlast
      · intro hall; exact ⟨fun k hk => hall k (by omega), hall m (by omega)⟩
  have haccZero : forRange 0 8 (0 : UInt64) (fun i acc => acc ||| getArr t i) = 0 ↔
      Spec.X448.evalFe8 (feLimbsToInt a) % Spec.X448.x448P = 0 := by
    rw [show (8 : Int) = ((8 : Nat) : Int) from rfl, hloop 8 (Nat.le_refl 8),
        ← evalFe8_zero_iff_limbs_zero t hcBnd, hcEq]
  unfold u64ToU8
  generalize haccEq : forRange 0 8 (0 : UInt64) (fun i acc => acc ||| getArr t i) = acc
  rw [haccEq] at haccZero
  have hbv : ((((1 : UInt64) ^^^ shrU64 (acc ||| (bitNotU64 acc + 1)) 63) &&& 1)).toBitVec =
      if acc.toBitVec == 0#64 then 1#64 else 0#64 := by
    unfold bitNotU64
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, u64_shr_nat_toBitVec _ 63 (by omega),
      UInt64.toBitVec_or, u64_toBitVec_add, u64_toBitVec_not, u64_one_bv]
    generalize acc.toBitVec = aB
    bv_decide
  have hu64Eq : ((1 : UInt64) ^^^ shrU64 (acc ||| (bitNotU64 acc + 1)) 63) &&& 1 =
      if acc = 0 then 1 else 0 := by
    apply UInt64.toBitVec_inj.mp; rw [hbv]
    by_cases h0 : acc = 0
    · subst h0; simp
    · have hne : (acc.toBitVec == 0#64) = false :=
        Bool.eq_false_iff.mpr (fun h => h0 (UInt64.toBitVec_inj.mp (eq_of_beq h)))
      simp [h0, hne]
  rw [hu64Eq]
  by_cases hz : Spec.X448.evalFe8 (feLimbsToInt a) % Spec.X448.x448P = 0
  · simp only [hz, ↓reduceIte, haccZero.mpr hz]; rfl
  · have hnz : acc ≠ 0 := fun h => hz (haccZero.mp h)
    simp only [hz, hnz, ↓reduceIte]; rfl

private theorem ed448_feAdd_eq_x448 (dst a b : Array UInt64) :
    Spec.GoModel.Ed448.feAdd dst a b = Spec.GoModel.X448.feAdd dst a b := by
  unfold Spec.GoModel.Ed448.feAdd Spec.GoModel.X448.feAdd; dsimp only

private theorem ed448_feSub_eq_x448 (dst a b : Array UInt64) :
    Spec.GoModel.Ed448.feSub dst a b = Spec.GoModel.X448.feSub dst a b := by
  unfold Spec.GoModel.Ed448.feSub Spec.GoModel.X448.feSub; dsimp only

private theorem ed448_feEqual_refines (a b : Array UInt64)
    (ha : feBounded a (2 ^ 56)) (hb : feBounded b (2 ^ 56)) :
    Spec.GoModel.Ed448.feEqual a b =
      if Spec.X448.evalFe8 (feLimbsToInt a) % Spec.X448.x448P =
         Spec.X448.evalFe8 (feLimbsToInt b) % Spec.X448.x448P then 1 else 0 := by
  unfold Spec.GoModel.Ed448.feEqual
  dsimp only
  rw [ed448_feSub_eq_x448]
  have hsub := x448_feSub_refines (mkArr 8 0) a b (size_mkArr 8 0) ha.2 hb.2
  have hsubBnd62 : feBounded (Spec.GoModel.X448.feSub (mkArr 8 0) a b) (2 ^ 62) :=
    ⟨hsub.1.1, fun k hk => Nat.lt_trans (hsub.1.2 k hk) (by decide)⟩
  rw [ed448_feIsZero_refines _ hsubBnd62]
  have hsubMod : Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.X448.feSub (mkArr 8 0) a b)) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt a) - Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P := hsub.2
  rw [hsubMod]
  have hiff : (Spec.X448.evalFe8 (feLimbsToInt a) - Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P = 0 ↔
      Spec.X448.evalFe8 (feLimbsToInt a) % Spec.X448.x448P =
      Spec.X448.evalFe8 (feLimbsToInt b) % Spec.X448.x448P := by
    have hPpos : 0 < Spec.X448.x448P := by decide
    constructor
    · intro h
      have h1 : (Spec.X448.evalFe8 (feLimbsToInt a) % Spec.X448.x448P -
                 Spec.X448.evalFe8 (feLimbsToInt b) % Spec.X448.x448P) % Spec.X448.x448P = 0 := by
        rw [← Int.sub_emod]; exact h
      have ha1 := Int.emod_nonneg (Spec.X448.evalFe8 (feLimbsToInt a)) (by omega : Spec.X448.x448P ≠ 0)
      have ha2 := Int.emod_lt_of_pos (Spec.X448.evalFe8 (feLimbsToInt a)) hPpos
      have hb1 := Int.emod_nonneg (Spec.X448.evalFe8 (feLimbsToInt b)) (by omega : Spec.X448.x448P ≠ 0)
      have hb2 := Int.emod_lt_of_pos (Spec.X448.evalFe8 (feLimbsToInt b)) hPpos
      let da := Spec.X448.evalFe8 (feLimbsToInt a) % Spec.X448.x448P
      let db := Spec.X448.evalFe8 (feLimbsToInt b) % Spec.X448.x448P
      let q := (da - db) / Spec.X448.x448P
      have hq : Spec.X448.x448P * q = da - db := by
        have hdm := Int.ediv_add_emod (da - db) Spec.X448.x448P
        rw [h1, Int.add_zero] at hdm; exact hdm
      have hq0 : q = 0 := by
        by_cases hp : 1 ≤ q
        · have := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt hPpos)
          rw [Int.mul_one, hq] at this; omega
        · by_cases hn : q ≤ -1
          · have := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hPpos)
            rw [Int.mul_neg, Int.mul_one, hq] at this; omega
          · omega
      rw [hq0, Int.mul_zero] at hq
      omega
    · intro h
      rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  by_cases heq : Spec.X448.evalFe8 (feLimbsToInt a) % Spec.X448.x448P =
                 Spec.X448.evalFe8 (feLimbsToInt b) % Spec.X448.x448P
  · simp only [heq, hiff.mpr heq, ↓reduceIte]
  · have hne : (Spec.X448.evalFe8 (feLimbsToInt a) - Spec.X448.evalFe8 (feLimbsToInt b)) % Spec.X448.x448P ≠ 0 :=
      fun h => heq (hiff.mp h)
    simp only [heq, hne, ↓reduceIte]

def projBounded (p : Spec.GoModel.Ed448.ProjPoint) : Prop :=
  feBounded p.x (2 ^ 56) ∧ feBounded p.y (2 ^ 56) ∧ feBounded p.z (2 ^ 56)

private theorem int_mod_add_congr (a a' b b' m : Int) (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem int_mod_sub_congr (a a' b b' m : Int) (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a - b) % m = (a' - b') % m := by rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem int_mod_mul_congr (a a' b b' m : Int) (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a * b) % m = (a' * b') % m := by rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

theorem ed448_pointDouble_refines (dst p : Spec.GoModel.Ed448.ProjPoint)
    (hd : dst.x.size = 8 ∧ dst.y.size = 8 ∧ dst.z.size = 8) (hp : projBounded p) :
    projBounded (Spec.GoModel.Ed448.PointDouble dst p) ∧
    let R := evalEdProjPoint (Spec.GoModel.Ed448.PointDouble dst p)
    let S := Spec.Ed448.ed448ProjDouble (evalEdProjPoint p)
    R.1 % Spec.Ed448.ed448P = S.1 % Spec.Ed448.ed448P ∧
    R.2.1 % Spec.Ed448.ed448P = S.2.1 % Spec.Ed448.ed448P ∧
    R.2.2 % Spec.Ed448.ed448P = S.2.2 % Spec.Ed448.ed448P := by
  dsimp only
  unfold projBounded Spec.GoModel.Ed448.PointDouble Spec.GoModel.Ed448.pointDouble
    Spec.GoModel.Ed448.feMul Spec.GoModel.Ed448.feSqr
    Spec.GoModel.Kernels.X448FeMul Spec.GoModel.Kernels.X448FeSqr Spec.GoModel.Kernels.X448FeSqrPureGo
    evalEdProjPoint Spec.Ed448.ed448ProjDouble
  dsimp only
  have hPeq : Spec.Ed448.ed448P = Spec.X448.x448P := rfl
  rw [hPeq]
  simp only [ed448_feAdd_eq_x448, ed448_feSub_eq_x448]
  rcases x448_feAdd_refines (mkArr 8 0) p.x p.y (size_mkArr 8 0) hp.1.2 hp.2.1.2 with ⟨bXY, mXY⟩
  generalize Spec.GoModel.X448.feAdd (mkArr 8 0) p.x p.y = xy at bXY mXY ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) xy xy (size_mkArr 8 0) bXY bXY with ⟨bB, mB⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) xy xy = bFe at bB mB ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) p.x p.x (size_mkArr 8 0) hp.1 hp.1 with ⟨bC, mC⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) p.x p.x = cFe at bC mC ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) p.y p.y (size_mkArr 8 0) hp.2.1 hp.2.1 with ⟨bD, mD⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) p.y p.y = dFe at bD mD ⊢
  rcases x448_feAdd_refines (mkArr 8 0) cFe dFe (size_mkArr 8 0) bC.2 bD.2 with ⟨bE, mE⟩
  generalize Spec.GoModel.X448.feAdd (mkArr 8 0) cFe dFe = eFe at bE mE ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) p.z p.z (size_mkArr 8 0) hp.2.2 hp.2.2 with ⟨bH, mH⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) p.z p.z = hFe at bH mH ⊢
  rcases x448_feAdd_refines (mkArr 8 0) hFe hFe (size_mkArr 8 0) bH.2 bH.2 with ⟨bJ1, mJ1⟩
  generalize Spec.GoModel.X448.feAdd (mkArr 8 0) hFe hFe = j1Fe at bJ1 mJ1 ⊢
  rcases x448_feSub_refines j1Fe eFe j1Fe bJ1.1 bE.2 bJ1.2 with ⟨bJ, mJ⟩
  generalize Spec.GoModel.X448.feSub j1Fe eFe j1Fe = jFe at bJ mJ ⊢
  rcases x448_feSub_refines (mkArr 8 0) bFe eFe (size_mkArr 8 0) bB.2 bE.2 with ⟨bBE, mBE⟩
  generalize Spec.GoModel.X448.feSub (mkArr 8 0) bFe eFe = beFe at bBE mBE ⊢
  rcases x448_feSub_refines (mkArr 8 0) cFe dFe (size_mkArr 8 0) bC.2 bD.2 with ⟨bCD, mCD⟩
  generalize Spec.GoModel.X448.feSub (mkArr 8 0) cFe dFe = cdFe at bCD mCD ⊢
  rcases x448FeMulPureGo_refines dst.x beFe jFe hd.1 bBE bJ with ⟨bRx, mRx⟩
  rcases x448FeMulPureGo_refines dst.y eFe cdFe hd.2.1 bE bCD with ⟨bRy, mRy⟩
  rcases x448FeMulPureGo_refines dst.z eFe jFe hd.2.2 bE bJ with ⟨bRz, mRz⟩
  have mB' : Spec.X448.evalFe8 (feLimbsToInt bFe) % Spec.X448.x448P =
      ((Spec.X448.evalFe8 (feLimbsToInt p.x) + Spec.X448.evalFe8 (feLimbsToInt p.y)) *
       (Spec.X448.evalFe8 (feLimbsToInt p.x) + Spec.X448.evalFe8 (feLimbsToInt p.y))) % Spec.X448.x448P :=
    mB.trans (int_mod_mul_congr _ _ _ _ _ mXY mXY)
  have mE' : Spec.X448.evalFe8 (feLimbsToInt eFe) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt p.x) * Spec.X448.evalFe8 (feLimbsToInt p.x) +
       Spec.X448.evalFe8 (feLimbsToInt p.y) * Spec.X448.evalFe8 (feLimbsToInt p.y)) % Spec.X448.x448P :=
    mE.trans (int_mod_add_congr _ _ _ _ _ mC mD)
  have mJ1' : Spec.X448.evalFe8 (feLimbsToInt j1Fe) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt p.z) * Spec.X448.evalFe8 (feLimbsToInt p.z) +
       Spec.X448.evalFe8 (feLimbsToInt p.z) * Spec.X448.evalFe8 (feLimbsToInt p.z)) % Spec.X448.x448P :=
    mJ1.trans (int_mod_add_congr _ _ _ _ _ mH mH)
  have mJ' : Spec.X448.evalFe8 (feLimbsToInt jFe) % Spec.X448.x448P =
      ((Spec.X448.evalFe8 (feLimbsToInt p.x) * Spec.X448.evalFe8 (feLimbsToInt p.x) +
        Spec.X448.evalFe8 (feLimbsToInt p.y) * Spec.X448.evalFe8 (feLimbsToInt p.y)) -
       (Spec.X448.evalFe8 (feLimbsToInt p.z) * Spec.X448.evalFe8 (feLimbsToInt p.z) +
        Spec.X448.evalFe8 (feLimbsToInt p.z) * Spec.X448.evalFe8 (feLimbsToInt p.z))) % Spec.X448.x448P :=
    mJ.trans (int_mod_sub_congr _ _ _ _ _ mE' mJ1')
  have mBE' : Spec.X448.evalFe8 (feLimbsToInt beFe) % Spec.X448.x448P =
      (((Spec.X448.evalFe8 (feLimbsToInt p.x) + Spec.X448.evalFe8 (feLimbsToInt p.y)) *
        (Spec.X448.evalFe8 (feLimbsToInt p.x) + Spec.X448.evalFe8 (feLimbsToInt p.y))) -
       (Spec.X448.evalFe8 (feLimbsToInt p.x) * Spec.X448.evalFe8 (feLimbsToInt p.x) +
        Spec.X448.evalFe8 (feLimbsToInt p.y) * Spec.X448.evalFe8 (feLimbsToInt p.y))) % Spec.X448.x448P :=
    mBE.trans (int_mod_sub_congr _ _ _ _ _ mB' mE')
  have mCD' : Spec.X448.evalFe8 (feLimbsToInt cdFe) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt p.x) * Spec.X448.evalFe8 (feLimbsToInt p.x) -
       Spec.X448.evalFe8 (feLimbsToInt p.y) * Spec.X448.evalFe8 (feLimbsToInt p.y)) % Spec.X448.x448P :=
    mCD.trans (int_mod_sub_congr _ _ _ _ _ mC mD)
  exact ⟨⟨bRx, bRy, bRz⟩,
    mRx.trans (int_mod_mul_congr _ _ _ _ _ mBE' mJ'),
    mRy.trans (int_mod_mul_congr _ _ _ _ _ mE' mCD'),
    mRz.trans (int_mod_mul_congr _ _ _ _ _ mE' mJ')⟩

#print axioms Spec.Refinement.RootCurveAEAD.ed448_pointDouble_refines

theorem ed448_pointAdd_refines (dst p q : Spec.GoModel.Ed448.ProjPoint)
    (hd : dst.x.size = 8 ∧ dst.y.size = 8 ∧ dst.z.size = 8)
    (hp : projBounded p) (hq : projBounded q) :
    projBounded (Spec.GoModel.Ed448.PointAdd dst p q) ∧
    let R := evalEdProjPoint (Spec.GoModel.Ed448.PointAdd dst p q)
    let S := Spec.Ed448.ed448ProjAdd (evalEdProjPoint p) (evalEdProjPoint q)
    R.1 % Spec.Ed448.ed448P = S.1 % Spec.Ed448.ed448P ∧
    R.2.1 % Spec.Ed448.ed448P = S.2.1 % Spec.Ed448.ed448P ∧
    R.2.2 % Spec.Ed448.ed448P = S.2.2 % Spec.Ed448.ed448P := by
  dsimp only
  unfold projBounded Spec.GoModel.Ed448.PointAdd Spec.GoModel.Ed448.pointAdd
    Spec.GoModel.Ed448.feMul Spec.GoModel.Ed448.feSqr
    Spec.GoModel.Kernels.X448FeMul Spec.GoModel.Kernels.X448FeSqr Spec.GoModel.Kernels.X448FeSqrPureGo
    evalEdProjPoint Spec.Ed448.ed448ProjAdd
  dsimp only
  have hPeq : Spec.Ed448.ed448P = Spec.X448.x448P := rfl
  rw [hPeq]
  simp only [ed448_feAdd_eq_x448, ed448_feSub_eq_x448]
  rcases x448FeMulPureGo_refines (mkArr 8 0) p.z q.z (size_mkArr 8 0) hp.2.2 hq.2.2 with ⟨bA, mA⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) p.z q.z = aFe at bA mA ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) aFe aFe (size_mkArr 8 0) bA bA with ⟨bB, mB⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) aFe aFe = bFe at bB mB ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) p.x q.x (size_mkArr 8 0) hp.1 hq.1 with ⟨bC, mC⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) p.x q.x = cFe at bC mC ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) p.y q.y (size_mkArr 8 0) hp.2.1 hq.2.1 with ⟨bD, mD⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) p.y q.y = dFe at bD mD ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) cFe dFe (size_mkArr 8 0) bC bD with ⟨bCD, mCD⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) cFe dFe = cdFe at bCD mCD ⊢
  rcases ed448_feMulSmall_refines (mkArr 8 0) cdFe 39081 (size_mkArr 8 0) bCD (by decide) with ⟨bE, mE⟩
  generalize Spec.GoModel.Ed448.feMulSmall (mkArr 8 0) cdFe 39081 = eFe at bE mE ⊢
  rcases x448_feAdd_refines (mkArr 8 0) bFe eFe (size_mkArr 8 0) bB.2 bE.2 with ⟨bF, mF⟩
  generalize Spec.GoModel.X448.feAdd (mkArr 8 0) bFe eFe = fFe at bF mF ⊢
  rcases x448_feSub_refines (mkArr 8 0) bFe eFe (size_mkArr 8 0) bB.2 bE.2 with ⟨bG, mG⟩
  generalize Spec.GoModel.X448.feSub (mkArr 8 0) bFe eFe = gFe at bG mG ⊢
  rcases x448_feAdd_refines (mkArr 8 0) p.x p.y (size_mkArr 8 0) hp.1.2 hp.2.1.2 with ⟨bPXY, mPXY⟩
  generalize Spec.GoModel.X448.feAdd (mkArr 8 0) p.x p.y = pxyFe at bPXY mPXY ⊢
  rcases x448_feAdd_refines (mkArr 8 0) q.x q.y (size_mkArr 8 0) hq.1.2 hq.2.1.2 with ⟨bQXY, mQXY⟩
  generalize Spec.GoModel.X448.feAdd (mkArr 8 0) q.x q.y = qxyFe at bQXY mQXY ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) pxyFe qxyFe (size_mkArr 8 0) bPXY bQXY with ⟨bH, mH⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) pxyFe qxyFe = hFe at bH mH ⊢
  rcases x448_feSub_refines (mkArr 8 0) hFe cFe (size_mkArr 8 0) bH.2 bC.2 with ⟨bT1a, mT1a⟩
  generalize Spec.GoModel.X448.feSub (mkArr 8 0) hFe cFe = t1aFe at bT1a mT1a ⊢
  rcases x448_feSub_refines t1aFe t1aFe dFe bT1a.1 bT1a.2 bD.2 with ⟨bT1, mT1⟩
  generalize Spec.GoModel.X448.feSub t1aFe t1aFe dFe = t1Fe at bT1 mT1 ⊢
  rcases x448_feSub_refines (mkArr 8 0) dFe cFe (size_mkArr 8 0) bD.2 bC.2 with ⟨bT2, mT2⟩
  generalize Spec.GoModel.X448.feSub (mkArr 8 0) dFe cFe = t2Fe at bT2 mT2 ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) aFe fFe (size_mkArr 8 0) bA bF with ⟨bAF, mAF⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) aFe fFe = afFe at bAF mAF ⊢
  rcases x448FeMulPureGo_refines (mkArr 8 0) aFe gFe (size_mkArr 8 0) bA bG with ⟨bAG, mAG⟩
  generalize Spec.GoModel.Kernels.X448FeMulPureGo (mkArr 8 0) aFe gFe = agFe at bAG mAG ⊢
  rcases x448FeMulPureGo_refines dst.x afFe t1Fe hd.1 bAF bT1 with ⟨bRx, mRx⟩
  rcases x448FeMulPureGo_refines dst.y agFe t2Fe hd.2.1 bAG bT2 with ⟨bRy, mRy⟩
  rcases x448FeMulPureGo_refines dst.z fFe gFe hd.2.2 bF bG with ⟨bRz, mRz⟩
  let x1 := Spec.X448.evalFe8 (feLimbsToInt p.x); let y1 := Spec.X448.evalFe8 (feLimbsToInt p.y); let z1 := Spec.X448.evalFe8 (feLimbsToInt p.z)
  let x2 := Spec.X448.evalFe8 (feLimbsToInt q.x); let y2 := Spec.X448.evalFe8 (feLimbsToInt q.y); let z2 := Spec.X448.evalFe8 (feLimbsToInt q.z)
  let sA := z1 * z2; let sB := sA * sA; let sC := x1 * x2; let sD := y1 * y2
  let sE := 39081 * (sC * sD); let sF := sB + sE; let sG := sB - sE
  let sH := (x1 + y1) * (x2 + y2); let sT1 := sH - sC - sD; let sT2 := sD - sC
  have mB' : Spec.X448.evalFe8 (feLimbsToInt bFe) % Spec.X448.x448P = sB % Spec.X448.x448P :=
    mB.trans (int_mod_mul_congr _ _ _ _ _ mA mA)
  have mCD' : Spec.X448.evalFe8 (feLimbsToInt cdFe) % Spec.X448.x448P = (sC * sD) % Spec.X448.x448P :=
    mCD.trans (int_mod_mul_congr _ _ _ _ _ mC mD)
  have h39081 : ((39081 : UInt64).toNat : Int) = 39081 := rfl
  have mE' : Spec.X448.evalFe8 (feLimbsToInt eFe) % Spec.X448.x448P = sE % Spec.X448.x448P := by
    rw [h39081] at mE
    exact mE.trans ((int_mod_mul_congr _ _ _ _ _ mCD' rfl).trans (by rw [Int.mul_comm]))
  have mF' : Spec.X448.evalFe8 (feLimbsToInt fFe) % Spec.X448.x448P = sF % Spec.X448.x448P :=
    mF.trans (int_mod_add_congr _ _ _ _ _ mB' mE')
  have mG' : Spec.X448.evalFe8 (feLimbsToInt gFe) % Spec.X448.x448P = sG % Spec.X448.x448P :=
    mG.trans (int_mod_sub_congr _ _ _ _ _ mB' mE')
  have mH' : Spec.X448.evalFe8 (feLimbsToInt hFe) % Spec.X448.x448P = sH % Spec.X448.x448P :=
    mH.trans (int_mod_mul_congr _ _ _ _ _ mPXY mQXY)
  have mT1a' : Spec.X448.evalFe8 (feLimbsToInt t1aFe) % Spec.X448.x448P = (sH - sC) % Spec.X448.x448P :=
    mT1a.trans (int_mod_sub_congr _ _ _ _ _ mH' mC)
  have mT1' : Spec.X448.evalFe8 (feLimbsToInt t1Fe) % Spec.X448.x448P = sT1 % Spec.X448.x448P :=
    mT1.trans (int_mod_sub_congr _ _ _ _ _ mT1a' mD)
  have mT2' : Spec.X448.evalFe8 (feLimbsToInt t2Fe) % Spec.X448.x448P = sT2 % Spec.X448.x448P :=
    mT2.trans (int_mod_sub_congr _ _ _ _ _ mD mC)
  have mAF' : Spec.X448.evalFe8 (feLimbsToInt afFe) % Spec.X448.x448P = (sA * sF) % Spec.X448.x448P :=
    mAF.trans (int_mod_mul_congr _ _ _ _ _ mA mF')
  have mAG' : Spec.X448.evalFe8 (feLimbsToInt agFe) % Spec.X448.x448P = (sA * sG) % Spec.X448.x448P :=
    mAG.trans (int_mod_mul_congr _ _ _ _ _ mA mG')
  exact ⟨⟨bRx, bRy, bRz⟩,
    mRx.trans (int_mod_mul_congr _ _ _ _ _ mAF' mT1'),
    mRy.trans (int_mod_mul_congr _ _ _ _ _ mAG' mT2'),
    mRz.trans (int_mod_mul_congr _ _ _ _ _ mF' mG')⟩

#print axioms Spec.Refinement.RootCurveAEAD.ed448_pointAdd_refines

theorem ed448_pointEqual_refines (a b : Spec.GoModel.Ed448.ProjPoint)
    (ha : projBounded a) (hb : projBounded b) :
    Spec.GoModel.Ed448.PointEqual a b = true ↔
      Spec.Ed448.ed448ProjEq (evalEdProjPoint a) (evalEdProjPoint b) := by
  unfold Spec.GoModel.Ed448.PointEqual Spec.GoModel.Ed448.pointEqual
    Spec.GoModel.Ed448.feMul Spec.GoModel.Kernels.X448FeMul
    Spec.Ed448.ed448ProjEq evalEdProjPoint
  dsimp only
  have hPeq : Spec.Ed448.ed448P = Spec.X448.x448P := rfl
  rw [hPeq]
  rcases x448FeMulPureGo_refines (mkArr 8 0) a.x b.z (size_mkArr 8 0) ha.1 hb.2.2 with ⟨bLX, mLX⟩
  rcases x448FeMulPureGo_refines (mkArr 8 0) b.x a.z (size_mkArr 8 0) hb.1 ha.2.2 with ⟨bRX, mRX⟩
  rcases x448FeMulPureGo_refines (mkArr 8 0) a.y b.z (size_mkArr 8 0) ha.2.1 hb.2.2 with ⟨bLY, mLY⟩
  rcases x448FeMulPureGo_refines (mkArr 8 0) b.y a.z (size_mkArr 8 0) hb.2.1 ha.2.2 with ⟨bRY, mRY⟩
  rw [ed448_feEqual_refines _ _ bLX bRX, ed448_feEqual_refines _ _ bLY bRY, mLX, mRX, mLY, mRY]
  by_cases hx : (Spec.X448.evalFe8 (feLimbsToInt a.x) * Spec.X448.evalFe8 (feLimbsToInt b.z)) % Spec.X448.x448P =
      (Spec.X448.evalFe8 (feLimbsToInt b.x) * Spec.X448.evalFe8 (feLimbsToInt a.z)) % Spec.X448.x448P
  · by_cases hy : (Spec.X448.evalFe8 (feLimbsToInt a.y) * Spec.X448.evalFe8 (feLimbsToInt b.z)) % Spec.X448.x448P =
        (Spec.X448.evalFe8 (feLimbsToInt b.y) * Spec.X448.evalFe8 (feLimbsToInt a.z)) % Spec.X448.x448P
    · simp only [hx, hy, ↓reduceIte, and_self, iff_true]; decide
    · simp only [hx, hy, ↓reduceIte, and_false, iff_false]; decide
  · by_cases hy : (Spec.X448.evalFe8 (feLimbsToInt a.y) * Spec.X448.evalFe8 (feLimbsToInt b.z)) % Spec.X448.x448P =
        (Spec.X448.evalFe8 (feLimbsToInt b.y) * Spec.X448.evalFe8 (feLimbsToInt a.z)) % Spec.X448.x448P
    · simp only [hx, hy, ↓reduceIte, false_and, iff_false]; decide
    · simp only [hx, hy, ↓reduceIte, false_and, iff_false]; decide

#print axioms Spec.Refinement.RootCurveAEAD.ed448_pointEqual_refines

private theorem ed448_projEq_mod_congr (P P' Q Q' : Int × Int × Int)
    (hPx : P.1 % Spec.Ed448.ed448P = P'.1 % Spec.Ed448.ed448P)
    (hPy : P.2.1 % Spec.Ed448.ed448P = P'.2.1 % Spec.Ed448.ed448P)
    (hPz : P.2.2 % Spec.Ed448.ed448P = P'.2.2 % Spec.Ed448.ed448P)
    (hQx : Q.1 % Spec.Ed448.ed448P = Q'.1 % Spec.Ed448.ed448P)
    (hQy : Q.2.1 % Spec.Ed448.ed448P = Q'.2.1 % Spec.Ed448.ed448P)
    (hQz : Q.2.2 % Spec.Ed448.ed448P = Q'.2.2 % Spec.Ed448.ed448P) :
    Spec.Ed448.ed448ProjEq P Q ↔ Spec.Ed448.ed448ProjEq P' Q' := by
  unfold Spec.Ed448.ed448ProjEq
  rw [int_mod_mul_congr P.1 P'.1 Q.2.2 Q'.2.2 _ hPx hQz,
      int_mod_mul_congr Q.1 Q'.1 P.2.2 P'.2.2 _ hQx hPz,
      int_mod_mul_congr P.2.1 P'.2.1 Q.2.2 Q'.2.2 _ hPy hQz,
      int_mod_mul_congr Q.2.1 Q'.2.1 P.2.2 P'.2.2 _ hQy hPz]

private theorem ed448_projDouble_mod_congr (P P' : Int × Int × Int)
    (hx : P.1 % Spec.Ed448.ed448P = P'.1 % Spec.Ed448.ed448P)
    (hy : P.2.1 % Spec.Ed448.ed448P = P'.2.1 % Spec.Ed448.ed448P)
    (hz : P.2.2 % Spec.Ed448.ed448P = P'.2.2 % Spec.Ed448.ed448P) :
    (Spec.Ed448.ed448ProjDouble P).1 % Spec.Ed448.ed448P = (Spec.Ed448.ed448ProjDouble P').1 % Spec.Ed448.ed448P ∧
    (Spec.Ed448.ed448ProjDouble P).2.1 % Spec.Ed448.ed448P = (Spec.Ed448.ed448ProjDouble P').2.1 % Spec.Ed448.ed448P ∧
    (Spec.Ed448.ed448ProjDouble P).2.2 % Spec.Ed448.ed448P = (Spec.Ed448.ed448ProjDouble P').2.2 % Spec.Ed448.ed448P := by
  unfold Spec.Ed448.ed448ProjDouble; dsimp only
  have hxy := int_mod_add_congr _ _ _ _ _ hx hy
  have hb := int_mod_mul_congr _ _ _ _ _ hxy hxy
  have hc := int_mod_mul_congr _ _ _ _ _ hx hx
  have hd := int_mod_mul_congr _ _ _ _ _ hy hy
  have he := int_mod_add_congr _ _ _ _ _ hc hd
  have hh := int_mod_mul_congr _ _ _ _ _ hz hz
  have h2h := int_mod_add_congr _ _ _ _ _ hh hh
  have hj := int_mod_sub_congr _ _ _ _ _ he h2h
  exact ⟨int_mod_mul_congr _ _ _ _ _ (int_mod_sub_congr _ _ _ _ _ hb he) hj,
         int_mod_mul_congr _ _ _ _ _ he (int_mod_sub_congr _ _ _ _ _ hc hd),
         int_mod_mul_congr _ _ _ _ _ he hj⟩

private theorem ed448_projAdd_mod_congr (P P' Q Q' : Int × Int × Int)
    (hPx : P.1 % Spec.Ed448.ed448P = P'.1 % Spec.Ed448.ed448P)
    (hPy : P.2.1 % Spec.Ed448.ed448P = P'.2.1 % Spec.Ed448.ed448P)
    (hPz : P.2.2 % Spec.Ed448.ed448P = P'.2.2 % Spec.Ed448.ed448P)
    (hQx : Q.1 % Spec.Ed448.ed448P = Q'.1 % Spec.Ed448.ed448P)
    (hQy : Q.2.1 % Spec.Ed448.ed448P = Q'.2.1 % Spec.Ed448.ed448P)
    (hQz : Q.2.2 % Spec.Ed448.ed448P = Q'.2.2 % Spec.Ed448.ed448P) :
    (Spec.Ed448.ed448ProjAdd P Q).1 % Spec.Ed448.ed448P = (Spec.Ed448.ed448ProjAdd P' Q').1 % Spec.Ed448.ed448P ∧
    (Spec.Ed448.ed448ProjAdd P Q).2.1 % Spec.Ed448.ed448P = (Spec.Ed448.ed448ProjAdd P' Q').2.1 % Spec.Ed448.ed448P ∧
    (Spec.Ed448.ed448ProjAdd P Q).2.2 % Spec.Ed448.ed448P = (Spec.Ed448.ed448ProjAdd P' Q').2.2 % Spec.Ed448.ed448P := by
  unfold Spec.Ed448.ed448ProjAdd; dsimp only
  have ha := int_mod_mul_congr _ _ _ _ _ hPz hQz
  have hb := int_mod_mul_congr _ _ _ _ _ ha ha
  have hc := int_mod_mul_congr _ _ _ _ _ hPx hQx
  have hd := int_mod_mul_congr _ _ _ _ _ hPy hQy
  have hcd := int_mod_mul_congr _ _ _ _ _ hc hd
  have he := int_mod_mul_congr 39081 39081 _ _ _ rfl hcd
  have hf := int_mod_add_congr _ _ _ _ _ hb he
  have hg := int_mod_sub_congr _ _ _ _ _ hb he
  have hh := int_mod_mul_congr _ _ _ _ _ (int_mod_add_congr _ _ _ _ _ hPx hPy) (int_mod_add_congr _ _ _ _ _ hQx hQy)
  have ht1 := int_mod_sub_congr _ _ _ _ _ (int_mod_sub_congr _ _ _ _ _ hh hc) hd
  have ht2 := int_mod_sub_congr _ _ _ _ _ hd hc
  exact ⟨int_mod_mul_congr _ _ _ _ _ (int_mod_mul_congr _ _ _ _ _ ha hf) ht1,
         int_mod_mul_congr _ _ _ _ _ (int_mod_mul_congr _ _ _ _ _ ha hg) ht2,
         int_mod_mul_congr _ _ _ _ _ hf hg⟩

private theorem ed448_basic_fe_props :
    let zeroFe : Spec.GoModel.Ed448.FieldElem := mkArr 8 0
    let oneFe : Spec.GoModel.Ed448.FieldElem := Spec.GoModel.Ed448.FeOne zeroFe
    let negOneFe : Spec.GoModel.Ed448.FieldElem := Spec.GoModel.Ed448.FeNeg zeroFe oneFe
    feBounded zeroFe (2 ^ 56) ∧ Spec.X448.evalFe8 (feLimbsToInt zeroFe) = 0 ∧
    feBounded oneFe (2 ^ 56) ∧ Spec.X448.evalFe8 (feLimbsToInt oneFe) = 1 ∧
    feBounded negOneFe (2 ^ 56) ∧
      Spec.X448.evalFe8 (feLimbsToInt negOneFe) % Spec.Ed448.ed448P = (Spec.Ed448.ed448P - 1) % Spec.Ed448.ed448P := by
  dsimp only
  have hzB : feBounded (mkArr 8 (0 : UInt64)) (2 ^ 56) :=
    ⟨size_mkArr 8 0, fun k hk => by rw [getArr_mkArr 8 0 (k : Int) (by omega) (by omega)]; decide⟩
  have hzE : Spec.X448.evalFe8 (feLimbsToInt (mkArr 8 (0 : UInt64))) = 0 := by
    rw [evalFe8_feLimbsToInt,
        getArr_mkArr 8 0 0 (by omega) (by omega), getArr_mkArr 8 0 1 (by omega) (by omega),
        getArr_mkArr 8 0 2 (by omega) (by omega), getArr_mkArr 8 0 3 (by omega) (by omega),
        getArr_mkArr 8 0 4 (by omega) (by omega), getArr_mkArr 8 0 5 (by omega) (by omega),
        getArr_mkArr 8 0 6 (by omega) (by omega), getArr_mkArr 8 0 7 (by omega) (by omega)]
    decide
  have hoB : feBounded (Spec.GoModel.Ed448.FeOne (mkArr 8 0)) (2 ^ 56) := by
    unfold Spec.GoModel.Ed448.FeOne Spec.GoModel.Ed448.feOne; dsimp only
    rcases setArr8_get (mkArr 8 (0 : UInt64)) (size_mkArr 8 0) 1 0 0 0 0 0 0 0 with ⟨sz, g0, g1, g2, g3, g4, g5, g6, g7⟩
    refine ⟨sz, fun k hk => ?_⟩
    match k with
    | 0 => rw [show ((0 : Nat) : Int) = 0 from rfl, g0]; decide
    | 1 => rw [show ((1 : Nat) : Int) = 1 from rfl, g1]; decide
    | 2 => rw [show ((2 : Nat) : Int) = 2 from rfl, g2]; decide
    | 3 => rw [show ((3 : Nat) : Int) = 3 from rfl, g3]; decide
    | 4 => rw [show ((4 : Nat) : Int) = 4 from rfl, g4]; decide
    | 5 => rw [show ((5 : Nat) : Int) = 5 from rfl, g5]; decide
    | 6 => rw [show ((6 : Nat) : Int) = 6 from rfl, g6]; decide
    | 7 => rw [show ((7 : Nat) : Int) = 7 from rfl, g7]; decide
    | _ + 8 => omega
  have hoE : Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.Ed448.FeOne (mkArr 8 0))) = 1 := by
    unfold Spec.GoModel.Ed448.FeOne Spec.GoModel.Ed448.feOne; dsimp only
    rcases setArr8_get (mkArr 8 (0 : UInt64)) (size_mkArr 8 0) 1 0 0 0 0 0 0 0 with ⟨_, g0, g1, g2, g3, g4, g5, g6, g7⟩
    rw [evalFe8_feLimbsToInt, g0, g1, g2, g3, g4, g5, g6, g7]; decide
  have hn := x448_feSub_refines (mkArr 8 0) (mkArr 8 0) (Spec.GoModel.Ed448.FeOne (mkArr 8 0))
    (size_mkArr 8 0) hzB.2 hoB.2
  have hnEq : Spec.GoModel.Ed448.FeNeg (mkArr 8 0) (Spec.GoModel.Ed448.FeOne (mkArr 8 0)) =
      Spec.GoModel.X448.feSub (mkArr 8 0) (mkArr 8 0) (Spec.GoModel.Ed448.FeOne (mkArr 8 0)) := by
    unfold Spec.GoModel.Ed448.FeNeg Spec.GoModel.Ed448.feNeg; dsimp only
    rw [ed448_feSub_eq_x448]
  have hnMod : Spec.X448.evalFe8 (feLimbsToInt (Spec.GoModel.Ed448.FeNeg (mkArr 8 0) (Spec.GoModel.Ed448.FeOne (mkArr 8 0)))) % Spec.Ed448.ed448P =
      (Spec.Ed448.ed448P - 1) % Spec.Ed448.ed448P := by
    rw [hnEq]
    have hPeq : Spec.Ed448.ed448P = Spec.X448.x448P := rfl
    rw [hPeq, hn.2, hzE, hoE, show (0 : Int) - 1 = -1 from rfl,
        show Spec.X448.x448P - 1 = -1 + Spec.X448.x448P * 1 by omega, Int.add_mul_emod_self_left]
  exact ⟨hzB, hzE, hoB, hoE, by rw [hnEq]; exact hn.1, hnMod⟩

-- Theorem 5.3: Ed448.PointDouble, PointAdd, and PointEqual on identity and all 4 RFC 8032
-- 4-torsion points refine Spec.Ed448.ed448ProjDouble_id, ed448ProjAdd_id_left, and ed448Torsion_order_structure.
theorem ed448_pointOps_identity_and_torsion_refines_spec :
    let zeroFe : Spec.GoModel.Ed448.FieldElem := mkArr 8 0
    let zeroPt : Spec.GoModel.Ed448.ProjPoint := Spec.GoModel.Ed448.NewProjPoint zeroFe zeroFe zeroFe
    let oneFe : Spec.GoModel.Ed448.FieldElem := Spec.GoModel.Ed448.FeOne zeroFe
    let negOneFe : Spec.GoModel.Ed448.FieldElem := Spec.GoModel.Ed448.FeNeg zeroFe oneFe
    let idPt := Spec.GoModel.Ed448.PointIdentity zeroPt
    let t2 := Spec.GoModel.Ed448.NewProjPoint zeroFe negOneFe oneFe
    let t4a := Spec.GoModel.Ed448.NewProjPoint oneFe zeroFe oneFe
    let t4b := Spec.GoModel.Ed448.NewProjPoint negOneFe zeroFe oneFe
    Spec.GoModel.Ed448.PointEqual (Spec.GoModel.Ed448.PointDouble zeroPt idPt) idPt = true ∧
    Spec.GoModel.Ed448.PointEqual (Spec.GoModel.Ed448.PointAdd zeroPt idPt idPt) idPt = true ∧
    Spec.GoModel.Ed448.PointEqual (Spec.GoModel.Ed448.PointAdd zeroPt idPt t2) t2 = true ∧
    Spec.GoModel.Ed448.PointEqual (Spec.GoModel.Ed448.PointDouble zeroPt t2) idPt = true ∧
    Spec.GoModel.Ed448.PointEqual (Spec.GoModel.Ed448.PointDouble zeroPt t4a) t2 = true ∧
    Spec.GoModel.Ed448.PointEqual (Spec.GoModel.Ed448.PointDouble zeroPt t4b) t2 = true ∧
    Spec.GoModel.Ed448.PointEqual (Spec.GoModel.Ed448.PointAdd zeroPt t4a t4b) idPt = true ∧
    Spec.Ed448.ed448ProjEqValid (Spec.Ed448.ed448ProjDouble (0, Spec.Ed448.ed448P - 1, 1)) Spec.Ed448.ed448ProjId ∧
    Spec.Ed448.ed448ProjEqValid (Spec.Ed448.ed448ProjDouble (1, 0, 1)) (0, Spec.Ed448.ed448P - 1, 1) ∧
    Spec.Ed448.ed448ProjEqValid (Spec.Ed448.ed448ProjDouble (Spec.Ed448.ed448P - 1, 0, 1)) (0, Spec.Ed448.ed448P - 1, 1) := by
  intro zeroFe zeroPt oneFe negOneFe idPt t2 t4a t4b
  have hspec := Spec.Ed448.ed448Torsion_order_structure
  rcases ed448_basic_fe_props with ⟨hzB, hzE, hoB, hoE, hnB, hnM⟩
  have hdefSz : zeroPt.x.size = 8 ∧ zeroPt.y.size = 8 ∧ zeroPt.z.size = 8 := by
    unfold zeroPt Spec.GoModel.Ed448.NewProjPoint
    exact ⟨size_mkArr 8 0, size_mkArr 8 0, size_mkArr 8 0⟩
  have hzFeB : feBounded (Spec.GoModel.Ed448.feZero zeroFe) (2 ^ 56) := by
    unfold Spec.GoModel.Ed448.feZero; dsimp only
    rcases setArr8_get zeroFe hzB.1 (0 : UInt64) 0 0 0 0 0 0 0 with ⟨sz, g0, g1, g2, g3, g4, g5, g6, g7⟩
    refine ⟨sz, fun k hk => ?_⟩
    match k with
    | 0 => rw [show ((0 : Nat) : Int) = 0 from rfl, g0]; decide
    | 1 => rw [show ((1 : Nat) : Int) = 1 from rfl, g1]; decide
    | 2 => rw [show ((2 : Nat) : Int) = 2 from rfl, g2]; decide
    | 3 => rw [show ((3 : Nat) : Int) = 3 from rfl, g3]; decide
    | 4 => rw [show ((4 : Nat) : Int) = 4 from rfl, g4]; decide
    | 5 => rw [show ((5 : Nat) : Int) = 5 from rfl, g5]; decide
    | 6 => rw [show ((6 : Nat) : Int) = 6 from rfl, g6]; decide
    | 7 => rw [show ((7 : Nat) : Int) = 7 from rfl, g7]; decide
    | _ + 8 => omega
  have hoB' : feBounded (Spec.GoModel.Ed448.feOne zeroFe) (2 ^ 56) := by
    unfold Spec.GoModel.Ed448.FeOne at hoB; exact hoB
  have hidB : projBounded idPt := by
    unfold projBounded idPt Spec.GoModel.Ed448.PointIdentity Spec.GoModel.Ed448.pointIdentity
      zeroPt Spec.GoModel.Ed448.NewProjPoint
    dsimp only
    exact ⟨hzFeB, hoB', hoB'⟩
  have ht2B : projBounded t2 := by
    unfold projBounded t2 Spec.GoModel.Ed448.NewProjPoint
    dsimp only
    exact ⟨hzB, hnB, hoB⟩
  have ht4aB : projBounded t4a := by
    unfold projBounded t4a Spec.GoModel.Ed448.NewProjPoint
    dsimp only
    exact ⟨hoB, hzB, hoB⟩
  have ht4bB : projBounded t4b := by
    unfold projBounded t4b Spec.GoModel.Ed448.NewProjPoint
    dsimp only
    exact ⟨hnB, hzB, hoB⟩
  have hidEv : evalEdProjPoint idPt = Spec.Ed448.ed448ProjId :=
    (ed448_pointIdentity_refines_spec zeroPt hdefSz).1
  have ht2M : (evalEdProjPoint t2).1 % Spec.Ed448.ed448P = 0 % Spec.Ed448.ed448P ∧
      (evalEdProjPoint t2).2.1 % Spec.Ed448.ed448P = (Spec.Ed448.ed448P - 1) % Spec.Ed448.ed448P ∧
      (evalEdProjPoint t2).2.2 % Spec.Ed448.ed448P = 1 % Spec.Ed448.ed448P :=
    ⟨by unfold evalEdProjPoint t2 Spec.GoModel.Ed448.NewProjPoint; dsimp only; rw [hzE],
     by unfold evalEdProjPoint t2 Spec.GoModel.Ed448.NewProjPoint; dsimp only; exact hnM,
     by unfold evalEdProjPoint t2 Spec.GoModel.Ed448.NewProjPoint; dsimp only; rw [hoE]⟩
  have ht4aM : (evalEdProjPoint t4a).1 % Spec.Ed448.ed448P = 1 % Spec.Ed448.ed448P ∧
      (evalEdProjPoint t4a).2.1 % Spec.Ed448.ed448P = 0 % Spec.Ed448.ed448P ∧
      (evalEdProjPoint t4a).2.2 % Spec.Ed448.ed448P = 1 % Spec.Ed448.ed448P :=
    ⟨by unfold evalEdProjPoint t4a Spec.GoModel.Ed448.NewProjPoint; dsimp only; rw [hoE],
     by unfold evalEdProjPoint t4a Spec.GoModel.Ed448.NewProjPoint; dsimp only; rw [hzE],
     by unfold evalEdProjPoint t4a Spec.GoModel.Ed448.NewProjPoint; dsimp only; rw [hoE]⟩
  have ht4bM : (evalEdProjPoint t4b).1 % Spec.Ed448.ed448P = (Spec.Ed448.ed448P - 1) % Spec.Ed448.ed448P ∧
      (evalEdProjPoint t4b).2.1 % Spec.Ed448.ed448P = 0 % Spec.Ed448.ed448P ∧
      (evalEdProjPoint t4b).2.2 % Spec.Ed448.ed448P = 1 % Spec.Ed448.ed448P :=
    ⟨by unfold evalEdProjPoint t4b Spec.GoModel.Ed448.NewProjPoint; dsimp only; exact hnM,
     by unfold evalEdProjPoint t4b Spec.GoModel.Ed448.NewProjPoint; dsimp only; rw [hzE],
     by unfold evalEdProjPoint t4b Spec.GoModel.Ed448.NewProjPoint; dsimp only; rw [hoE]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hspec.1, hspec.2.1, hspec.2.2⟩
  · rcases ed448_pointDouble_refines zeroPt idPt hdefSz hidB with ⟨hb, mx, my, mz⟩
    rw [ed448_pointEqual_refines _ _ hb hidB,
        ed448_projEq_mod_congr _ _ _ _ mx my mz rfl rfl rfl, hidEv]
    exact Spec.Ed448.ed448ProjDouble_id.2.2.2
  · rcases ed448_pointAdd_refines zeroPt idPt idPt hdefSz hidB hidB with ⟨hb, mx, my, mz⟩
    rw [ed448_pointEqual_refines _ _ hb hidB,
        ed448_projEq_mod_congr _ _ _ _ mx my mz rfl rfl rfl, hidEv]
    unfold Spec.Ed448.ed448ProjEq Spec.Ed448.ed448ProjAdd Spec.Ed448.ed448ProjId; dsimp only
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero, Int.zero_add, Int.one_mul, Int.mul_one, Int.sub_self]
    exact ⟨trivial, trivial⟩
  · rcases ed448_pointAdd_refines zeroPt idPt t2 hdefSz hidB ht2B with ⟨hb, mx, my, mz⟩
    rcases ed448_projAdd_mod_congr (evalEdProjPoint idPt) (0, 1, 1) (evalEdProjPoint t2) (0, Spec.Ed448.ed448P - 1, 1)
      (by rw [hidEv]; rfl) (by rw [hidEv]; rfl) (by rw [hidEv]; rfl) ht2M.1 ht2M.2.1 ht2M.2.2
      with ⟨cx, cy, cz⟩
    rw [ed448_pointEqual_refines _ _ hb ht2B,
        ed448_projEq_mod_congr _ (Spec.Ed448.ed448ProjAdd (0, 1, 1) (0, Spec.Ed448.ed448P - 1, 1))
          _ (0, Spec.Ed448.ed448P - 1, 1)
          (mx.trans cx) (my.trans cy) (mz.trans cz) ht2M.1 ht2M.2.1 ht2M.2.2]
    unfold Spec.Ed448.ed448ProjEq Spec.Ed448.ed448ProjAdd; dsimp only
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero, Int.zero_add, Int.one_mul, Int.mul_one, Int.sub_self]
    exact ⟨trivial, trivial⟩
  · rcases ed448_pointDouble_refines zeroPt t2 hdefSz ht2B with ⟨hb, mx, my, mz⟩
    rcases ed448_projDouble_mod_congr _ (0, Spec.Ed448.ed448P - 1, 1) ht2M.1 ht2M.2.1 ht2M.2.2
      with ⟨cx, cy, cz⟩
    rw [ed448_pointEqual_refines _ _ hb hidB,
        ed448_projEq_mod_congr _ (Spec.Ed448.ed448ProjDouble (0, Spec.Ed448.ed448P - 1, 1))
          _ Spec.Ed448.ed448ProjId (mx.trans cx) (my.trans cy) (mz.trans cz)
          (by rw [hidEv]) (by rw [hidEv]) (by rw [hidEv])]
    exact hspec.1.2.2
  · rcases ed448_pointDouble_refines zeroPt t4a hdefSz ht4aB with ⟨hb, mx, my, mz⟩
    rcases ed448_projDouble_mod_congr _ (1, 0, 1) ht4aM.1 ht4aM.2.1 ht4aM.2.2 with ⟨cx, cy, cz⟩
    rw [ed448_pointEqual_refines _ _ hb ht2B,
        ed448_projEq_mod_congr _ (Spec.Ed448.ed448ProjDouble (1, 0, 1))
          _ (0, Spec.Ed448.ed448P - 1, 1) (mx.trans cx) (my.trans cy) (mz.trans cz)
          ht2M.1 ht2M.2.1 ht2M.2.2]
    exact hspec.2.1.2.2
  · rcases ed448_pointDouble_refines zeroPt t4b hdefSz ht4bB with ⟨hb, mx, my, mz⟩
    rcases ed448_projDouble_mod_congr _ (Spec.Ed448.ed448P - 1, 0, 1) ht4bM.1 ht4bM.2.1 ht4bM.2.2
      with ⟨cx, cy, cz⟩
    rw [ed448_pointEqual_refines _ _ hb ht2B,
        ed448_projEq_mod_congr _ (Spec.Ed448.ed448ProjDouble (Spec.Ed448.ed448P - 1, 0, 1))
          _ (0, Spec.Ed448.ed448P - 1, 1) (mx.trans cx) (my.trans cy) (mz.trans cz)
          ht2M.1 ht2M.2.1 ht2M.2.2]
    exact hspec.2.2.2.2
  · rcases ed448_pointAdd_refines zeroPt t4a t4b hdefSz ht4aB ht4bB with ⟨hb, mx, my, mz⟩
    rcases ed448_projAdd_mod_congr _ (1, 0, 1) _ (Spec.Ed448.ed448P - 1, 0, 1)
      ht4aM.1 ht4aM.2.1 ht4aM.2.2 ht4bM.1 ht4bM.2.1 ht4bM.2.2 with ⟨cx, cy, cz⟩
    rw [ed448_pointEqual_refines _ _ hb hidB,
        ed448_projEq_mod_congr _ (Spec.Ed448.ed448ProjAdd (1, 0, 1) (Spec.Ed448.ed448P - 1, 0, 1))
          _ Spec.Ed448.ed448ProjId (mx.trans cx) (my.trans cy) (mz.trans cz)
          (by rw [hidEv]) (by rw [hidEv]) (by rw [hidEv])]
    unfold Spec.Ed448.ed448ProjEq Spec.Ed448.ed448ProjAdd Spec.Ed448.ed448ProjId; dsimp only
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero, Int.zero_add, Int.one_mul, Int.mul_one, Int.zero_sub, Int.sub_self]
    refine ⟨trivial, ?_⟩
    rw [show -(Spec.Ed448.ed448P - 1) = 1 + Spec.Ed448.ed448P * (-1) by omega, Int.add_mul_emod_self_left]

#print axioms Spec.Refinement.RootCurveAEAD.ed448_pointOps_identity_and_torsion_refines_spec

-- Theorem 5.4: Ed448 verification gate, top-byte sign decoding, and scalar clamping
-- refine Spec.Ed448 & RFC 8032 non-malleability invariants.
theorem ed448_verifyGate_and_scalar_refines_spec (g : Spec.GoModel.Ed448.ed448VerifyGate)
    (topByte : UInt8) (s : Array UInt8) (hs : s.size = 57) :
    (Spec.GoModel.Ed448.ed448VerifyGateAccepted g = true →
      0 ≤ g.ctxLen.toInt ∧ g.ctxLen.toInt ≤ 255 ∧ (g.phFlag = 0 ∨ g.phFlag = 1) ∧
      g.aDecoded = true ∧ g.aSmallOrder = false ∧
      g.rDecoded = true ∧ g.rSmallOrder = false ∧
      g.sCanonical = true) ∧
    ((Spec.GoModel.Ed448.ed448CheckPointTopByte topByte).2 = true ↔
      topByte = 0 ∨ topByte = 128) ∧
    (getArr (Spec.GoModel.Ed448.clampEd448ScalarVerified s) 56 = 0 ∧
     ((getArr (Spec.GoModel.Ed448.clampEd448ScalarVerified s) 0).toBitVec =
        Spec.X448.x448ClampLow (getArr s 0).toBitVec) ∧
     Spec.Ed448.ed448ScalarHighCanonical
        (getArr (Spec.GoModel.Ed448.clampEd448ScalarVerified s) 56).toBitVec (BitVec.ofNat 8 1) =
        BitVec.ofNat 8 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold Spec.GoModel.Ed448.ed448VerifyGateAccepted Spec.GoModel.Ed448.validEd448ContextLen
      Spec.GoModel.Ed448.validEd448PHFlag Spec.GoModel.Ed448.ed448PointAccepted i32ToInt at h
    split at h
    · cases h
    · next h1 =>
      split at h
      · cases h
      · next h2 =>
        split at h
        · cases h
        · next h3 =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true,
            Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not,
            beq_iff_eq, beq_eq_false_iff_ne] at h1 h2 h3
          have hctx : 0 ≤ g.ctxLen.toInt ∧ g.ctxLen.toInt ≤ 255 := by
            by_cases hc1 : 0 ≤ g.ctxLen.toInt
            · by_cases hc2 : g.ctxLen.toInt ≤ 255
              · exact ⟨hc1, hc2⟩
              · exfalso; exact h1 (Or.inl (Or.inr hc2))
            · exfalso; exact h1 (Or.inl (Or.inl hc1))
          have hph : g.phFlag = 0 ∨ g.phFlag = 1 := by
            by_cases hp0 : g.phFlag = 0
            · exact Or.inl hp0
            · by_cases hp1 : g.phFlag = 1
              · exact Or.inr hp1
              · exfalso; exact h1 (Or.inr ⟨hp0, hp1⟩)
          have ha : g.aDecoded = true ∧ g.aSmallOrder = false := by
            cases ha1 : g.aDecoded <;> cases ha2 : g.aSmallOrder <;> simp_all
          have hr : g.rDecoded = true ∧ g.rSmallOrder = false := by
            cases hr1 : g.rDecoded <;> cases hr2 : g.rSmallOrder <;> simp_all
          exact ⟨hctx.1, hctx.2, hph, ha.1, ha.2, hr.1, hr.2, h⟩
  · unfold Spec.GoModel.Ed448.ed448CheckPointTopByte
    by_cases h0 : topByte = 0
    · subst h0; simp
    · have hb0 : (topByte == 0) = false := Bool.eq_false_iff.mpr (fun h => h0 (beq_iff_eq.mp h))
      by_cases h128 : topByte = 128
      · subst h128; simp [hb0]
      · have hb128 : (topByte == 128) = false := Bool.eq_false_iff.mpr (fun h => h128 (beq_iff_eq.mp h))
        simp [hb0, hb128, h0, h128]
  · have h56 : getArr (Spec.GoModel.Ed448.clampEd448ScalarVerified s) 56 = 0 := by
      unfold Spec.GoModel.Ed448.clampEd448ScalarVerified
      rw [getArr_setArr_same _ 56 _ (by omega) (by simp [size_setArr, hs])]
    refine ⟨h56, ?_, ?_⟩
    · unfold Spec.GoModel.Ed448.clampEd448ScalarVerified Spec.GoModel.Kernels.X448ClampLow
        Spec.X448.x448ClampLow
      dsimp only
      rw [getArr_setArr_ne _ 56 0 _ (by omega), getArr_setArr_ne _ 55 0 _ (by omega),
          getArr_setArr_same _ 0 _ (by omega) (by omega), UInt8.toBitVec_and]
      rfl
    · rw [h56]
      exact (Spec.Ed448.ed448ScalarHighCanonical_spec 0#8 1#8 (by decide))

#print axioms Spec.Refinement.RootCurveAEAD.ed448_verifyGate_and_scalar_refines_spec

-- =============================================================================
-- 6. Decaf448 (RFC 9496): ULEB128 Length, Goldilocks Constants, and Encoding Refinement
-- =============================================================================

private theorem uleb128_step_lt (n : UInt64) :
    (shrU64 n 7).toNat = n.toNat / 128 := by
  have hbv := u64_shr_nat_toBitVec n 7 (by omega)
  have hnat := congrArg BitVec.toNat hbv
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hnat
  exact hnat

-- Theorem 6.1: Decaf448.uleb128Len exact range (1..10), exact threshold characterization,
-- and CPace ZPad block-alignment refinement against Spec.Decaf448.cpace_zpad_block_aligned.
theorem decaf448_uleb128Len_refines_spec (n : UInt64) (prsPrefixedLen : Nat)
    (hFit : 1 + Spec.Decaf448.cpaceDSIPrefixedLen + prsPrefixedLen ≤ Spec.Decaf448.cpaceSInBytes) :
    (1 ≤ (Spec.GoModel.Decaf448.uleb128Len n).toNat ∧ (Spec.GoModel.Decaf448.uleb128Len n).toNat ≤ 10) ∧
    (Spec.GoModel.Decaf448.uleb128Len n = 1 ↔ n.toNat < 128) ∧
    Spec.GoModel.Decaf448.uleb128Len (UInt64.ofNat (Spec.Decaf448.cpaceLenZPad prsPrefixedLen)) = 1 := by
  have h128Nat : (128 : UInt64).toNat = 128 := rfl
  have h1Nat : (1 : UInt64).toNat = 1 := rfl
  let stepFn : UInt64 × UInt64 → Option (UInt64 × UInt64) :=
    fun (l, x) =>
      if decide ((128 : UInt64) ≤ x) then
        let x : UInt64 := shrU64 x 7
        let l : UInt64 := l + 1
        some (l, x)
      else none
  have forFuel_succ_some : ∀ {α : Type} (k : Nat) (s s' : α) (f : α → Option α),
      f s = some s' → forFuel (k + 1) s f = forFuel k s' f := by
    intro α k s s' f h
    change (match f s with | none => s | some next => forFuel k next f) = _
    rw [h]
  have forFuel_succ_none : ∀ {α : Type} (k : Nat) (s : α) (f : α → Option α),
      f s = none → forFuel (k + 1) s f = s := by
    intro α k s f h
    change (match f s with | none => s | some next => forFuel k next f) = _
    rw [h]
  have hfuel : ∀ (f : Nat) (l x : UInt64),
      x.toNat < 128 ^ (f + 1) → l.toNat + f < 64 →
      let r := (forFuel f (l, x) stepFn).1
      l.toNat ≤ r.toNat ∧ r.toNat ≤ l.toNat + f ∧ (r = l ↔ x.toNat < 128) := by
    intro f
    induction f with
    | zero =>
      intro l x hx _
      dsimp only [forFuel]
      have h128 : x.toNat < 128 := by simp at hx; exact hx
      exact ⟨Nat.le_refl _, by omega, ⟨fun _ => h128, fun _ => rfl⟩⟩
    | succ k ih =>
      intro l x hx hl
      dsimp only
      by_cases hge : (128 : UInt64) ≤ x
      · have hstep : stepFn (l, x) = some (l + 1, shrU64 x 7) := by
          dsimp only [stepFn]; simp only [hge, decide_true, ↓reduceIte]
        rw [forFuel_succ_some k (l, x) (l + 1, shrU64 x 7) stepFn hstep]
        have hgeN : 128 ≤ x.toNat := by
          have := UInt64.le_iff_toNat_le.mp hge; rw [h128Nat] at this; exact this
        have hsh := uleb128_step_lt x
        have hpow : 128 ^ (k + 1 + 1) = 128 * 128 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hx' : (shrU64 x 7).toNat < 128 ^ (k + 1) := by
          rw [hsh]; rw [hpow] at hx; exact Nat.div_lt_of_lt_mul hx
        have hl1 : (l + 1).toNat = l.toNat + 1 := by
          rw [UInt64.toNat_add, h1Nat, Nat.mod_eq_of_lt (by omega)]
        rcases ih (l + 1) (shrU64 x 7) hx' (by omega) with ⟨hlo, hhi, _⟩
        refine ⟨by omega, by omega, ?_⟩
        constructor
        · intro heq
          have hnat := congrArg UInt64.toNat heq
          omega
        · intro hlt; omega
      · have hstep : stepFn (l, x) = none := by
          dsimp only [stepFn]; simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [forFuel_succ_none k (l, x) stepFn hstep]
        have hlt : x.toNat < 128 := by
          have hn : ¬ (128 ≤ x.toNat) := fun h => hge (UInt64.le_iff_toNat_le.mpr (by rw [h128Nat]; exact h))
          omega
        dsimp only
        exact ⟨Nat.le_refl _, by omega, ⟨fun _ => hlt, fun _ => rfl⟩⟩
  have hbound : ∀ (m : UInt64),
      let r := Spec.GoModel.Decaf448.uleb128Len m
      1 ≤ r.toNat ∧ r.toNat ≤ 10 ∧ (r = 1 ↔ m.toNat < 128) := by
    intro m
    unfold Spec.GoModel.Decaf448.uleb128Len
    have hstop : ∀ (f1 f2 : Nat) (l x : UInt64),
        x.toNat < 128 ^ (f1 + 1) → f1 ≤ f2 →
        forFuel f2 (l, x) stepFn = forFuel f1 (l, x) stepFn := by
      intro f1
      induction f1 with
      | zero =>
        intro f2 l x hx _
        have h128 : x.toNat < 128 := by simp at hx; exact hx
        have hnot : ¬ ((128 : UInt64) ≤ x) := fun h => by
          have := UInt64.le_iff_toNat_le.mp h; rw [h128Nat] at this; omega
        cases f2 with
        | zero => rfl
        | succ k =>
          have hstep : stepFn (l, x) = none := by
            dsimp only [stepFn]; simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [forFuel_succ_none k (l, x) stepFn hstep]; rfl
      | succ k ih =>
        intro f2 l x hx hle
        cases f2 with
        | zero => omega
        | succ j =>
          by_cases hge : (128 : UInt64) ≤ x
          · have hstep : stepFn (l, x) = some (l + 1, shrU64 x 7) := by
              dsimp only [stepFn]; simp only [hge, decide_true, ↓reduceIte]
            rw [forFuel_succ_some j (l, x) (l + 1, shrU64 x 7) stepFn hstep,
                forFuel_succ_some k (l, x) (l + 1, shrU64 x 7) stepFn hstep]
            have hsh := uleb128_step_lt x
            have hpow : 128 ^ (k + 1 + 1) = 128 * 128 ^ (k + 1) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            have hx' : (shrU64 x 7).toNat < 128 ^ (k + 1) := by
              rw [hsh]; rw [hpow] at hx; exact Nat.div_lt_of_lt_mul hx
            exact ih j (l + 1) (shrU64 x 7) hx' (by omega)
          · have hstep : stepFn (l, x) = none := by
              dsimp only [stepFn]; simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [forFuel_succ_none j (l, x) stepFn hstep, forFuel_succ_none k (l, x) stepFn hstep]
    have hmLt : m.toNat < 128 ^ (9 + 1) :=
      Nat.lt_trans m.toBitVec.isLt (by decide)
    change 1 ≤ (forFuel 64 (1, m) stepFn).1.toNat ∧ (forFuel 64 (1, m) stepFn).1.toNat ≤ 10 ∧
      ((forFuel 64 (1, m) stepFn).1 = 1 ↔ m.toNat < 128)
    rw [hstop 9 64 1 m hmLt (by omega)]
    have hf := hfuel 9 1 m hmLt (by decide)
    rw [h1Nat] at hf
    exact hf
  have hn := hbound n
  refine ⟨⟨hn.1, hn.2.1⟩, hn.2.2, ?_⟩
  have hzp := (Spec.Decaf448.cpace_zpad_block_aligned prsPrefixedLen hFit).1
  have hzpU64 : (UInt64.ofNat (Spec.Decaf448.cpaceLenZPad prsPrefixedLen)).toNat < 128 := by
    rw [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hzp (by decide))]
    exact hzp
  exact (hbound (UInt64.ofNat (Spec.Decaf448.cpaceLenZPad prsPrefixedLen))).2.2.mpr hzpU64

#print axioms Spec.Refinement.RootCurveAEAD.decaf448_uleb128Len_refines_spec

-- Theorem 6.2: Decaf448 hardcoded Goldilocks field constants feSqrtMinusD and feInvSqrtMinusD
-- satisfy exact algebraic identities sqrt(-d)^2 == 39081 and sqrt(-d) * invSqrt(-d) == 1 (mod decafP).
set_option exponentiation.threshold 512 in
theorem decaf448_sqrtMinusD_constants_refine_spec :
    let s := Spec.X448.evalFe8 (feLimbsToInt Spec.GoModel.Decaf448.feSqrtMinusD)
    let invS := Spec.X448.evalFe8 (feLimbsToInt Spec.GoModel.Decaf448.feInvSqrtMinusD)
    let p : Int := Int.ofNat Spec.Decaf448.decafP
    (s * s) % p = 39081 ∧
      (s * invS) % p = 1 ∧
      (0 < s ∧ s < p) ∧
      (0 < invS ∧ invS < p) := by
  unfold Spec.X448.evalFe8 feLimbsToInt Spec.GoModel.Decaf448.feSqrtMinusD
    Spec.GoModel.Decaf448.feInvSqrtMinusD Spec.Decaf448.decafP Spec.X448.x448Base56 Spec.X448.x448Phi
  decide

#print axioms Spec.Refinement.RootCurveAEAD.decaf448_sqrtMinusD_constants_refine_spec

set_option exponentiation.threshold 512 in
private theorem decafP_and_neg1_eq :
    Int.ofNat Spec.Decaf448.decafP = Spec.Ed448.ed448P ∧
    Int.ofNat (Spec.Decaf448.decafNegModP 1) = (Spec.Ed448.ed448P - 1) % Spec.Ed448.ed448P := by
  decide

-- Theorem 6.3: Decaf448.decafCTAbs, decafEncodeFixup, and decafElligatorSelect refine
-- Spec.Decaf448.decafEncode_identity_zero and decafNegModP canonicalization invariants.
theorem decaf448_ctAbs_encodeFixup_elligator_refines_spec
    (v tv : Spec.GoModel.Ed448.FieldElem) (hv : v.size = 8) (htv : tv.size = 8) :
    let zeroFe : Spec.GoModel.Ed448.FieldElem := mkArr 8 0
    let absZero := Spec.GoModel.Decaf448.decafCTAbs zeroFe zeroFe
    let encZero := Spec.GoModel.Decaf448.decafEncodeFixup (mkArr 56 0) zeroFe
    let selSq := Spec.GoModel.Decaf448.decafElligatorSelect (mkArr 2 zeroFe) v tv 1
    let selNSq := Spec.GoModel.Decaf448.decafElligatorSelect (mkArr 2 zeroFe) v tv 0
    Spec.GoModel.Ed448.FeIsNegative absZero = 0 ∧
    Spec.X448.evalFe8 (feLimbsToInt absZero) = Int.ofNat (Spec.Decaf448.decafCTAbs 0) ∧
    encZero = mkArr 56 0 ∧
    getArr selSq 0 = v ∧
    getArr selNSq 0 = tv ∧
    Spec.X448.evalFe8 (feLimbsToInt (getArr selSq 1)) = 1 ∧
    Spec.X448.evalFe8 (feLimbsToInt (getArr selNSq 1)) % Int.ofNat Spec.Decaf448.decafP =
      Int.ofNat (Spec.Decaf448.decafNegModP 1) := by
  have hcmov1 : ∀ a b : Spec.GoModel.Ed448.FieldElem, a.size = 8 → b.size = 8 →
      Spec.GoModel.Ed448.FeCMov a b 1 = b := by
    intro a b ha hb
    unfold Spec.GoModel.Ed448.FeCMov; dsimp only
    rw [ed448_feCMov_refines a b 1 ha hb]; rfl
  have hcmov0 : ∀ a b : Spec.GoModel.Ed448.FieldElem, a.size = 8 → b.size = 8 →
      Spec.GoModel.Ed448.FeCMov a b 0 = a := by
    intro a b ha hb
    unfold Spec.GoModel.Ed448.FeCMov; dsimp only
    rw [ed448_feCMov_refines a b 0 ha hb]; rfl
  rcases ed448_basic_fe_props with ⟨hzB, hzE, hoB, hoE, hnB, hnM⟩
  have hcanonZero : Spec.GoModel.Ed448.feCanonicalize (mkArr 8 0) = mkArr 8 0 := by
    have hz62 : feBounded (mkArr 8 (0 : UInt64)) (2 ^ 62) :=
      ⟨hzB.1, fun k hk => Nat.lt_trans (hzB.2 k hk) (by decide)⟩
    rcases ed448_feCanonicalize_refines (mkArr 8 0) hz62 with ⟨hcB, hcE⟩
    rw [hzE, Int.zero_emod] at hcE
    have hall0 := (evalFe8_zero_iff_limbs_zero _ hcB).mp hcE
    apply array_ext_getArr _ (mkArr 8 0) (by rw [hcB.1, size_mkArr])
    intro k hk; rw [hcB.1] at hk
    rw [hall0 k hk, getArr_mkArr 8 0 (k : Int) (by omega) (by omega)]
  have hnegZero : Spec.GoModel.Ed448.FeIsNegative (mkArr 8 0) = 0 := by
    unfold Spec.GoModel.Ed448.FeIsNegative; dsimp only
    rw [hcanonZero, getArr_mkArr 8 0 0 (by omega) (by omega)]; rfl
  have habsZero : Spec.GoModel.Decaf448.decafCTAbs (mkArr 8 0) (mkArr 8 0) = mkArr 8 0 := by
    unfold Spec.GoModel.Decaf448.decafCTAbs; dsimp only
    rw [hnegZero]
    have hnegSz : (Spec.GoModel.Ed448.FeNeg (mkArr 8 0) (mkArr 8 0)).size = 8 :=
      (x448_feSub_refines (mkArr 8 0) (mkArr 8 0) (mkArr 8 0) (size_mkArr 8 0) hzB.2 hzB.2).1.1
    rw [hcmov0 (mkArr 8 0) _ hzB.1 hnegSz]
    exact hcanonZero
  have htoBytesZero : Spec.GoModel.Ed448.FeToBytes (mkArr 56 0) (mkArr 8 0) = mkArr 56 0 := by
    unfold Spec.GoModel.Ed448.FeToBytes Spec.GoModel.Ed448.feToBytes; dsimp only
    rw [hcanonZero]
    have hset0 : ∀ (arr : Array UInt8) (idx : Int),
        arr = mkArr 56 0 → 0 ≤ idx → idx < 56 → setArr arr idx 0 = mkArr 56 0 := by
      intro arr idx harr h0 hlt
      subst harr
      apply array_ext_getArr _ (mkArr 56 0) (by rw [size_setArr])
      intro k hk; rw [size_setArr, size_mkArr] at hk
      by_cases heq : idx = (k : Int)
      · rw [heq, getArr_setArr_same _ (k : Int) 0 (by omega) (by rw [size_mkArr]; omega),
            getArr_mkArr 56 0 (k : Int) (by omega) (by omega)]
      · rw [getArr_setArr_ne _ idx (k : Int) 0 heq]
    have hloop : ∀ n : Nat, n ≤ 8 →
        forRange 0 (n : Int) (mkArr 56 (0 : UInt8)) (fun i out =>
          let off : Int := i * 7
          let v : UInt64 := getArr (mkArr 8 0) i
          let out := setArr out (off + 0) (u64ToU8 (v &&& 255))
          let out := setArr out (off + 1) (u64ToU8 (shrU64 v 8 &&& 255))
          let out := setArr out (off + 2) (u64ToU8 (shrU64 v 16 &&& 255))
          let out := setArr out (off + 3) (u64ToU8 (shrU64 v 24 &&& 255))
          let out := setArr out (off + 4) (u64ToU8 (shrU64 v 32 &&& 255))
          let out := setArr out (off + 5) (u64ToU8 (shrU64 v 40 &&& 255))
          setArr out (off + 6) (u64ToU8 (shrU64 v 48 &&& 255))) = mkArr 56 0 := by
      intro n hn
      induction n with
      | zero => rw [show ((0 : Nat) : Int) = 0 from rfl, forRange_empty 0 0 _ _ (by omega)]
      | succ m ih =>
        rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, forRange_succ 0 (m : Int) _ _ (by omega)]
        dsimp only
        rw [ih (by omega), getArr_mkArr 8 0 (m : Int) (by omega) (by omega)]
        rw [show u64ToU8 ((0 : UInt64) &&& 255) = 0 from rfl,
            show u64ToU8 (shrU64 (0 : UInt64) 8 &&& 255) = 0 from rfl,
            show u64ToU8 (shrU64 (0 : UInt64) 16 &&& 255) = 0 from rfl,
            show u64ToU8 (shrU64 (0 : UInt64) 24 &&& 255) = 0 from rfl,
            show u64ToU8 (shrU64 (0 : UInt64) 32 &&& 255) = 0 from rfl,
            show u64ToU8 (shrU64 (0 : UInt64) 40 &&& 255) = 0 from rfl,
            show u64ToU8 (shrU64 (0 : UInt64) 48 &&& 255) = 0 from rfl]
        rw [hset0 _ _ rfl (by omega) (by omega), hset0 _ _ rfl (by omega) (by omega),
            hset0 _ _ rfl (by omega) (by omega), hset0 _ _ rfl (by omega) (by omega),
            hset0 _ _ rfl (by omega) (by omega), hset0 _ _ rfl (by omega) (by omega),
            hset0 _ _ rfl (by omega) (by omega)]
    have h8 := hloop 8 (Nat.le_refl 8)
    rw [show ((8 : Nat) : Int) = 8 from rfl] at h8
    exact h8
  have hencZero : Spec.GoModel.Decaf448.decafEncodeFixup (mkArr 56 0) (mkArr 8 0) = mkArr 56 0 := by
    unfold Spec.GoModel.Decaf448.decafEncodeFixup; dsimp only
    rw [habsZero, htoBytesZero]
  have hdecafP : Int.ofNat Spec.Decaf448.decafP = Spec.Ed448.ed448P := decafP_and_neg1_eq.1
  have hneg1Spec : Int.ofNat (Spec.Decaf448.decafNegModP 1) = (Spec.Ed448.ed448P - 1) % Spec.Ed448.ed448P :=
    decafP_and_neg1_eq.2
  dsimp only
  refine ⟨by rw [habsZero, hnegZero], by rw [habsZero, hzE, Spec.Decaf448.decafEncode_identity_zero.1]; rfl, hencZero, ?_, ?_, ?_, ?_⟩
  · unfold Spec.GoModel.Decaf448.decafElligatorSelect
    dsimp only
    rw [getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_ne _ 1 0 _ (by omega),
        getArr_setArr_same _ 0 _ (by omega) (by simp [size_setArr, size_mkArr]),
        getArr_setArr_same _ 0 _ (by omega) (by simp [size_setArr, size_mkArr]),
        hcmov1 tv v htv hv]
  · unfold Spec.GoModel.Decaf448.decafElligatorSelect
    dsimp only
    rw [getArr_setArr_ne _ 1 0 _ (by omega), getArr_setArr_ne _ 1 0 _ (by omega),
        getArr_setArr_same _ 0 _ (by omega) (by simp [size_setArr, size_mkArr]),
        getArr_setArr_same _ 0 _ (by omega) (by simp [size_setArr, size_mkArr]),
        hcmov0 tv v htv hv]
  · unfold Spec.GoModel.Decaf448.decafElligatorSelect
    dsimp only
    rw [getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, size_mkArr]),
        getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, size_mkArr]),
        hcmov1 _ _ hnB.1 hoB.1, hoE]
  · unfold Spec.GoModel.Decaf448.decafElligatorSelect
    dsimp only
    rw [getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, size_mkArr]),
        getArr_setArr_same _ 1 _ (by omega) (by simp [size_setArr, size_mkArr]),
        hcmov0 _ _ hnB.1 hoB.1, hdecafP, hneg1Spec, hnM]

#print axioms Spec.Refinement.RootCurveAEAD.decaf448_ctAbs_encodeFixup_elligator_refines_spec

end Spec.Refinement.RootCurveAEAD
