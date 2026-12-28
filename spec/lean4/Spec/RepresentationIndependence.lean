import Std.Tactic.BVDecide
import Spec.Scalar
import Spec.MLKEM
import Spec.MLDSA
import Spec.X448
import Spec.Phase2
import Spec.SNTRUPNTT

namespace Spec.RepresentationIndependence

-- =============================================================================
-- 0. Private Int / BitVec modular uniqueness and signed-cast helpers
-- =============================================================================

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem bool_or_elim {a b : Bool} (h : (a || b) = true) :
    a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

private theorem bv32_eq_of_beq (x y : BitVec 32) (h : (x == y) = true) : x = y :=
  eq_of_beq h

private theorem bv64_eq_of_beq (x y : BitVec 64) (h : (x == y) = true) : x = y :=
  eq_of_beq h

private theorem int_mul_nonneg (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      have h : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl
      rw [h]
      exact Int.ofNat_zero_le (m * n)
    | negSucc _ => omega
  | negSucc _ => omega

private theorem int_neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  omega

private theorem int_mul_le_mul_left {a b c : Int} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  have h : 0 ≤ a * (c + -b) := int_mul_nonneg a (c + -b) ha (by omega)
  rw [Int.mul_add, Int.mul_neg] at h
  omega

private theorem int_ne_zero_of_pos {a : Int} (h : 0 < a) : a ≠ 0 := by
  omega

private theorem int_ofNat_lt_zero_add {a b : Nat} (h : a < b) :
    (a : Int) < (0 : Int) + (b : Int) := by
  omega

private theorem nat_eq_of_int_ofNat_eq {a b : Nat} (h : (a : Int) = (b : Int)) : a = b := by
  omega

private theorem int_add_of_sub_eq {a r m : Int} (h : a - r = m) : a = r + m := by
  omega

private theorem int_add_of_add_eq {m r a : Int} (h : m + r = a) : a = r + m := by
  omega

private theorem int_mul_ge2 {a b : Int} (ha : 2 ≤ a) (hb : 2 ≤ b) : 2 ≤ a * b := by
  have hm : a * 2 ≤ a * b := int_mul_le_mul_left (by omega) hb
  omega

private theorem int_quad_pos {p : Int} (hp : 2 ≤ p) : 0 < p * p - p - 1 := by
  have hsq : p * 2 ≤ p * p := int_mul_le_mul_left (by omega) hp
  omega

private theorem int_pow2_ge2 : ∀ n : Nat, (2 : Int) ≤ (2 : Int) ^ (n + 1)
  | 0 => by decide
  | k + 1 => by
    have ih := int_pow2_ge2 k
    have hstep : (2 : Int) ^ (k + 2) = (2 : Int) ^ (k + 1) * 2 := Int.pow_succ (2 : Int) (k + 1)
    rw [hstep]
    exact int_mul_ge2 ih (by decide)

private theorem int_eq_of_mod_eq_interval (q lo : Int) {r1 r2 : Int}
    (hq : 0 < q)
    (h1lo : lo ≤ r1) (h1hi : r1 < lo + q)
    (h2lo : lo ≤ r2) (h2hi : r2 < lo + q)
    (hmod : r1 % q = r2 % q) : r1 = r2 := by
  have hd1 := Int.ediv_add_emod r1 q
  have hd2 := Int.ediv_add_emod r2 q
  have hdiff : r1 - r2 = q * (r1 / q - r2 / q) := by
    rw [Int.mul_sub]
    omega
  by_cases hpos : 1 ≤ r1 / q - r2 / q
  · have hm : q * 1 ≤ q * (r1 / q - r2 / q) := int_mul_le_mul_left (by omega) hpos
    rw [Int.mul_one] at hm
    omega
  · by_cases hneg : r1 / q - r2 / q ≤ -1
    · have hm : q * (r1 / q - r2 / q) ≤ q * (-1) := int_mul_le_mul_left (by omega) hneg
      rw [Int.mul_neg, Int.mul_one] at hm
      omega
    · have hz : r1 / q - r2 / q = 0 := by omega
      rw [hz, Int.mul_zero] at hdiff
      omega

private theorem bv16_toInt_cases (x : BitVec 16) :
    (x.toNat < 32768 ∧ x.toInt = (x.toNat : Int)) ∨
    (32768 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - 65536) := by
  have h := BitVec.toInt_eq_toNat_cond x
  split at h
  · left; omega
  · right; omega

private theorem bv32_toInt_cases (x : BitVec 32) :
    (x.toNat < 2147483648 ∧ x.toInt = (x.toNat : Int)) ∨
    (2147483648 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - 4294967296) := by
  have h := BitVec.toInt_eq_toNat_cond x
  split at h
  · left; omega
  · right; omega

private theorem bv64_toInt_cases (x : BitVec 64) :
    (x.toNat < 9223372036854775808 ∧ x.toInt = (x.toNat : Int)) ∨
    (9223372036854775808 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - 18446744073709551616) := by
  have h := BitVec.toInt_eq_toNat_cond x
  split at h
  · left; omega
  · right; omega

private theorem bv16_eq_of_toInt_eq (x y : BitVec 16) (h : x.toInt = y.toInt) : x = y := by
  apply BitVec.eq_of_toNat_eq
  have hxlt := x.isLt
  have hylt := y.isLt
  have hx := bv16_toInt_cases x
  have hy := bv16_toInt_cases y
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
  omega

private theorem bv16_toNat_zeroExtend32 (x : BitVec 16) :
    (x.zeroExtend 32).toNat = x.toNat := by
  have hlt : x.toNat < 2 ^ 32 := Nat.lt_trans x.isLt (by decide)
  simp at hlt ⊢ <;> exact Nat.mod_eq_of_lt hlt

private theorem bv16_toNat_zeroExtend64 (x : BitVec 16) :
    (x.zeroExtend 64).toNat = x.toNat := by
  have hlt : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  simp at hlt ⊢ <;> exact Nat.mod_eq_of_lt hlt

private theorem bv32_toNat_zeroExtend64 (x : BitVec 32) :
    (x.zeroExtend 64).toNat = x.toNat := by
  have hlt : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  simp at hlt ⊢ <;> exact Nat.mod_eq_of_lt hlt

private theorem bv16_signExtend32_cases (x : BitVec 16) :
    (BitVec.ult x (BitVec.ofNat 16 32768) = true ∧ x.signExtend 32 = x.zeroExtend 32) ∨
    (BitVec.ult (BitVec.ofNat 16 32767) x = true ∧
      x.signExtend 32 = x.zeroExtend 32 + BitVec.ofNat 32 4294901760) := by
  bv_decide

private theorem bv16_signExtend32_toInt (x : BitVec 16) :
    (x.signExtend 32).toInt = x.toInt := by
  have hxlt := x.isLt
  have hze := bv16_toNat_zeroExtend32 x
  have hx := bv16_toInt_cases x
  have hsx := bv32_toInt_cases (x.signExtend 32)
  rcases bv16_signExtend32_cases x with ⟨hult, heq⟩ | ⟨hult, heq⟩
  · have h1 : (BitVec.ofNat 16 32768).toNat = 32768 := by decide
    simp only [BitVec.ult, decide_eq_true_eq, h1] at hult
    have hn : (x.signExtend 32).toNat = x.toNat := by rw [heq, hze]
    rcases hx with ⟨_, hx2⟩ | ⟨hx1, _⟩ <;> rcases hsx with ⟨_, hs2⟩ | ⟨hs1, _⟩ <;> omega
  · have h1 : (BitVec.ofNat 16 32767).toNat = 32767 := by decide
    simp only [BitVec.ult, decide_eq_true_eq, h1] at hult
    have hc : (BitVec.ofNat 32 4294901760).toNat = 4294901760 := by decide
    have hn : (x.signExtend 32).toNat = x.toNat + 4294901760 := by
      rw [heq, BitVec.toNat_add, hze, hc]
      exact Nat.mod_eq_of_lt (by omega)
    rcases hx with ⟨hx1, _⟩ | ⟨_, hx2⟩ <;> rcases hsx with ⟨hs1, _⟩ | ⟨_, hs2⟩ <;> omega

private theorem bv16_signExtend64_cases (x : BitVec 16) :
    (BitVec.ult x (BitVec.ofNat 16 32768) = true ∧ x.signExtend 64 = x.zeroExtend 64) ∨
    (BitVec.ult (BitVec.ofNat 16 32767) x = true ∧
      x.signExtend 64 = x.zeroExtend 64 + BitVec.ofNat 64 18446744073709486080) := by
  bv_decide

private theorem bv16_signExtend64_toInt (x : BitVec 16) :
    (x.signExtend 64).toInt = x.toInt := by
  have hxlt := x.isLt
  have hze := bv16_toNat_zeroExtend64 x
  have hx := bv16_toInt_cases x
  have hsx := bv64_toInt_cases (x.signExtend 64)
  rcases bv16_signExtend64_cases x with ⟨hult, heq⟩ | ⟨hult, heq⟩
  · have h1 : (BitVec.ofNat 16 32768).toNat = 32768 := by decide
    simp only [BitVec.ult, decide_eq_true_eq, h1] at hult
    have hn : (x.signExtend 64).toNat = x.toNat := by rw [heq, hze]
    rcases hx with ⟨_, hx2⟩ | ⟨hx1, _⟩ <;> rcases hsx with ⟨_, hs2⟩ | ⟨hs1, _⟩ <;> omega
  · have h1 : (BitVec.ofNat 16 32767).toNat = 32767 := by decide
    simp only [BitVec.ult, decide_eq_true_eq, h1] at hult
    have hc : (BitVec.ofNat 64 18446744073709486080).toNat = 18446744073709486080 := by decide
    have hn : (x.signExtend 64).toNat = x.toNat + 18446744073709486080 := by
      rw [heq, BitVec.toNat_add, hze, hc]
      exact Nat.mod_eq_of_lt (by omega)
    rcases hx with ⟨hx1, _⟩ | ⟨_, hx2⟩ <;> rcases hsx with ⟨hs1, _⟩ | ⟨_, hs2⟩ <;> omega

private theorem bv32_signExtend64_cases (x : BitVec 32) :
    (BitVec.ult x (BitVec.ofNat 32 2147483648) = true ∧ x.signExtend 64 = x.zeroExtend 64) ∨
    (BitVec.ult (BitVec.ofNat 32 2147483647) x = true ∧
      x.signExtend 64 = x.zeroExtend 64 + BitVec.ofNat 64 18446744069414584320) := by
  bv_decide

private theorem bv32_signExtend64_toInt (x : BitVec 32) :
    (x.signExtend 64).toInt = x.toInt := by
  have hxlt := x.isLt
  have hze := bv32_toNat_zeroExtend64 x
  have hx := bv32_toInt_cases x
  have hsx := bv64_toInt_cases (x.signExtend 64)
  rcases bv32_signExtend64_cases x with ⟨hult, heq⟩ | ⟨hult, heq⟩
  · have h1 : (BitVec.ofNat 32 2147483648).toNat = 2147483648 := by decide
    simp only [BitVec.ult, decide_eq_true_eq, h1] at hult
    have hn : (x.signExtend 64).toNat = x.toNat := by rw [heq, hze]
    rcases hx with ⟨_, hx2⟩ | ⟨hx1, _⟩ <;> rcases hsx with ⟨_, hs2⟩ | ⟨hs1, _⟩ <;> omega
  · have h1 : (BitVec.ofNat 32 2147483647).toNat = 2147483647 := by decide
    simp only [BitVec.ult, decide_eq_true_eq, h1] at hult
    have hc : (BitVec.ofNat 64 18446744069414584320).toNat = 18446744069414584320 := by decide
    have hn : (x.signExtend 64).toNat = x.toNat + 18446744069414584320 := by
      rw [heq, BitVec.toNat_add, hze, hc]
      exact Nat.mod_eq_of_lt (by omega)
    rcases hx with ⟨hx1, _⟩ | ⟨_, hx2⟩ <;> rcases hsx with ⟨hs1, _⟩ | ⟨_, hs2⟩ <;> omega

private theorem bv32_sub_toInt (x y : BitVec 32)
    (hlo : (-2147483648 : Int) ≤ x.toInt - y.toInt)
    (hhi : x.toInt - y.toInt < (2147483648 : Int)) :
    (x - y).toInt = x.toInt - y.toInt := by
  have hxlt := x.isLt
  have hylt := y.isLt
  have hx := bv32_toInt_cases x
  have hy := bv32_toInt_cases y
  have hxy := bv32_toInt_cases (x - y)
  rw [BitVec.toNat_sub] at hxy
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
  rcases hxy with ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩ <;>
  omega

private theorem bv32_mul_const_toInt (x : BitVec 32) (c : Nat)
    (hc : (BitVec.ofNat 32 c).toNat = c)
    (hlo : (-2147483648 : Int) ≤ x.toInt * (c : Int))
    (hhi : x.toInt * (c : Int) < 2147483648) :
    (x * BitVec.ofNat 32 c).toInt = x.toInt * (c : Int) := by
  have hpow32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hxlt : x.toNat < 4294967296 := by
    have h := x.isLt
    rw [hpow32] at h
    exact h
  have hmul : (x * BitVec.ofNat 32 c).toNat = (x.toNat * c) % 4294967296 := by
    rw [BitVec.toNat_mul, hc, hpow32]
  have hxc := bv32_toInt_cases (x * BitVec.ofNat 32 c)
  rcases bv32_toInt_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have hnm : (x.toNat : Int) * (c : Int) = ((x.toNat * c : Nat) : Int) := rfl
    rw [hx2, hnm] at hhi ⊢
    have hlt : x.toNat * c < 2147483648 := by omega
    have hmod : (x.toNat * c) % 4294967296 = x.toNat * c :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmul, hmod] at hxc
    clear hmul
    rcases hxc with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  · let a : Nat := 4294967296 - x.toNat
    have hxaN : x.toNat + a = 4294967296 := by omega
    have hxaI : x.toInt = -(a : Int) := by omega
    have hnm : (a : Int) * (c : Int) = ((a * c : Nat) : Int) := rfl
    have hprodI : x.toInt * (c : Int) = -((a * c : Nat) : Int) := by
      rw [hxaI, Int.neg_mul, hnm]
    rw [hprodI] at hlo ⊢
    have hac_le : a * c ≤ 2147483648 := by omega
    have hsum : x.toNat * c + a * c = 4294967296 * c := by
      rw [← Nat.add_mul, hxaN]
    by_cases hac0 : a * c = 0
    · rw [hac0, Nat.add_zero] at hsum
      have hmod : (x.toNat * c) % 4294967296 = 0 := by
        rw [hsum, ← Nat.zero_add (4294967296 * c), Nat.add_mul_mod_self_left]
      rw [hmul, hmod] at hxc
      clear hmul hsum
      rw [hac0]
      rcases hxc with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    · have hc1 : 1 ≤ c := by
        by_cases hc0 : c = 0
        · rw [hc0, Nat.mul_zero] at hac0
          exact False.elim (hac0 rfl)
        · omega
      let r : Nat := 4294967296 - a * c
      have hstep : 4294967296 * c = 4294967296 * (c - 1) + 4294967296 := by
        have hcm : (c - 1) + 1 = c := by omega
        have hms : 4294967296 * ((c - 1) + 1) = 4294967296 * (c - 1) + 4294967296 :=
          Nat.mul_succ 4294967296 (c - 1)
        rw [hcm] at hms
        exact hms
      rw [hstep] at hsum
      have hdecomp : x.toNat * c = r + 4294967296 * (c - 1) := by omega
      have hmod : (x.toNat * c) % 4294967296 = r := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmul, hmod] at hxc
      clear hmul hsum hstep hdecomp
      rcases hxc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega

private theorem bv64_add_toInt (x y : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt + y.toInt)
    (hhi : x.toInt + y.toInt < (9223372036854775808 : Int)) :
    (x + y).toInt = x.toInt + y.toInt := by
  have hxlt := x.isLt
  have hylt := y.isLt
  have hx := bv64_toInt_cases x
  have hy := bv64_toInt_cases y
  have hxy := bv64_toInt_cases (x + y)
  rw [BitVec.toNat_add] at hxy
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
  rcases hxy with ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩ <;>
  omega

private theorem bv64_sub_toInt (x y : BitVec 64)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt - y.toInt)
    (hhi : x.toInt - y.toInt < (9223372036854775808 : Int)) :
    (x - y).toInt = x.toInt - y.toInt := by
  have hxlt := x.isLt
  have hylt := y.isLt
  have hx := bv64_toInt_cases x
  have hy := bv64_toInt_cases y
  have hxy := bv64_toInt_cases (x - y)
  rw [BitVec.toNat_sub] at hxy
  rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
  rcases hxy with ⟨hxy1, hxy2⟩ | ⟨hxy1, hxy2⟩ <;>
  omega

private theorem bv64_mul_const_toInt (x : BitVec 64) (c : Nat)
    (hc : (BitVec.ofNat 64 c).toNat = c)
    (hlo : (-9223372036854775808 : Int) ≤ x.toInt * (c : Int))
    (hhi : x.toInt * (c : Int) < 9223372036854775808) :
    (x * BitVec.ofNat 64 c).toInt = x.toInt * (c : Int) := by
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hxlt : x.toNat < 18446744073709551616 := by
    have h := x.isLt
    rw [hpow64] at h
    exact h
  have hmul : (x * BitVec.ofNat 64 c).toNat = (x.toNat * c) % 18446744073709551616 := by
    rw [BitVec.toNat_mul, hc, hpow64]
  have hxc := bv64_toInt_cases (x * BitVec.ofNat 64 c)
  rcases bv64_toInt_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have hnm : (x.toNat : Int) * (c : Int) = ((x.toNat * c : Nat) : Int) := rfl
    rw [hx2, hnm] at hhi ⊢
    have hlt : x.toNat * c < 9223372036854775808 := by omega
    have hmod : (x.toNat * c) % 18446744073709551616 = x.toNat * c :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmul, hmod] at hxc
    clear hmul
    rcases hxc with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  · let a : Nat := 18446744073709551616 - x.toNat
    have hxaN : x.toNat + a = 18446744073709551616 := by omega
    have hxaI : x.toInt = -(a : Int) := by omega
    have hnm : (a : Int) * (c : Int) = ((a * c : Nat) : Int) := rfl
    have hprodI : x.toInt * (c : Int) = -((a * c : Nat) : Int) := by
      rw [hxaI, Int.neg_mul, hnm]
    rw [hprodI] at hlo ⊢
    have hac_le : a * c ≤ 9223372036854775808 := by omega
    have hsum : x.toNat * c + a * c = 18446744073709551616 * c := by
      rw [← Nat.add_mul, hxaN]
    by_cases hac0 : a * c = 0
    · rw [hac0, Nat.add_zero] at hsum
      have hmod : (x.toNat * c) % 18446744073709551616 = 0 := by
        rw [hsum, ← Nat.zero_add (18446744073709551616 * c), Nat.add_mul_mod_self_left]
      rw [hmul, hmod] at hxc
      clear hmul hsum
      rw [hac0]
      rcases hxc with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    · have hc1 : 1 ≤ c := by
        by_cases hc0 : c = 0
        · rw [hc0, Nat.mul_zero] at hac0
          exact False.elim (hac0 rfl)
        · omega
      let r : Nat := 18446744073709551616 - a * c
      have hstep : 18446744073709551616 * c =
          18446744073709551616 * (c - 1) + 18446744073709551616 := by
        have hcm : (c - 1) + 1 = c := by omega
        have hms : 18446744073709551616 * ((c - 1) + 1) =
            18446744073709551616 * (c - 1) + 18446744073709551616 :=
          Nat.mul_succ 18446744073709551616 (c - 1)
        rw [hcm] at hms
        exact hms
      rw [hstep] at hsum
      have hdecomp : x.toNat * c = r + 18446744073709551616 * (c - 1) := by omega
      have hmod : (x.toNat * c) % 18446744073709551616 = r := by
        rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmul, hmod] at hxc
      clear hmul hsum hstep hdecomp
      rcases hxc with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega

private theorem bv32_sshiftRight26_bounds (x : BitVec 32) :
    BitVec.sle (BitVec.ofInt 32 (-32)) (x.sshiftRight 26) = true ∧
    BitVec.sle (x.sshiftRight 26) (BitVec.ofNat 32 31) = true := by
  bv_decide

private theorem bv32_sshiftRight23_bounds (x : BitVec 32) :
    BitVec.sle (BitVec.ofInt 32 (-256)) (x.sshiftRight 23) = true ∧
    BitVec.sle (x.sshiftRight 23) (BitVec.ofNat 32 255) = true := by
  bv_decide

private theorem bv64_sshiftRight40_bounds (x : BitVec 64) :
    BitVec.sle (BitVec.ofInt 64 (-8388608)) (x.sshiftRight 40) = true ∧
    BitVec.sle (x.sshiftRight 40) (BitVec.ofNat 64 8388607) = true := by
  bv_decide

-- =============================================================================
-- 1. ML-KEM Representation Independence (mod 3329 canonicalization)
-- =============================================================================

private theorem mlkemCanonicalize_mod_and_bound (a : BitVec 16) :
    (Spec.mlkemCanonicalize a).toNat < 3329 ∧
    ((Spec.mlkemCanonicalize a).toNat : Int) % 3329 = a.toInt % 3329 := by
  have hc := Spec.mlkemCanonicalize_correct a
  dsimp only at hc
  let r := Spec.mlkemCanonicalize a
  let r32 := r.zeroExtend 32
  let a32 := a.signExtend 32
  let t := ((BitVec.ofNat 32 20159) * a32 + ((BitVec.ofNat 32 1) <<< 25)).sshiftRight 26
  have hsplit := bool_and_elim hc
  have hr_ult : BitVec.ult r (BitVec.ofNat 16 3329) = true := hsplit.1
  have h3329_16 : (BitVec.ofNat 16 3329).toNat = 3329 := by decide
  simp only [BitVec.ult, decide_eq_true_eq, h3329_16] at hr_ult
  refine ⟨hr_ult, ?_⟩
  have htB := bv32_sshiftRight26_bounds ((BitVec.ofNat 32 20159) * a32 + ((BitVec.ofNat 32 1) <<< 25))
  have htlo : (-32 : Int) ≤ t.toInt := by
    have h1 : (BitVec.ofInt 32 (-32)).toInt = -32 := by decide
    have h2 : BitVec.sle (BitVec.ofInt 32 (-32)) t = true := htB.1
    simp only [BitVec.sle, decide_eq_true_eq, h1] at h2
    exact h2
  have hthi : t.toInt ≤ 31 := by
    have h1 : (BitVec.ofNat 32 31).toInt = 31 := by decide
    have h2 : BitVec.sle t (BitVec.ofNat 32 31) = true := htB.2
    simp only [BitVec.sle, decide_eq_true_eq, h1] at h2
    exact h2
  have ha32 : a32.toInt = a.toInt := bv16_signExtend32_toInt a
  have hr32 : r32.toInt = (r.toNat : Int) := by
    have hze := bv16_toNat_zeroExtend32 r
    have hrc := bv32_toInt_cases r32
    dsimp only [r32] at hrc ⊢
    rw [hze] at hrc
    rcases hrc with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have haB : (-32768 : Int) ≤ a.toInt ∧ a.toInt ≤ 32767 := by
    have halt := a.isLt
    rcases bv16_toInt_cases a with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hsub : (a32 - r32).toInt = a.toInt - (r.toNat : Int) := by
    have hlo : (-2147483648 : Int) ≤ a32.toInt - r32.toInt := by
      rw [ha32, hr32]; clear hc hsplit hr32 ha32; omega
    have hhi : a32.toInt - r32.toInt < (2147483648 : Int) := by
      rw [ha32, hr32]; clear hc hsplit hr32 ha32; omega
    rw [bv32_sub_toInt a32 r32 hlo hhi, ha32, hr32]
  rcases bool_or_elim hsplit.2 with heq1 | heq2
  · have hbv := bv32_eq_of_beq _ _ heq1
    have hint := congrArg BitVec.toInt hbv
    change (a32 - r32).toInt = (t * BitVec.ofNat 32 3329).toInt at hint
    have hmlo : (-2147483648 : Int) ≤ t.toInt * (3329 : Int) := by
      have h1 : (3329 : Int) * (-32 : Int) ≤ (3329 : Int) * t.toInt :=
        int_mul_le_mul_left (by decide) htlo
      rw [Int.mul_comm 3329 t.toInt] at h1
      exact Int.le_trans (by decide) h1
    have hmhi : t.toInt * (3329 : Int) < (2147483648 : Int) := by
      have h1 : (3329 : Int) * t.toInt ≤ (3329 : Int) * (31 : Int) :=
        int_mul_le_mul_left (by decide) hthi
      rw [Int.mul_comm 3329 t.toInt] at h1
      exact Int.lt_of_le_of_lt h1 (by decide)
    have hmul := bv32_mul_const_toInt t 3329 (by decide) hmlo hmhi
    rw [hsub, hmul] at hint
    have hcomb : a.toInt = (r.toNat : Int) + 3329 * t.toInt := by
      rw [Int.mul_comm 3329 t.toInt]
      exact int_add_of_sub_eq hint
    rw [hcomb, Int.add_mul_emod_self_left]
  · have hbv := bv32_eq_of_beq _ _ heq2
    have hint := congrArg BitVec.toInt hbv
    change (a32 - r32).toInt = ((t - BitVec.ofNat 32 1) * BitVec.ofNat 32 3329).toInt at hint
    have h1 : (BitVec.ofNat 32 1).toInt = 1 := by decide
    have ht1 : (t - BitVec.ofNat 32 1).toInt = t.toInt - 1 := by
      have hlo : (-2147483648 : Int) ≤ t.toInt - (BitVec.ofNat 32 1).toInt := by
        rw [h1]; clear hc hsplit heq2 hbv hint; omega
      have hhi : t.toInt - (BitVec.ofNat 32 1).toInt < (2147483648 : Int) := by
        rw [h1]; clear hc hsplit heq2 hbv hint; omega
      rw [bv32_sub_toInt t (BitVec.ofNat 32 1) hlo hhi, h1]
    have hmlo : (-2147483648 : Int) ≤ (t - BitVec.ofNat 32 1).toInt * (3329 : Int) := by
      have h2 : (3329 : Int) * (-33 : Int) ≤ (3329 : Int) * (t - BitVec.ofNat 32 1).toInt :=
        int_mul_le_mul_left (by decide) (by rw [ht1]; clear hc hsplit heq2 hbv hint; omega)
      rw [Int.mul_comm 3329 (t - BitVec.ofNat 32 1).toInt] at h2
      exact Int.le_trans (by decide) h2
    have hmhi : (t - BitVec.ofNat 32 1).toInt * (3329 : Int) < (2147483648 : Int) := by
      have h2 : (3329 : Int) * (t - BitVec.ofNat 32 1).toInt ≤ (3329 : Int) * (31 : Int) :=
        int_mul_le_mul_left (by decide) (by rw [ht1]; clear hc hsplit heq2 hbv hint; omega)
      rw [Int.mul_comm 3329 (t - BitVec.ofNat 32 1).toInt] at h2
      exact Int.lt_of_le_of_lt h2 (by decide)
    have hmul := bv32_mul_const_toInt (t - BitVec.ofNat 32 1) 3329 (by decide) hmlo hmhi
    rw [hsub, hmul, ht1] at hint
    have hcomb : a.toInt = (r.toNat : Int) + 3329 * (t.toInt - 1) := by
      rw [Int.mul_comm 3329 (t.toInt - 1)]
      exact int_add_of_sub_eq hint
    rw [hcomb, Int.add_mul_emod_self_left]

theorem mlkem_canonicalize_rep_indep (x y : BitVec 16)
    (hmod : x.toInt % 3329 = y.toInt % 3329) :
    Spec.mlkemCanonicalize x = Spec.mlkemCanonicalize y := by
  have hx := mlkemCanonicalize_mod_and_bound x
  have hy := mlkemCanonicalize_mod_and_bound y
  have hreq : ((Spec.mlkemCanonicalize x).toNat : Int) = ((Spec.mlkemCanonicalize y).toNat : Int) :=
    int_eq_of_mod_eq_interval 3329 0 (by decide)
      (Int.ofNat_zero_le _) (int_ofNat_lt_zero_add hx.1)
      (Int.ofNat_zero_le _) (int_ofNat_lt_zero_add hy.1)
      (by rw [hx.2, hy.2, hmod])
  exact BitVec.eq_of_toNat_eq (nat_eq_of_int_ofNat_eq hreq)

#print axioms mlkem_canonicalize_rep_indep

-- =============================================================================
-- 2. ML-KEM NTT / INTT / BaseMul vector Representation Independence
-- =============================================================================

theorem mlkem_ntt_intt_basemul_rep_indep (f g : Fin 256 → BitVec 16)
    (hmod : ∀ i : Fin 256, (f i).toInt % Spec.MLKEM.qInt = (g i).toInt % Spec.MLKEM.qInt) :
    ∀ i : Fin 256, Spec.mlkemCanonicalize (f i) = Spec.mlkemCanonicalize (g i) := by
  intro i
  exact mlkem_canonicalize_rep_indep (f i) (g i) (hmod i)

#print axioms mlkem_ntt_intt_basemul_rep_indep

-- =============================================================================
-- 3. ML-DSA Representation Independence (mod 8380417 freeze)
-- =============================================================================

private theorem mldsaFreeze_mod_and_bound (a : BitVec 32)
    (ha : a.toInt ≤ 2143289343) :
    (Spec.mldsaFreeze a).toNat < 8380417 ∧
    ((Spec.mldsaFreeze a).toNat : Int) % 8380417 = a.toInt % 8380417 := by
  have hhi : BitVec.sle a (BitVec.ofNat 32 2143289343) = true := by
    have hc : (BitVec.ofNat 32 2143289343).toInt = 2143289343 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, hc]
    exact ha
  have hc := Spec.mldsaFreeze_correct a hhi
  dsimp only at hc
  let r := Spec.mldsaFreeze a
  let r64 := r.zeroExtend 64
  let a64 := a.signExtend 64
  let t := (a + ((BitVec.ofNat 32 1) <<< 22)).sshiftRight 23
  let t64 := t.signExtend 64
  have hsplit := bool_and_elim hc
  have hr_ult : BitVec.ult r (BitVec.ofNat 32 8380417) = true := hsplit.1
  have hq32 : (BitVec.ofNat 32 8380417).toNat = 8380417 := by decide
  simp only [BitVec.ult, decide_eq_true_eq, hq32] at hr_ult
  refine ⟨hr_ult, ?_⟩
  have htB := bv32_sshiftRight23_bounds (a + ((BitVec.ofNat 32 1) <<< 22))
  have htlo : (-256 : Int) ≤ t.toInt := by
    have h1 : (BitVec.ofInt 32 (-256)).toInt = -256 := by decide
    have h2 : BitVec.sle (BitVec.ofInt 32 (-256)) t = true := htB.1
    simp only [BitVec.sle, decide_eq_true_eq, h1] at h2
    exact h2
  have hthi : t.toInt ≤ 255 := by
    have h1 : (BitVec.ofNat 32 255).toInt = 255 := by decide
    have h2 : BitVec.sle t (BitVec.ofNat 32 255) = true := htB.2
    simp only [BitVec.sle, decide_eq_true_eq, h1] at h2
    exact h2
  have ht64 : t64.toInt = t.toInt := bv32_signExtend64_toInt t
  have ha64 : a64.toInt = a.toInt := bv32_signExtend64_toInt a
  have hr64 : r64.toInt = (r.toNat : Int) := by
    have hze := bv32_toNat_zeroExtend64 r
    have hrc := bv64_toInt_cases r64
    dsimp only [r64] at hrc ⊢
    rw [hze] at hrc
    rcases hrc with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have haB : (-2147483648 : Int) ≤ a.toInt ∧ a.toInt ≤ 2147483647 := by
    have halt := a.isLt
    rcases bv32_toInt_cases a with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hsub : (a64 - r64).toInt = a.toInt - (r.toNat : Int) := by
    have hlo : (-9223372036854775808 : Int) ≤ a64.toInt - r64.toInt := by
      rw [ha64, hr64]; clear hhi hc hsplit hr64 ha64 ht64; omega
    have hhi2 : a64.toInt - r64.toInt < (9223372036854775808 : Int) := by
      rw [ha64, hr64]; clear hhi hc hsplit hr64 ha64 ht64; omega
    rw [bv64_sub_toInt a64 r64 hlo hhi2, ha64, hr64]
  rcases bool_or_elim hsplit.2 with heq1 | heq2
  · have hbv := bv64_eq_of_beq _ _ heq1
    have hint := congrArg BitVec.toInt hbv
    change (a64 - r64).toInt = (t64 * BitVec.ofNat 64 8380417).toInt at hint
    have hmlo : (-9223372036854775808 : Int) ≤ t64.toInt * (8380417 : Int) := by
      have h1 : (8380417 : Int) * (-256 : Int) ≤ (8380417 : Int) * t64.toInt :=
        int_mul_le_mul_left (by decide) (by rw [ht64]; exact htlo)
      rw [Int.mul_comm 8380417 t64.toInt] at h1
      exact Int.le_trans (by decide) h1
    have hmhi : t64.toInt * (8380417 : Int) < (9223372036854775808 : Int) := by
      have h1 : (8380417 : Int) * t64.toInt ≤ (8380417 : Int) * (255 : Int) :=
        int_mul_le_mul_left (by decide) (by rw [ht64]; exact hthi)
      rw [Int.mul_comm 8380417 t64.toInt] at h1
      exact Int.lt_of_le_of_lt h1 (by decide)
    have hmul := bv64_mul_const_toInt t64 8380417 (by decide) hmlo hmhi
    clear hmlo hmhi
    rw [hsub, hmul, ht64] at hint
    have hcomb : a.toInt = (r.toNat : Int) + 8380417 * t.toInt := by
      rw [Int.mul_comm 8380417 t.toInt]
      exact int_add_of_sub_eq hint
    rw [hcomb, Int.add_mul_emod_self_left]
  · have hbv := bv64_eq_of_beq _ _ heq2
    have hint := congrArg BitVec.toInt hbv
    change (a64 - r64).toInt = ((t64 - BitVec.ofNat 64 1) * BitVec.ofNat 64 8380417).toInt at hint
    have h1 : (BitVec.ofNat 64 1).toInt = 1 := by decide
    have ht1 : (t64 - BitVec.ofNat 64 1).toInt = t.toInt - 1 := by
      have hlo : (-9223372036854775808 : Int) ≤ t64.toInt - (BitVec.ofNat 64 1).toInt := by
        rw [ht64, h1]; clear hhi hc hsplit heq2 hbv hint; omega
      have hhi2 : t64.toInt - (BitVec.ofNat 64 1).toInt < (9223372036854775808 : Int) := by
        rw [ht64, h1]; clear hhi hc hsplit heq2 hbv hint; omega
      rw [bv64_sub_toInt t64 (BitVec.ofNat 64 1) hlo hhi2, ht64, h1]
    have hmlo : (-9223372036854775808 : Int) ≤ (t64 - BitVec.ofNat 64 1).toInt * (8380417 : Int) := by
      have h2 : (8380417 : Int) * (-257 : Int) ≤ (8380417 : Int) * (t64 - BitVec.ofNat 64 1).toInt :=
        int_mul_le_mul_left (by decide) (by rw [ht1]; clear hhi hc hsplit heq2 hbv hint; omega)
      rw [Int.mul_comm 8380417 (t64 - BitVec.ofNat 64 1).toInt] at h2
      exact Int.le_trans (by decide) h2
    have hmhi : (t64 - BitVec.ofNat 64 1).toInt * (8380417 : Int) < (9223372036854775808 : Int) := by
      have h2 : (8380417 : Int) * (t64 - BitVec.ofNat 64 1).toInt ≤ (8380417 : Int) * (255 : Int) :=
        int_mul_le_mul_left (by decide) (by rw [ht1]; clear hhi hc hsplit heq2 hbv hint; omega)
      rw [Int.mul_comm 8380417 (t64 - BitVec.ofNat 64 1).toInt] at h2
      exact Int.lt_of_le_of_lt h2 (by decide)
    have hmul := bv64_mul_const_toInt (t64 - BitVec.ofNat 64 1) 8380417 (by decide) hmlo hmhi
    clear hmlo hmhi
    rw [hsub, hmul, ht1] at hint
    have hcomb : a.toInt = (r.toNat : Int) + 8380417 * (t.toInt - 1) := by
      rw [Int.mul_comm 8380417 (t.toInt - 1)]
      exact int_add_of_sub_eq hint
    rw [hcomb, Int.add_mul_emod_self_left]

theorem mldsa_freeze_rep_indep (x y : BitVec 32)
    (hx : x.toInt ≤ 2143289343)
    (hy : y.toInt ≤ 2143289343)
    (hmod : x.toInt % 8380417 = y.toInt % 8380417) :
    Spec.mldsaFreeze x = Spec.mldsaFreeze y := by
  have hrx := mldsaFreeze_mod_and_bound x hx
  have hry := mldsaFreeze_mod_and_bound y hy
  have hreq : ((Spec.mldsaFreeze x).toNat : Int) = ((Spec.mldsaFreeze y).toNat : Int) :=
    int_eq_of_mod_eq_interval 8380417 0 (by decide)
      (Int.ofNat_zero_le _) (int_ofNat_lt_zero_add hrx.1)
      (Int.ofNat_zero_le _) (int_ofNat_lt_zero_add hry.1)
      (by rw [hrx.2, hry.2, hmod])
  exact BitVec.eq_of_toNat_eq (nat_eq_of_int_ofNat_eq hreq)

#print axioms mldsa_freeze_rep_indep

-- =============================================================================
-- 4. ML-DSA NTT / INTT / PointwiseMont vector Representation Independence
-- =============================================================================

theorem mldsa_ntt_intt_pointwise_rep_indep (f g : Fin 256 → BitVec 32)
    (hf : ∀ i : Fin 256, (f i).toInt ≤ 2143289343)
    (hg : ∀ i : Fin 256, (g i).toInt ≤ 2143289343)
    (hmod : ∀ i : Fin 256, (f i).toInt % Spec.MLDSA.qInt = (g i).toInt % Spec.MLDSA.qInt) :
    ∀ i : Fin 256, Spec.mldsaFreeze (f i) = Spec.mldsaFreeze (g i) := by
  intro i
  exact mldsa_freeze_rep_indep (f i) (g i) (hf i) (hg i) (hmod i)

#print axioms mldsa_ntt_intt_pointwise_rep_indep

-- =============================================================================
-- 5. X448 Goldilocks Field Mul / Sqr Representation Independence (mod x448P)
-- =============================================================================

private theorem x448P_pos : (0 : Int) < Spec.X448.x448P := by
  have hb : (2 : Int) ≤ Spec.X448.x448Base56 := int_pow2_ge2 55
  have h1 : (2 : Int) ≤ Spec.X448.x448Base56 * Spec.X448.x448Base56 := int_mul_ge2 hb hb
  have h2 : (2 : Int) ≤ Spec.X448.x448Base56 * Spec.X448.x448Base56 * Spec.X448.x448Base56 :=
    int_mul_ge2 h1 hb
  have hphi : (2 : Int) ≤ Spec.X448.x448Phi := int_mul_ge2 h2 hb
  exact int_quad_pos hphi

theorem x448_mul_sqr_rep_indep (a1 b1 a2 b2 u v : Fin 8 → Int)
    (ha : Spec.X448.evalFe8 a1 % Spec.X448.x448P = Spec.X448.evalFe8 a2 % Spec.X448.x448P)
    (hb : Spec.X448.evalFe8 b1 % Spec.X448.x448P = Spec.X448.evalFe8 b2 % Spec.X448.x448P)
    (hu : Spec.X448.evalFe8 u % Spec.X448.x448P =
      (Spec.X448.evalFe8 a1 * Spec.X448.evalFe8 b1) % Spec.X448.x448P)
    (hv : Spec.X448.evalFe8 v % Spec.X448.x448P =
      (Spec.X448.evalFe8 a2 * Spec.X448.evalFe8 b2) % Spec.X448.x448P) :
    Spec.X448.evalFe8 u % Spec.X448.x448P = Spec.X448.evalFe8 v % Spec.X448.x448P ∧
      0 ≤ Spec.X448.evalFe8 u % Spec.X448.x448P ∧
      Spec.X448.evalFe8 u % Spec.X448.x448P < Spec.X448.x448P := by
  have heq : Spec.X448.evalFe8 u % Spec.X448.x448P = Spec.X448.evalFe8 v % Spec.X448.x448P := by
    rw [hu, hv, Int.mul_emod (Spec.X448.evalFe8 a1), Int.mul_emod (Spec.X448.evalFe8 a2), ha, hb]
  have hpos := x448P_pos
  refine ⟨heq, Int.emod_nonneg _ (int_ne_zero_of_pos hpos), Int.emod_lt_of_pos _ hpos⟩

#print axioms x448_mul_sqr_rep_indep

theorem x448_canonical_unique (u v : Fin 8 → Int)
    (hulo : 0 ≤ Spec.X448.evalFe8 u) (huhi : Spec.X448.evalFe8 u < Spec.X448.x448P)
    (hvlo : 0 ≤ Spec.X448.evalFe8 v) (hvhi : Spec.X448.evalFe8 v < Spec.X448.x448P)
    (hmod : Spec.X448.evalFe8 u % Spec.X448.x448P = Spec.X448.evalFe8 v % Spec.X448.x448P) :
    Spec.X448.evalFe8 u = Spec.X448.evalFe8 v := by
  exact int_eq_of_mod_eq_interval Spec.X448.x448P 0 x448P_pos
    hulo (by rw [Int.zero_add]; exact huhi) hvlo (by rw [Int.zero_add]; exact hvhi) hmod

#print axioms x448_canonical_unique

-- =============================================================================
-- 6. SNTRUP PolyMulAcc16 / FqReduce64 / FqFreeze Representation Independence
-- =============================================================================

theorem sntrup_fq_reduce64_4591_rep_indep (x y : BitVec 64)
    (hxlo : (-38000000000 : Int) ≤ x.toInt) (hxhi : x.toInt ≤ 38000000000)
    (hylo : (-38000000000 : Int) ≤ y.toInt) (hyhi : y.toInt ≤ 38000000000)
    (hmod : x.toInt % (Spec.SNTRUPNTT.fq4591Q : Int) = y.toInt % (Spec.SNTRUPNTT.fq4591Q : Int)) :
    Spec.SNTRUPNTT.sntrupFqReduce64_4591 x = Spec.SNTRUPNTT.sntrupFqReduce64_4591 y := by
  have hclo : (BitVec.ofInt 64 (-38000000000)).toInt = -38000000000 := by decide
  have hchi : (BitVec.ofNat 64 38000000000).toInt = 38000000000 := by decide
  have hx := Spec.SNTRUPNTT.sntrupFqReduce64_4591_spec x
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hxlo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hxhi)
  have hy := Spec.SNTRUPNTT.sntrupFqReduce64_4591_spec y
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hylo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hyhi)
  dsimp only at hx hy
  have hlo16 : (BitVec.ofInt 16 (-2295)).toInt = -2295 := by decide
  have hhi16 : (BitVec.ofNat 16 2295).toInt = 2295 := by decide
  have hx1 := hx.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hx1
  have hx2 := hx.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hx2
  have hy1 := hy.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hy1
  have hy2 := hy.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hy2
  have heqI : (Spec.SNTRUPNTT.sntrupFqReduce64_4591 x).toInt =
      (Spec.SNTRUPNTT.sntrupFqReduce64_4591 y).toInt :=
    int_eq_of_mod_eq_interval (Spec.SNTRUPNTT.fq4591Q : Int) (-2295) (by decide)
      hx1 (Int.lt_of_le_of_lt hx2 (by decide))
      hy1 (Int.lt_of_le_of_lt hy2 (by decide))
      (by rw [hx.2.2.2, hy.2.2.2, hmod])
  exact bv16_eq_of_toInt_eq _ _ heqI

#print axioms sntrup_fq_reduce64_4591_rep_indep

theorem sntrup_fq_reduce64_7177_rep_indep (x y : BitVec 64)
    (hxlo : (-55000000000 : Int) ≤ x.toInt) (hxhi : x.toInt ≤ 55000000000)
    (hylo : (-55000000000 : Int) ≤ y.toInt) (hyhi : y.toInt ≤ 55000000000)
    (hmod : x.toInt % (Spec.SNTRUPNTT.fq7177Q : Int) = y.toInt % (Spec.SNTRUPNTT.fq7177Q : Int)) :
    Spec.SNTRUPNTT.sntrupFqReduce64_7177 x = Spec.SNTRUPNTT.sntrupFqReduce64_7177 y := by
  have hclo : (BitVec.ofInt 64 (-55000000000)).toInt = -55000000000 := by decide
  have hchi : (BitVec.ofNat 64 55000000000).toInt = 55000000000 := by decide
  have hx := Spec.SNTRUPNTT.sntrupFqReduce64_7177_spec x
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hxlo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hxhi)
  have hy := Spec.SNTRUPNTT.sntrupFqReduce64_7177_spec y
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hylo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hyhi)
  dsimp only at hx hy
  have hlo16 : (BitVec.ofInt 16 (-3588)).toInt = -3588 := by decide
  have hhi16 : (BitVec.ofNat 16 3588).toInt = 3588 := by decide
  have hx1 := hx.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hx1
  have hx2 := hx.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hx2
  have hy1 := hy.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hy1
  have hy2 := hy.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hy2
  have heqI : (Spec.SNTRUPNTT.sntrupFqReduce64_7177 x).toInt =
      (Spec.SNTRUPNTT.sntrupFqReduce64_7177 y).toInt :=
    int_eq_of_mod_eq_interval (Spec.SNTRUPNTT.fq7177Q : Int) (-3588) (by decide)
      hx1 (Int.lt_of_le_of_lt hx2 (by decide))
      hy1 (Int.lt_of_le_of_lt hy2 (by decide))
      (by rw [hx.2.2.2, hy.2.2.2, hmod])
  exact bv16_eq_of_toInt_eq _ _ heqI

#print axioms sntrup_fq_reduce64_7177_rep_indep

theorem sntrup_fq_reduce64_7879_rep_indep (x y : BitVec 64)
    (hxlo : (-60000000000 : Int) ≤ x.toInt) (hxhi : x.toInt ≤ 60000000000)
    (hylo : (-60000000000 : Int) ≤ y.toInt) (hyhi : y.toInt ≤ 60000000000)
    (hmod : x.toInt % (Spec.SNTRUPNTT.fq7879Q : Int) = y.toInt % (Spec.SNTRUPNTT.fq7879Q : Int)) :
    Spec.SNTRUPNTT.sntrupFqReduce64_7879 x = Spec.SNTRUPNTT.sntrupFqReduce64_7879 y := by
  have hclo : (BitVec.ofInt 64 (-60000000000)).toInt = -60000000000 := by decide
  have hchi : (BitVec.ofNat 64 60000000000).toInt = 60000000000 := by decide
  have hx := Spec.SNTRUPNTT.sntrupFqReduce64_7879_spec x
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hxlo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hxhi)
  have hy := Spec.SNTRUPNTT.sntrupFqReduce64_7879_spec y
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hylo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hyhi)
  dsimp only at hx hy
  have hlo16 : (BitVec.ofInt 16 (-3939)).toInt = -3939 := by decide
  have hhi16 : (BitVec.ofNat 16 3939).toInt = 3939 := by decide
  have hx1 := hx.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hx1
  have hx2 := hx.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hx2
  have hy1 := hy.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hy1
  have hy2 := hy.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hy2
  have heqI : (Spec.SNTRUPNTT.sntrupFqReduce64_7879 x).toInt =
      (Spec.SNTRUPNTT.sntrupFqReduce64_7879 y).toInt :=
    int_eq_of_mod_eq_interval (Spec.SNTRUPNTT.fq7879Q : Int) (-3939) (by decide)
      hx1 (Int.lt_of_le_of_lt hx2 (by decide))
      hy1 (Int.lt_of_le_of_lt hy2 (by decide))
      (by rw [hx.2.2.2, hy.2.2.2, hmod])
  exact bv16_eq_of_toInt_eq _ _ heqI

#print axioms sntrup_fq_reduce64_7879_rep_indep

private theorem fqFreeze_mod_of_eq (q mult : Nat) (a : BitVec 32) (r : BitVec 16)
    (hq : (BitVec.ofNat 64 q).toNat = q)
    (hqB : (q : Int) ≤ 8192)
    (hrlo : (-8192 : Int) ≤ r.toInt) (hrhi : r.toInt ≤ 8192)
    (heq : BitVec.sshiftRight (a.signExtend 64 * BitVec.ofNat 64 mult + BitVec.ofNat 64 549755813888) 40 *
      BitVec.ofNat 64 q + r.signExtend 64 = a.signExtend 64) :
    r.toInt % (q : Int) = a.toInt % (q : Int) := by
  let qhat := BitVec.sshiftRight (a.signExtend 64 * BitVec.ofNat 64 mult + BitVec.ofNat 64 549755813888) 40
  have hqhatB := bv64_sshiftRight40_bounds (a.signExtend 64 * BitVec.ofNat 64 mult + BitVec.ofNat 64 549755813888)
  have hqhlo : (-8388608 : Int) ≤ qhat.toInt := by
    have h1 : (BitVec.ofInt 64 (-8388608)).toInt = -8388608 := by decide
    have h2 : BitVec.sle (BitVec.ofInt 64 (-8388608)) qhat = true := hqhatB.1
    simp only [BitVec.sle, decide_eq_true_eq, h1] at h2
    exact h2
  have hqhhi : qhat.toInt ≤ 8388607 := by
    have h1 : (BitVec.ofNat 64 8388607).toInt = 8388607 := by decide
    have h2 : BitVec.sle qhat (BitVec.ofNat 64 8388607) = true := hqhatB.2
    simp only [BitVec.sle, decide_eq_true_eq, h1] at h2
    exact h2
  have hqNN : (0 : Int) ≤ (q : Int) := Int.ofNat_zero_le q
  have hmulLo : (-8388608 : Int) * (q : Int) ≤ qhat.toInt * (q : Int) := by
    rw [Int.mul_comm (-8388608) (q : Int), Int.mul_comm qhat.toInt (q : Int)]
    exact int_mul_le_mul_left hqNN hqhlo
  have hmulHi : qhat.toInt * (q : Int) ≤ 8388607 * (q : Int) := by
    rw [Int.mul_comm qhat.toInt (q : Int), Int.mul_comm 8388607 (q : Int)]
    exact int_mul_le_mul_left hqNN hqhhi
  have hqLoBound : (-68719476736 : Int) ≤ (-8388608 : Int) * (q : Int) := by
    have hpos := int_mul_le_mul_left (by decide : (0 : Int) ≤ 8388608) hqB
    have hneg : -(8388608 * (8192 : Int)) ≤ -(8388608 * (q : Int)) := int_neg_le_neg hpos
    rw [← Int.neg_mul] at hneg
    exact Int.le_trans (by decide) hneg
  have hqHiBound : (8388607 : Int) * (q : Int) ≤ (68719468544 : Int) :=
    Int.le_trans (int_mul_le_mul_left (by decide : (0 : Int) ≤ 8388607) hqB) (by decide)
  have hprodLo : (-68719476736 : Int) ≤ qhat.toInt * (q : Int) := Int.le_trans hqLoBound hmulLo
  have hprodHi : qhat.toInt * (q : Int) ≤ (68719468544 : Int) := Int.le_trans hmulHi hqHiBound
  clear hmulLo hmulHi hqLoBound hqHiBound
  have hmul : (qhat * BitVec.ofNat 64 q).toInt = qhat.toInt * (q : Int) :=
    bv64_mul_const_toInt qhat q hq (Int.le_trans (by decide) hprodLo) (Int.lt_of_le_of_lt hprodHi (by decide))
  have hr64 : (r.signExtend 64).toInt = r.toInt := bv16_signExtend64_toInt r
  have ha64 : (a.signExtend 64).toInt = a.toInt := bv32_signExtend64_toInt a
  have hadd : (qhat * BitVec.ofNat 64 q + r.signExtend 64).toInt =
      qhat.toInt * (q : Int) + r.toInt := by
    have hlo : (-9223372036854775808 : Int) ≤ (qhat * BitVec.ofNat 64 q).toInt + (r.signExtend 64).toInt := by
      rw [hmul, hr64]; clear heq hqhatB hmul hr64 ha64; omega
    have hhi : (qhat * BitVec.ofNat 64 q).toInt + (r.signExtend 64).toInt < (9223372036854775808 : Int) := by
      rw [hmul, hr64]; clear heq hqhatB hmul hr64 ha64; omega
    rw [bv64_add_toInt (qhat * BitVec.ofNat 64 q) (r.signExtend 64) hlo hhi, hmul, hr64]
  have hint := congrArg BitVec.toInt heq
  change (qhat * BitVec.ofNat 64 q + r.signExtend 64).toInt = (a.signExtend 64).toInt at hint
  rw [hadd, ha64] at hint
  have hcomb : a.toInt = r.toInt + (q : Int) * qhat.toInt := by
    rw [Int.mul_comm (q : Int) qhat.toInt]
    exact int_add_of_add_eq hint
  rw [hcomb, Int.add_mul_emod_self_left]

theorem sntrup_fq_freeze_4591_rep_indep (x y : BitVec 32)
    (hxlo : (-33554432 : Int) ≤ x.toInt) (hxhi : x.toInt ≤ 33554432)
    (hylo : (-33554432 : Int) ≤ y.toInt) (hyhi : y.toInt ≤ 33554432)
    (hmod : x.toInt % (Spec.Phase2.fq4591Q : Int) = y.toInt % (Spec.Phase2.fq4591Q : Int)) :
    Spec.Phase2.fqFreeze4591 x = Spec.Phase2.fqFreeze4591 y := by
  have hclo : (BitVec.ofInt 32 (-33554432)).toInt = -33554432 := by decide
  have hchi : (BitVec.ofNat 32 33554432).toInt = 33554432 := by decide
  have hx := Spec.Phase2.fqFreeze4591_spec x
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hxlo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hxhi)
  have hy := Spec.Phase2.fqFreeze4591_spec y
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hylo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hyhi)
  dsimp only at hx hy
  have hlo16 : (BitVec.ofInt 16 (-2295)).toInt = -2295 := by decide
  have hhi16 : (BitVec.ofNat 16 2295).toInt = 2295 := by decide
  have hx1 := hx.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hx1
  have hx2 := hx.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hx2
  have hy1 := hy.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hy1
  have hy2 := hy.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hy2
  have hmx := fqFreeze_mod_of_eq Spec.Phase2.fq4591Q Spec.Phase2.fq4591Mult x
    (Spec.Phase2.fqFreeze4591 x) (by decide) (by decide)
    (Int.le_trans (by decide) hx1) (Int.le_trans hx2 (by decide)) hx.2.2
  have hmy := fqFreeze_mod_of_eq Spec.Phase2.fq4591Q Spec.Phase2.fq4591Mult y
    (Spec.Phase2.fqFreeze4591 y) (by decide) (by decide)
    (Int.le_trans (by decide) hy1) (Int.le_trans hy2 (by decide)) hy.2.2
  have heqI : (Spec.Phase2.fqFreeze4591 x).toInt = (Spec.Phase2.fqFreeze4591 y).toInt :=
    int_eq_of_mod_eq_interval (Spec.Phase2.fq4591Q : Int) (-2295) (by decide)
      hx1 (Int.lt_of_le_of_lt hx2 (by decide))
      hy1 (Int.lt_of_le_of_lt hy2 (by decide))
      (by rw [hmx, hmy, hmod])
  exact bv16_eq_of_toInt_eq _ _ heqI

#print axioms sntrup_fq_freeze_4591_rep_indep

theorem sntrup_fq_freeze_7177_rep_indep (x y : BitVec 32)
    (hxlo : (-33554432 : Int) ≤ x.toInt) (hxhi : x.toInt ≤ 33554432)
    (hylo : (-33554432 : Int) ≤ y.toInt) (hyhi : y.toInt ≤ 33554432)
    (hmod : x.toInt % (Spec.Phase2.fq7177Q : Int) = y.toInt % (Spec.Phase2.fq7177Q : Int)) :
    Spec.Phase2.fqFreeze7177 x = Spec.Phase2.fqFreeze7177 y := by
  have hclo : (BitVec.ofInt 32 (-33554432)).toInt = -33554432 := by decide
  have hchi : (BitVec.ofNat 32 33554432).toInt = 33554432 := by decide
  have hx := Spec.Phase2.fqFreeze7177_spec x
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hxlo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hxhi)
  have hy := Spec.Phase2.fqFreeze7177_spec y
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hylo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hyhi)
  dsimp only at hx hy
  have hlo16 : (BitVec.ofInt 16 (-3588)).toInt = -3588 := by decide
  have hhi16 : (BitVec.ofNat 16 3588).toInt = 3588 := by decide
  have hx1 := hx.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hx1
  have hx2 := hx.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hx2
  have hy1 := hy.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hy1
  have hy2 := hy.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hy2
  have hmx := fqFreeze_mod_of_eq Spec.Phase2.fq7177Q Spec.Phase2.fq7177Mult x
    (Spec.Phase2.fqFreeze7177 x) (by decide) (by decide)
    (Int.le_trans (by decide) hx1) (Int.le_trans hx2 (by decide)) hx.2.2
  have hmy := fqFreeze_mod_of_eq Spec.Phase2.fq7177Q Spec.Phase2.fq7177Mult y
    (Spec.Phase2.fqFreeze7177 y) (by decide) (by decide)
    (Int.le_trans (by decide) hy1) (Int.le_trans hy2 (by decide)) hy.2.2
  have heqI : (Spec.Phase2.fqFreeze7177 x).toInt = (Spec.Phase2.fqFreeze7177 y).toInt :=
    int_eq_of_mod_eq_interval (Spec.Phase2.fq7177Q : Int) (-3588) (by decide)
      hx1 (Int.lt_of_le_of_lt hx2 (by decide))
      hy1 (Int.lt_of_le_of_lt hy2 (by decide))
      (by rw [hmx, hmy, hmod])
  exact bv16_eq_of_toInt_eq _ _ heqI

#print axioms sntrup_fq_freeze_7177_rep_indep

theorem sntrup_fq_freeze_7879_rep_indep (x y : BitVec 32)
    (hxlo : (-33554432 : Int) ≤ x.toInt) (hxhi : x.toInt ≤ 33554432)
    (hylo : (-33554432 : Int) ≤ y.toInt) (hyhi : y.toInt ≤ 33554432)
    (hmod : x.toInt % (Spec.Phase2.fq7879Q : Int) = y.toInt % (Spec.Phase2.fq7879Q : Int)) :
    Spec.Phase2.fqFreeze7879 x = Spec.Phase2.fqFreeze7879 y := by
  have hclo : (BitVec.ofInt 32 (-33554432)).toInt = -33554432 := by decide
  have hchi : (BitVec.ofNat 32 33554432).toInt = 33554432 := by decide
  have hx := Spec.Phase2.fqFreeze7879_spec x
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hxlo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hxhi)
  have hy := Spec.Phase2.fqFreeze7879_spec y
    (by simp only [BitVec.sle, decide_eq_true_eq, hclo]; exact hylo)
    (by simp only [BitVec.sle, decide_eq_true_eq, hchi]; exact hyhi)
  dsimp only at hx hy
  have hlo16 : (BitVec.ofInt 16 (-3939)).toInt = -3939 := by decide
  have hhi16 : (BitVec.ofNat 16 3939).toInt = 3939 := by decide
  have hx1 := hx.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hx1
  have hx2 := hx.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hx2
  have hy1 := hy.1; simp only [BitVec.sle, decide_eq_true_eq, hlo16] at hy1
  have hy2 := hy.2.1; simp only [BitVec.sle, decide_eq_true_eq, hhi16] at hy2
  have hmx := fqFreeze_mod_of_eq Spec.Phase2.fq7879Q Spec.Phase2.fq7879Mult x
    (Spec.Phase2.fqFreeze7879 x) (by decide) (by decide)
    (Int.le_trans (by decide) hx1) (Int.le_trans hx2 (by decide)) hx.2.2
  have hmy := fqFreeze_mod_of_eq Spec.Phase2.fq7879Q Spec.Phase2.fq7879Mult y
    (Spec.Phase2.fqFreeze7879 y) (by decide) (by decide)
    (Int.le_trans (by decide) hy1) (Int.le_trans hy2 (by decide)) hy.2.2
  have heqI : (Spec.Phase2.fqFreeze7879 x).toInt = (Spec.Phase2.fqFreeze7879 y).toInt :=
    int_eq_of_mod_eq_interval (Spec.Phase2.fq7879Q : Int) (-3939) (by decide)
      hx1 (Int.lt_of_le_of_lt hx2 (by decide))
      hy1 (Int.lt_of_le_of_lt hy2 (by decide))
      (by rw [hmx, hmy, hmod])
  exact bv16_eq_of_toInt_eq _ _ heqI

#print axioms sntrup_fq_freeze_7879_rep_indep

theorem sntrup_polymulacc16_4591_rep_indep (u v : Fin 16 → BitVec 32)
    (h : ∀ i : Fin 16,
      (-33554432 : Int) ≤ (u i).toInt ∧ (u i).toInt ≤ 33554432 ∧
      (-33554432 : Int) ≤ (v i).toInt ∧ (v i).toInt ≤ 33554432 ∧
      (u i).toInt % (Spec.Phase2.fq4591Q : Int) = (v i).toInt % (Spec.Phase2.fq4591Q : Int)) :
    ∀ i : Fin 16, Spec.Phase2.fqFreeze4591 (u i) = Spec.Phase2.fqFreeze4591 (v i) := by
  intro i
  have a := h i
  exact sntrup_fq_freeze_4591_rep_indep (u i) (v i) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

#print axioms sntrup_polymulacc16_4591_rep_indep

theorem sntrup_polymulacc16_7177_rep_indep (u v : Fin 16 → BitVec 32)
    (h : ∀ i : Fin 16,
      (-33554432 : Int) ≤ (u i).toInt ∧ (u i).toInt ≤ 33554432 ∧
      (-33554432 : Int) ≤ (v i).toInt ∧ (v i).toInt ≤ 33554432 ∧
      (u i).toInt % (Spec.Phase2.fq7177Q : Int) = (v i).toInt % (Spec.Phase2.fq7177Q : Int)) :
    ∀ i : Fin 16, Spec.Phase2.fqFreeze7177 (u i) = Spec.Phase2.fqFreeze7177 (v i) := by
  intro i
  have a := h i
  exact sntrup_fq_freeze_7177_rep_indep (u i) (v i) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

#print axioms sntrup_polymulacc16_7177_rep_indep

theorem sntrup_polymulacc16_7879_rep_indep (u v : Fin 16 → BitVec 32)
    (h : ∀ i : Fin 16,
      (-33554432 : Int) ≤ (u i).toInt ∧ (u i).toInt ≤ 33554432 ∧
      (-33554432 : Int) ≤ (v i).toInt ∧ (v i).toInt ≤ 33554432 ∧
      (u i).toInt % (Spec.Phase2.fq7879Q : Int) = (v i).toInt % (Spec.Phase2.fq7879Q : Int)) :
    ∀ i : Fin 16, Spec.Phase2.fqFreeze7879 (u i) = Spec.Phase2.fqFreeze7879 (v i) := by
  intro i
  have a := h i
  exact sntrup_fq_freeze_7879_rep_indep (u i) (v i) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

#print axioms sntrup_polymulacc16_7879_rep_indep

theorem sntrup_ntt_reduce64_vec16_4591_rep_indep (u v : Fin 16 → BitVec 64)
    (h : ∀ i : Fin 16,
      (-38000000000 : Int) ≤ (u i).toInt ∧ (u i).toInt ≤ 38000000000 ∧
      (-38000000000 : Int) ≤ (v i).toInt ∧ (v i).toInt ≤ 38000000000 ∧
      (u i).toInt % (Spec.SNTRUPNTT.fq4591Q : Int) = (v i).toInt % (Spec.SNTRUPNTT.fq4591Q : Int)) :
    ∀ i : Fin 16, Spec.SNTRUPNTT.sntrupFqReduce64_4591 (u i) = Spec.SNTRUPNTT.sntrupFqReduce64_4591 (v i) := by
  intro i
  have a := h i
  exact sntrup_fq_reduce64_4591_rep_indep (u i) (v i) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

#print axioms sntrup_ntt_reduce64_vec16_4591_rep_indep

theorem sntrup_ntt_reduce64_vec16_7177_rep_indep (u v : Fin 16 → BitVec 64)
    (h : ∀ i : Fin 16,
      (-55000000000 : Int) ≤ (u i).toInt ∧ (u i).toInt ≤ 55000000000 ∧
      (-55000000000 : Int) ≤ (v i).toInt ∧ (v i).toInt ≤ 55000000000 ∧
      (u i).toInt % (Spec.SNTRUPNTT.fq7177Q : Int) = (v i).toInt % (Spec.SNTRUPNTT.fq7177Q : Int)) :
    ∀ i : Fin 16, Spec.SNTRUPNTT.sntrupFqReduce64_7177 (u i) = Spec.SNTRUPNTT.sntrupFqReduce64_7177 (v i) := by
  intro i
  have a := h i
  exact sntrup_fq_reduce64_7177_rep_indep (u i) (v i) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

#print axioms sntrup_ntt_reduce64_vec16_7177_rep_indep

theorem sntrup_ntt_reduce64_vec16_7879_rep_indep (u v : Fin 16 → BitVec 64)
    (h : ∀ i : Fin 16,
      (-60000000000 : Int) ≤ (u i).toInt ∧ (u i).toInt ≤ 60000000000 ∧
      (-60000000000 : Int) ≤ (v i).toInt ∧ (v i).toInt ≤ 60000000000 ∧
      (u i).toInt % (Spec.SNTRUPNTT.fq7879Q : Int) = (v i).toInt % (Spec.SNTRUPNTT.fq7879Q : Int)) :
    ∀ i : Fin 16, Spec.SNTRUPNTT.sntrupFqReduce64_7879 (u i) = Spec.SNTRUPNTT.sntrupFqReduce64_7879 (v i) := by
  intro i
  have a := h i
  exact sntrup_fq_reduce64_7879_rep_indep (u i) (v i) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

#print axioms sntrup_ntt_reduce64_vec16_7879_rep_indep

end Spec.RepresentationIndependence
