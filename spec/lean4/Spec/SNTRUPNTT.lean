import Std.Tactic.BVDecide

namespace Spec.SNTRUPNTT

-- =============================================================================
-- 0. Shared Layer 0 arithmetic constants (single source of truth for exports)
-- =============================================================================

-- 62-bit NTT prime P = 0x3fffffee00000001 = 4611685941117976577 (2^32 | P - 1).
def nttPNat : Nat := 0x3fffffee00000001
def nttTwoPNat : Nat := 0x7fffffdc00000002
def nttFourPNat : Nat := 0xffffffb800000004
def nttHalfPNat : Nat := 0x1ffffff700000001
def nttPInvNat : Nat := 0xc000001200000001

def fq4591Q : Nat := 4591
def fq4591Mult : Nat := 239492840
def fq4591Half : Nat := 2295
def fq4591Bound : Nat := 38000000000

def fq7177Q : Nat := 7177
def fq7177Mult : Nat := 153199335
def fq7177Half : Nat := 3588
def fq7177Bound : Nat := 55000000000

def fq7879Q : Nat := 7879
def fq7879Mult : Nat := 139549642
def fq7879Half : Nat := 3939
def fq7879Bound : Nat := 60000000000

-- =============================================================================
-- 1. Private Nat / Int / BitVec bridge lemmas (core Lean 4.16.0 only)
-- =============================================================================

private theorem nat_div_lt_of_lt_mul {x y k : Nat} (h : x < y * k) : x / k < y := by
  have hdm : k * (x / k) + x % k = x := Nat.div_add_mod x k
  by_cases hlt : x / k < y
  · exact hlt
  · have hge : y ≤ x / k := by omega
    have hmul : y * k ≤ (x / k) * k := Nat.mul_le_mul hge (by omega)
    rw [Nat.mul_comm k (x / k)] at hdm
    omega

private theorem nat_mul_lt_mul_right {a b c : Nat} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h1 : (a + 1) * c ≤ b * c := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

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

private theorem int_mul_le_mul_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b + -a) * c := int_mul_nonneg (b + -a) c (by omega) hc
  rw [Int.add_mul, Int.neg_mul] at h
  omega

private theorem int_mul_le_mul_left {a b c : Int} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  rw [Int.mul_comm a b, Int.mul_comm a c]
  exact int_mul_le_mul_right hbc ha

private theorem int_mul_bounds_of_abs {x b c : Int} (hc : 0 ≤ c)
    (hlo : -b ≤ x) (hhi : x ≤ b) :
    -(b * c) ≤ x * c ∧ x * c ≤ b * c := by
  have h1 : (-b) * c ≤ x * c := int_mul_le_mul_right hlo hc
  have h2 : x * c ≤ b * c := int_mul_le_mul_right hhi hc
  rw [Int.neg_mul] at h1
  exact ⟨h1, h2⟩

private theorem int_mul_bounds_of_abs_any {x b c e : Int}
    (hc1 : -e ≤ c) (hc2 : c ≤ e) (hlo : -b ≤ x) (hhi : x ≤ b) :
    -(b * e) ≤ x * c ∧ x * c ≤ b * e := by
  have he : 0 ≤ e := by omega
  by_cases hx : 0 ≤ x
  · have h1 : x * (-e) ≤ x * c := int_mul_le_mul_left hx hc1
    have h2 : x * c ≤ x * e := int_mul_le_mul_left hx hc2
    have h3 : x * e ≤ b * e := int_mul_le_mul_right hhi he
    rw [Int.mul_neg] at h1
    omega
  · have hnx : 0 ≤ -x := by omega
    have h1 : (-x) * (-e) ≤ (-x) * c := int_mul_le_mul_left hnx hc1
    have h2 : (-x) * c ≤ (-x) * e := int_mul_le_mul_left hnx hc2
    have h3 : (-x) * e ≤ b * e := int_mul_le_mul_right (by omega) he
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1 h2 h3
    omega

private theorem int_bounds_of_mul_pos {x c lo hi : Int} (hc : 0 < c)
    (h1 : (lo - 1) * c < x * c)
    (h2 : x * c < (hi + 1) * c) :
    lo ≤ x ∧ x ≤ hi := by
  constructor
  · by_cases h : lo ≤ x
    · exact h
    · have hmul : x * c ≤ (lo - 1) * c := int_mul_le_mul_right (by omega) (by omega)
      omega
  · by_cases h : x ≤ hi
    · exact h
    · have hmul : (hi + 1) * c ≤ x * c := int_mul_le_mul_right (by omega) (by omega)
      omega

private theorem int_step_qh_bounds {vm qh r qhB B bias boundM : Int} (hB : 0 < B)
    (hvmLo : -boundM ≤ vm) (hvmHi : vm ≤ boundM)
    (hrlo : 0 ≤ r) (hrhi : r < B)
    (hdiv : vm + bias = qh * B + r)
    (hlo : (-qhB - 1) * B < -boundM + bias - (B - 1))
    (hhi : boundM + bias < (qhB + 1) * B) :
    -qhB ≤ qh ∧ qh ≤ qhB :=
  int_bounds_of_mul_pos hB (by omega) (by omega)

private theorem int_step_v_bounds {v mult r qhErr vB bias qhErrB : Int} (hmult : 0 < mult)
    (hrlo : 0 ≤ r) (hrhi : r < 2 * bias)
    (herrLo : -qhErrB ≤ qhErr) (herrHi : qhErr ≤ qhErrB)
    (heq : v * mult = r - bias + qhErr)
    (hlo : (-vB - 1) * mult < -bias - qhErrB)
    (hhi : (bias - 1) + qhErrB < (vB + 1) * mult) :
    -vB ≤ v ∧ v ≤ vB :=
  int_bounds_of_mul_pos hmult (by omega) (by omega)

private theorem int_fit_i64_of_abs_add {x b d : Int}
    (hlo : -b ≤ x) (hhi : x ≤ b) (hd : 0 ≤ d) (hfit : b + d < 9223372036854775808) :
    (-9223372036854775808 : Int) ≤ x ∧ x < 9223372036854775808 := by omega

private theorem int_fit_i64_add_bias {x b bias : Int}
    (hlo : -b ≤ x) (hhi : x ≤ b) (hbias : 0 ≤ bias) (hfit : b + bias < 9223372036854775808) :
    (-9223372036854775808 : Int) ≤ x + bias ∧ x + bias < 9223372036854775808 := by omega

private theorem int_fit_i64_sub {x y bx by_ : Int}
    (hxlo : -bx ≤ x) (hxhi : x ≤ bx) (hylo : -by_ ≤ y) (hyhi : y ≤ by_)
    (hfit : by_ + bx < 9223372036854775808) :
    (-9223372036854775808 : Int) ≤ x - y ∧ x - y < 9223372036854775808 := by omega

private theorem int_fit_i16_of_half {x h : Int}
    (hlo : -h ≤ x) (hhi : x ≤ h) (hh : h ≤ 32767) :
    (-32768 : Int) ≤ x ∧ x ≤ 32767 := by omega

private theorem int_nonneg_of_abs_bounds {x b : Int} (hlo : -b ≤ x) (hhi : x ≤ b) :
    0 ≤ b := by omega

private theorem int_barrett_mod_recombine {v v1 v2 r qh1 qh2 q : Int}
    (hv1 : v1 = v - qh1 * q) (hv2 : v2 = v1 - qh2 * q) (hr : r = v2) :
    v = r + q * (qh1 + qh2) := by
  rw [Int.mul_add, Int.mul_comm q qh1, Int.mul_comm q qh2]
  omega

private theorem bv64_toNat_zeroExtend128 (x : BitVec 64) :
    (x.zeroExtend 128).toNat = x.toNat := by
  have hlt : x.toNat < 2 ^ 128 := Nat.lt_trans x.isLt (by decide)
  simp at hlt ⊢ <;> exact Nat.mod_eq_of_lt hlt

private theorem bv128_toNat_truncate64 (x : BitVec 128) :
    (x.truncate 64).toNat = x.toNat % 2 ^ 64 := by
  simp <;> omega

private theorem bv128_toNat_hi64 (x : BitVec 128) :
    ((x >>> 64).truncate 64).toNat = x.toNat / 2 ^ 64 := by
  have hx : x.toNat < 2 ^ 64 * 2 ^ 64 := by
    have h := x.isLt
    have hp : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
    rw [hp] at h
    exact h
  have hlt : x.toNat / 2 ^ 64 < 2 ^ 64 := nat_div_lt_of_lt_mul hx
  simp [Nat.shiftRight_eq_div_pow] at hlt ⊢ <;> exact Nat.mod_eq_of_lt hlt

private theorem bv64_toInt_cases (x : BitVec 64) :
    (x.toNat < 9223372036854775808 ∧ x.toInt = (x.toNat : Int)) ∨
    (9223372036854775808 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - 18446744073709551616) := by
  have h := BitVec.toInt_eq_toNat_cond x
  split at h
  · left
    omega
  · right
    omega

private theorem bv16_toInt_cases (x : BitVec 16) :
    (x.toNat < 32768 ∧ x.toInt = (x.toNat : Int)) ∨
    (32768 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - 65536) := by
  have h := BitVec.toInt_eq_toNat_cond x
  split at h
  · left
    omega
  · right
    omega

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

private theorem bv64_shl40_eq_mul (q : BitVec 64) :
    q <<< 40 = q * BitVec.ofNat 64 1099511627776 := by
  apply BitVec.eq_of_toNat_eq
  have hc : (BitVec.ofNat 64 1099511627776).toNat = 1099511627776 := by decide
  have hp : (2 : Nat) ^ 40 = 1099511627776 := by decide
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, hc, Nat.shiftLeft_eq, hp]

private theorem bv64_sshiftRight40_decomp (x : BitVec 64) :
    x = (BitVec.sshiftRight x 40 <<< 40) +
        (x &&& BitVec.ofNat 64 1099511627775) ∧
      BitVec.sle (BitVec.ofInt 64 (-8388608)) (BitVec.sshiftRight x 40) = true ∧
      BitVec.sle (BitVec.sshiftRight x 40) (BitVec.ofNat 64 8388607) = true ∧
      BitVec.ult (x &&& BitVec.ofNat 64 1099511627775) (BitVec.ofNat 64 1099511627776) = true := by
  bv_decide (config := { timeout := 30 })

private theorem bv64_sshiftRight40_spec (x : BitVec 64) :
    ∃ r : Int, 0 ≤ r ∧ r < 1099511627776 ∧
      x.toInt = (BitVec.sshiftRight x 40).toInt * 1099511627776 + r := by
  have hd := bv64_sshiftRight40_decomp x
  rcases hd with ⟨heq0, hqlo, hqhi, hrem⟩
  have heq : x = (BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776) +
      (x &&& BitVec.ofNat 64 1099511627775) := by
    rw [← bv64_shl40_eq_mul]
    exact heq0
  have hqloI : (-8388608 : Int) ≤ (BitVec.sshiftRight x 40).toInt := by
    have h1 : (BitVec.ofInt 64 (-8388608)).toInt = -8388608 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hqlo
    exact hqlo
  have hqhiI : (BitVec.sshiftRight x 40).toInt ≤ 8388607 := by
    have h1 : (BitVec.ofNat 64 8388607).toInt = 8388607 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hqhi
    exact hqhi
  have hremN : (x &&& BitVec.ofNat 64 1099511627775).toNat < 1099511627776 := by
    have h1 : (BitVec.ofNat 64 1099511627776).toNat = 1099511627776 := by decide
    simp only [BitVec.ult, decide_eq_true_eq, h1] at hrem
    exact hrem
  have hremI : (x &&& BitVec.ofNat 64 1099511627775).toInt =
      ((x &&& BitVec.ofNat 64 1099511627775).toNat : Int) := by
    have h := bv64_toInt_cases (x &&& BitVec.ofNat 64 1099511627775)
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
  have hmul : (BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776).toInt =
      (BitVec.sshiftRight x 40).toInt * 1099511627776 :=
    bv64_mul_const_toInt (BitVec.sshiftRight x 40) 1099511627776 (by decide) (by omega) (by omega)
  have hadd :
      ((BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776) +
        (x &&& BitVec.ofNat 64 1099511627775)).toInt =
      (BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776).toInt +
        (x &&& BitVec.ofNat 64 1099511627775).toInt :=
    bv64_add_toInt _ _ (by omega) (by omega)
  refine ⟨(x &&& BitVec.ofNat 64 1099511627775).toInt, by omega, by omega, ?_⟩
  have hx : x.toInt =
      ((BitVec.sshiftRight x 40 * BitVec.ofNat 64 1099511627776) +
        (x &&& BitVec.ofNat 64 1099511627775)).toInt :=
    congrArg BitVec.toInt heq
  omega

private theorem bv64_truncate16_toInt (x : BitVec 64)
    (hlo : (-32768 : Int) ≤ x.toInt)
    (hhi : x.toInt ≤ 32767) :
    (x.truncate 16).toInt = x.toInt := by
  have hpow64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  have hxlt : x.toNat < 18446744073709551616 := by
    have h := x.isLt
    rw [hpow64] at h
    exact h
  have htn : (x.truncate 16).toNat = x.toNat % 65536 := by simp <;> omega
  have ht := bv16_toInt_cases (x.truncate 16)
  rcases bv64_toInt_cases x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
  · have hmod : x.toNat % 65536 = x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [htn, hmod] at ht
    clear htn
    rcases ht with ⟨_, ht2⟩ | ⟨ht1, _⟩ <;> omega
  · let r : Nat := x.toNat - 18446744073709486080
    have hdecomp : x.toNat = r + 281474976710655 * 65536 := by omega
    have hmod : x.toNat % 65536 = r := by
      rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [htn, hmod] at ht
    clear htn hdecomp
    rcases ht with ⟨ht1, _⟩ | ⟨_, ht2⟩ <;> omega

private theorem bv64_truncate16_sle_bounds (x : BitVec 64) (lo hi : BitVec 16)
    (hlo : BitVec.sle (lo.signExtend 64) x = true)
    (hhi : BitVec.sle x (hi.signExtend 64) = true) :
    BitVec.sle lo (x.truncate 16) = true ∧ BitVec.sle (x.truncate 16) hi = true := by
  bv_decide (config := { timeout := 30 })

private theorem bv64_truncate16_signExtend64_eq (x : BitVec 64)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-32768)) x = true)
    (hhi : BitVec.sle x (BitVec.ofNat 64 32767) = true) :
    (x.truncate 16).signExtend 64 = x := by
  bv_decide (config := { timeout := 30 })

private theorem bv64_add_mul (a b c : BitVec 64) : (a + b) * c = a * c + b * c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul]
  rw [Nat.mul_mod ((a.toNat + b.toNat) % 2 ^ 64) c.toNat (2 ^ 64)]
  rw [Nat.mod_mod (a.toNat + b.toNat) (2 ^ 64)]
  rw [← Nat.mul_mod (a.toNat + b.toNat) c.toNat (2 ^ 64)]
  rw [Nat.add_mul, Nat.add_mod]

private theorem bv64_add_sub_sub_cancel (v x y : BitVec 64) :
    (x + y) + ((v - x) - y) = v := by
  apply BitVec.eq_of_toNat_eq
  have hv := v.isLt
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
  omega

private theorem bv64_barrett2_recombine (v qh1 qh2 q : BitVec 64) :
    (qh1 + qh2) * q + ((v - qh1 * q) - qh2 * q) = v := by
  rw [bv64_add_mul]
  exact bv64_add_sub_sub_cancel v (qh1 * q) (qh2 * q)

private theorem barrett_step_ident (v v1 qh r q mult err : Int)
    (hqerr : 1099511627776 - q * mult = err)
    (hdiv : v * mult + 549755813888 = qh * 1099511627776 + r)
    (hv1 : v1 = v - qh * q) :
    v1 * mult = r - 549755813888 + qh * err := by
  have hv : v = v1 + qh * q := by omega
  rw [hv, Int.add_mul, Int.mul_assoc] at hdiv
  rw [← hqerr]
  have heq : 1099511627776 - q * mult = 1099511627776 + -(q * mult) := by omega
  have hsub : qh * (1099511627776 + -(q * mult)) =
      qh * 1099511627776 + -(qh * (q * mult)) := by
    rw [Int.mul_add, Int.mul_neg]
  rw [heq, hsub]
  omega

-- =============================================================================
-- 2. Two-step 64-bit centered Barrett reductions for sntrup Fq (4591/7177/7879)
-- =============================================================================

def sntrupFqReduce64Aux (q mult : BitVec 64) (v : BitVec 64) : BitVec 16 :=
  let qh1 : BitVec 64 := BitVec.sshiftRight (v * mult + BitVec.ofNat 64 549755813888) 40
  let v1 : BitVec 64 := v - qh1 * q
  let qh2 : BitVec 64 := BitVec.sshiftRight (v1 * mult + BitVec.ofNat 64 549755813888) 40
  (v1 - qh2 * q).truncate 16

def sntrupFqReduce64_4591 (v : BitVec 64) : BitVec 16 :=
  sntrupFqReduce64Aux (BitVec.ofNat 64 fq4591Q) (BitVec.ofNat 64 fq4591Mult) v

def sntrupFqReduce64_7177 (v : BitVec 64) : BitVec 16 :=
  sntrupFqReduce64Aux (BitVec.ofNat 64 fq7177Q) (BitVec.ofNat 64 fq7177Mult) v

def sntrupFqReduce64_7879 (v : BitVec 64) : BitVec 16 :=
  sntrupFqReduce64Aux (BitVec.ofNat 64 fq7879Q) (BitVec.ofNat 64 fq7879Mult) v

private theorem sntrupFqReduce64Aux_spec
    (qNat multNat halfNat boundNat : Nat)
    (qh1B v1B qh2B err errAbs : Int)
    (hmeta :
      (BitVec.ofNat 64 qNat).toNat = qNat ∧
      (BitVec.ofNat 64 multNat).toNat = multNat ∧
      0 < (qNat : Int) ∧
      0 < (multNat : Int) ∧
      (halfNat : Int) ≤ 32767 ∧
      1099511627776 - (qNat : Int) * (multNat : Int) = err ∧
      -errAbs ≤ err ∧
      err ≤ errAbs ∧
      ((BitVec.ofInt 16 (-(halfNat : Int))).signExtend 64).toInt = -(halfNat : Int) ∧
      ((BitVec.ofNat 16 halfNat).signExtend 64).toInt = (halfNat : Int))
    (hstep1 :
      (boundNat : Int) * (multNat : Int) + 549755813888 < 9223372036854775808 ∧
      (-qh1B - 1) * 1099511627776 < -((boundNat : Int) * (multNat : Int)) + 549755813888 - 1099511627775 ∧
      (boundNat : Int) * (multNat : Int) + 549755813888 < (qh1B + 1) * 1099511627776 ∧
      qh1B * (qNat : Int) + (boundNat : Int) < 9223372036854775808 ∧
      (-v1B - 1) * (multNat : Int) < -549755813888 - qh1B * errAbs ∧
      549755813887 + qh1B * errAbs < (v1B + 1) * (multNat : Int))
    (hstep2 :
      v1B * (multNat : Int) + 549755813888 < 9223372036854775808 ∧
      (-qh2B - 1) * 1099511627776 < -(v1B * (multNat : Int)) + 549755813888 - 1099511627775 ∧
      v1B * (multNat : Int) + 549755813888 < (qh2B + 1) * 1099511627776 ∧
      qh2B * (qNat : Int) + v1B < 9223372036854775808 ∧
      (-(halfNat : Int) - 1) * (multNat : Int) < -549755813888 - qh2B * errAbs ∧
      549755813887 + qh2B * errAbs < ((halfNat : Int) + 1) * (multNat : Int))
    (v : BitVec 64)
    (hvlo : -(boundNat : Int) ≤ v.toInt)
    (hvhi : v.toInt ≤ (boundNat : Int)) :
    let q := BitVec.ofNat 64 qNat
    let mult := BitVec.ofNat 64 multNat
    let qh1 := BitVec.sshiftRight (v * mult + BitVec.ofNat 64 549755813888) 40
    let v1 := v - qh1 * q
    let qh2 := BitVec.sshiftRight (v1 * mult + BitVec.ofNat 64 549755813888) 40
    let r := sntrupFqReduce64Aux q mult v
    BitVec.sle (BitVec.ofInt 16 (-(halfNat : Int))) r = true ∧
      BitVec.sle r (BitVec.ofNat 16 halfNat) = true ∧
      (qh1 + qh2) * q + r.signExtend 64 = v ∧
      r.toInt % (qNat : Int) = v.toInt % (qNat : Int) := by
  rcases hmeta with ⟨hqNat, hmultNat, hqPos, hmultPos, hhalfBound, herrEq, herrLo, herrHi, hloHalf, hhiHalf⟩
  rcases hstep1 with ⟨hs1Fit, hqh1Lo, hqh1Hi, hq1Fit, hv1Lo, hv1Hi⟩
  rcases hstep2 with ⟨hs2Fit, hqh2Lo, hqh2Hi, hq2Fit, hv2Lo, hv2Hi⟩
  dsimp only [sntrupFqReduce64Aux]
  let q : BitVec 64 := BitVec.ofNat 64 qNat
  let mult : BitVec 64 := BitVec.ofNat 64 multNat
  let s1 : BitVec 64 := v * mult + BitVec.ofNat 64 549755813888
  let qh1 : BitVec 64 := BitVec.sshiftRight s1 40
  let v1 : BitVec 64 := v - qh1 * q
  let s2 : BitVec 64 := v1 * mult + BitVec.ofNat 64 549755813888
  let qh2 : BitVec 64 := BitVec.sshiftRight s2 40
  let v2 : BitVec 64 := v1 - qh2 * q
  let r : BitVec 16 := v2.truncate 16
  change BitVec.sle (BitVec.ofInt 16 (-(halfNat : Int))) r = true ∧
    BitVec.sle r (BitVec.ofNat 16 halfNat) = true ∧
    (qh1 + qh2) * q + r.signExtend 64 = v ∧
    r.toInt % (qNat : Int) = v.toInt % (qNat : Int)
  have hbias : (BitVec.ofNat 64 549755813888).toInt = 549755813888 := by decide
  have hbiasNN : (0 : Int) ≤ 549755813888 := by decide
  have hvm1B := int_mul_bounds_of_abs (Int.ofNat_zero_le multNat) hvlo hvhi
  have hvm1Fit := int_fit_i64_of_abs_add hvm1B.1 hvm1B.2 hbiasNN hs1Fit
  have hvm1 : (v * mult).toInt = v.toInt * (multNat : Int) :=
    bv64_mul_const_toInt v multNat hmultNat hvm1Fit.1 hvm1Fit.2
  have hs1Fit2 := int_fit_i64_add_bias hvm1B.1 hvm1B.2 hbiasNN hs1Fit
  have hs1 : s1.toInt = v.toInt * (multNat : Int) + 549755813888 := by
    dsimp only [s1]
    rw [bv64_add_toInt (v * mult) (BitVec.ofNat 64 549755813888)
      (by rw [hvm1, hbias]; exact hs1Fit2.1) (by rw [hvm1, hbias]; exact hs1Fit2.2), hvm1, hbias]
  have ⟨r1, hr1lo, hr1hi, hqh1eq⟩ := bv64_sshiftRight40_spec s1
  change s1.toInt = qh1.toInt * 1099511627776 + r1 at hqh1eq
  rw [hs1] at hqh1eq
  have hqh1B : -qh1B ≤ qh1.toInt ∧ qh1.toInt ≤ qh1B :=
    int_step_qh_bounds (by decide : (0 : Int) < 1099511627776)
      hvm1B.1 hvm1B.2 hr1lo hr1hi hqh1eq hqh1Lo hqh1Hi
  have hq1mB := int_mul_bounds_of_abs (Int.ofNat_zero_le qNat) hqh1B.1 hqh1B.2
  have hq1mFit := int_fit_i64_of_abs_add hq1mB.1 hq1mB.2 (Int.ofNat_zero_le boundNat) hq1Fit
  have hq1m : (qh1 * q).toInt = qh1.toInt * (qNat : Int) :=
    bv64_mul_const_toInt qh1 qNat hqNat hq1mFit.1 hq1mFit.2
  have hv1Fit := int_fit_i64_sub hvlo hvhi hq1mB.1 hq1mB.2 hq1Fit
  have hv1 : v1.toInt = v.toInt - qh1.toInt * (qNat : Int) := by
    dsimp only [v1]
    rw [bv64_sub_toInt v (qh1 * q)
      (by rw [hq1m]; exact hv1Fit.1) (by rw [hq1m]; exact hv1Fit.2), hq1m]
  have hv1eq : v1.toInt * (multNat : Int) = r1 - 549755813888 + qh1.toInt * err :=
    barrett_step_ident v.toInt v1.toInt qh1.toInt r1 (qNat : Int) (multNat : Int) err herrEq hqh1eq hv1
  have herr1B := int_mul_bounds_of_abs_any herrLo herrHi hqh1B.1 hqh1B.2
  have hv1B : -v1B ≤ v1.toInt ∧ v1.toInt ≤ v1B :=
    int_step_v_bounds hmultPos hr1lo hr1hi herr1B.1 herr1B.2 hv1eq hv1Lo hv1Hi
  have hvm2B := int_mul_bounds_of_abs (Int.ofNat_zero_le multNat) hv1B.1 hv1B.2
  have hvm2Fit := int_fit_i64_of_abs_add hvm2B.1 hvm2B.2 hbiasNN hs2Fit
  have hvm2 : (v1 * mult).toInt = v1.toInt * (multNat : Int) :=
    bv64_mul_const_toInt v1 multNat hmultNat hvm2Fit.1 hvm2Fit.2
  have hs2Fit2 := int_fit_i64_add_bias hvm2B.1 hvm2B.2 hbiasNN hs2Fit
  have hs2 : s2.toInt = v1.toInt * (multNat : Int) + 549755813888 := by
    dsimp only [s2]
    rw [bv64_add_toInt (v1 * mult) (BitVec.ofNat 64 549755813888)
      (by rw [hvm2, hbias]; exact hs2Fit2.1) (by rw [hvm2, hbias]; exact hs2Fit2.2), hvm2, hbias]
  have ⟨r2, hr2lo, hr2hi, hqh2eq⟩ := bv64_sshiftRight40_spec s2
  change s2.toInt = qh2.toInt * 1099511627776 + r2 at hqh2eq
  rw [hs2] at hqh2eq
  have hqh2B : -qh2B ≤ qh2.toInt ∧ qh2.toInt ≤ qh2B :=
    int_step_qh_bounds (by decide : (0 : Int) < 1099511627776)
      hvm2B.1 hvm2B.2 hr2lo hr2hi hqh2eq hqh2Lo hqh2Hi
  have hq2mB := int_mul_bounds_of_abs (Int.ofNat_zero_le qNat) hqh2B.1 hqh2B.2
  have hv1BNN : 0 ≤ v1B := int_nonneg_of_abs_bounds hv1B.1 hv1B.2
  have hq2mFit := int_fit_i64_of_abs_add hq2mB.1 hq2mB.2 hv1BNN hq2Fit
  have hq2m : (qh2 * q).toInt = qh2.toInt * (qNat : Int) :=
    bv64_mul_const_toInt qh2 qNat hqNat hq2mFit.1 hq2mFit.2
  have hv2Fit := int_fit_i64_sub hv1B.1 hv1B.2 hq2mB.1 hq2mB.2 hq2Fit
  have hv2 : v2.toInt = v1.toInt - qh2.toInt * (qNat : Int) := by
    dsimp only [v2]
    rw [bv64_sub_toInt v1 (qh2 * q)
      (by rw [hq2m]; exact hv2Fit.1) (by rw [hq2m]; exact hv2Fit.2), hq2m]
  have hv2eq : v2.toInt * (multNat : Int) = r2 - 549755813888 + qh2.toInt * err :=
    barrett_step_ident v1.toInt v2.toInt qh2.toInt r2 (qNat : Int) (multNat : Int) err herrEq hqh2eq hv2
  have herr2B := int_mul_bounds_of_abs_any herrLo herrHi hqh2B.1 hqh2B.2
  have hv2B : -(halfNat : Int) ≤ v2.toInt ∧ v2.toInt ≤ (halfNat : Int) :=
    int_step_v_bounds hmultPos hr2lo hr2hi herr2B.1 herr2B.2 hv2eq hv2Lo hv2Hi
  have hv2_sle_lo : BitVec.sle ((BitVec.ofInt 16 (-(halfNat : Int))).signExtend 64) v2 = true := by
    simp only [BitVec.sle, decide_eq_true_eq, hloHalf]
    exact hv2B.1
  have hv2_sle_hi : BitVec.sle v2 ((BitVec.ofNat 16 halfNat).signExtend 64) = true := by
    simp only [BitVec.sle, decide_eq_true_eq, hhiHalf]
    exact hv2B.2
  have hr_bounds :=
    bv64_truncate16_sle_bounds v2 (BitVec.ofInt 16 (-(halfNat : Int))) (BitVec.ofNat 16 halfNat)
      hv2_sle_lo hv2_sle_hi
  have hv2_i16 := int_fit_i16_of_half hv2B.1 hv2B.2 hhalfBound
  have hv2_se_lo : BitVec.sle (BitVec.ofInt 64 (-32768)) v2 = true := by
    have h1 : (BitVec.ofInt 64 (-32768)).toInt = -32768 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    exact hv2_i16.1
  have hv2_se_hi : BitVec.sle v2 (BitVec.ofNat 64 32767) = true := by
    have h1 : (BitVec.ofNat 64 32767).toInt = 32767 := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1]
    exact hv2_i16.2
  have hr_se : r.signExtend 64 = v2 :=
    bv64_truncate16_signExtend64_eq v2 hv2_se_lo hv2_se_hi
  have hr_toInt : r.toInt = v2.toInt :=
    bv64_truncate16_toInt v2 hv2_i16.1 hv2_i16.2
  refine ⟨hr_bounds.1, hr_bounds.2, ?_, ?_⟩
  · rw [hr_se]
    exact bv64_barrett2_recombine v qh1 qh2 q
  · have hmodEq : v.toInt = r.toInt + (qNat : Int) * (qh1.toInt + qh2.toInt) :=
      int_barrett_mod_recombine hv1 hv2 hr_toInt
    rw [hmodEq, Int.add_mul_emod_self_left]

theorem sntrupFqReduce64_4591_spec (v : BitVec 64)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-38000000000)) v = true)
    (hhi : BitVec.sle v (BitVec.ofNat 64 38000000000) = true) :
    let q := BitVec.ofNat 64 fq4591Q
    let mult := BitVec.ofNat 64 fq4591Mult
    let qh1 := BitVec.sshiftRight (v * mult + BitVec.ofNat 64 549755813888) 40
    let v1 := v - qh1 * q
    let qh2 := BitVec.sshiftRight (v1 * mult + BitVec.ofNat 64 549755813888) 40
    let r := sntrupFqReduce64_4591 v
    BitVec.sle (BitVec.ofInt 16 (-2295)) r = true ∧
      BitVec.sle r (BitVec.ofNat 16 2295) = true ∧
      (qh1 + qh2) * q + r.signExtend 64 = v ∧
      r.toInt % (fq4591Q : Int) = v.toInt % (fq4591Q : Int) := by
  have hvlo : -(fq4591Bound : Int) ≤ v.toInt := by
    have h1 : (BitVec.ofInt 64 (-38000000000)).toInt = -(fq4591Bound : Int) := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hlo
    exact hlo
  have hvhi : v.toInt ≤ (fq4591Bound : Int) := by
    have h1 : (BitVec.ofNat 64 38000000000).toInt = (fq4591Bound : Int) := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hhi
    exact hhi
  exact sntrupFqReduce64Aux_spec fq4591Q fq4591Mult fq4591Half fq4591Bound
    8277065 2318 2 (-664) 664 (by decide) (by decide) (by decide) v hvlo hvhi

#print axioms sntrupFqReduce64_4591_spec

theorem sntrupFqReduce64_7177_spec (v : BitVec 64)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-55000000000)) v = true)
    (hhi : BitVec.sle v (BitVec.ofNat 64 55000000000) = true) :
    let q := BitVec.ofNat 64 fq7177Q
    let mult := BitVec.ofNat 64 fq7177Mult
    let qh1 := BitVec.sshiftRight (v * mult + BitVec.ofNat 64 549755813888) 40
    let v1 := v - qh1 * q
    let qh2 := BitVec.sshiftRight (v1 * mult + BitVec.ofNat 64 549755813888) 40
    let r := sntrupFqReduce64_7177 v
    BitVec.sle (BitVec.ofInt 16 (-3588)) r = true ∧
      BitVec.sle r (BitVec.ofNat 16 3588) = true ∧
      (qh1 + qh2) * q + r.signExtend 64 = v ∧
      r.toInt % (fq7177Q : Int) = v.toInt % (fq7177Q : Int) := by
  have hvlo : -(fq7177Bound : Int) ≤ v.toInt := by
    have h1 : (BitVec.ofInt 64 (-55000000000)).toInt = -(fq7177Bound : Int) := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hlo
    exact hlo
  have hvhi : v.toInt ≤ (fq7177Bound : Int) := by
    have h1 : (BitVec.ofNat 64 55000000000).toInt = (fq7177Bound : Int) := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hhi
    exact hhi
  exact sntrupFqReduce64Aux_spec fq7177Q fq7177Mult fq7177Half fq7177Bound
    7663370 3612 2 481 481 (by decide) (by decide) (by decide) v hvlo hvhi

#print axioms sntrupFqReduce64_7177_spec

theorem sntrupFqReduce64_7879_spec (v : BitVec 64)
    (hlo : BitVec.sle (BitVec.ofInt 64 (-60000000000)) v = true)
    (hhi : BitVec.sle v (BitVec.ofNat 64 60000000000) = true) :
    let q := BitVec.ofNat 64 fq7879Q
    let mult := BitVec.ofNat 64 fq7879Mult
    let qh1 := BitVec.sshiftRight (v * mult + BitVec.ofNat 64 549755813888) 40
    let v1 := v - qh1 * q
    let qh2 := BitVec.sshiftRight (v1 * mult + BitVec.ofNat 64 549755813888) 40
    let r := sntrupFqReduce64_7879 v
    BitVec.sle (BitVec.ofInt 16 (-3939)) r = true ∧
      BitVec.sle r (BitVec.ofNat 16 3939) = true ∧
      (qh1 + qh2) * q + r.signExtend 64 = v ∧
      r.toInt % (fq7879Q : Int) = v.toInt % (fq7879Q : Int) := by
  have hvlo : -(fq7879Bound : Int) ≤ v.toInt := by
    have h1 : (BitVec.ofInt 64 (-60000000000)).toInt = -(fq7879Bound : Int) := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hlo
    exact hlo
  have hvhi : v.toInt ≤ (fq7879Bound : Int) := by
    have h1 : (BitVec.ofNat 64 60000000000).toInt = (fq7879Bound : Int) := by decide
    simp only [BitVec.sle, decide_eq_true_eq, h1] at hhi
    exact hhi
  exact sntrupFqReduce64Aux_spec fq7879Q fq7879Mult fq7879Half fq7879Bound
    7615181 4023 2 (-1542) 1542 (by decide) (by decide) (by decide) v hvlo hvhi

#print axioms sntrupFqReduce64_7879_spec

-- =============================================================================
-- 3. 62-bit NTT Montgomery multiplication (exact Nat arithmetic proof)
-- =============================================================================

private theorem nttP_inv_mod : (nttPInvNat * nttPNat) % 2 ^ 64 = 1 := by decide

private theorem ntt_mont_final_toNat (hi mHi : BitVec 64)
    (hhi : hi.toNat < nttPNat) (hmHi : mHi.toNat < nttPNat) :
    ((hi - mHi) + BitVec.ofNat 64 nttPNat).toNat = hi.toNat + nttPNat - mHi.toNat := by
  have hP64 : (BitVec.ofNat 64 nttPNat).toNat = nttPNat := by decide
  rw [BitVec.toNat_add, BitVec.toNat_sub, hP64]
  dsimp only [nttPNat] at hhi hmHi ⊢
  omega

private theorem ntt_mont_range (r hi mHi : Nat)
    (hhi : hi < nttPNat) (hmHi : mHi < nttPNat) (hr : r = hi + nttPNat - mHi) :
    0 < r ∧ r < nttTwoPNat ∧ r + mHi = hi + nttPNat := by
  dsimp only [nttPNat, nttTwoPNat] at hhi hmHi hr ⊢
  omega

private theorem ntt_mont_key_eq (r hi mHi lo ab mP p B : Nat)
    (hr : r + mHi = hi + p)
    (hab : hi * B + lo = ab)
    (hmp : mHi * B + lo = mP) :
    r * B + mP = ab + p * B := by
  have h1 : (r + mHi) * B = (hi + p) * B := congrArg (· * B) hr
  rw [Nat.add_mul, Nat.add_mul] at h1
  omega

def sntrupNTTMontMul (a b : BitVec 64) : BitVec 64 :=
  let ab : BitVec 128 := a.zeroExtend 128 * b.zeroExtend 128
  let hi : BitVec 64 := (ab >>> 64).truncate 64
  let lo : BitVec 64 := ab.truncate 64
  let m : BitVec 64 := lo * BitVec.ofNat 64 nttPInvNat
  let mp : BitVec 128 := m.zeroExtend 128 * BitVec.ofNat 128 nttPNat
  let mHi : BitVec 64 := (mp >>> 64).truncate 64
  (hi - mHi) + BitVec.ofNat 64 nttPNat

theorem sntrupNTTMontMul_spec (a b : BitVec 64)
    (h : a.toNat * b.toNat < nttPNat * 2 ^ 64) :
    let r := sntrupNTTMontMul a b
    0 < r.toNat ∧ r.toNat < nttTwoPNat ∧
      (r.toNat * 2 ^ 64) % nttPNat = (a.toNat * b.toNat) % nttPNat := by
  dsimp only [sntrupNTTMontMul]
  let ab : BitVec 128 := a.zeroExtend 128 * b.zeroExtend 128
  let hi : BitVec 64 := (ab >>> 64).truncate 64
  let lo : BitVec 64 := ab.truncate 64
  let m : BitVec 64 := lo * BitVec.ofNat 64 nttPInvNat
  let mp : BitVec 128 := m.zeroExtend 128 * BitVec.ofNat 128 nttPNat
  let mHi : BitVec 64 := (mp >>> 64).truncate 64
  let r : BitVec 64 := (hi - mHi) + BitVec.ofNat 64 nttPNat
  change 0 < r.toNat ∧ r.toNat < nttTwoPNat ∧
      (r.toNat * 2 ^ 64) % nttPNat = (a.toNat * b.toNat) % nttPNat
  have hab_lt : a.toNat * b.toNat < 2 ^ 128 :=
    Nat.lt_trans h (by decide)
  have hab : ab.toNat = a.toNat * b.toNat := by
    dsimp only [ab]
    rw [BitVec.toNat_mul, bv64_toNat_zeroExtend128, bv64_toNat_zeroExtend128,
      Nat.mod_eq_of_lt hab_lt]
  have hhi : hi.toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
    dsimp only [hi]
    rw [bv128_toNat_hi64, hab]
  have hlo : lo.toNat = (a.toNat * b.toNat) % 2 ^ 64 := by
    dsimp only [lo]
    rw [bv128_toNat_truncate64, hab]
  have hmp_lt_p : m.toNat * nttPNat < nttPNat * 2 ^ 64 := by
    rw [Nat.mul_comm nttPNat (2 ^ 64)]
    exact nat_mul_lt_mul_right m.isLt (by decide)
  have hmp_lt : m.toNat * nttPNat < 2 ^ 128 :=
    Nat.lt_trans hmp_lt_p (by decide)
  have hP128_val : (BitVec.ofNat 128 nttPNat).toNat = nttPNat := by decide
  have hPInv_val : (BitVec.ofNat 64 nttPInvNat).toNat = nttPInvNat := by decide
  have hm : m.toNat = (lo.toNat * nttPInvNat) % 2 ^ 64 := by
    dsimp only [m]
    rw [BitVec.toNat_mul, hPInv_val]
  have hmp : mp.toNat = m.toNat * nttPNat := by
    dsimp only [mp]
    rw [BitVec.toNat_mul, bv64_toNat_zeroExtend128, hP128_val, Nat.mod_eq_of_lt hmp_lt]
  have hmHi : mHi.toNat = (m.toNat * nttPNat) / 2 ^ 64 := by
    dsimp only [mHi]
    rw [bv128_toNat_hi64, hmp]
  have hmLo : (m.toNat * nttPNat) % 2 ^ 64 = lo.toNat := by
    have hlo_lt := lo.isLt
    rw [hm]
    rw [Nat.mul_mod ((lo.toNat * nttPInvNat) % 2 ^ 64) nttPNat (2 ^ 64)]
    rw [Nat.mod_mod (lo.toNat * nttPInvNat) (2 ^ 64)]
    rw [← Nat.mul_mod (lo.toNat * nttPInvNat) nttPNat (2 ^ 64)]
    rw [Nat.mul_assoc lo.toNat nttPInvNat nttPNat]
    rw [Nat.mul_mod lo.toNat (nttPInvNat * nttPNat) (2 ^ 64)]
    rw [nttP_inv_mod, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hlo_lt]
  have hhi_lt : hi.toNat < nttPNat := by
    rw [hhi]
    exact nat_div_lt_of_lt_mul h
  have hmHi_lt : mHi.toNat < nttPNat := by
    rw [hmHi]
    exact nat_div_lt_of_lt_mul hmp_lt_p
  have hr : r.toNat = hi.toNat + nttPNat - mHi.toNat :=
    ntt_mont_final_toNat hi mHi hhi_lt hmHi_lt
  have hrng := ntt_mont_range r.toNat hi.toNat mHi.toNat hhi_lt hmHi_lt hr
  have hab_div : hi.toNat * 2 ^ 64 + lo.toNat = a.toNat * b.toNat := by
    rw [hhi, hlo, Nat.mul_comm _ (2 ^ 64)]
    exact Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  have hmp_div : mHi.toNat * 2 ^ 64 + lo.toNat = m.toNat * nttPNat := by
    rw [hmHi, ← hmLo, Nat.mul_comm _ (2 ^ 64)]
    exact Nat.div_add_mod (m.toNat * nttPNat) (2 ^ 64)
  have hkey : r.toNat * 2 ^ 64 + m.toNat * nttPNat = a.toNat * b.toNat + nttPNat * 2 ^ 64 :=
    ntt_mont_key_eq r.toNat hi.toNat mHi.toNat lo.toNat
      (a.toNat * b.toNat) (m.toNat * nttPNat) nttPNat (2 ^ 64) hrng.2.2 hab_div hmp_div
  refine ⟨hrng.1, hrng.2.1, ?_⟩
  have h1 := congrArg (· % nttPNat) hkey
  dsimp only at h1
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_left] at h1
  exact h1

#print axioms sntrupNTTMontMul_spec

theorem sntrupNTTMontMul_2P_2P (a b : BitVec 64)
    (ha : a.toNat < nttTwoPNat)
    (hb : b.toNat < nttTwoPNat) :
    let r := sntrupNTTMontMul a b
    0 < r.toNat ∧ r.toNat < nttTwoPNat ∧
      (r.toNat * 2 ^ 64) % nttPNat = (a.toNat * b.toNat) % nttPNat := by
  have h1 : a.toNat * b.toNat ≤ (nttTwoPNat - 1) * (nttTwoPNat - 1) :=
    Nat.mul_le_mul (by simp only [nttTwoPNat] at ha ⊢; omega) (by simp only [nttTwoPNat] at hb ⊢; omega)
  have h2 : (nttTwoPNat - 1) * (nttTwoPNat - 1) < nttPNat * 2 ^ 64 := by decide
  exact sntrupNTTMontMul_spec a b (Nat.lt_of_le_of_lt h1 h2)

#print axioms sntrupNTTMontMul_2P_2P

theorem sntrupNTTMontMul_4P_P (a b : BitVec 64)
    (ha : a.toNat < nttFourPNat)
    (hb : b.toNat < nttPNat) :
    let r := sntrupNTTMontMul a b
    0 < r.toNat ∧ r.toNat < nttTwoPNat ∧
      (r.toNat * 2 ^ 64) % nttPNat = (a.toNat * b.toNat) % nttPNat := by
  have h1 : a.toNat * b.toNat ≤ (nttFourPNat - 1) * (nttPNat - 1) :=
    Nat.mul_le_mul (by simp only [nttFourPNat] at ha ⊢; omega) (by simp only [nttPNat] at hb ⊢; omega)
  have h2 : (nttFourPNat - 1) * (nttPNat - 1) < nttPNat * 2 ^ 64 := by decide
  exact sntrupNTTMontMul_spec a b (Nat.lt_of_le_of_lt h1 h2)

#print axioms sntrupNTTMontMul_4P_P

-- =============================================================================
-- 4. Constant-time NTT modular reduction, subtraction, canonicalization, & cast
-- =============================================================================

def sntrupNTTReduce2P (s : BitVec 64) : BitVec 64 :=
  let d := s - BitVec.ofNat 64 nttTwoPNat
  let mask := BitVec.ofNat 64 0 - (d >>> 63)
  d + (BitVec.ofNat 64 nttTwoPNat &&& mask)

theorem sntrupNTTReduce2P_spec (s : BitVec 64)
    (hs : BitVec.ult s (BitVec.ofNat 64 nttFourPNat) = true) :
    sntrupNTTReduce2P s =
      (if BitVec.ult s (BitVec.ofNat 64 nttTwoPNat) then s else s - BitVec.ofNat 64 nttTwoPNat) ∧
      BitVec.ult (sntrupNTTReduce2P s) (BitVec.ofNat 64 nttTwoPNat) = true := by
  simp only [sntrupNTTReduce2P, nttTwoPNat, nttFourPNat] at hs ⊢
  bv_decide (config := { timeout := 30 })

#print axioms sntrupNTTReduce2P_spec

def sntrupNTTSub2P (u v : BitVec 64) : BitVec 64 :=
  let d := u - v
  let mask := BitVec.ofNat 64 0 - (d >>> 63)
  d + (BitVec.ofNat 64 nttTwoPNat &&& mask)

theorem sntrupNTTSub2P_spec (u v : BitVec 64)
    (hu : BitVec.ult u (BitVec.ofNat 64 nttTwoPNat) = true)
    (hv : BitVec.ult v (BitVec.ofNat 64 nttTwoPNat) = true) :
    sntrupNTTSub2P u v =
      (if BitVec.ule v u then u - v else u - v + BitVec.ofNat 64 nttTwoPNat) ∧
      BitVec.ult (sntrupNTTSub2P u v) (BitVec.ofNat 64 nttTwoPNat) = true := by
  simp only [sntrupNTTSub2P, nttTwoPNat] at hu hv ⊢
  bv_decide (config := { timeout := 30 })

#print axioms sntrupNTTSub2P_spec

def sntrupNTTCanon (v : BitVec 64) : BitVec 64 :=
  let d := v - BitVec.ofNat 64 nttPNat
  let mask := BitVec.ofNat 64 0 - (d >>> 63)
  d + (BitVec.ofNat 64 nttPNat &&& mask)

theorem sntrupNTTCanon_spec (v : BitVec 64)
    (hv : BitVec.ult v (BitVec.ofNat 64 nttTwoPNat) = true) :
    sntrupNTTCanon v =
      (if BitVec.ult v (BitVec.ofNat 64 nttPNat) then v else v - BitVec.ofNat 64 nttPNat) ∧
      BitVec.ult (sntrupNTTCanon v) (BitVec.ofNat 64 nttPNat) = true := by
  simp only [sntrupNTTCanon, nttPNat, nttTwoPNat] at hv ⊢
  bv_decide (config := { timeout := 30 })

#print axioms sntrupNTTCanon_spec

def sntrupNTTFromI16 (v : BitVec 16) : BitVec 64 :=
  let v32 : BitVec 32 := v.signExtend 32
  let sign : BitVec 32 := BitVec.sshiftRight v32 31
  let abs32 : BitVec 32 := (v32 ^^^ sign) - sign
  let abs : BitVec 64 := abs32.zeroExtend 64
  let sbit : BitVec 64 := (sign &&& BitVec.ofNat 32 1).zeroExtend 64
  let mask : BitVec 64 := BitVec.ofNat 64 0 - sbit
  (abs &&& BitVec.not mask) ||| ((BitVec.ofNat 64 nttPNat - abs) &&& mask)

theorem sntrupNTTFromI16_spec (v : BitVec 16) :
    let r := sntrupNTTFromI16 v
    BitVec.ult r (BitVec.ofNat 64 nttPNat) = true ∧
      r = (if BitVec.slt v (BitVec.ofNat 16 0) then BitVec.ofNat 64 nttPNat + v.signExtend 64 else v.signExtend 64) := by
  simp only [sntrupNTTFromI16, nttPNat]
  bv_decide (config := { timeout := 30 })

#print axioms sntrupNTTFromI16_spec

def sntrupNTTToI64 (x : BitVec 64) : BitVec 64 :=
  let d := x - BitVec.ofNat 64 nttPNat
  let cm := BitVec.ofNat 64 0 - (d >>> 63)
  let xc := d + (BitVec.ofNat 64 nttPNat &&& cm)
  let neg := BitVec.ofNat 64 1 ^^^ ((xc - BitVec.ofNat 64 nttHalfPNat) >>> 63)
  let mask := BitVec.ofNat 64 0 - neg
  xc - (BitVec.ofNat 64 nttPNat &&& mask)

theorem sntrupNTTToI64_spec (x : BitVec 64)
    (hx : BitVec.ult x (BitVec.ofNat 64 nttTwoPNat) = true) :
    let xc := sntrupNTTCanon x
    let r := sntrupNTTToI64 x
    r = (if BitVec.ult xc (BitVec.ofNat 64 nttHalfPNat) then xc else xc - BitVec.ofNat 64 nttPNat) ∧
      BitVec.sle (BitVec.ofInt 64 (-2305842970558988288)) r = true ∧
      BitVec.sle r (BitVec.ofNat 64 2305842970558988288) = true := by
  simp only [sntrupNTTToI64, sntrupNTTCanon, nttPNat, nttTwoPNat, nttHalfPNat] at hx ⊢
  bv_decide (config := { timeout := 30 })

#print axioms sntrupNTTToI64_spec

theorem sntrupNTT_roundtrip_i16 (v : BitVec 16) :
    sntrupNTTToI64 (sntrupNTTFromI16 v) = v.signExtend 64 := by
  simp only [sntrupNTTToI64, sntrupNTTFromI16, nttPNat, nttHalfPNat]
  bv_decide (config := { timeout := 30 })

#print axioms sntrupNTT_roundtrip_i16

-- =============================================================================
-- 5. Bitsliced GF(3) linear combination (g * f0 - f * g0 mod 3, 64 lanes)
-- =============================================================================

def sntrupR3LinCombPos (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64) : BitVec 64 :=
  let ap := (gp &&& fp0) ||| (gm &&& fm0)
  let am := (gm &&& fp0) ||| (gp &&& fm0)
  let bp := (fp &&& gm0) ||| (fm &&& gp0)
  let bm := (fm &&& gm0) ||| (fp &&& gp0)
  let s0 := ap ^^^ bp
  let s1 := am ^^^ bm
  (s0 &&& BitVec.not s1) ||| (am &&& bm)

def sntrupR3LinCombNeg (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64) : BitVec 64 :=
  let ap := (gp &&& fp0) ||| (gm &&& fm0)
  let am := (gm &&& fp0) ||| (gp &&& fm0)
  let bp := (fp &&& gm0) ||| (fm &&& gp0)
  let bm := (fm &&& gm0) ||| (fp &&& gp0)
  let s0 := ap ^^^ bp
  let s1 := am ^^^ bm
  (s1 &&& BitVec.not s0) ||| (ap &&& bp)

theorem sntrupR3LinComb_disjoint (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64)
    (hg : (gp &&& gm) = BitVec.ofNat 64 0)
    (hf : (fp &&& fm) = BitVec.ofNat 64 0)
    (hf0 : (fp0 &&& fm0) = BitVec.ofNat 64 0)
    (hg0 : (gp0 &&& gm0) = BitVec.ofNat 64 0) :
    (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 &&&
      sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0) = BitVec.ofNat 64 0 := by
  simp only [sntrupR3LinCombPos, sntrupR3LinCombNeg]
  bv_decide (config := { timeout := 30 })

#print axioms sntrupR3LinComb_disjoint

theorem sntrupR3LinComb_mask_comm (gp gm fp fm fp0 fm0 gp0 gm0 mask : BitVec 64) :
    (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 &&& mask) =
      sntrupR3LinCombPos (gp &&& mask) (gm &&& mask) (fp &&& mask) (fm &&& mask)
        (fp0 &&& mask) (fm0 &&& mask) (gp0 &&& mask) (gm0 &&& mask) ∧
    (sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0 &&& mask) =
      sntrupR3LinCombNeg (gp &&& mask) (gm &&& mask) (fp &&& mask) (fm &&& mask)
        (fp0 &&& mask) (fm0 &&& mask) (gp0 &&& mask) (gm0 &&& mask) := by
  simp only [sntrupR3LinCombPos, sntrupR3LinCombNeg]
  bv_decide (config := { timeout := 30 })

#print axioms sntrupR3LinComb_mask_comm

theorem sntrupR3LinComb_gf3_lane (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64)
    (hgp : BitVec.ule gp (BitVec.ofNat 64 1) = true)
    (hgm : BitVec.ule gm (BitVec.ofNat 64 1) = true)
    (hfp : BitVec.ule fp (BitVec.ofNat 64 1) = true)
    (hfm : BitVec.ule fm (BitVec.ofNat 64 1) = true)
    (hfp0 : BitVec.ule fp0 (BitVec.ofNat 64 1) = true)
    (hfm0 : BitVec.ule fm0 (BitVec.ofNat 64 1) = true)
    (hgp0 : BitVec.ule gp0 (BitVec.ofNat 64 1) = true)
    (hgm0 : BitVec.ule gm0 (BitVec.ofNat 64 1) = true)
    (hg : (gp &&& gm) = BitVec.ofNat 64 0)
    (hf : (fp &&& fm) = BitVec.ofNat 64 0)
    (hf0 : (fp0 &&& fm0) = BitVec.ofNat 64 0)
    (hg0 : (gp0 &&& gm0) = BitVec.ofNat 64 0) :
    let pos := (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0).truncate 8
    let neg := (sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0).truncate 8
    let g := gp.truncate 8 - gm.truncate 8
    let f := fp.truncate 8 - fm.truncate 8
    let f0 := fp0.truncate 8 - fm0.truncate 8
    let g0 := gp0.truncate 8 - gm0.truncate 8
    let lhs := pos - neg
    let rhs := g * f0 - f * g0
    BitVec.ule pos (BitVec.ofNat 8 1) = true ∧
      BitVec.ule neg (BitVec.ofNat 8 1) = true ∧
      (pos &&& neg) = BitVec.ofNat 8 0 ∧
      ((lhs == rhs) || (lhs == rhs + BitVec.ofNat 8 3) || (lhs == rhs - BitVec.ofNat 8 3)) = true := by
  simp only [sntrupR3LinCombPos, sntrupR3LinCombNeg]
  bv_decide (config := { timeout := 30 })

#print axioms sntrupR3LinComb_gf3_lane

private theorem sntrupR3LinComb_shr1 (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64) :
    (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 >>> 1) =
      sntrupR3LinCombPos (gp >>> 1) (gm >>> 1) (fp >>> 1) (fm >>> 1)
        (fp0 >>> 1) (fm0 >>> 1) (gp0 >>> 1) (gm0 >>> 1) ∧
    (sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0 >>> 1) =
      sntrupR3LinCombNeg (gp >>> 1) (gm >>> 1) (fp >>> 1) (fm >>> 1)
        (fp0 >>> 1) (fm0 >>> 1) (gp0 >>> 1) (gm0 >>> 1) := by
  simp only [sntrupR3LinCombPos, sntrupR3LinCombNeg]
  bv_decide (config := { timeout := 30 })

private theorem bv64_ushiftRight_zero (x : BitVec 64) : x >>> 0 = x := by
  bv_decide (config := { timeout := 30 })

private theorem bv64_ushiftRight_succ (x : BitVec 64) (k : Nat) :
    x >>> (k + 1) = (x >>> k) >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.pow_one]

theorem sntrupR3LinComb_shift_equiv (k : Nat) (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64) :
    (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 >>> k) =
      sntrupR3LinCombPos (gp >>> k) (gm >>> k) (fp >>> k) (fm >>> k)
        (fp0 >>> k) (fm0 >>> k) (gp0 >>> k) (gm0 >>> k) ∧
    (sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0 >>> k) =
      sntrupR3LinCombNeg (gp >>> k) (gm >>> k) (fp >>> k) (fm >>> k)
        (fp0 >>> k) (fm0 >>> k) (gp0 >>> k) (gm0 >>> k) := by
  induction k with
  | zero =>
    simp only [bv64_ushiftRight_zero]
    exact ⟨trivial, trivial⟩
  | succ m ih =>
    rw [bv64_ushiftRight_succ (sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0) m,
      bv64_ushiftRight_succ (sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0) m,
      bv64_ushiftRight_succ gp m, bv64_ushiftRight_succ gm m,
      bv64_ushiftRight_succ fp m, bv64_ushiftRight_succ fm m,
      bv64_ushiftRight_succ fp0 m, bv64_ushiftRight_succ fm0 m,
      bv64_ushiftRight_succ gp0 m, bv64_ushiftRight_succ gm0 m,
      ih.1, ih.2]
    exact sntrupR3LinComb_shr1 (gp >>> m) (gm >>> m) (fp >>> m) (fm >>> m)
      (fp0 >>> m) (fm0 >>> m) (gp0 >>> m) (gm0 >>> m)

#print axioms sntrupR3LinComb_shift_equiv

private theorem bv64_lane_ule_one (x : BitVec 64) :
    BitVec.ule (x &&& BitVec.ofNat 64 1) (BitVec.ofNat 64 1) = true := by
  bv_decide (config := { timeout := 30 })

private theorem bv64_lane_disjoint (x y : BitVec 64) (k : Nat)
    (h : (x &&& y) = BitVec.ofNat 64 0) :
    (((x >>> k) &&& BitVec.ofNat 64 1) &&& ((y >>> k) &&& BitVec.ofNat 64 1)) = BitVec.ofNat 64 0 := by
  have h1 : ∀ a b : BitVec 64, ((a &&& BitVec.ofNat 64 1) &&& (b &&& BitVec.ofNat 64 1)) =
      (a &&& b) &&& BitVec.ofNat 64 1 := by
    intro a b
    bv_decide (config := { timeout := 30 })
  have h2 : ∀ (n : Nat) (a b : BitVec 64), (a >>> n) &&& (b >>> n) = (a &&& b) >>> n := by
    intro n
    induction n with
    | zero =>
      intro a b
      rw [bv64_ushiftRight_zero, bv64_ushiftRight_zero, bv64_ushiftRight_zero]
    | succ m ih =>
      intro a b
      rw [bv64_ushiftRight_succ a m, bv64_ushiftRight_succ b m, bv64_ushiftRight_succ (a &&& b) m]
      have hshr1 : ∀ u v : BitVec 64, (u >>> 1) &&& (v >>> 1) = (u &&& v) >>> 1 := by
        intro u v
        bv_decide (config := { timeout := 30 })
      rw [hshr1, ih]
  have hz : ∀ n : Nat, (BitVec.ofNat 64 0 >>> n) = BitVec.ofNat 64 0 := by
    intro n
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp
  rw [h1, h2, h, hz]
  bv_decide (config := { timeout := 30 })

theorem sntrupR3LinComb_gf3_all_lanes (k : Nat) (gp gm fp fm fp0 fm0 gp0 gm0 : BitVec 64)
    (hg : (gp &&& gm) = BitVec.ofNat 64 0)
    (hf : (fp &&& fm) = BitVec.ofNat 64 0)
    (hf0 : (fp0 &&& fm0) = BitVec.ofNat 64 0)
    (hg0 : (gp0 &&& gm0) = BitVec.ofNat 64 0) :
    let posK := ((sntrupR3LinCombPos gp gm fp fm fp0 fm0 gp0 gm0 >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let negK := ((sntrupR3LinCombNeg gp gm fp fm fp0 fm0 gp0 gm0 >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let g := ((gp >>> k) &&& BitVec.ofNat 64 1).truncate 8 - ((gm >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let f := ((fp >>> k) &&& BitVec.ofNat 64 1).truncate 8 - ((fm >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let f0 := ((fp0 >>> k) &&& BitVec.ofNat 64 1).truncate 8 - ((fm0 >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let g0 := ((gp0 >>> k) &&& BitVec.ofNat 64 1).truncate 8 - ((gm0 >>> k) &&& BitVec.ofNat 64 1).truncate 8
    let lhs := posK - negK
    let rhs := g * f0 - f * g0
    BitVec.ule posK (BitVec.ofNat 8 1) = true ∧
      BitVec.ule negK (BitVec.ofNat 8 1) = true ∧
      (posK &&& negK) = BitVec.ofNat 8 0 ∧
      ((lhs == rhs) || (lhs == rhs + BitVec.ofNat 8 3) || (lhs == rhs - BitVec.ofNat 8 3)) = true := by
  have hsh := sntrupR3LinComb_shift_equiv k gp gm fp fm fp0 fm0 gp0 gm0
  have hmk := sntrupR3LinComb_mask_comm
    (gp >>> k) (gm >>> k) (fp >>> k) (fm >>> k)
    (fp0 >>> k) (fm0 >>> k) (gp0 >>> k) (gm0 >>> k)
    (BitVec.ofNat 64 1)
  have hlane := sntrupR3LinComb_gf3_lane
    ((gp >>> k) &&& BitVec.ofNat 64 1) ((gm >>> k) &&& BitVec.ofNat 64 1)
    ((fp >>> k) &&& BitVec.ofNat 64 1) ((fm >>> k) &&& BitVec.ofNat 64 1)
    ((fp0 >>> k) &&& BitVec.ofNat 64 1) ((fm0 >>> k) &&& BitVec.ofNat 64 1)
    ((gp0 >>> k) &&& BitVec.ofNat 64 1) ((gm0 >>> k) &&& BitVec.ofNat 64 1)
    (bv64_lane_ule_one _) (bv64_lane_ule_one _) (bv64_lane_ule_one _) (bv64_lane_ule_one _)
    (bv64_lane_ule_one _) (bv64_lane_ule_one _) (bv64_lane_ule_one _) (bv64_lane_ule_one _)
    (bv64_lane_disjoint gp gm k hg) (bv64_lane_disjoint fp fm k hf)
    (bv64_lane_disjoint fp0 fm0 k hf0) (bv64_lane_disjoint gp0 gm0 k hg0)
  dsimp only at hlane ⊢
  rw [hsh.1, hsh.2, hmk.1, hmk.2]
  exact hlane

#print axioms sntrupR3LinComb_gf3_all_lanes

-- =============================================================================
-- 6. Cyclic NTT / INTT algebraic correctness over Z / P Z (N = 2048 and N = 4096)
-- =============================================================================

def nttPInt : Int := Int.ofNat nttPNat

-- Primitive 4096-th and 2048-th roots of unity mod P and their inverses, matching
-- conservative/kem/sntrup/ntt_twiddles.go (sntrupNTTFwdTw / sntrupNTTInvTw) and
-- conservative/kem/sntrup/jumpdivsteps.go.
def nttW4096Nat : Nat := 2462668184272348822
def nttWI4096Nat : Nat := 2574970085829798175
def nttW2048Nat : Nat := (nttW4096Nat * nttW4096Nat) % nttPNat
def nttWI2048Nat : Nat := (nttWI4096Nat * nttWI4096Nat) % nttPNat
def nttW4Nat : Nat := 4446668614610668978
def nttWI4Nat : Nat := 165017326507307599

def nttInv4096Nat : Nat := 4610560041230008321
def nttInv2048Nat : Nat := 4609434141342040065

-- Public Montgomery constants matching jumpdivsteps.go and ntt_twiddles.go.
def nttRModPNat : Nat := 0x00000047fffffffc
def nttR3ModPNat : Nat := 0x32F96D91F99B8BBF
def nttW4MNat : Nat := 0x17368EC9F48D7899
def nttWI4MNat : Nat := 0x28C971240B728768
def nttW4096MNat : Nat := 0x30c6396dc05cbb19
def nttWI4096MNat : Nat := 0x24f7405de7c874f0

def nttPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => (x * nttPow x k) % nttPInt

def nttSum (n : Nat) (g : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => (nttSum k g + g k) % nttPInt

def nttBitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => nttBitRev k (x / 2) + (x % 2) * 2 ^ k

def liftFin {N : Nat} (hN : 0 < N) (f : Fin N → Int) (i : Nat) : Int :=
  f ⟨i % N, Nat.mod_lt i hN⟩

-- Gentleman-Sande (DIF) forward butterfly matching nttButterflyFwd in jumpdivsteps.go.
def sntrupGSButterfly (u v tw : Int) : Int × Int :=
  ((u + v) % nttPInt, ((u - v) * tw) % nttPInt)

-- Cooley-Tukey (DIT) inverse butterfly matching nttButterflyInv in jumpdivsteps.go.
def sntrupCTButterfly (u v twInv : Int) : Int × Int :=
  ((u + v * twInv) % nttPInt, (u - v * twInv) % nttPInt)

-- Fused radix-4 forward block (stages m = 2 and m = 1) matching nttR4BlockFwd in jumpdivsteps.go.
def sntrupR4BlockFwd (u0 u1 v0 v1 : Int) : Int × Int × Int × Int :=
  let t0 := (u0 + v0) % nttPInt
  let t1 := (u1 + v1) % nttPInt
  let t2 := (u0 - v0) % nttPInt
  let t3 := ((u1 - v1) * Int.ofNat nttW4Nat) % nttPInt
  ((t0 + t1) % nttPInt, (t0 - t1) % nttPInt, (t2 + t3) % nttPInt, (t2 - t3) % nttPInt)

-- Fused radix-4 inverse block (stages m = 1 and m = 2) matching nttR4BlockInv in jumpdivsteps.go.
def sntrupR4BlockInv (a0 a1 a2 a3 : Int) : Int × Int × Int × Int :=
  let t0 := (a0 + a1) % nttPInt
  let t1 := (a0 - a1) % nttPInt
  let t2 := (a2 + a3) % nttPInt
  let t3 := ((a2 - a3) * Int.ofNat nttWI4Nat) % nttPInt
  ((t0 + t2) % nttPInt, (t1 + t3) % nttPInt, (t0 - t2) % nttPInt, (t1 - t3) % nttPInt)

-- Single DIF forward layer s (0 <= s < L) for N = 2^L with half-length m = 2^(L - 1 - s).
-- Twiddle at offset j in [0, m) is w^(j * 2^s), matching sntrupNTTFwdTw[m + j].
def sntrupDIFLayer (L s : Nat) (w : Int) (f : Nat → Int) (idx : Nat) : Int :=
  let m := 2 ^ (L - 1 - s)
  let j := idx % (2 * m)
  if j < m then
    (f idx + f (idx + m)) % nttPInt
  else
    let j' := j - m
    ((f (idx - m) - f idx) * nttPow w (j' * 2 ^ s)) % nttPInt

-- Single DIT inverse layer s (0 <= s < L) for N = 2^L with half-length m = 2^(L - 1 - s).
-- Twiddle at offset j in [0, m) is wi^(j * 2^s), matching sntrupNTTInvTw[m + j].
def sntrupDITLayer (L s : Nat) (wi : Int) (f : Nat → Int) (idx : Nat) : Int :=
  let m := 2 ^ (L - 1 - s)
  let j := idx % (2 * m)
  if j < m then
    (f idx + f (idx + m) * nttPow wi (j * 2 ^ s)) % nttPInt
  else
    let j' := j - m
    (f (idx - m) - f idx * nttPow wi (j' * 2 ^ s)) % nttPInt

-- Apply DIF stages 0, 1, ..., k - 1 (from m = 2^(L-1) down to m = 2^(L-k)).
def sntrupDIFStages (L : Nat) (w : Int) : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | k + 1, f => sntrupDIFLayer L k w (sntrupDIFStages L w k f)

-- Apply DIT stages k - 1 down to 0 (from m = 2^(L-k) up to m = 2^(L-1)).
def sntrupDITStages (L : Nat) (wi : Int) : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | k + 1, f => sntrupDITStages L wi k (sntrupDITLayer L k wi f)

def sntrupDFT (N : Nat) (w : Int) (f : Nat → Int) (r : Nat) : Int :=
  nttSum N fun j => f j * nttPow w (r * j)

def sntrupCyclicConv (N : Nat) (a b : Nat → Int) (k : Nat) : Int :=
  nttSum N fun j => a j * b ((k + N - j % N) % N)

private theorem pos2048 : 0 < 2048 := by decide
private theorem pos4096 : 0 < 4096 := by decide

def sntrupNTT2048 (f : Fin 2048 → Int) (k : Fin 2048) : Int :=
  sntrupDIFStages 11 (Int.ofNat nttW2048Nat) 11 (liftFin pos2048 f) k.val

def sntrupINTT2048 (f : Fin 2048 → Int) (i : Fin 2048) : Int :=
  (sntrupDITStages 11 (Int.ofNat nttWI2048Nat) 11 (liftFin pos2048 f) i.val *
    Int.ofNat nttInv2048Nat) % nttPInt

def sntrupNTT4096 (f : Fin 4096 → Int) (k : Fin 4096) : Int :=
  sntrupDIFStages 12 (Int.ofNat nttW4096Nat) 12 (liftFin pos4096 f) k.val

def sntrupINTT4096 (f : Fin 4096 → Int) (i : Fin 4096) : Int :=
  (sntrupDITStages 12 (Int.ofNat nttWI4096Nat) 12 (liftFin pos4096 f) i.val *
    Int.ofNat nttInv4096Nat) % nttPInt

def sntrupPointwiseMul2048 (a b : Fin 2048 → Int) (k : Fin 2048) : Int :=
  (a k * b k) % nttPInt

def sntrupPointwiseMul4096 (a b : Fin 4096 → Int) (k : Fin 4096) : Int :=
  (a k * b k) % nttPInt

-- Private algebraic helpers over Z / P Z.

private theorem nttPow_mod (a b : Int) (hab : a % nttPInt = b % nttPInt) (m : Nat) :
    nttPow a m % nttPInt = nttPow b m % nttPInt := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [nttPow, Int.emod_emod]
    rw [Int.mul_emod a, Int.mul_emod b, hab, ih]

private theorem nttPow_add (r : Int) (a b : Nat) :
    nttPow r (a + b) % nttPInt = (nttPow r a * nttPow r b) % nttPInt := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    simp only [nttPow, Int.one_mul]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [nttPow, Int.emod_emod]
    rw [Int.mul_emod r (nttPow r (k + b)), ih, ← Int.mul_emod, ← Int.mul_assoc]
    rw [Int.mul_emod ((r * nttPow r k) % nttPInt), Int.emod_emod, ← Int.mul_emod]

private theorem nttPow_mul (r : Int) (a b : Nat) :
    nttPow r (a * b) % nttPInt = nttPow (nttPow r a) b % nttPInt := by
  induction b with
  | zero => simp only [Nat.mul_zero, nttPow]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (a * k) a, nttPow_add]
    simp only [nttPow, Int.emod_emod]
    rw [Int.mul_emod (nttPow r a) (nttPow r (a * k)), ih, ← Int.mul_emod]

private theorem nttPow_even (z r : Int) (hsq : (z * z) % nttPInt = r % nttPInt) (m : Nat) :
    nttPow z (2 * m) % nttPInt = nttPow r m % nttPInt := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [nttPow, Int.emod_emod]
    rw [Int.mul_emod z ((z * nttPow z (2 * k)) % nttPInt), Int.emod_emod, ← Int.mul_emod]
    rw [← Int.mul_assoc, Int.mul_emod (z * z), hsq, ih, ← Int.mul_emod]

private theorem nttPow_one (m : Nat) : nttPow 1 m % nttPInt = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    simp only [nttPow, Int.emod_emod, Int.one_mul]
    exact ih

private theorem nttPow_neg_one_odd (t : Nat) :
    nttPow (-1) (2 * t + 1) % nttPInt = (-1) % nttPInt := by
  induction t with
  | zero => decide
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hsq : nttPow (-1) 2 % nttPInt = 1 := by decide
    rw [h2, nttPow_add, Int.mul_emod, ih, hsq, Int.mul_one, Int.emod_emod]

private theorem nttPow_mul_inv (w wi : Int) (hinv : (w * wi) % nttPInt = 1) (e : Nat) :
    (nttPow w e * nttPow wi e) % nttPInt = 1 := by
  induction e with
  | zero =>
    simp only [nttPow]
    decide
  | succ k ih =>
    simp only [nttPow]
    rw [Int.mul_emod ((w * nttPow w k) % nttPInt), Int.emod_emod, Int.emod_emod, ← Int.mul_emod]
    have hre : (w * nttPow w k) * (wi * nttPow wi k) = (w * wi) * (nttPow w k * nttPow wi k) := by
      rw [Int.mul_assoc, Int.mul_left_comm (nttPow w k) wi (nttPow wi k), ← Int.mul_assoc]
    rw [hre, Int.mul_emod (w * wi), hinv, ih]
    decide

private theorem nttPow_full_one_of_half_neg_one {e : Nat} {r : Int}
    (hhalf : nttPow r (2 ^ e) % nttPInt = (-1) % nttPInt) :
    nttPow r (2 ^ (e + 1)) % nttPInt = 1 := by
  have h2 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by
    have hp := Nat.pow_succ 2 e
    omega
  rw [h2, nttPow_add, Int.mul_emod, hhalf, ← Int.mul_emod]
  decide

private theorem nttPow_mod_period {r : Int} {N : Nat}
    (_hN : 0 < N) (hper : nttPow r N % nttPInt = 1) (k : Nat) :
    nttPow r (k % N) % nttPInt = nttPow r k % nttPInt := by
  have hdm : k = k % N + N * (k / N) := by
    have h := Nat.div_add_mod k N
    omega
  have hk : nttPow r k % nttPInt = nttPow r (k % N + N * (k / N)) % nttPInt := by
    rw [← hdm]
  rw [hk, nttPow_add, Int.mul_emod (nttPow r (k % N)), nttPow_mul]
  have h1 : nttPow r N % nttPInt = (1 : Int) % nttPInt := by rw [hper]; decide
  rw [nttPow_mod _ 1 h1, nttPow_one, Int.mul_one, Int.emod_emod]

private theorem nttPow_ne_one_of_half_neg_one (e : Nat) (r : Int)
    (hhalf : nttPow r (2 ^ e) % nttPInt = (-1) % nttPInt)
    (k : Nat) (hk0 : 0 < k) (hkle : k < 2 ^ (e + 1)) :
    nttPow r k % nttPInt ≠ 1 := by
  induction e generalizing r k with
  | zero =>
    have h2 : 2 ^ 1 = 2 := rfl
    have hk1 : k = 1 := by omega
    subst hk1
    have h1 : 2 ^ 0 = 1 := rfl
    rw [h1] at hhalf
    rw [hhalf]
    decide
  | succ e ih =>
    by_cases heven : k % 2 = 0
    · have hk_eq : k = 2 * (k / 2) := by omega
      have hk0' : 0 < k / 2 := by omega
      have hpow : 2 ^ (e + 2) = 2 * 2 ^ (e + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hkle' : k / 2 < 2 ^ (e + 1) := by omega
      have hhalf' : nttPow (nttPow r 2) (2 ^ e) % nttPInt = (-1) % nttPInt := by
        rw [← nttPow_mul, Nat.mul_comm 2 (2 ^ e), ← Nat.pow_succ]
        exact hhalf
      rw [hk_eq, nttPow_mul]
      exact ih (nttPow r 2) hhalf' (k / 2) hk0' hkle'
    · intro h1
      have hk_eq : k = 2 * (k / 2) + 1 := by omega
      have h1' : nttPow r k % nttPInt = (1 : Int) % nttPInt := by rw [h1]; decide
      have hmul1 : nttPow r (k * 2 ^ (e + 1)) % nttPInt = 1 := by
        rw [nttPow_mul, nttPow_mod _ 1 h1', nttPow_one]
      have hmul2 : nttPow r (k * 2 ^ (e + 1)) % nttPInt = (-1) % nttPInt := by
        rw [Nat.mul_comm, nttPow_mul, nttPow_mod _ (-1) hhalf, hk_eq, nttPow_neg_one_odd]
      rw [hmul1] at hmul2
      have hne : (1 : Int) ≠ (-1) % nttPInt := by decide
      exact hne hmul2

private theorem nttPow_distinct_lt_pow2 (e : Nat) (r : Int)
    (hhalf : nttPow r (2 ^ e) % nttPInt = (-1) % nttPInt)
    (a b : Nat) (hab : a < b) (hb : b < 2 ^ (e + 1)) :
    nttPow r a % nttPInt ≠ nttPow r b % nttPInt := by
  intro heq
  have hfull : nttPow r (2 ^ (e + 1)) % nttPInt = 1 := nttPow_full_one_of_half_neg_one hhalf
  let c := 2 ^ (e + 1) - a
  let d := b - a
  have hac : a + c = 2 ^ (e + 1) := by omega
  have hbc : b + c = 2 ^ (e + 1) + d := by omega
  have hd0 : 0 < d := by omega
  have hdlt : d < 2 ^ (e + 1) := by omega
  have hmul : nttPow r (a + c) % nttPInt = nttPow r (b + c) % nttPInt := by
    rw [nttPow_add, nttPow_add, Int.mul_emod (nttPow r a), Int.mul_emod (nttPow r b), heq]
  rw [hac, hbc, hfull, nttPow_add, Int.mul_emod (nttPow r (2 ^ (e + 1))), hfull,
    Int.one_mul, Int.emod_emod] at hmul
  exact nttPow_ne_one_of_half_neg_one e r hhalf d hd0 hdlt hmul.symm

private theorem nttW4096_half_neg_one :
    nttPow (Int.ofNat nttW4096Nat) (2 ^ 11) % nttPInt = (-1) % nttPInt := by
  have s1 : nttPow 2462668184272348822 2048 % nttPInt = nttPow 3117988034827192157 1024 % nttPInt :=
    nttPow_even 2462668184272348822 3117988034827192157 (by decide) 1024
  have s2 : nttPow 3117988034827192157 1024 % nttPInt = nttPow 4532495299229587596 512 % nttPInt :=
    nttPow_even 3117988034827192157 4532495299229587596 (by decide) 512
  have s3 : nttPow 4532495299229587596 512 % nttPInt = nttPow 4415938960043164648 256 % nttPInt :=
    nttPow_even 4532495299229587596 4415938960043164648 (by decide) 256
  have s4 : nttPow 4415938960043164648 256 % nttPInt = nttPow 763137916175280961 128 % nttPInt :=
    nttPow_even 4415938960043164648 763137916175280961 (by decide) 128
  have s5 : nttPow 763137916175280961 128 % nttPInt = nttPow 1225119396442491183 64 % nttPInt :=
    nttPow_even 763137916175280961 1225119396442491183 (by decide) 64
  have s6 : nttPow 1225119396442491183 64 % nttPInt = nttPow 2614620971477356819 32 % nttPInt :=
    nttPow_even 1225119396442491183 2614620971477356819 (by decide) 32
  have s7 : nttPow 2614620971477356819 32 % nttPInt = nttPow 2885839737250956760 16 % nttPInt :=
    nttPow_even 2614620971477356819 2885839737250956760 (by decide) 16
  have s8 : nttPow 2885839737250956760 16 % nttPInt = nttPow 2100913635431973278 8 % nttPInt :=
    nttPow_even 2885839737250956760 2100913635431973278 (by decide) 8
  have s9 : nttPow 2100913635431973278 8 % nttPInt = nttPow 2043176325378052321 4 % nttPInt :=
    nttPow_even 2100913635431973278 2043176325378052321 (by decide) 4
  have s10 : nttPow 2043176325378052321 4 % nttPInt = nttPow 4446668614610668978 2 % nttPInt :=
    nttPow_even 2043176325378052321 4446668614610668978 (by decide) 2
  have s11 : nttPow 4446668614610668978 2 % nttPInt = (-1) % nttPInt := by decide
  change nttPow 2462668184272348822 2048 % nttPInt = (-1) % nttPInt
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]

private theorem nttW2048_half_neg_one :
    nttPow (Int.ofNat nttW2048Nat) (2 ^ 10) % nttPInt = (-1) % nttPInt := by
  have hsq : (Int.ofNat nttW4096Nat * Int.ofNat nttW4096Nat) % nttPInt =
      Int.ofNat nttW2048Nat % nttPInt := by decide
  have hev := nttPow_even (Int.ofNat nttW4096Nat) (Int.ofNat nttW2048Nat) hsq 1024
  have h2048 : 2 * 1024 = 2 ^ 11 := by decide
  have h1024 : 1024 = 2 ^ 10 := by decide
  rw [h2048] at hev
  rw [← h1024, ← hev]
  exact nttW4096_half_neg_one

private theorem nttW4096_pow1024_eq_w4 :
    nttPow (Int.ofNat nttW4096Nat) 1024 % nttPInt = Int.ofNat nttW4Nat := by
  have s1 : nttPow 2462668184272348822 1024 % nttPInt = nttPow 3117988034827192157 512 % nttPInt :=
    nttPow_even 2462668184272348822 3117988034827192157 (by decide) 512
  have s2 : nttPow 3117988034827192157 512 % nttPInt = nttPow 4532495299229587596 256 % nttPInt :=
    nttPow_even 3117988034827192157 4532495299229587596 (by decide) 256
  have s3 : nttPow 4532495299229587596 256 % nttPInt = nttPow 4415938960043164648 128 % nttPInt :=
    nttPow_even 4532495299229587596 4415938960043164648 (by decide) 128
  have s4 : nttPow 4415938960043164648 128 % nttPInt = nttPow 763137916175280961 64 % nttPInt :=
    nttPow_even 4415938960043164648 763137916175280961 (by decide) 64
  have s5 : nttPow 763137916175280961 64 % nttPInt = nttPow 1225119396442491183 32 % nttPInt :=
    nttPow_even 763137916175280961 1225119396442491183 (by decide) 32
  have s6 : nttPow 1225119396442491183 32 % nttPInt = nttPow 2614620971477356819 16 % nttPInt :=
    nttPow_even 1225119396442491183 2614620971477356819 (by decide) 16
  have s7 : nttPow 2614620971477356819 16 % nttPInt = nttPow 2885839737250956760 8 % nttPInt :=
    nttPow_even 2614620971477356819 2885839737250956760 (by decide) 8
  have s8 : nttPow 2885839737250956760 8 % nttPInt = nttPow 2100913635431973278 4 % nttPInt :=
    nttPow_even 2885839737250956760 2100913635431973278 (by decide) 4
  have s9 : nttPow 2100913635431973278 4 % nttPInt = nttPow 2043176325378052321 2 % nttPInt :=
    nttPow_even 2100913635431973278 2043176325378052321 (by decide) 2
  have s10 : nttPow 2043176325378052321 2 % nttPInt = Int.ofNat nttW4Nat := by decide
  change nttPow 2462668184272348822 1024 % nttPInt = Int.ofNat nttW4Nat
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

private theorem nttWI4096_pow1024_eq_wi4 :
    nttPow (Int.ofNat nttWI4096Nat) 1024 % nttPInt = Int.ofNat nttWI4Nat := by
  have hinv : (Int.ofNat nttW4096Nat * Int.ofNat nttWI4096Nat) % nttPInt = 1 := by decide
  have hp0 := nttPow_mul_inv (Int.ofNat nttW4096Nat) (Int.ofNat nttWI4096Nat) hinv 1024
  have hp : (Int.ofNat nttW4Nat * nttPow (Int.ofNat nttWI4096Nat) 1024) % nttPInt = 1 := by
    rw [Int.mul_emod (Int.ofNat nttW4Nat)]
    have hw4m : Int.ofNat nttW4Nat % nttPInt = Int.ofNat nttW4Nat := by decide
    rw [hw4m, ← nttW4096_pow1024_eq_w4, ← Int.mul_emod]
    exact hp0
  have hw4inv : (Int.ofNat nttWI4Nat * Int.ofNat nttW4Nat) % nttPInt = 1 := by decide
  have h1 : (Int.ofNat nttWI4Nat * (Int.ofNat nttW4Nat * nttPow (Int.ofNat nttWI4096Nat) 1024)) % nttPInt =
      Int.ofNat nttWI4Nat % nttPInt := by
    rw [Int.mul_emod (Int.ofNat nttWI4Nat), hp, Int.mul_one, Int.emod_emod]
  rw [← Int.mul_assoc, Int.mul_emod (Int.ofNat nttWI4Nat * Int.ofNat nttW4Nat), hw4inv,
    Int.one_mul, Int.emod_emod] at h1
  have hwi4mod : Int.ofNat nttWI4Nat % nttPInt = Int.ofNat nttWI4Nat := by decide
  rw [h1, hwi4mod]

theorem sntrupNTT_w4096_order :
    nttPow (Int.ofNat nttW4096Nat) 2048 % nttPInt = Int.ofNat (nttPNat - 1) ∧
      nttPow (Int.ofNat nttW4096Nat) 4096 % nttPInt = 1 := by
  have hneg : (-1 : Int) % nttPInt = Int.ofNat (nttPNat - 1) := by decide
  have h2048 : (2 ^ 11 : Nat) = 2048 := by decide
  have h4096 : (2 ^ (11 + 1) : Nat) = 4096 := by decide
  constructor
  · have h := nttW4096_half_neg_one
    rw [h2048, hneg] at h
    exact h
  · have h := nttPow_full_one_of_half_neg_one nttW4096_half_neg_one
    rw [h4096] at h
    exact h

#print axioms sntrupNTT_w4096_order

theorem sntrupNTT_w2048_order :
    nttPow (Int.ofNat nttW2048Nat) 1024 % nttPInt = Int.ofNat (nttPNat - 1) ∧
      nttPow (Int.ofNat nttW2048Nat) 2048 % nttPInt = 1 := by
  have hneg : (-1 : Int) % nttPInt = Int.ofNat (nttPNat - 1) := by decide
  have h1024 : (2 ^ 10 : Nat) = 1024 := by decide
  have h2048 : (2 ^ (10 + 1) : Nat) = 2048 := by decide
  constructor
  · have h := nttW2048_half_neg_one
    rw [h1024, hneg] at h
    exact h
  · have h := nttPow_full_one_of_half_neg_one nttW2048_half_neg_one
    rw [h2048] at h
    exact h

#print axioms sntrupNTT_w2048_order

private theorem nttW2048_pow512_eq_w4 :
    nttPow (Int.ofNat nttW2048Nat) 512 % nttPInt = Int.ofNat nttW4Nat := by
  have hsq : (Int.ofNat nttW4096Nat * Int.ofNat nttW4096Nat) % nttPInt =
      Int.ofNat nttW2048Nat % nttPInt := by decide
  have hev := nttPow_even (Int.ofNat nttW4096Nat) (Int.ofNat nttW2048Nat) hsq 512
  rw [← hev]
  exact nttW4096_pow1024_eq_w4

private theorem nttWI2048_pow512_eq_wi4 :
    nttPow (Int.ofNat nttWI2048Nat) 512 % nttPInt = Int.ofNat nttWI4Nat := by
  have hsq : (Int.ofNat nttWI4096Nat * Int.ofNat nttWI4096Nat) % nttPInt =
      Int.ofNat nttWI2048Nat % nttPInt := by decide
  have hev := nttPow_even (Int.ofNat nttWI4096Nat) (Int.ofNat nttWI2048Nat) hsq 512
  rw [← hev]
  exact nttWI4096_pow1024_eq_wi4

theorem sntrupNTT_roots_inv_and_mont :
    (nttW4096Nat * nttWI4096Nat) % nttPNat = 1 ∧
      (nttW2048Nat * nttWI2048Nat) % nttPNat = 1 ∧
      (4096 * nttInv4096Nat) % nttPNat = 1 ∧
      nttInv4096Nat = nttPNat - ((nttPNat - 1) >>> 12) ∧
      (2048 * nttInv2048Nat) % nttPNat = 1 ∧
      nttInv2048Nat = nttPNat - ((nttPNat - 1) >>> 11) ∧
      (nttW4096Nat * 2 ^ 64) % nttPNat = nttW4096MNat ∧
      (nttWI4096Nat * 2 ^ 64) % nttPNat = nttWI4096MNat ∧
      (nttW4Nat * 2 ^ 64) % nttPNat = nttW4MNat ∧
      (nttWI4Nat * 2 ^ 64) % nttPNat = nttWI4MNat ∧
      2 ^ 64 % nttPNat = nttRModPNat ∧
      2 ^ 192 % nttPNat = nttR3ModPNat ∧
      nttPow (Int.ofNat nttW4096Nat) 1024 % nttPInt = Int.ofNat nttW4Nat ∧
      nttPow (Int.ofNat nttWI4096Nat) 1024 % nttPInt = Int.ofNat nttWI4Nat ∧
      nttPow (Int.ofNat nttW2048Nat) 512 % nttPInt = Int.ofNat nttW4Nat ∧
      nttPow (Int.ofNat nttWI2048Nat) 512 % nttPInt = Int.ofNat nttWI4Nat := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    nttW4096_pow1024_eq_w4, nttWI4096_pow1024_eq_wi4,
    nttW2048_pow512_eq_w4, nttWI2048_pow512_eq_wi4⟩

#print axioms sntrupNTT_roots_inv_and_mont

theorem sntrupNTT_mont_scale_cancel (N invN c s scale res : Nat)
    (hInv : (N * invN) % nttPNat = 1)
    (hScale : (scale * 2 ^ 64) % nttPNat = (invN * nttR3ModPNat) % nttPNat)
    (hPt : (s * 2 ^ 64) % nttPNat = (N * c) % nttPNat)
    (hRes : (res * 2 ^ 64) % nttPNat = (s * scale) % nttPNat) :
    res % nttPNat = c % nttPNat := by
  have hR3 : nttR3ModPNat % nttPNat = (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) % nttPNat := by decide
  have hrInv : (1152921465952141636 * 2 ^ 64) % nttPNat = 1 := by decide
  have hStep : (res * (2 ^ 64 * (2 ^ 64 * 2 ^ 64))) % nttPNat =
      (c * (2 ^ 64 * (2 ^ 64 * 2 ^ 64))) % nttPNat := by
    have h1 : (res * (2 ^ 64 * (2 ^ 64 * 2 ^ 64))) % nttPNat =
        ((s * scale) * (2 ^ 64 * 2 ^ 64)) % nttPNat := by
      rw [← Nat.mul_assoc, Nat.mul_mod (res * 2 ^ 64), hRes, ← Nat.mul_mod (s * scale)]
    rw [h1]
    have h2 : s * scale * (2 ^ 64 * 2 ^ 64) = (s * 2 ^ 64) * (scale * 2 ^ 64) := by ac_rfl
    rw [h2, Nat.mul_mod (s * 2 ^ 64), hPt, hScale, ← Nat.mul_mod]
    have h3 : (N * c) * (invN * nttR3ModPNat) = (N * invN) * (c * nttR3ModPNat) := by ac_rfl
    rw [h3, Nat.mul_mod (N * invN), hInv, Nat.one_mul, Nat.mod_mod]
    rw [Nat.mul_mod c nttR3ModPNat, hR3, ← Nat.mul_mod]
  have hCancel : ∀ x y : Nat, (x * 2 ^ 64) % nttPNat = (y * 2 ^ 64) % nttPNat →
      x % nttPNat = y % nttPNat := by
    intro x y hxy
    have hx : (x * (2 ^ 64 * 1152921465952141636)) % nttPNat =
        (y * (2 ^ 64 * 1152921465952141636)) % nttPNat := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_mod (x * 2 ^ 64), Nat.mul_mod (y * 2 ^ 64), hxy]
    rw [Nat.mul_comm (2 ^ 64) 1152921465952141636, Nat.mul_mod x, Nat.mul_mod y, hrInv,
      Nat.mul_one, Nat.mul_one, Nat.mod_mod, Nat.mod_mod] at hx
    exact hx
  apply hCancel
  apply hCancel
  apply hCancel
  have hL : res * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 = res * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by ac_rfl
  have hR : c * 2 ^ 64 * 2 ^ 64 * 2 ^ 64 = c * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) := by ac_rfl
  rw [hL, hR]
  exact hStep

#print axioms sntrupNTT_mont_scale_cancel

theorem sntrupNTT_w4096_powers_distinct (i j : Fin 4096) (hij : i ≠ j) :
    nttPow (Int.ofNat nttW4096Nat) i.val % nttPInt ≠
      nttPow (Int.ofNat nttW4096Nat) j.val % nttPInt := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · exact nttPow_distinct_lt_pow2 11 (Int.ofNat nttW4096Nat) nttW4096_half_neg_one i.val j.val hlt j.isLt
  · have hgt : j.val < i.val := by omega
    intro heq
    exact nttPow_distinct_lt_pow2 11 (Int.ofNat nttW4096Nat) nttW4096_half_neg_one j.val i.val hgt i.isLt heq.symm

#print axioms sntrupNTT_w4096_powers_distinct

theorem sntrupNTT_w2048_powers_distinct (i j : Fin 2048) (hij : i ≠ j) :
    nttPow (Int.ofNat nttW2048Nat) i.val % nttPInt ≠
      nttPow (Int.ofNat nttW2048Nat) j.val % nttPInt := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · exact nttPow_distinct_lt_pow2 10 (Int.ofNat nttW2048Nat) nttW2048_half_neg_one i.val j.val hlt j.isLt
  · have hgt : j.val < i.val := by omega
    intro heq
    exact nttPow_distinct_lt_pow2 10 (Int.ofNat nttW2048Nat) nttW2048_half_neg_one j.val i.val hgt i.isLt heq.symm

#print axioms sntrupNTT_w2048_powers_distinct

-- Butterfly algebraic inversion and linearity over Z / P Z.

theorem sntrupGS_CT_butterfly_inversion (u v tw twInv : Int)
    (htw : (tw * twInv) % nttPInt = 1) :
    let p := sntrupGSButterfly u v tw
    let g := sntrupCTButterfly p.1 p.2 twInv
    g.1 % nttPInt = (2 * u) % nttPInt ∧ g.2 % nttPInt = (2 * v) % nttPInt := by
  simp only [sntrupGSButterfly, sntrupCTButterfly]
  have hmul : (((u - v) * tw) % nttPInt * twInv) % nttPInt = (u - v) % nttPInt := by
    rw [Int.mul_emod ((u - v) * tw % nttPInt), Int.emod_emod, ← Int.mul_emod]
    rw [Int.mul_assoc (u - v) tw twInv, Int.mul_emod (u - v), htw, Int.mul_one, Int.emod_emod]
  constructor
  · rw [Int.emod_emod, Int.add_emod ((u + v) % nttPInt), Int.emod_emod, hmul, ← Int.add_emod]
    have h1 : (u + v) + (u - v) = 2 * u := by omega
    rw [h1]
  · rw [Int.emod_emod, Int.sub_emod ((u + v) % nttPInt), Int.emod_emod, hmul, ← Int.sub_emod]
    have h2 : (u + v) - (u - v) = 2 * v := by omega
    rw [h2]

#print axioms sntrupGS_CT_butterfly_inversion

theorem sntrupCT_GS_butterfly_inversion (u v tw twInv : Int)
    (htw : (tw * twInv) % nttPInt = 1) :
    let p := sntrupCTButterfly u v twInv
    let g := sntrupGSButterfly p.1 p.2 tw
    g.1 % nttPInt = (2 * u) % nttPInt ∧ g.2 % nttPInt = (2 * v) % nttPInt := by
  simp only [sntrupGSButterfly, sntrupCTButterfly]
  constructor
  · rw [Int.emod_emod, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    have h1 : (u + v * twInv) + (u - v * twInv) = 2 * u := by omega
    rw [h1]
  · rw [Int.emod_emod, Int.mul_emod, Int.sub_emod, Int.emod_emod, Int.emod_emod,
      ← Int.sub_emod, ← Int.mul_emod]
    have hdiff : (u + v * twInv) - (u - v * twInv) = (2 * v) * twInv := by
      have h2v : (2 : Int) * v = v + v := by omega
      rw [h2v, Int.add_mul]
      omega
    rw [hdiff, Int.mul_assoc (2 * v) twInv tw, Int.mul_comm twInv tw,
      Int.mul_emod (2 * v), htw, Int.mul_one, Int.emod_emod]

#print axioms sntrupCT_GS_butterfly_inversion

theorem sntrupGSButterfly_linear (u1 v1 u2 v2 tw : Int) :
    let p1 := sntrupGSButterfly u1 v1 tw
    let p2 := sntrupGSButterfly u2 v2 tw
    let ps := sntrupGSButterfly (u1 + u2) (v1 + v2) tw
    ps.1 % nttPInt = (p1.1 + p2.1) % nttPInt ∧ ps.2 % nttPInt = (p1.2 + p2.2) % nttPInt := by
  simp only [sntrupGSButterfly]
  constructor
  · rw [Int.emod_emod, ← Int.add_emod]
    have h : (u1 + u2) + (v1 + v2) = (u1 + v1) + (u2 + v2) := by omega
    rw [h]
  · rw [Int.emod_emod, ← Int.add_emod]
    have h : ((u1 + u2) - (v1 + v2)) * tw = (u1 - v1) * tw + (u2 - v2) * tw := by
      rw [← Int.add_mul]
      congr 1
      omega
    rw [h]

#print axioms sntrupGSButterfly_linear

theorem sntrupCTButterfly_linear (u1 v1 u2 v2 twInv : Int) :
    let p1 := sntrupCTButterfly u1 v1 twInv
    let p2 := sntrupCTButterfly u2 v2 twInv
    let ps := sntrupCTButterfly (u1 + u2) (v1 + v2) twInv
    ps.1 % nttPInt = (p1.1 + p2.1) % nttPInt ∧ ps.2 % nttPInt = (p1.2 + p2.2) % nttPInt := by
  simp only [sntrupCTButterfly]
  constructor
  · rw [Int.emod_emod, ← Int.add_emod]
    have h : (u1 + u2) + (v1 + v2) * twInv = (u1 + v1 * twInv) + (u2 + v2 * twInv) := by
      rw [Int.add_mul]
      omega
    rw [h]
  · rw [Int.emod_emod, ← Int.add_emod]
    have h : (u1 + u2) - (v1 + v2) * twInv = (u1 - v1 * twInv) + (u2 - v2 * twInv) := by
      rw [Int.add_mul]
      omega
    rw [h]

#print axioms sntrupCTButterfly_linear

-- Equivalence of fused radix-4 blocks (nttR4BlockFwd / nttR4BlockInv) to bottom two stages.

theorem sntrupR4BlockFwd_eq_two_stages (u0 u1 v0 v1 : Int) :
    let b0 := sntrupGSButterfly u0 v0 1
    let b1 := sntrupGSButterfly u1 v1 (Int.ofNat nttW4Nat)
    let c0 := sntrupGSButterfly b0.1 b1.1 1
    let c1 := sntrupGSButterfly b0.2 b1.2 1
    let r := sntrupR4BlockFwd u0 u1 v0 v1
    r.1 % nttPInt = c0.1 % nttPInt ∧
      r.2.1 % nttPInt = c0.2 % nttPInt ∧
      r.2.2.1 % nttPInt = c1.1 % nttPInt ∧
      r.2.2.2 % nttPInt = c1.2 % nttPInt := by
  dsimp only [sntrupR4BlockFwd, sntrupGSButterfly]
  simp only [Int.mul_one, Int.emod_emod]
  exact ⟨trivial, trivial, trivial, trivial⟩

#print axioms sntrupR4BlockFwd_eq_two_stages

theorem sntrupR4BlockInv_eq_two_stages (a0 a1 a2 a3 : Int) :
    let b0 := sntrupCTButterfly a0 a1 1
    let b1 := sntrupCTButterfly a2 a3 1
    let c0 := sntrupCTButterfly b0.1 b1.1 1
    let c1 := sntrupCTButterfly b0.2 b1.2 (Int.ofNat nttWI4Nat)
    let r := sntrupR4BlockInv a0 a1 a2 a3
    r.1 % nttPInt = c0.1 % nttPInt ∧
      r.2.1 % nttPInt = c1.1 % nttPInt ∧
      r.2.2.1 % nttPInt = c0.2 % nttPInt ∧
      r.2.2.2 % nttPInt = c1.2 % nttPInt := by
  dsimp only [sntrupR4BlockInv, sntrupCTButterfly]
  have hm : ((a2 - a3) * Int.ofNat nttWI4Nat) % nttPInt =
      ((a2 - a3) % nttPInt * Int.ofNat nttWI4Nat) % nttPInt := by
    rw [Int.mul_emod ((a2 - a3) % nttPInt), Int.emod_emod, ← Int.mul_emod]
  simp only [Int.mul_one, Int.emod_emod]
  refine ⟨trivial, ?_, trivial, ?_⟩
  · rw [Int.add_emod ((a0 - a1) % nttPInt), Int.add_emod ((a0 - a1) % nttPInt), ← hm]
    simp only [Int.emod_emod]
  · rw [Int.sub_emod ((a0 - a1) % nttPInt), Int.sub_emod ((a0 - a1) % nttPInt), ← hm]
    simp only [Int.emod_emod]

#print axioms sntrupR4BlockInv_eq_two_stages

theorem sntrupR4Block_inversion (u0 u1 v0 v1 : Int) :
    let f := sntrupR4BlockFwd u0 u1 v0 v1
    let g := sntrupR4BlockInv f.1 f.2.1 f.2.2.1 f.2.2.2
    g.1 % nttPInt = (4 * u0) % nttPInt ∧
      g.2.1 % nttPInt = (4 * u1) % nttPInt ∧
      g.2.2.1 % nttPInt = (4 * v0) % nttPInt ∧
      g.2.2.2 % nttPInt = (4 * v1) % nttPInt := by
  have hw4 : (Int.ofNat nttW4Nat * Int.ofNat nttWI4Nat) % nttPInt = 1 := by decide
  have h1 : ((1 : Int) * 1) % nttPInt = 1 := by decide
  let t0 := (u0 + v0) % nttPInt
  let t1 := (u1 + v1) % nttPInt
  let t2 := (u0 - v0) % nttPInt
  let t3 := ((u1 - v1) * Int.ofNat nttW4Nat) % nttPInt
  have hc0 := sntrupGS_CT_butterfly_inversion t0 t1 1 1 h1
  have hc1 := sntrupGS_CT_butterfly_inversion t2 t3 1 1 h1
  simp only [sntrupGSButterfly, sntrupCTButterfly, Int.mul_one, Int.emod_emod] at hc0 hc1
  have ht01 : ((t0 + t1) % nttPInt + (t0 - t1) % nttPInt) % nttPInt = (2 * (u0 + v0)) % nttPInt := by
    rw [hc0.1]
    simp only [t0]
    rw [Int.mul_emod 2, Int.emod_emod, ← Int.mul_emod]
  have ht02 : ((t0 + t1) % nttPInt - (t0 - t1) % nttPInt) % nttPInt = (2 * (u1 + v1)) % nttPInt := by
    rw [hc0.2]
    simp only [t1]
    rw [Int.mul_emod 2, Int.emod_emod, ← Int.mul_emod]
  have ht21 : ((t2 + t3) % nttPInt + (t2 - t3) % nttPInt) % nttPInt = (2 * (u0 - v0)) % nttPInt := by
    rw [hc1.1]
    simp only [t2]
    rw [Int.mul_emod 2, Int.emod_emod, ← Int.mul_emod]
  have ht22 : (((t2 + t3) % nttPInt - (t2 - t3) % nttPInt) % nttPInt * Int.ofNat nttWI4Nat) % nttPInt =
      (2 * (u1 - v1)) % nttPInt := by
    rw [Int.mul_emod (((t2 + t3) % nttPInt - (t2 - t3) % nttPInt) % nttPInt), Int.emod_emod, hc1.2]
    simp only [t3]
    rw [← Int.mul_emod, Int.mul_emod (2 * _), Int.mul_emod 2, Int.emod_emod, ← Int.mul_emod 2, ← Int.mul_emod]
    have hre : 2 * ((u1 - v1) * Int.ofNat nttW4Nat) * Int.ofNat nttWI4Nat =
        (2 * (u1 - v1)) * (Int.ofNat nttW4Nat * Int.ofNat nttWI4Nat) := by ac_rfl
    rw [hre, Int.mul_emod (2 * (u1 - v1)), hw4, Int.mul_one, Int.emod_emod]
  have h1a : (((t0 + t1) % nttPInt + (t0 - t1) % nttPInt) % nttPInt +
      ((t2 + t3) % nttPInt + (t2 - t3) % nttPInt) % nttPInt) % nttPInt = (4 * u0) % nttPInt := by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ht01, ht21, ← Int.add_emod]
    congr 1; omega
  have h1b : (((t0 + t1) % nttPInt - (t0 - t1) % nttPInt) % nttPInt +
      (((t2 + t3) % nttPInt - (t2 - t3) % nttPInt) % nttPInt * Int.ofNat nttWI4Nat) % nttPInt) % nttPInt = (4 * u1) % nttPInt := by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ht02, ht22, ← Int.add_emod]
    congr 1; omega
  have h1c : (((t0 + t1) % nttPInt + (t0 - t1) % nttPInt) % nttPInt -
      ((t2 + t3) % nttPInt + (t2 - t3) % nttPInt) % nttPInt) % nttPInt = (4 * v0) % nttPInt := by
    rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ht01, ht21, ← Int.sub_emod]
    congr 1; omega
  have h1d : (((t0 + t1) % nttPInt - (t0 - t1) % nttPInt) % nttPInt -
      (((t2 + t3) % nttPInt - (t2 - t3) % nttPInt) % nttPInt * Int.ofNat nttWI4Nat) % nttPInt) % nttPInt = (4 * v1) % nttPInt := by
    rw [Int.sub_emod, Int.emod_emod, Int.emod_emod, ht02, ht22, ← Int.sub_emod]
    congr 1; omega
  dsimp only [sntrupR4BlockFwd, sntrupR4BlockInv]
  simp only [Int.emod_emod]
  have ht22' : (((t2 + t3) % nttPInt - (t2 - t3) % nttPInt) * Int.ofNat nttWI4Nat) % nttPInt =
      (((t2 + t3) % nttPInt - (t2 - t3) % nttPInt) % nttPInt * Int.ofNat nttWI4Nat) % nttPInt := by
    rw [Int.mul_emod ((_ - _) % nttPInt), Int.emod_emod, ← Int.mul_emod]
  refine ⟨h1a, ?_, h1c, ?_⟩
  · rw [ht22']; exact h1b
  · rw [ht22']; exact h1d

#print axioms sntrupR4Block_inversion

-- Generic multi-layer algebraic inversion, DFT evaluation, and cyclic convolution over Z / P Z.

private theorem nttSum_congr (n : Nat) (g1 g2 : Nat → Int)
    (h : ∀ m : Nat, m < n → g1 m % nttPInt = g2 m % nttPInt) :
    nttSum n g1 % nttPInt = nttSum n g2 % nttPInt := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [nttSum, Int.emod_emod]
    rw [Int.add_emod (nttSum k g1), Int.add_emod (nttSum k g2)]
    rw [ih (fun m hm => h m (by omega)), h k (by omega)]

private theorem nttSum_scale_left (n : Nat) (c : Int) (g : Nat → Int) :
    nttSum n (fun m => c * g m) % nttPInt = (c * nttSum n g) % nttPInt := by
  induction n with
  | zero => simp [nttSum]
  | succ k ih =>
    simp only [nttSum, Int.emod_emod]
    rw [Int.add_emod (nttSum k (fun m => c * g m)), ih, ← Int.add_emod, ← Int.mul_add]
    rw [Int.mul_emod c ((nttSum k g + g k) % nttPInt), Int.emod_emod, ← Int.mul_emod]

private theorem nttSum_scale_right (n : Nat) (c : Int) (g : Nat → Int) :
    nttSum n (fun m => g m * c) % nttPInt = (nttSum n g * c) % nttPInt := by
  have h1 : nttSum n (fun m => g m * c) % nttPInt = nttSum n (fun m => c * g m) % nttPInt :=
    nttSum_congr n _ _ fun m _ => by rw [Int.mul_comm]
  rw [h1, nttSum_scale_left, Int.mul_comm]

private theorem nttSum_add (n : Nat) (g1 g2 : Nat → Int) :
    nttSum n (fun m => g1 m + g2 m) % nttPInt = (nttSum n g1 + nttSum n g2) % nttPInt := by
  induction n with
  | zero => simp [nttSum]
  | succ k ih =>
    simp only [nttSum, Int.emod_emod]
    rw [Int.add_emod (nttSum k _), ih, ← Int.add_emod]
    rw [Int.add_emod ((nttSum k g1 + g1 k) % nttPInt), Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; omega

private theorem nttSum_sub (n : Nat) (g1 g2 : Nat → Int) :
    nttSum n (fun m => g1 m - g2 m) % nttPInt = (nttSum n g1 - nttSum n g2) % nttPInt := by
  induction n with
  | zero => simp [nttSum]
  | succ k ih =>
    simp only [nttSum, Int.emod_emod]
    rw [Int.add_emod (nttSum k _), ih, ← Int.add_emod]
    rw [Int.sub_emod ((nttSum k g1 + g1 k) % nttPInt), Int.emod_emod, Int.emod_emod, ← Int.sub_emod]
    congr 1; omega

private theorem nttSum_double (n : Nat) (g : Nat → Int) :
    nttSum (2 * n) g % nttPInt =
      (nttSum n (fun m => g (2 * m)) + nttSum n (fun m => g (2 * m + 1))) % nttPInt := by
  induction n with
  | zero => simp [nttSum]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [nttSum, Int.emod_emod]
    rw [Int.add_emod ((nttSum (2 * k) g + g (2 * k)) % nttPInt), Int.emod_emod]
    rw [Int.add_emod (nttSum (2 * k) g), ih]
    rw [← Int.add_emod (nttSum k (fun m => g (2 * m)) + nttSum k (fun m => g (2 * m + 1))) (g (2 * k))]
    rw [← Int.add_emod, ← Int.add_emod]
    congr 1; omega

private theorem nttSum_split (a b : Nat) (g : Nat → Int) :
    nttSum (a + b) g % nttPInt = (nttSum a g + nttSum b (fun k => g (a + k))) % nttPInt := by
  induction b with
  | zero => simp [nttSum]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [nttSum, Int.emod_emod]
    rw [Int.add_emod (nttSum (a + k) g), ih, ← Int.add_emod]
    rw [Int.add_emod (nttSum a g) ((nttSum k _ + _) % nttPInt), Int.emod_emod, ← Int.add_emod]
    congr 1; omega

private theorem nttSum_comm (m n : Nat) (g : Nat → Nat → Int) :
    nttSum m (fun i => nttSum n (fun j => g i j)) % nttPInt =
      nttSum n (fun j => nttSum m (fun i => g i j)) % nttPInt := by
  induction m with
  | zero =>
    simp only [nttSum]
    symm
    have hz : nttSum n (fun _ => (0 : Int)) % nttPInt = 0 := by
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [nttSum, Int.emod_emod, Int.add_zero]
        exact ih
    exact hz
  | succ k ih =>
    simp only [nttSum, Int.emod_emod]
    rw [Int.add_emod (nttSum k _), ih, ← Int.add_emod]
    rw [← nttSum_add]
    exact nttSum_congr n _ _ fun j _ => by simp only [nttSum, Int.emod_emod]

private theorem nttSum_shift_mod (N j : Nat) (hj : j < N) (g : Nat → Int) :
    nttSum N (fun k => g ((k + N - j) % N)) % nttPInt = nttSum N g % nttPInt := by
  have hsplit1 : N = j + (N - j) := by omega
  have hsplit2 : N = (N - j) + j := by omega
  have hL : nttSum N (fun k => g ((k + N - j) % N)) % nttPInt =
      (nttSum j (fun k => g ((k + N - j) % N)) + nttSum (N - j) (fun k => g ((j + k + N - j) % N))) % nttPInt := by
    have h := nttSum_split j (N - j) (fun k => g ((k + N - j) % N))
    rw [← hsplit1] at h
    exact h
  have hR : nttSum N g % nttPInt = (nttSum (N - j) g + nttSum j (fun k => g ((N - j) + k))) % nttPInt := by
    have h := nttSum_split (N - j) j g
    rw [← hsplit2] at h
    exact h
  have hp1 : nttSum j (fun k => g ((k + N - j) % N)) % nttPInt =
      nttSum j (fun k => g ((N - j) + k)) % nttPInt := by
    apply nttSum_congr
    intro k hk
    have hmod : (k + N - j) % N = (N - j) + k := by
      have h1 : k + N - j = (N - j) + k := by omega
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  have hp2 : nttSum (N - j) (fun k => g ((j + k + N - j) % N)) % nttPInt =
      nttSum (N - j) g % nttPInt := by
    apply nttSum_congr
    intro k hk
    have hmod : (j + k + N - j) % N = k := by
      have h1 : j + k + N - j = k + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
  rw [hL, hR, Int.add_emod, hp1, hp2, ← Int.add_emod, Int.add_comm]

private theorem sntrupDIFLayer_congr (L s : Nat) (w : Int) (a b : Nat → Int)
    (hs : s < L)
    (hab : ∀ i : Nat, i < 2 ^ L → a i % nttPInt = b i % nttPInt)
    (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDIFLayer L s w a idx % nttPInt = sntrupDIFLayer L s w b idx % nttPInt := by
  simp only [sntrupDIFLayer]
  have hm_pos : 0 < 2 ^ (L - 1 - s) := Nat.pow_pos (by decide)
  have h2m_dvd : 2 * 2 ^ (L - 1 - s) ∣ 2 ^ L := by
    have hpow : 2 ^ L = 2 ^ (L - 1 - s) * 2 ^ (s + 1) := by
      rw [← Nat.pow_add]
      congr 1; omega
    have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨2 ^ s, ?_⟩
    rw [hpow, h2]; ac_rfl
  rcases h2m_dvd with ⟨q, hq⟩
  split
  · rename_i hlt
    have hpartner : idx + 2 ^ (L - 1 - s) < 2 ^ L := by
      have hdm := Nat.div_add_mod idx (2 * 2 ^ (L - 1 - s))
      have hqlt : idx / (2 * 2 ^ (L - 1 - s)) < q := by
        by_cases hc : idx / (2 * 2 ^ (L - 1 - s)) < q
        · exact hc
        · have hge : q ≤ idx / (2 * 2 ^ (L - 1 - s)) := by omega
          have hm := Nat.mul_le_mul_left (2 * 2 ^ (L - 1 - s)) hge
          omega
      have hle : (idx / (2 * 2 ^ (L - 1 - s)) + 1) ≤ q := by omega
      have hmul := Nat.mul_le_mul_left (2 * 2 ^ (L - 1 - s)) hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    rw [Int.emod_emod, Int.emod_emod, Int.add_emod (a idx), Int.add_emod (b idx),
      hab idx hidx, hab _ hpartner]
  · rename_i hge
    have hpartner : idx - 2 ^ (L - 1 - s) < 2 ^ L := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hidx
    rw [Int.emod_emod, Int.emod_emod, Int.mul_emod (a _ - a idx), Int.mul_emod (b _ - b idx),
      Int.sub_emod (a _), Int.sub_emod (b _), hab _ hpartner, hab idx hidx]

private theorem sntrupDITLayer_congr (L s : Nat) (wi : Int) (a b : Nat → Int)
    (hs : s < L)
    (hab : ∀ i : Nat, i < 2 ^ L → a i % nttPInt = b i % nttPInt)
    (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDITLayer L s wi a idx % nttPInt = sntrupDITLayer L s wi b idx % nttPInt := by
  simp only [sntrupDITLayer]
  have h2m_dvd : 2 * 2 ^ (L - 1 - s) ∣ 2 ^ L := by
    have hpow : 2 ^ L = 2 ^ (L - 1 - s) * 2 ^ (s + 1) := by
      rw [← Nat.pow_add]
      congr 1; omega
    have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨2 ^ s, ?_⟩
    rw [hpow, h2]; ac_rfl
  rcases h2m_dvd with ⟨q, hq⟩
  split
  · rename_i hlt
    have hpartner : idx + 2 ^ (L - 1 - s) < 2 ^ L := by
      have hdm := Nat.div_add_mod idx (2 * 2 ^ (L - 1 - s))
      have hqlt : idx / (2 * 2 ^ (L - 1 - s)) < q := by
        by_cases hc : idx / (2 * 2 ^ (L - 1 - s)) < q
        · exact hc
        · have hge' : q ≤ idx / (2 * 2 ^ (L - 1 - s)) := by omega
          have hm := Nat.mul_le_mul_left (2 * 2 ^ (L - 1 - s)) hge'
          omega
      have hle : (idx / (2 * 2 ^ (L - 1 - s)) + 1) ≤ q := by omega
      have hmul := Nat.mul_le_mul_left (2 * 2 ^ (L - 1 - s)) hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    rw [Int.emod_emod, Int.emod_emod, Int.add_emod (a idx), Int.add_emod (b idx),
      Int.mul_emod (a _), Int.mul_emod (b _), hab idx hidx, hab _ hpartner]
  · rename_i hge
    have hpartner : idx - 2 ^ (L - 1 - s) < 2 ^ L := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hidx
    rw [Int.emod_emod, Int.emod_emod, Int.sub_emod (a _), Int.sub_emod (b _),
      Int.mul_emod (a idx), Int.mul_emod (b idx), hab _ hpartner, hab idx hidx]

private theorem sntrupDIFLayer_scale (L s : Nat) (w c : Int) (a : Nat → Int) (idx : Nat) :
    sntrupDIFLayer L s w (fun i => c * a i) idx % nttPInt =
      (c * sntrupDIFLayer L s w a idx) % nttPInt := by
  simp only [sntrupDIFLayer]
  split
  · rw [Int.emod_emod, ← Int.mul_add, Int.mul_emod c ((a idx + a _) % nttPInt),
      Int.emod_emod, ← Int.mul_emod]
  · rw [Int.emod_emod, ← Int.mul_sub, Int.mul_assoc c,
      Int.mul_emod c (((a _ - a idx) * _) % nttPInt), Int.emod_emod, ← Int.mul_emod]

private theorem sntrupDITLayer_scale (L s : Nat) (wi c : Int) (a : Nat → Int) (idx : Nat) :
    sntrupDITLayer L s wi (fun i => c * a i) idx % nttPInt =
      (c * sntrupDITLayer L s wi a idx) % nttPInt := by
  simp only [sntrupDITLayer]
  split
  · rw [Int.emod_emod, Int.mul_assoc c (a _), ← Int.mul_add,
      Int.mul_emod c ((a idx + _) % nttPInt), Int.emod_emod, ← Int.mul_emod]
  · rw [Int.emod_emod, Int.mul_assoc c (a idx), ← Int.mul_sub,
      Int.mul_emod c ((a _ - _) % nttPInt), Int.emod_emod, ← Int.mul_emod]

private theorem sntrupDIFStages_congr (L k : Nat) (hk : k ≤ L) (w : Int) (a b : Nat → Int)
    (hab : ∀ i : Nat, i < 2 ^ L → a i % nttPInt = b i % nttPInt)
    (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDIFStages L w k a idx % nttPInt = sntrupDIFStages L w k b idx % nttPInt := by
  induction k generalizing idx with
  | zero => exact hab idx hidx
  | succ k ih =>
    simp only [sntrupDIFStages]
    exact sntrupDIFLayer_congr L k w _ _ (by omega) (fun i hi => ih (by omega) i hi) idx hidx

private theorem sntrupDITStages_congr (L k : Nat) (hk : k ≤ L) (wi : Int) (a b : Nat → Int)
    (hab : ∀ i : Nat, i < 2 ^ L → a i % nttPInt = b i % nttPInt)
    (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDITStages L wi k a idx % nttPInt = sntrupDITStages L wi k b idx % nttPInt := by
  induction k generalizing a b idx with
  | zero => exact hab idx hidx
  | succ k ih =>
    simp only [sntrupDITStages]
    exact ih (by omega) _ _
      (fun i hi => sntrupDITLayer_congr L k wi a b (by omega) hab i hi) idx hidx

private theorem sntrupDITStages_scale (L k : Nat) (hk : k ≤ L) (wi c : Int) (a : Nat → Int)
    (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDITStages L wi k (fun i => c * a i) idx % nttPInt =
      (c * sntrupDITStages L wi k a idx) % nttPInt := by
  induction k generalizing a idx with
  | zero => rfl
  | succ k ih =>
    simp only [sntrupDITStages]
    rw [sntrupDITStages_congr L k (by omega) wi _ (fun i => c * sntrupDITLayer L k wi a i)
      (fun i _ => sntrupDITLayer_scale L k wi c a i) idx hidx]
    exact ih (by omega) (sntrupDITLayer L k wi a) idx hidx

private theorem sntrupDIFStages_scale (L k : Nat) (hk : k ≤ L) (w c : Int) (a : Nat → Int)
    (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDIFStages L w k (fun i => c * a i) idx % nttPInt =
      (c * sntrupDIFStages L w k a idx) % nttPInt := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih =>
    simp only [sntrupDIFStages]
    rw [sntrupDIFLayer_congr L k w _ (fun i => c * sntrupDIFStages L w k a i) (by omega)
      (fun i hi => ih (by omega) i hi) idx hidx]
    exact sntrupDIFLayer_scale L k w c _ idx

private theorem mod_2m_partner_lo {idx m : Nat} (hlt : idx % (2 * m) < m) :
    (idx + m) % (2 * m) = idx % (2 * m) + m ∧ ¬((idx + m) % (2 * m) < m) ∧
      (idx + m) - m = idx := by
  have h1 : idx + m = 2 * m * (idx / (2 * m)) + (idx % (2 * m) + m) := by
    have hdm := Nat.div_add_mod idx (2 * m)
    omega
  have hmod : (idx + m) % (2 * m) = idx % (2 * m) + m := by
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hmod, by omega, by omega⟩

private theorem mod_2m_partner_hi {idx m : Nat} (hm : 0 < m) (hge : ¬(idx % (2 * m) < m)) :
    (idx - m) % (2 * m) = idx % (2 * m) - m ∧ (idx - m) % (2 * m) < m ∧
      (idx - m) + m = idx := by
  have hdm := Nat.div_add_mod idx (2 * m)
  have hrem_lt : idx % (2 * m) < 2 * m := Nat.mod_lt idx (by omega)
  have h1 : idx - m = 2 * m * (idx / (2 * m)) + (idx % (2 * m) - m) := by omega
  have hmod : (idx - m) % (2 * m) = idx % (2 * m) - m := by
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hmod, by omega, by omega⟩

private theorem sntrupDITLayer_DIFLayer_cancel (L s : Nat) (w wi : Int)
    (hinv : (w * wi) % nttPInt = 1) (f : Nat → Int) (idx : Nat) :
    sntrupDITLayer L s wi (sntrupDIFLayer L s w f) idx % nttPInt = (2 * f idx) % nttPInt := by
  simp only [sntrupDITLayer]
  have hm : 0 < 2 ^ (L - 1 - s) := Nat.pow_pos (by decide)
  by_cases hlt : idx % (2 * 2 ^ (L - 1 - s)) < 2 ^ (L - 1 - s)
  · simp only [hlt, ite_true, sntrupDIFLayer]
    have hp := mod_2m_partner_lo hlt
    rw [hp.1]
    have hnot : ¬ (idx % (2 * 2 ^ (L - 1 - s)) + 2 ^ (L - 1 - s) < 2 ^ (L - 1 - s)) := by omega
    simp only [hnot, ite_false, hp.2.2]
    have hj : idx % (2 * 2 ^ (L - 1 - s)) + 2 ^ (L - 1 - s) - 2 ^ (L - 1 - s) =
        idx % (2 * 2 ^ (L - 1 - s)) := by omega
    rw [hj]
    have hbf := (sntrupGS_CT_butterfly_inversion (f idx) (f (idx + 2 ^ (L - 1 - s)))
      (nttPow w (idx % (2 * 2 ^ (L - 1 - s)) * 2 ^ s))
      (nttPow wi (idx % (2 * 2 ^ (L - 1 - s)) * 2 ^ s))
      (nttPow_mul_inv w wi hinv _)).1
    simp only [sntrupGSButterfly, sntrupCTButterfly] at hbf
    exact hbf
  · simp only [hlt, ite_false, sntrupDIFLayer]
    have hp := mod_2m_partner_hi hm hlt
    rw [hp.1]
    have hlt2 : idx % (2 * 2 ^ (L - 1 - s)) - 2 ^ (L - 1 - s) < 2 ^ (L - 1 - s) := by
      have hrem : idx % (2 * 2 ^ (L - 1 - s)) < 2 * 2 ^ (L - 1 - s) := Nat.mod_lt _ (by omega)
      omega
    simp only [hlt2, ite_true, hp.2.2]
    have hbf := (sntrupGS_CT_butterfly_inversion (f (idx - 2 ^ (L - 1 - s))) (f idx)
      (nttPow w ((idx % (2 * 2 ^ (L - 1 - s)) - 2 ^ (L - 1 - s)) * 2 ^ s))
      (nttPow wi ((idx % (2 * 2 ^ (L - 1 - s)) - 2 ^ (L - 1 - s)) * 2 ^ s))
      (nttPow_mul_inv w wi hinv _)).2
    simp only [sntrupGSButterfly, sntrupCTButterfly] at hbf
    exact hbf

private theorem sntrupDIFLayer_DITLayer_cancel (L s : Nat) (w wi : Int)
    (hinv : (w * wi) % nttPInt = 1) (f : Nat → Int) (idx : Nat) :
    sntrupDIFLayer L s w (sntrupDITLayer L s wi f) idx % nttPInt = (2 * f idx) % nttPInt := by
  simp only [sntrupDIFLayer]
  have hm : 0 < 2 ^ (L - 1 - s) := Nat.pow_pos (by decide)
  by_cases hlt : idx % (2 * 2 ^ (L - 1 - s)) < 2 ^ (L - 1 - s)
  · simp only [hlt, ite_true, sntrupDITLayer]
    have hp := mod_2m_partner_lo hlt
    rw [hp.1]
    have hnot : ¬ (idx % (2 * 2 ^ (L - 1 - s)) + 2 ^ (L - 1 - s) < 2 ^ (L - 1 - s)) := by omega
    simp only [hnot, ite_false, hp.2.2]
    have hj : idx % (2 * 2 ^ (L - 1 - s)) + 2 ^ (L - 1 - s) - 2 ^ (L - 1 - s) =
        idx % (2 * 2 ^ (L - 1 - s)) := by omega
    rw [hj]
    have hbf := (sntrupCT_GS_butterfly_inversion (f idx) (f (idx + 2 ^ (L - 1 - s)))
      (nttPow w (idx % (2 * 2 ^ (L - 1 - s)) * 2 ^ s))
      (nttPow wi (idx % (2 * 2 ^ (L - 1 - s)) * 2 ^ s))
      (nttPow_mul_inv w wi hinv _)).1
    simp only [sntrupGSButterfly, sntrupCTButterfly] at hbf
    exact hbf
  · simp only [hlt, ite_false, sntrupDITLayer]
    have hp := mod_2m_partner_hi hm hlt
    rw [hp.1]
    have hlt2 : idx % (2 * 2 ^ (L - 1 - s)) - 2 ^ (L - 1 - s) < 2 ^ (L - 1 - s) := by
      have hrem : idx % (2 * 2 ^ (L - 1 - s)) < 2 * 2 ^ (L - 1 - s) := Nat.mod_lt _ (by omega)
      omega
    simp only [hlt2, ite_true, hp.2.2]
    have hbf := (sntrupCT_GS_butterfly_inversion (f (idx - 2 ^ (L - 1 - s))) (f idx)
      (nttPow w ((idx % (2 * 2 ^ (L - 1 - s)) - 2 ^ (L - 1 - s)) * 2 ^ s))
      (nttPow wi ((idx % (2 * 2 ^ (L - 1 - s)) - 2 ^ (L - 1 - s)) * 2 ^ s))
      (nttPow_mul_inv w wi hinv _)).2
    simp only [sntrupGSButterfly, sntrupCTButterfly] at hbf
    exact hbf

private theorem sntrupDIT_DIF_stages_cancel (L k : Nat) (hk : k ≤ L) (w wi : Int)
    (hinv : (w * wi) % nttPInt = 1) (f : Nat → Int) (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDITStages L wi k (sntrupDIFStages L w k f) idx % nttPInt =
      (Int.ofNat (2 ^ k) * f idx) % nttPInt := by
  induction k generalizing idx with
  | zero => simp [sntrupDITStages, sntrupDIFStages]
  | succ k ih =>
    simp only [sntrupDITStages, sntrupDIFStages]
    rw [sntrupDITStages_congr L k (by omega) wi _ (fun i => 2 * sntrupDIFStages L w k f i)
      (fun i _ => sntrupDITLayer_DIFLayer_cancel L k w wi hinv _ i) idx hidx]
    rw [sntrupDITStages_scale L k (by omega) wi 2 _ idx hidx]
    rw [Int.mul_emod 2, ih (by omega) idx hidx, ← Int.mul_emod, ← Int.mul_assoc]
    have hpow : (2 : Int) * Int.ofNat (2 ^ k) = Int.ofNat (2 ^ (k + 1)) := by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp]
      rfl
    rw [hpow]

private theorem sntrupDIF_DIT_stages_cancel (L k : Nat) (hk : k ≤ L) (w wi : Int)
    (hinv : (w * wi) % nttPInt = 1) (f : Nat → Int) (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDIFStages L w k (sntrupDITStages L wi k f) idx % nttPInt =
      (Int.ofNat (2 ^ k) * f idx) % nttPInt := by
  induction k generalizing f idx with
  | zero => simp [sntrupDITStages, sntrupDIFStages]
  | succ k ih =>
    simp only [sntrupDITStages, sntrupDIFStages]
    rw [sntrupDIFLayer_congr L k w _ (fun i => Int.ofNat (2 ^ k) * sntrupDITLayer L k wi f i) (by omega)
      (fun i hi => ih (by omega) (sntrupDITLayer L k wi f) i hi) idx hidx]
    rw [sntrupDIFLayer_scale L k w (Int.ofNat (2 ^ k)) _ idx]
    rw [Int.mul_emod (Int.ofNat (2 ^ k)), sntrupDIFLayer_DITLayer_cancel L k w wi hinv f idx,
      ← Int.mul_emod, ← Int.mul_assoc]
    have hpow : Int.ofNat (2 ^ k) * (2 : Int) = Int.ofNat (2 ^ (k + 1)) := by
      have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [hp]
      rfl
    rw [hpow]

-- Stage invariant for DIF NTT leading directly to the DFT evaluation identity.
private def sntrupDIFStageSpec (L : Nat) (w : Int) (s : Nat) (f : Nat → Int) (idx : Nat) : Int :=
  let M := 2 ^ (L - s)
  let b := idx / M
  let j := idx % M
  let r := nttBitRev s b
  nttSum (2 ^ s) fun t => f (j + t * M) * nttPow w (r * (j + t * M))

private theorem sntrupDIFStageSpec_zero (L : Nat) (w : Int) (f : Nat → Int)
    (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDIFStageSpec L w 0 f idx % nttPInt = f idx % nttPInt := by
  simp only [sntrupDIFStageSpec, Nat.sub_zero, Nat.pow_zero, nttBitRev, Nat.zero_mul,
    nttSum, nttPow, Int.zero_add, Int.mul_one, Int.emod_emod]
  rw [Nat.mod_eq_of_lt hidx, Nat.add_zero]

private theorem sntrupDIFStageSpec_step (L s : Nat) (hs : s < L) (w : Int)
    (hhalf : nttPow w (2 ^ (L - 1)) % nttPInt = (-1) % nttPInt)
    (f : Nat → Int) (idx : Nat) (_hidx : idx < 2 ^ L) :
    sntrupDIFLayer L s w (sntrupDIFStageSpec L w s f) idx % nttPInt =
      sntrupDIFStageSpec L w (s + 1) f idx % nttPInt := by
  have hm_pos : 0 < 2 ^ (L - 1 - s) := Nat.pow_pos (by decide)
  have hM_eq : 2 ^ (L - s) = 2 * 2 ^ (L - 1 - s) := by
    have hsub : L - s = (L - 1 - s) + 1 := by omega
    rw [hsub, Nat.pow_succ, Nat.mul_comm]
  have hM1_eq : 2 ^ (L - (s + 1)) = 2 ^ (L - 1 - s) := by
    congr 1; omega
  have h2s_eq : 2 ^ (s + 1) = 2 * 2 ^ s := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hfull : nttPow w (2 ^ L) % nttPInt = 1 := by
    have hL : 2 ^ ((L - 1) + 1) = 2 ^ L := by congr 1; omega
    have h := nttPow_full_one_of_half_neg_one hhalf
    rw [hL] at h
    exact h
  let m := 2 ^ (L - 1 - s)
  let b := idx / (2 * m)
  simp only [sntrupDIFLayer, sntrupDIFStageSpec, hM_eq, hM1_eq, h2s_eq]
  change (if idx % (2 * m) < m then
      (nttSum (2 ^ s) (fun t => f (idx % (2 * m) + t * (2 * m)) *
          nttPow w (nttBitRev s (idx / (2 * m)) * (idx % (2 * m) + t * (2 * m)))) +
       nttSum (2 ^ s) (fun t => f ((idx + m) % (2 * m) + t * (2 * m)) *
          nttPow w (nttBitRev s ((idx + m) / (2 * m)) * ((idx + m) % (2 * m) + t * (2 * m))))) % nttPInt
    else
      ((nttSum (2 ^ s) (fun t => f ((idx - m) % (2 * m) + t * (2 * m)) *
          nttPow w (nttBitRev s ((idx - m) / (2 * m)) * ((idx - m) % (2 * m) + t * (2 * m)))) -
        nttSum (2 ^ s) (fun t => f (idx % (2 * m) + t * (2 * m)) *
          nttPow w (nttBitRev s (idx / (2 * m)) * (idx % (2 * m) + t * (2 * m))))) *
       nttPow w ((idx % (2 * m) - m) * 2 ^ s)) % nttPInt) % nttPInt =
    nttSum (2 * 2 ^ s) (fun t => f (idx % m + t * m) * nttPow w (nttBitRev (s + 1) (idx / m) * (idx % m + t * m))) % nttPInt
  by_cases hlt : idx % (2 * m) < m
  · simp only [hlt, ite_true, Int.emod_emod]
    have hdm := Nat.div_add_mod idx (2 * m)
    have hidx_m : idx = m * (2 * b) + idx % (2 * m) := by
      have hcomm : 2 * m * b = m * (2 * b) := by ac_rfl
      rw [← hcomm]
      exact hdm.symm
    have hdiv_m : idx / m = 2 * b := by
      have h := Nat.mul_add_div hm_pos (2 * b) (idx % (2 * m))
      rw [Nat.div_eq_of_lt hlt, Nat.add_zero] at h
      rw [← h]
      exact congrArg (· / m) hidx_m
    have hmod_m : idx % m = idx % (2 * m) := by
      have h := Nat.mul_add_mod m (2 * b) (idx % (2 * m))
      rw [Nat.mod_eq_of_lt hlt] at h
      rw [← h]
      exact congrArg (· % m) hidx_m
    have hp_div : (idx + m) / (2 * m) = b := by
      have h1 : idx + m = 2 * m * b + (idx % (2 * m) + m) := by dsimp only [b]; omega
      have hlt2 : idx % (2 * m) + m < 2 * m := by omega
      rw [h1, Nat.mul_add_div (by omega : 0 < 2 * m), Nat.div_eq_of_lt hlt2, Nat.add_zero]
    have hp_mod : (idx + m) % (2 * m) = idx % (2 * m) + m := (mod_2m_partner_lo hlt).1
    have hrev : nttBitRev (s + 1) (2 * b) = nttBitRev s b := by
      simp only [nttBitRev]
      have h1 : (2 * b) / 2 = b := by omega
      have h2 : (2 * b) % 2 = 0 := by omega
      rw [h1, h2, Nat.zero_mul, Nat.add_zero]
    rw [hdiv_m, hmod_m, hp_div, hp_mod, hrev, nttSum_double]
    rw [Int.add_emod (nttSum (2 ^ s) _), Int.add_emod (nttSum (2 ^ s) _)]
    congr 1
    congr 1
    · apply nttSum_congr
      intro t _
      have he : idx % (2 * m) + t * (2 * m) = idx % (2 * m) + 2 * t * m := by
        congr 1; ac_rfl
      rw [he]
    · apply nttSum_congr
      intro t _
      have he : idx % (2 * m) + m + t * (2 * m) = idx % (2 * m) + (2 * t + 1) * m := by
        rw [Nat.add_mul (2 * t) 1 m, Nat.one_mul]
        have : t * (2 * m) = 2 * t * m := by ac_rfl
        omega
      rw [he]
  · simp only [hlt, ite_false, Int.emod_emod]
    have hdm := Nat.div_add_mod idx (2 * m)
    have hrem_lt : idx % (2 * m) < 2 * m := Nat.mod_lt idx (by omega)
    let j' := idx % (2 * m) - m
    have hj'_lt : j' < m := by omega
    have hidx_m : idx = m * (2 * b + 1) + j' := by
      have hcomm : m * (2 * b + 1) = 2 * m * b + m := by
        rw [Nat.mul_add, Nat.mul_one]
        have : m * (2 * b) = 2 * m * b := by ac_rfl
        omega
      dsimp only [b, j'] at hcomm ⊢
      omega
    have hdiv_m : idx / m = 2 * b + 1 := by
      rw [hidx_m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hj'_lt, Nat.add_zero]
    have hmod_m : idx % m = j' := by
      rw [hidx_m, Nat.mul_add_mod, Nat.mod_eq_of_lt hj'_lt]
    have hp_div : (idx - m) / (2 * m) = b := by
      have h1 : idx - m = 2 * m * b + j' := by dsimp only [b, j']; omega
      have hlt2 : j' < 2 * m := by omega
      rw [h1, Nat.mul_add_div (by omega : 0 < 2 * m), Nat.div_eq_of_lt hlt2, Nat.add_zero]
    have hp_mod : (idx - m) % (2 * m) = j' := (mod_2m_partner_hi hm_pos hlt).1
    have hrev : nttBitRev (s + 1) (2 * b + 1) = nttBitRev s b + 2 ^ s := by
      simp only [nttBitRev]
      have h1 : (2 * b + 1) / 2 = b := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      rw [h1, h2, Nat.one_mul]
    have hsm_half : 2 ^ s * m = 2 ^ (L - 1) := by
      dsimp only [m]
      rw [← Nat.pow_add]
      congr 1; omega
    have hsm_full : 2 ^ s * (2 * m) = 2 ^ L := by
      have h1 : 2 ^ s * (2 * m) = 2 * (2 ^ s * m) := by rw [Nat.mul_left_comm]
      rw [h1, hsm_half, ← Nat.mul_comm (2 ^ (L - 1)) 2, ← Nat.pow_succ]
      congr 1; omega
    rw [hdiv_m, hmod_m, hp_div, hp_mod, hrev, nttSum_double]
    rw [Int.sub_mul, Int.sub_emod, ← nttSum_scale_right, ← nttSum_scale_right, ← Int.sub_emod]
    have hsub_to_add : ∀ x y : Int, (x - y) % nttPInt = (x + (-y)) % nttPInt := by
      intro x y; rw [Int.sub_eq_add_neg]
    rw [hsub_to_add]
    have hneg_sum : ∀ g : Nat → Int, (-nttSum (2 ^ s) g) % nttPInt =
        nttSum (2 ^ s) (fun t => (-1) * g t) % nttPInt := by
      intro g
      rw [nttSum_scale_left, Int.neg_mul, Int.one_mul]
    rw [Int.add_emod _ (- _), hneg_sum, ← Int.add_emod]
    rw [Int.add_emod (nttSum (2 ^ s) _), Int.add_emod (nttSum (2 ^ s) _)]
    congr 1
    congr 1
    · apply nttSum_congr
      intro t _
      have hi_eq : j' + t * (2 * m) = j' + 2 * t * m := by
        congr 1; rw [← Nat.mul_assoc, Nat.mul_comm t 2]
      rw [hi_eq, Int.mul_assoc, Int.mul_emod (f _), Int.mul_emod (f _)]
      congr 1
      congr 1
      change (nttPow w (nttBitRev s b * (j' + 2 * t * m)) * nttPow w (j' * 2 ^ s)) % nttPInt =
        nttPow w ((nttBitRev s b + 2 ^ s) * (j' + 2 * t * m)) % nttPInt
      rw [← nttPow_add]
      have hexp : (nttBitRev s b + 2 ^ s) * (j' + 2 * t * m) =
          (nttBitRev s b * (j' + 2 * t * m) + j' * 2 ^ s) + 2 ^ L * t := by
        rw [Nat.add_mul, Nat.mul_add (2 ^ s) j' (2 * t * m)]
        have h1 : 2 ^ s * (2 * t * m) = 2 ^ L * t := by
          rw [← hsm_full]
          have h2 : 2 * t * m = (2 * m) * t := by rw [Nat.mul_assoc, Nat.mul_comm t m, ← Nat.mul_assoc]
          rw [h2, ← Nat.mul_assoc]
        rw [h1, Nat.mul_comm (2 ^ s) j']
        omega
      rw [hexp, nttPow_add w (nttBitRev s b * (j' + 2 * t * m) + j' * 2 ^ s) (2 ^ L * t),
        Int.mul_emod _ (nttPow w (2 ^ L * t)), nttPow_mul]
      have h1 : nttPow w (2 ^ L) % nttPInt = (1 : Int) % nttPInt := by rw [hfull]; decide
      rw [nttPow_mod _ 1 h1, nttPow_one, Int.mul_one, Int.emod_emod]
    · apply nttSum_congr
      intro t _
      have hi_eq : idx % (2 * m) + t * (2 * m) = j' + (2 * t + 1) * m := by
        rw [Nat.add_mul (2 * t) 1 m, Nat.one_mul, ← Nat.mul_assoc t 2 m, Nat.mul_comm t 2]
        omega
      rw [hi_eq]
      have hre : (-1 : Int) * (f (j' + (2 * t + 1) * m) *
          nttPow w (nttBitRev s b * (j' + (2 * t + 1) * m)) * nttPow w (j' * 2 ^ s)) =
          f (j' + (2 * t + 1) * m) *
          ((nttPow w (nttBitRev s b * (j' + (2 * t + 1) * m)) * nttPow w (j' * 2 ^ s)) * (-1)) := by
        rw [Int.mul_assoc (f _), Int.mul_left_comm (-1) (f _), Int.mul_comm (-1)]
      rw [hre, Int.mul_emod (f _), Int.mul_emod (f _)]
      congr 1
      congr 1
      have hexp : (nttBitRev s b + 2 ^ s) * (j' + (2 * t + 1) * m) =
          (nttBitRev s b * (j' + (2 * t + 1) * m) + j' * 2 ^ s) + 2 ^ (L - 1) * (2 * t + 1) := by
        rw [Nat.add_mul, Nat.mul_add (2 ^ s) j' ((2 * t + 1) * m)]
        have h1 : 2 ^ s * ((2 * t + 1) * m) = 2 ^ (L - 1) * (2 * t + 1) := by
          rw [← hsm_half, Nat.mul_comm (2 * t + 1) m, ← Nat.mul_assoc]
        rw [h1, Nat.mul_comm (2 ^ s) j']
        omega
      rw [hexp, nttPow_add, Int.mul_emod _ (nttPow w (2 ^ (L - 1) * (2 * t + 1))), nttPow_mul]
      rw [nttPow_mod _ (-1) hhalf, nttPow_neg_one_odd, nttPow_add, Int.mul_emod (_ * _)]

private theorem sntrupDIFStages_eq_spec (L s : Nat) (hs : s ≤ L) (w : Int)
    (hhalf : nttPow w (2 ^ (L - 1)) % nttPInt = (-1) % nttPInt)
    (f : Nat → Int) (idx : Nat) (hidx : idx < 2 ^ L) :
    sntrupDIFStages L w s f idx % nttPInt = sntrupDIFStageSpec L w s f idx % nttPInt := by
  induction s generalizing idx with
  | zero =>
    simp only [sntrupDIFStages]
    exact (sntrupDIFStageSpec_zero L w f idx hidx).symm
  | succ s ih =>
    simp only [sntrupDIFStages]
    rw [sntrupDIFLayer_congr L s w _ _ (by omega) (fun i hi => ih (by omega) i hi) idx hidx]
    exact sntrupDIFStageSpec_step L s (by omega) w hhalf f idx hidx

private theorem sntrupDIFStages_eq_dft (L : Nat) (w : Int)
    (hhalf : nttPow w (2 ^ (L - 1)) % nttPInt = (-1) % nttPInt)
    (f : Nat → Int) (k : Nat) (hk : k < 2 ^ L) :
    sntrupDIFStages L w L f k % nttPInt = sntrupDFT (2 ^ L) w f (nttBitRev L k) % nttPInt := by
  rw [sntrupDIFStages_eq_spec L L (Nat.le_refl L) w hhalf f k hk]
  simp only [sntrupDIFStageSpec, sntrupDFT, Nat.sub_self, Nat.pow_zero, Nat.div_one,
    Nat.mod_one, Nat.zero_add, Nat.mul_one]

private theorem sntrupDFT_cyclicConv (N : Nat) (hN : 0 < N) (w : Int)
    (hper : nttPow w N % nttPInt = 1) (a b : Nat → Int) (r : Nat) :
    sntrupDFT N w (sntrupCyclicConv N a b) r % nttPInt =
      (sntrupDFT N w a r * sntrupDFT N w b r) % nttPInt := by
  simp only [sntrupDFT, sntrupCyclicConv]
  have h1 : nttSum N (fun k => nttSum N (fun j => a j * b ((k + N - j % N) % N)) * nttPow w (r * k)) % nttPInt =
      nttSum N (fun k => nttSum N (fun j => a j * b ((k + N - j % N) % N) * nttPow w (r * k))) % nttPInt := by
    apply nttSum_congr
    intro k _
    exact (nttSum_scale_right N (nttPow w (r * k)) _).symm
  rw [h1, nttSum_comm]
  have h2 : nttSum N (fun j => nttSum N (fun k => a j * b ((k + N - j % N) % N) * nttPow w (r * k))) % nttPInt =
      nttSum N (fun j => (a j * nttPow w (r * j)) * nttSum N (fun l => b l * nttPow w (r * l))) % nttPInt := by
    apply nttSum_congr
    intro j hj
    have hjmod : j % N = j := Nat.mod_eq_of_lt hj
    have hinner1 : nttSum N (fun k => a j * b ((k + N - j % N) % N) * nttPow w (r * k)) % nttPInt =
        (a j * nttSum N (fun k => b ((k + N - j) % N) * nttPow w (r * k))) % nttPInt := by
      rw [← nttSum_scale_left]
      apply nttSum_congr
      intro k _
      rw [hjmod, Int.mul_assoc]
    rw [hinner1]
    have hinner2 : nttSum N (fun k => b ((k + N - j) % N) * nttPow w (r * k)) % nttPInt =
        (nttPow w (r * j) * nttSum N (fun l => b l * nttPow w (r * l))) % nttPInt := by
      have hshift := nttSum_shift_mod N j hj (fun l => b l * nttPow w (r * (l + j)))
      have heq1 : nttSum N (fun k => b ((k + N - j) % N) * nttPow w (r * k)) % nttPInt =
          nttSum N (fun k => b ((k + N - j) % N) * nttPow w (r * ((k + N - j) % N + j))) % nttPInt := by
        apply nttSum_congr
        intro k hk
        rw [Int.mul_emod (b _), Int.mul_emod (b _)]
        congr 1
        have hkm : ((k + N - j) % N + j) % N = k % N := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hadd : k + N - j + j = k + N := by omega
          rw [hadd, Nat.add_mod_right]
        have hrm : (r * ((k + N - j) % N + j)) % N = (r * k) % N := by
          rw [Nat.mul_mod, hkm, ← Nat.mul_mod]
        rw [← nttPow_mod_period hN hper (r * k), ← nttPow_mod_period hN hper (r * ((k + N - j) % N + j)), hrm]
      rw [heq1, hshift, ← nttSum_scale_left]
      apply nttSum_congr
      intro l _
      rw [Nat.mul_add, Nat.add_comm (r * l) (r * j), Int.mul_left_comm (nttPow w (r * j)) (b l)]
      rw [Int.mul_emod (b l), Int.mul_emod (b l), nttPow_add]
    rw [Int.mul_emod (a j), hinner2, ← Int.mul_emod, ← Int.mul_assoc]
  rw [h2, nttSum_scale_right]

-- =============================================================================
-- 7. Main 2048-point (11-layer) and 4096-point (12-layer) SNTRUP NTT theorems
-- =============================================================================

-- Parametric wrappers over abstract (L, N) so the kernel never unfolds 2^L stages.
private theorem sntrupINTT_NTT_gen (L N : Nat) (hN : N = 2 ^ L) (hpos : 0 < N)
    (w wi invN : Int) (hinv : (w * wi) % nttPInt = 1)
    (hNinv : (Int.ofNat (2 ^ L) * invN) % nttPInt = 1)
    (f : Fin N → Int) (i : Fin N) :
    ((sntrupDITStages L wi L
        (liftFin hpos (fun k : Fin N => sntrupDIFStages L w L (liftFin hpos f) k.val)) i.val *
      invN) % nttPInt) % nttPInt = f i % nttPInt := by
  have hiL : i.val < 2 ^ L := by rw [← hN]; exact i.isLt
  have hlift : ∀ j : Nat, j < 2 ^ L →
      liftFin hpos (fun k : Fin N => sntrupDIFStages L w L (liftFin hpos f) k.val) j % nttPInt =
      sntrupDIFStages L w L (liftFin hpos f) j % nttPInt := by
    intro j hj
    have hjN : j < N := by rw [hN]; exact hj
    simp only [liftFin, Nat.mod_eq_of_lt hjN]
  rw [Int.emod_emod, Int.mul_emod _ invN]
  rw [sntrupDITStages_congr L L (Nat.le_refl L) wi _ _ hlift i.val hiL]
  rw [sntrupDIT_DIF_stages_cancel L L (Nat.le_refl L) w wi hinv _ i.val hiL]
  rw [← Int.mul_emod]
  have hre : Int.ofNat (2 ^ L) * liftFin hpos f i.val * invN =
      liftFin hpos f i.val * (Int.ofNat (2 ^ L) * invN) := by ac_rfl
  rw [hre, Int.mul_emod (liftFin hpos f i.val), hNinv, Int.mul_one, Int.emod_emod]
  simp only [liftFin, Nat.mod_eq_of_lt i.isLt]

private theorem sntrupNTT_INTT_gen (L N : Nat) (hN : N = 2 ^ L) (hpos : 0 < N)
    (w wi invN : Int) (hinv : (w * wi) % nttPInt = 1)
    (hNinv : (invN * Int.ofNat (2 ^ L)) % nttPInt = 1)
    (f : Fin N → Int) (i : Fin N) :
    sntrupDIFStages L w L
      (liftFin hpos (fun k : Fin N => (sntrupDITStages L wi L (liftFin hpos f) k.val * invN) % nttPInt))
      i.val % nttPInt = f i % nttPInt := by
  have hiL : i.val < 2 ^ L := by rw [← hN]; exact i.isLt
  have hlift : ∀ j : Nat, j < 2 ^ L →
      liftFin hpos (fun k : Fin N => (sntrupDITStages L wi L (liftFin hpos f) k.val * invN) % nttPInt) j % nttPInt =
      (invN * sntrupDITStages L wi L (liftFin hpos f) j) % nttPInt := by
    intro j hj
    have hjN : j < N := by rw [hN]; exact hj
    simp only [liftFin, Nat.mod_eq_of_lt hjN, Int.emod_emod, Int.mul_comm]
  rw [sntrupDIFStages_congr L L (Nat.le_refl L) w _ _ hlift i.val hiL]
  rw [sntrupDIFStages_scale L L (Nat.le_refl L) w invN _ i.val hiL]
  rw [Int.mul_emod invN,
    sntrupDIF_DIT_stages_cancel L L (Nat.le_refl L) w wi hinv _ i.val hiL,
    ← Int.mul_emod, ← Int.mul_assoc, Int.mul_emod (invN * Int.ofNat (2 ^ L)),
    hNinv, Int.one_mul, Int.emod_emod]
  simp only [liftFin, Nat.mod_eq_of_lt i.isLt]

private theorem sntrupNTT_cyclic_conv_gen (L N : Nat) (hN : N = 2 ^ L) (hpos : 0 < N)
    (w wi invN : Int) (hinv : (w * wi) % nttPInt = 1)
    (hNinv : (Int.ofNat (2 ^ L) * invN) % nttPInt = 1)
    (hhalf : nttPow w (2 ^ (L - 1)) % nttPInt = (-1) % nttPInt)
    (hper : nttPow w N % nttPInt = 1)
    (a b : Fin N → Int) (k : Fin N) :
    ((sntrupDITStages L wi L
        (liftFin hpos (fun j : Fin N =>
          (sntrupDIFStages L w L (liftFin hpos a) j.val *
           sntrupDIFStages L w L (liftFin hpos b) j.val) % nttPInt)) k.val *
      invN) % nttPInt) % nttPInt =
      sntrupCyclicConv N (liftFin hpos a) (liftFin hpos b) k.val % nttPInt := by
  let conv : Fin N → Int :=
    fun j => sntrupCyclicConv N (liftFin hpos a) (liftFin hpos b) j.val
  have hdft_gen : ∀ (g : Fin N → Int) (j : Fin N),
      sntrupDIFStages L w L (liftFin hpos g) j.val % nttPInt =
      sntrupDFT N w (liftFin hpos g) (nttBitRev L j.val) % nttPInt := by
    intro g j
    have hjL : j.val < 2 ^ L := by rw [← hN]; exact j.isLt
    have h := sntrupDIFStages_eq_dft L w hhalf (liftFin hpos g) j.val hjL
    rw [← hN] at h
    exact h
  have hpt : ∀ j : Nat, j < 2 ^ L →
      liftFin hpos (fun idx : Fin N =>
        (sntrupDIFStages L w L (liftFin hpos a) idx.val *
         sntrupDIFStages L w L (liftFin hpos b) idx.val) % nttPInt) j % nttPInt =
      liftFin hpos (fun idx : Fin N => sntrupDIFStages L w L (liftFin hpos conv) idx.val) j % nttPInt := by
    intro j hj
    have hjN : j < N := by rw [hN]; exact hj
    let jf : Fin N := ⟨j, hjN⟩
    have hlj : ∀ (g : Fin N → Int), liftFin hpos g j = g jf := by
      intro g; simp only [liftFin, jf, Nat.mod_eq_of_lt hjN]
    rw [hlj, hlj]
    simp only [Int.emod_emod]
    rw [Int.mul_emod, hdft_gen a jf, hdft_gen b jf, ← Int.mul_emod, hdft_gen conv jf]
    have hconvLift : ∀ m : Nat, m < N →
        liftFin hpos conv m % nttPInt =
        sntrupCyclicConv N (liftFin hpos a) (liftFin hpos b) m % nttPInt := by
      intro m hm; simp only [liftFin, conv, Nat.mod_eq_of_lt hm]
    have hdftCon : sntrupDFT N w (liftFin hpos conv) (nttBitRev L jf.val) % nttPInt =
        sntrupDFT N w (sntrupCyclicConv N (liftFin hpos a) (liftFin hpos b)) (nttBitRev L jf.val) % nttPInt := by
      simp only [sntrupDFT]
      apply nttSum_congr
      intro m hm
      rw [Int.mul_emod, Int.mul_emod (sntrupCyclicConv N _ _ m), hconvLift m hm]
    rw [hdftCon, sntrupDFT_cyclicConv N hpos w hper]
  have hkL : k.val < 2 ^ L := by rw [← hN]; exact k.isLt
  have hEq : ((sntrupDITStages L wi L
        (liftFin hpos (fun j : Fin N =>
          (sntrupDIFStages L w L (liftFin hpos a) j.val *
           sntrupDIFStages L w L (liftFin hpos b) j.val) % nttPInt)) k.val *
      invN) % nttPInt) % nttPInt =
      ((sntrupDITStages L wi L
        (liftFin hpos (fun j : Fin N => sntrupDIFStages L w L (liftFin hpos conv) j.val)) k.val *
      invN) % nttPInt) % nttPInt := by
    rw [Int.emod_emod, Int.emod_emod, Int.mul_emod _ invN, Int.mul_emod _ invN]
    rw [sntrupDITStages_congr L L (Nat.le_refl L) wi _ _ hpt k.val hkL]
  rw [hEq]
  exact sntrupINTT_NTT_gen L N hN hpos w wi invN hinv hNinv conv k

theorem sntrupINTT2048_sntrupNTT2048 (f : Fin 2048 → Int) (i : Fin 2048) :
    sntrupINTT2048 (sntrupNTT2048 f) i % nttPInt = f i % nttPInt :=
  sntrupINTT_NTT_gen 11 2048 rfl pos2048
    (Int.ofNat nttW2048Nat) (Int.ofNat nttWI2048Nat) (Int.ofNat nttInv2048Nat)
    (by decide) (by decide) f i

#print axioms sntrupINTT2048_sntrupNTT2048

theorem sntrupNTT2048_sntrupINTT2048 (f : Fin 2048 → Int) (i : Fin 2048) :
    sntrupNTT2048 (sntrupINTT2048 f) i % nttPInt = f i % nttPInt :=
  sntrupNTT_INTT_gen 11 2048 rfl pos2048
    (Int.ofNat nttW2048Nat) (Int.ofNat nttWI2048Nat) (Int.ofNat nttInv2048Nat)
    (by decide) (by decide) f i

#print axioms sntrupNTT2048_sntrupINTT2048

theorem sntrupINTT4096_sntrupNTT4096 (f : Fin 4096 → Int) (i : Fin 4096) :
    sntrupINTT4096 (sntrupNTT4096 f) i % nttPInt = f i % nttPInt :=
  sntrupINTT_NTT_gen 12 4096 rfl pos4096
    (Int.ofNat nttW4096Nat) (Int.ofNat nttWI4096Nat) (Int.ofNat nttInv4096Nat)
    (by decide) (by decide) f i

#print axioms sntrupINTT4096_sntrupNTT4096

theorem sntrupNTT4096_sntrupINTT4096 (f : Fin 4096 → Int) (i : Fin 4096) :
    sntrupNTT4096 (sntrupINTT4096 f) i % nttPInt = f i % nttPInt :=
  sntrupNTT_INTT_gen 12 4096 rfl pos4096
    (Int.ofNat nttW4096Nat) (Int.ofNat nttWI4096Nat) (Int.ofNat nttInv4096Nat)
    (by decide) (by decide) f i

#print axioms sntrupNTT4096_sntrupINTT4096

theorem sntrupNTT2048_eq_dft (f : Fin 2048 → Int) (k : Fin 2048) :
    sntrupNTT2048 f k % nttPInt =
      sntrupDFT 2048 (Int.ofNat nttW2048Nat) (liftFin pos2048 f) (nttBitRev 11 k.val) % nttPInt := by
  have h2048 : (2 ^ 11 : Nat) = 2048 := rfl
  have h := sntrupDIFStages_eq_dft 11 (Int.ofNat nttW2048Nat) nttW2048_half_neg_one (liftFin pos2048 f) k.val k.isLt
  rw [h2048] at h
  exact h

#print axioms sntrupNTT2048_eq_dft

theorem sntrupNTT4096_eq_dft (f : Fin 4096 → Int) (k : Fin 4096) :
    sntrupNTT4096 f k % nttPInt =
      sntrupDFT 4096 (Int.ofNat nttW4096Nat) (liftFin pos4096 f) (nttBitRev 12 k.val) % nttPInt := by
  have h4096 : (2 ^ 12 : Nat) = 4096 := rfl
  have h := sntrupDIFStages_eq_dft 12 (Int.ofNat nttW4096Nat) nttW4096_half_neg_one (liftFin pos4096 f) k.val k.isLt
  rw [h4096] at h
  exact h

#print axioms sntrupNTT4096_eq_dft

theorem sntrupNTT2048_cyclic_convolution (a b : Fin 2048 → Int) (k : Fin 2048) :
    sntrupINTT2048 (sntrupPointwiseMul2048 (sntrupNTT2048 a) (sntrupNTT2048 b)) k % nttPInt =
      sntrupCyclicConv 2048 (liftFin pos2048 a) (liftFin pos2048 b) k.val % nttPInt :=
  sntrupNTT_cyclic_conv_gen 11 2048 rfl pos2048
    (Int.ofNat nttW2048Nat) (Int.ofNat nttWI2048Nat) (Int.ofNat nttInv2048Nat)
    (by decide) (by decide) nttW2048_half_neg_one sntrupNTT_w2048_order.2 a b k

#print axioms sntrupNTT2048_cyclic_convolution

theorem sntrupNTT4096_cyclic_convolution (a b : Fin 4096 → Int) (k : Fin 4096) :
    sntrupINTT4096 (sntrupPointwiseMul4096 (sntrupNTT4096 a) (sntrupNTT4096 b)) k % nttPInt =
      sntrupCyclicConv 4096 (liftFin pos4096 a) (liftFin pos4096 b) k.val % nttPInt :=
  sntrupNTT_cyclic_conv_gen 12 4096 rfl pos4096
    (Int.ofNat nttW4096Nat) (Int.ofNat nttWI4096Nat) (Int.ofNat nttInv4096Nat)
    (by decide) (by decide) nttW4096_half_neg_one sntrupNTT_w4096_order.2 a b k

#print axioms sntrupNTT4096_cyclic_convolution

end Spec.SNTRUPNTT
