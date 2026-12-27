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

end Spec.SNTRUPNTT
