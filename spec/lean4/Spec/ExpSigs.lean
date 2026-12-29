import Std.Tactic.BVDecide

set_option autoImplicit false

namespace Spec.ExpSigs

-- =============================================================================
-- 1. FN-DSA (Falcon / FIPS 206) Independent Algebraic Specification
--    Mod-12289 arithmetic, Montgomery and Barrett reduction, Fermat inversion,
--    NTT/INTT butterflies, verification equation, L2 norm check, 14-bit PK codec
-- =============================================================================

def fndsaQ : Nat := 12289
def fndsaQHalf : Nat := 6144
def fndsaMontR : Nat := 65536
def fndsaMontQInvNeg : Nat := 12287 -- (-12289^(-1)) mod 2^16
def fndsaBarrettMul32 : Nat := 349496 -- floor(2^32 / 12289)
def fndsaModQOffset : Int := 2147490461 -- 174749 * 12289 >= 2^31

def fndsaModAdd (a b : Nat) : Nat := (a + b) % fndsaQ

def fndsaModSub (a b : Nat) : Nat := (a % fndsaQ + fndsaQ - b % fndsaQ) % fndsaQ

def fndsaModMul (a b : Nat) : Nat := (a * b) % fndsaQ

def fndsaModPow (a : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => ((a % fndsaQ) * fndsaModPow a e) % fndsaQ

def fndsaModInv (a : Nat) : Nat :=
  if a % fndsaQ = 0 then 0 else fndsaModPow (a % fndsaQ) (fndsaQ - 2)

/-- Centered representative in [-6144, 6144] of a residue modulo 12289. -/
def fndsaCentered (u : Nat) : Int :=
  let r := u % fndsaQ
  if fndsaQHalf < r then (r : Int) - (fndsaQ : Int) else (r : Int)

/-- Independent Montgomery reduction for q = 12289 with R = 2^16. -/
def fndsaMontgomeryReduce (t : Nat) : Nat :=
  let m := (t * fndsaMontQInvNeg) % fndsaMontR
  let u := (t + m * fndsaQ) / fndsaMontR
  if fndsaQ ≤ u then u - fndsaQ else u

/-- Independent Barrett reduction for q = 12289 with scale 2^32. -/
def fndsaBarrettReduce32 (x : Nat) : Nat :=
  let q := (x * fndsaBarrettMul32) / (2 ^ 32)
  let r := x - q * fndsaQ
  if fndsaQ ≤ r then r - fndsaQ else r

/-- Independent primality check via trial division up to sqrt(n). -/
def isPrimeBounded (n : Nat) : Bool :=
  n ≥ 2 && (List.range 112).all (fun d => d < 2 || d * d > n || n % d ≠ 0)

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem nat_le_of_mul_le_right {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hlt : b * c < a * c := Nat.mul_lt_mul_of_pos_right (by omega) hc
    omega

private theorem fndsaQ_no_small_divisor :
    ∀ d : Nat, 2 ≤ d → d ≤ 111 → fndsaQ % d ≠ 0 := by
  intro d hd1 hd2
  have hall : (List.range 112).all (fun k => k < 2 || fndsaQ % k ≠ 0) = true := by decide
  have hmem : d ∈ List.range 112 := List.mem_range.mpr (by omega)
  have hd := List.all_eq_true.mp hall d hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
  cases hd with
  | inl hlt => omega
  | inr hne => exact hne

private theorem fndsaQ_prime_dvd :
    ∀ d : Nat, d ∣ fndsaQ → d = 1 ∨ d = fndsaQ := by
  intro d hd
  rcases hd with ⟨k, hk⟩
  by_cases hd0 : d = 0
  · subst hd0; simp [fndsaQ] at hk
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hk1 : k = 1
      · subst hk1; right; omega
      · by_cases hk0 : k = 0
        · subst hk0; simp [fndsaQ] at hk
        · have hd2 : 2 ≤ d := by omega
          have hk2 : 2 ≤ k := by omega
          by_cases hle : d ≤ 111
          · have hmod : fndsaQ % d = 0 := by rw [hk]; exact Nat.mul_mod_right d k
            exact absurd hmod (fndsaQ_no_small_divisor d hd2 hle)
          · have hkle : k ≤ 111 := by
              by_cases hgt : k ≤ 111
              · exact hgt
              · have h1 : 112 * 112 ≤ d * k := Nat.mul_le_mul (by omega) (by omega)
                have h2 : fndsaQ < 112 * 112 := by decide
                omega
            have hmod : fndsaQ % k = 0 := by rw [hk]; exact Nat.mul_mod_left d k
            exact absurd hmod (fndsaQ_no_small_divisor k hk2 hkle)

private theorem fndsaQ_dvd_mul_aux :
    ∀ a b : Nat, 0 < a → a < fndsaQ → fndsaQ ∣ a * b → fndsaQ ∣ b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha0 ha1 hdvd
    by_cases ha_eq1 : a = 1
    · subst ha_eq1; simpa using hdvd
    · have hnd : ¬ a ∣ fndsaQ := by
        intro hda
        cases fndsaQ_prime_dvd a hda with
        | inl h1 => omega
        | inr hq => omega
      let r := fndsaQ % a
      have hr0 : 0 < r := by
        have hne : r ≠ 0 := fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
        omega
      have hrLt : r < a := Nat.mod_lt fndsaQ ha0
      have hdm : a * (fndsaQ / a) + r = fndsaQ := Nat.div_add_mod fndsaQ a
      have hmul : r * b + fndsaQ / a * (a * b) = fndsaQ * b := by
        have h1 : (a * (fndsaQ / a) + r) * b = fndsaQ * b := by rw [hdm]
        rw [Nat.add_mul] at h1
        have h2 : a * (fndsaQ / a) * b = fndsaQ / a * (a * b) := by
          rw [Nat.mul_comm a (fndsaQ / a), Nat.mul_assoc]
        omega
      have hdvd_r : fndsaQ ∣ r * b := by
        rcases hdvd with ⟨c, hc⟩
        have hsub : r * b = fndsaQ * (b - fndsaQ / a * c) := by
          rw [Nat.mul_sub_left_distrib]
          have h1 : fndsaQ * (fndsaQ / a * c) = fndsaQ / a * (a * b) := by
            rw [hc, Nat.mul_left_comm]
          omega
        exact ⟨b - fndsaQ / a * c, hsub⟩
      exact ih r hrLt b hr0 (by omega) hdvd_r

private theorem fndsaQ_dvd_mul (a b : Nat) (h : fndsaQ ∣ a * b) :
    fndsaQ ∣ a ∨ fndsaQ ∣ b := by
  by_cases ha : fndsaQ ∣ a
  · exact Or.inl ha
  · right
    have hmod0 : 0 < a % fndsaQ := by
      have hne : a % fndsaQ ≠ 0 := fun hz => ha (Nat.dvd_of_mod_eq_zero hz)
      omega
    have hmodlt : a % fndsaQ < fndsaQ := Nat.mod_lt a (by decide)
    have hdvd_mod : fndsaQ ∣ (a % fndsaQ) * b := by
      have hzero : (a * b) % fndsaQ = 0 := Nat.mod_eq_zero_of_dvd h
      have h1 : ((a % fndsaQ) * b) % fndsaQ = 0 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        exact hzero
      exact Nat.dvd_of_mod_eq_zero h1
    exact fndsaQ_dvd_mul_aux (a % fndsaQ) b hmod0 hmodlt hdvd_mod

private theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change binom m 0 + binom m 1 = m + 1
    rw [binom_zero m, ih]
    omega

private theorem binom_mul_eq (n k : Nat) :
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ m =>
      simp only [binom]
      omega
  | succ m ih =>
    cases k with
    | zero =>
      rw [binom_zero (m + 1), binom_one (m + 2)]
      omega
    | succ r =>
      have hrec : binom (m + 2) (r + 2) = binom (m + 1) (r + 1) + binom (m + 1) (r + 2) := rfl
      have hrec2 : binom (m + 1) (r + 1) = binom m r + binom m (r + 1) := rfl
      have ih1 := ih r
      have ih2 := ih (r + 1)
      have hL : (r + 2) * binom (m + 2) (r + 2) =
          (r + 2) * binom (m + 1) (r + 1) + (r + 2) * binom (m + 1) (r + 2) := by
        rw [hrec, Nat.mul_add]
      have hA : (r + 2) * binom (m + 1) (r + 1) =
          (r + 1) * binom (m + 1) (r + 1) + binom (m + 1) (r + 1) := by
        rw [Nat.succ_mul]
      have hR : (m + 2) * binom (m + 1) (r + 1) =
          (m + 1) * binom (m + 1) (r + 1) + binom (m + 1) (r + 1) := by
        rw [Nat.succ_mul]
      rw [hL, hA, ih1, ih2, hR, hrec2, Nat.mul_add]
      omega

private theorem fndsaQ_dvd_binom (k : Nat) (hk0 : 0 < k) (hk1 : k < fndsaQ) :
    fndsaQ ∣ binom fndsaQ k := by
  cases k with
  | zero => omega
  | succ r =>
    have hqeq : fndsaQ = (fndsaQ - 1) + 1 := by decide
    have hmul : (r + 1) * binom ((fndsaQ - 1) + 1) (r + 1) = ((fndsaQ - 1) + 1) * binom (fndsaQ - 1) r :=
      binom_mul_eq (fndsaQ - 1) r
    rw [← hqeq] at hmul
    have hdvd : fndsaQ ∣ (r + 1) * binom fndsaQ (r + 1) := ⟨binom (fndsaQ - 1) r, hmul⟩
    cases fndsaQ_dvd_mul (r + 1) (binom fndsaQ (r + 1)) hdvd with
    | inl hle =>
      have hbad : fndsaQ ≤ r + 1 := Nat.le_of_dvd (by omega) hle
      omega
    | inr hok => exact hok

private def binomSum (n a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => binomSum n a k + binom n k * a ^ k

private theorem binomSum_succ_n (n a : Nat) :
    ∀ k : Nat, binomSum (n + 1) a (k + 1) = binomSum n a (k + 1) + a * binomSum n a k
  | 0 => by
    simp only [binomSum, binom, Nat.pow_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  | k + 1 => by
    have ih := binomSum_succ_n n a k
    have h1 : binomSum (n + 1) a (k + 2) =
        binomSum (n + 1) a (k + 1) + binom (n + 1) (k + 1) * a ^ (k + 1) := rfl
    have h2 : binomSum n a (k + 2) =
        binomSum n a (k + 1) + binom n (k + 1) * a ^ (k + 1) := rfl
    have h3 : binomSum n a (k + 1) =
        binomSum n a k + binom n k * a ^ k := rfl
    have hb : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
    have hpow : a * (binom n k * a ^ k) = binom n k * a ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm a (a ^ k)]
    rw [h1, ih, h2, hb, Nat.add_mul, h3, Nat.mul_add, hpow]
    omega

private theorem binom_gt_zero : ∀ x y : Nat, x < y → binom x y = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | u + 1, v + 1, h => by
    change binom u v + binom u (v + 1) = 0
    rw [binom_gt_zero u v (by omega), binom_gt_zero u (v + 1) (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change binom m m + binom m (m + 1) = 1
    rw [ih, binom_gt_zero m (m + 1) (by omega)]

private theorem pow_add_one_eq_binomSum (n a : Nat) :
    (a + 1) ^ n = binomSum n a n + a ^ n := by
  induction n with
  | zero =>
    simp only [binomSum, Nat.pow_zero, Nat.zero_add]
  | succ m ih =>
    have hpow : (a + 1) ^ (m + 1) = (a + 1) ^ m * (a + 1) := Nat.pow_succ (a + 1) m
    rw [hpow, ih, Nat.mul_add, Nat.mul_one, Nat.add_mul]
    have hcomm : binomSum m a m * a = a * binomSum m a m := Nat.mul_comm _ _
    have hpow2 : a ^ m * a = a ^ (m + 1) := (Nat.pow_succ a m).symm
    have hsum := binomSum_succ_n m a m
    have htop : binomSum m a (m + 1) = binomSum m a m + binom m m * a ^ m := rfl
    rw [binom_self m, Nat.one_mul] at htop
    rw [hcomm, hpow2, hsum, htop]
    omega

private theorem binomSum_ge_one (n a : Nat) : ∀ k : Nat, 1 ≤ binomSum n a (k + 1)
  | 0 => by simp [binomSum, binom_zero]
  | k + 1 => by
    have ih := binomSum_ge_one n a k
    change 1 ≤ binomSum n a (k + 1) + binom n (k + 1) * a ^ (k + 1)
    omega

private theorem fndsaQ_dvd_binomSum_tail (a : Nat) :
    ∀ k : Nat, k < fndsaQ → fndsaQ ∣ (binomSum fndsaQ a (k + 1) - 1)
  | 0, _ => by
    simp only [binomSum, binom_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add, Nat.sub_self]
    exact Nat.dvd_zero fndsaQ
  | k + 1, hk => by
    have ih := fndsaQ_dvd_binomSum_tail a k (by omega)
    have hpos : 1 ≤ binomSum fndsaQ a (k + 1) := binomSum_ge_one fndsaQ a k
    have hsub : binomSum fndsaQ a (k + 2) - 1 =
        (binomSum fndsaQ a (k + 1) - 1) + binom fndsaQ (k + 1) * a ^ (k + 1) := by
      have hstep : binomSum fndsaQ a (k + 2) =
          binomSum fndsaQ a (k + 1) + binom fndsaQ (k + 1) * a ^ (k + 1) := rfl
      omega
    rw [hsub]
    have hb : fndsaQ ∣ binom fndsaQ (k + 1) := fndsaQ_dvd_binom (k + 1) (by omega) hk
    exact Nat.dvd_add ih (Nat.dvd_trans hb (Nat.dvd_mul_right _ _))

private theorem fndsa_pow_mod_self (a : Nat) :
    a ^ fndsaQ % fndsaQ = a % fndsaQ := by
  induction a with
  | zero =>
    have h : 0 ^ fndsaQ = 0 := Nat.zero_pow (by decide)
    rw [h]
  | succ m ih =>
    have hexp := pow_add_one_eq_binomSum fndsaQ m
    have htail : fndsaQ ∣ (binomSum fndsaQ m fndsaQ - 1) :=
      fndsaQ_dvd_binomSum_tail m (fndsaQ - 1) (by decide)
    have hge1 : 1 ≤ binomSum fndsaQ m fndsaQ := binomSum_ge_one fndsaQ m (fndsaQ - 1)
    rcases htail with ⟨c, hc⟩
    have hrew : (m + 1) ^ fndsaQ = m ^ fndsaQ + 1 + fndsaQ * c := by omega
    rw [hrew, Nat.add_mul_mod_self_left, Nat.add_mod, ih, ← Nat.add_mod]

private theorem fndsaModPow_eq_pow_mod (a e : Nat) :
    fndsaModPow a e = (a ^ e) % fndsaQ := by
  induction e with
  | zero =>
    simp only [fndsaModPow, Nat.pow_zero]
    decide
  | succ m ih =>
    simp only [fndsaModPow]
    rw [ih, ← Nat.mul_mod, Nat.pow_succ, Nat.mul_comm]

private theorem nat_pow_pos (a : Nat) (ha : 0 < a) : ∀ e : Nat, 1 ≤ a ^ e
  | 0 => by simp
  | e + 1 => by
    have ih := nat_pow_pos a ha e
    rw [Nat.pow_succ]
    have h1 : 1 * 1 ≤ a ^ e * a := Nat.mul_le_mul ih ha
    omega

theorem fndsa_fermat_inv_exact (a : Nat) (ha : a % fndsaQ ≠ 0) :
    isPrimeBounded fndsaQ = true ∧
    fndsaModInv a < fndsaQ ∧
    fndsaModMul a (fndsaModInv a) = 1 := by
  have haPos : 0 < a := by
    cases a with
    | zero => simp at ha
    | succ _ => omega
  have hprime : isPrimeBounded fndsaQ = true := by decide
  have hinvDef : fndsaModInv a = (a % fndsaQ) ^ (fndsaQ - 2) % fndsaQ := by
    unfold fndsaModInv
    rw [if_neg ha, fndsaModPow_eq_pow_mod]
  have hinvLt : fndsaModInv a < fndsaQ := by
    rw [hinvDef]
    exact Nat.mod_lt _ (by decide)
  have hflt : a ^ fndsaQ % fndsaQ = a % fndsaQ := fndsa_pow_mod_self a
  have hpowEq : a ^ fndsaQ = a * a ^ (fndsaQ - 1) := by
    have hq1 : fndsaQ = (fndsaQ - 1) + 1 := by decide
    conv => lhs; rw [hq1]
    rw [Nat.pow_succ, Nat.mul_comm]
  have hposPow : 1 ≤ a ^ (fndsaQ - 1) := nat_pow_pos a haPos (fndsaQ - 1)
  have hge : a ≤ a * a ^ (fndsaQ - 1) := by
    have h1 : a * 1 ≤ a * a ^ (fndsaQ - 1) := Nat.mul_le_mul_left a hposPow
    omega
  have hdvd : fndsaQ ∣ a * a ^ (fndsaQ - 1) - a := by
    have hmod : (a * a ^ (fndsaQ - 1)) % fndsaQ = a % fndsaQ := by
      rw [← hpowEq]; exact hflt
    have h1 := Nat.div_add_mod (a * a ^ (fndsaQ - 1)) fndsaQ
    have h2 := Nat.div_add_mod a fndsaQ
    have hdiff : a * a ^ (fndsaQ - 1) - a = fndsaQ * (a * a ^ (fndsaQ - 1) / fndsaQ - a / fndsaQ) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    exact ⟨a * a ^ (fndsaQ - 1) / fndsaQ - a / fndsaQ, hdiff⟩
  have hfact : a * a ^ (fndsaQ - 1) - a = a * (a ^ (fndsaQ - 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hfact] at hdvd
  have hna : ¬ fndsaQ ∣ a := fun h => ha (Nat.mod_eq_zero_of_dvd h)
  have hdvd2 : fndsaQ ∣ a ^ (fndsaQ - 1) - 1 := by
    cases fndsaQ_dvd_mul a (a ^ (fndsaQ - 1) - 1) hdvd with
    | inl h => exact absurd h hna
    | inr h => exact h
  rcases hdvd2 with ⟨c, hc⟩
  have hpow1 : a ^ (fndsaQ - 1) % fndsaQ = 1 := by
    have heq : a ^ (fndsaQ - 1) = 1 + fndsaQ * c := by omega
    rw [heq, Nat.add_mul_mod_self_left]
    decide
  have hmul : fndsaModMul a (fndsaModInv a) = 1 := by
    unfold fndsaModMul
    rw [hinvDef]
    have hpowMod : (a % fndsaQ) ^ (fndsaQ - 2) % fndsaQ = a ^ (fndsaQ - 2) % fndsaQ := by
      clear hpow1 hflt hdvd hfact hna hposPow hge c hc hinvDef hinvLt hpowEq
      induction (fndsaQ - 2) with
      | zero => rfl
      | succ k ihk =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihk, Nat.mod_mod, ← Nat.mul_mod]
    rw [hpowMod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hcomb : a * a ^ (fndsaQ - 2) = a ^ (fndsaQ - 1) := by
      have hq2 : fndsaQ - 1 = (fndsaQ - 2) + 1 := by decide
      rw [hq2, Nat.pow_succ, Nat.mul_comm]
    rw [hcomb]
    exact hpow1
  exact ⟨hprime, hinvLt, hmul⟩

#print axioms fndsa_fermat_inv_exact

theorem fndsa_montgomery_reduce_exact (t : Nat) (ht : t < fndsaQ * fndsaMontR) :
    fndsaMontgomeryReduce t < fndsaQ ∧
    (fndsaMontgomeryReduce t * fndsaMontR) % fndsaQ = t % fndsaQ := by
  unfold fndsaMontgomeryReduce fndsaQ fndsaMontR fndsaMontQInvNeg at *
  dsimp only
  let m := (t * 12287) % 65536
  have hmLt : m < 65536 := Nat.mod_lt _ (by decide)
  have hdiv : (t + m * 12289) % 65536 = 0 := by
    have h1 : (t + m * 12289) % 65536 = (t % 65536 + ((t * 12287) % 65536 * 12289) % 65536) % 65536 := by
      rw [Nat.add_mod]
    have h2 : ((t * 12287) % 65536 * 12289) % 65536 = (t * (12287 * 12289)) % 65536 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    have h4 : t + t * (12287 * 12289) = t * (2304 * 65536) := by
      have hmul : 1 + 12287 * 12289 = 2304 * 65536 := by decide
      calc t + t * (12287 * 12289) = t * 1 + t * (12287 * 12289) := by rw [Nat.mul_one]
        _ = t * (1 + 12287 * 12289) := (Nat.mul_add t 1 _).symm
        _ = t * (2304 * 65536) := by rw [hmul]
    rw [h1, h2, ← Nat.add_mod, h4, ← Nat.mul_assoc]
    exact Nat.mul_mod_left _ 65536
  let u := (t + m * 12289) / 65536
  have huEq : u * 65536 = t + m * 12289 := by
    have hdm := Nat.div_add_mod (t + m * 12289) 65536
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm
    exact hdm
  have huLt : u < 2 * 12289 := by
    have h1 : m * 12289 ≤ 65535 * 12289 := Nat.mul_le_mul_right 12289 (by omega)
    omega
  change (if 12289 ≤ u then u - 12289 else u) < 12289 ∧
      (if 12289 ≤ u then u - 12289 else u) * 65536 % 12289 = t % 12289
  by_cases hge : 12289 ≤ u
  · rw [if_pos hge]
    constructor
    · omega
    · have hsub : (u - 12289) * 65536 + 12289 * 65536 = u * 65536 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge]
      have hcong : ((u - 12289) * 65536) % 12289 = (u * 65536) % 12289 := by
        rw [← hsub, Nat.add_mul_mod_self_left]
      rw [hcong, huEq, Nat.add_mul_mod_self_right]
  · rw [if_neg hge]
    constructor
    · omega
    · rw [huEq, Nat.add_mul_mod_self_right]

#print axioms fndsa_montgomery_reduce_exact

theorem fndsa_barrett_reduce32_exact (x : Nat) (hx : x ≤ 4294974108) :
    fndsaBarrettReduce32 x = x % fndsaQ := by
  unfold fndsaBarrettReduce32 fndsaBarrettMul32 fndsaQ
  dsimp only
  let q := (x * 349496) / 2 ^ 32
  have hprod_le : q * 12289 ≤ x := by
    have h1 : q * 2 ^ 32 ≤ x * 349496 := by
      have hdm := Nat.div_add_mod (x * 349496) (2 ^ 32)
      rw [Nat.mul_comm]
      omega
    have h2 : q * 2 ^ 32 * 12289 ≤ x * 349496 * 12289 := Nat.mul_le_mul_right 12289 h1
    have h3 : 349496 * 12289 ≤ 2 ^ 32 := by decide
    have h4 : x * 349496 * 12289 ≤ x * 2 ^ 32 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left x h3
    have h5 : (q * 12289) * 2 ^ 32 ≤ x * 2 ^ 32 := by
      have hcomm : (q * 12289) * 2 ^ 32 = q * 2 ^ 32 * 12289 := by
        rw [Nat.mul_right_comm]
      omega
    exact nat_le_of_mul_le_right h5 (by decide)
  have hr_lt : x - q * 12289 < 2 * 12289 := by
    have h1 : x * 349496 < (q + 1) * 2 ^ 32 := by
      have hdm := Nat.div_add_mod (x * 349496) (2 ^ 32)
      have hmlt : (x * 349496) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q]
      omega
    have h2 : x * 349496 * 12289 < (q + 1) * 2 ^ 32 * 12289 :=
      Nat.mul_lt_mul_of_pos_right h1 (by decide)
    have h3 : x * 2 ^ 32 = x * (349496 * 12289) + x * 10952 := by
      rw [← Nat.mul_add]
    have h4 : x * 10952 < 12289 * 2 ^ 32 := by
      have hbound : 4294974108 * 10952 < 12289 * 2 ^ 32 := by decide
      have hle : x * 10952 ≤ 4294974108 * 10952 := Nat.mul_le_mul_right 10952 hx
      omega
    have h5 : (x - q * 12289) * 2 ^ 32 < (2 * 12289) * 2 ^ 32 := by
      have hsub : (x - q * 12289) * 2 ^ 32 + q * 12289 * 2 ^ 32 = x * 2 ^ 32 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hprod_le]
      have hcomm1 : q * 12289 * 2 ^ 32 = q * 2 ^ 32 * 12289 := by rw [Nat.mul_right_comm]
      have hcomm2 : (q + 1) * 2 ^ 32 * 12289 = q * 2 ^ 32 * 12289 + 12289 * 2 ^ 32 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm (2 ^ 32) 12289]
      have hcomm3 : x * 349496 * 12289 = x * (349496 * 12289) := Nat.mul_assoc _ _ _
      have hcomm4 : (2 * 12289) * 2 ^ 32 = 12289 * 2 ^ 32 + 12289 * 2 ^ 32 := by omega
      omega
    exact Nat.lt_of_mul_lt_mul_right h5
  change (if 12289 ≤ x - q * 12289 then x - q * 12289 - 12289 else x - q * 12289) = x % 12289
  by_cases hge : 12289 ≤ x - q * 12289
  · rw [if_pos hge]
    have hxEq : x = (x - q * 12289 - 12289) + (q + 1) * 12289 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    conv => rhs; rw [hxEq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg hge]
    have hxEq : x = (x - q * 12289) + q * 12289 := by omega
    conv => rhs; rw [hxEq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

#print axioms fndsa_barrett_reduce32_exact

/-- NTT primitive 2n-th roots of unity and inverse constants for FN-DSA-512 and FN-DSA-1024. -/
def fndsaNTTConstants (n : Nat) : Nat × Nat × Nat :=
  if n = 512 then (49, 1254, 12265) else (7, 8778, 12277)

/-- Forward Cooley-Tukey butterfly mod 12289. -/
def fndsaFwdButterfly (u v s : Nat) : Nat × Nat :=
  let vs := fndsaModMul v s
  (fndsaModAdd u vs, fndsaModSub u vs)

/-- Inverse Gentleman-Sande butterfly mod 12289. -/
def fndsaInvButterfly (u v sInv : Nat) : Nat × Nat :=
  (fndsaModAdd u v, fndsaModMul (fndsaModSub u v) sInv)

private theorem fndsaModPow_add (a e1 e2 : Nat) :
    fndsaModPow a (e1 + e2) = (fndsaModPow a e1 * fndsaModPow a e2) % fndsaQ := by
  rw [fndsaModPow_eq_pow_mod, fndsaModPow_eq_pow_mod, fndsaModPow_eq_pow_mod,
      ← Nat.mul_mod, ← Nat.pow_add]

theorem fndsa_ntt_roots_and_butterfly_roundtrip :
    fndsaModMul 49 1254 = 1 ∧
    fndsaModPow 49 512 = 12288 ∧
    fndsaModMul 512 12265 = 1 ∧
    fndsaModMul 7 8778 = 1 ∧
    fndsaModPow 7 1024 = 12288 ∧
    fndsaModMul 1024 12277 = 1 ∧
    (∀ u v s sInv : Nat, u < fndsaQ → v < fndsaQ →
      fndsaModMul s sInv = 1 →
      let fwd := fndsaFwdButterfly u v s
      fndsaInvButterfly fwd.1 fwd.2 sInv = ((2 * u) % fndsaQ, (2 * v) % fndsaQ)) := by
  have hpow49 : fndsaModPow 49 512 = 12288 := by
    have h16 : fndsaModPow 49 16 = 7468 := by decide
    have h32 : fndsaModPow 49 32 = 3542 := by
      rw [show (32 : Nat) = 16 + 16 by decide, fndsaModPow_add, h16]; decide
    have h64 : fndsaModPow 49 64 = 10984 := by
      rw [show (64 : Nat) = 32 + 32 by decide, fndsaModPow_add, h32]; decide
    have h128 : fndsaModPow 49 128 = 7143 := by
      rw [show (128 : Nat) = 64 + 64 by decide, fndsaModPow_add, h64]; decide
    have h256 : fndsaModPow 49 256 = 10810 := by
      rw [show (256 : Nat) = 128 + 128 by decide, fndsaModPow_add, h128]; decide
    rw [show (512 : Nat) = 256 + 256 by decide, fndsaModPow_add, h256]; decide
  have hpow7 : fndsaModPow 7 1024 = 12288 := by
    have h2 : fndsaModPow 7 2 = 49 := by decide
    have hsq : ∀ k : Nat, fndsaModPow 7 (2 * k) = fndsaModPow 49 k := by
      intro k
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, fndsaModPow_add, ih, h2]
        rw [fndsaModPow_eq_pow_mod, fndsaModPow_eq_pow_mod]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.pow_succ]
    rw [show (1024 : Nat) = 2 * 512 by decide, hsq 512, hpow49]
  refine ⟨by decide, hpow49, by decide, by decide, hpow7, by decide, ?_⟩
  intro u v s sInv hu hv hinv
  unfold fndsaFwdButterfly fndsaInvButterfly fndsaModAdd fndsaModSub fndsaModMul at *
  dsimp only
  let vs := (v * s) % fndsaQ
  have hvsLt : vs < fndsaQ := Nat.mod_lt _ (by decide)
  have h1 : ((u + vs) % fndsaQ + (u % fndsaQ + fndsaQ - vs % fndsaQ) % fndsaQ) % fndsaQ =
      (2 * u) % fndsaQ := by
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hvsLt]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : u + vs + (u + fndsaQ - vs) = 2 * u + fndsaQ := by omega
    rw [heq, Nat.add_mod_right]
  have h2 : (((u + vs) % fndsaQ % fndsaQ + fndsaQ -
      (u % fndsaQ + fndsaQ - vs % fndsaQ) % fndsaQ % fndsaQ) % fndsaQ * sInv) % fndsaQ =
      (2 * v) % fndsaQ := by
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hvsLt, Nat.mod_mod, Nat.mod_mod]
    have hdiff : ((u + vs) % fndsaQ + fndsaQ - (u + fndsaQ - vs) % fndsaQ) % fndsaQ =
        (2 * vs) % fndsaQ := by
      have hq : fndsaQ = 12289 := rfl
      by_cases hc1 : u + vs < fndsaQ
      · rw [Nat.mod_eq_of_lt hc1]
        by_cases hc2 : vs ≤ u
        · have hsub : u + fndsaQ - vs = (u - vs) + fndsaQ := by omega
          have hlt2 : u - vs < fndsaQ := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          have heq : u + vs + fndsaQ - (u - vs) = 2 * vs + fndsaQ := by omega
          rw [heq, Nat.add_mod_right]
        · have hlt2 : u + fndsaQ - vs < fndsaQ := by omega
          rw [Nat.mod_eq_of_lt hlt2]
          have heq : u + vs + fndsaQ - (u + fndsaQ - vs) = 2 * vs := by omega
          rw [heq]
      · have hc1' : u + vs = (u + vs - fndsaQ) + fndsaQ := by omega
        have hlt1 : u + vs - fndsaQ < fndsaQ := by omega
        rw [hc1', Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
        by_cases hc2 : vs ≤ u
        · have hsub : u + fndsaQ - vs = (u - vs) + fndsaQ := by omega
          have hlt2 : u - vs < fndsaQ := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
          have heq : u + vs - fndsaQ + fndsaQ - (u - vs) = 2 * vs := by omega
          rw [heq]
        · have hlt2 : u + fndsaQ - vs < fndsaQ := by omega
          rw [Nat.mod_eq_of_lt hlt2]
          have heq : u + vs - fndsaQ + fndsaQ - (u + fndsaQ - vs) = 2 * vs - fndsaQ := by omega
          rw [heq]
          have hadd : 2 * vs = (2 * vs - fndsaQ) + fndsaQ := by omega
          conv => rhs; rw [hadd]
          rw [Nat.add_mod_right]
    rw [hdiff, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul : 2 * vs * sInv % fndsaQ = (2 * v * (s * sInv)) % fndsaQ := by
      change 2 * ((v * s) % fndsaQ) * sInv % fndsaQ = _
      rw [Nat.mul_mod (2 * ((v * s) % fndsaQ)), Nat.mul_mod 2 ((v * s) % fndsaQ), Nat.mod_mod,
        ← Nat.mul_mod 2 (v * s), ← Nat.mul_mod (2 * (v * s))]
      have hassoc : 2 * (v * s) * sInv = 2 * v * (s * sInv) := by
        rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      rw [hassoc]
    rw [hmul, Nat.mul_mod (2 * v) (s * sInv), hinv, Nat.mul_one, Nat.mod_mod]
  exact Prod.ext h1 h2

#print axioms fndsa_ntt_roots_and_butterfly_roundtrip

/-- FN-DSA verification equation: s1 + prod == c (mod 12289) with centered s1 in [-6144, 6144]. -/
def fndsaRecoverS1 (c prod : Nat) : Int :=
  fndsaCentered (fndsaModSub c prod)

def fndsaVerifyEquation (c prod : Nat) (s1 : Int) : Prop :=
  ((s1 + (prod : Int)) % (fndsaQ : Int) = (c : Int) % (fndsaQ : Int)) ∧
  (-(fndsaQHalf : Int) ≤ s1 ∧ s1 ≤ (fndsaQHalf : Int))

def fndsaTermNormSq (s1 s2 : Int) : Nat :=
  s1.natAbs * s1.natAbs + s2.natAbs * s2.natAbs

def fndsaPolyNormSq (n : Nat) (s1 s2 : Nat → Int) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => fndsaPolyNormSq k s1 s2 + fndsaTermNormSq (s1 k) (s2 k)

def fndsaIsShort (n : Nat) (s1 s2 : Nat → Int) (beta2 : Nat) : Prop :=
  fndsaPolyNormSq n s1 s2 ≤ beta2

theorem fndsa_recoverS1_unique_verify_eq (c prod : Nat) :
    fndsaVerifyEquation c prod (fndsaRecoverS1 c prod) ∧
    (∀ s1 : Int, fndsaVerifyEquation c prod s1 → s1 = fndsaRecoverS1 c prod) := by
  let u : Nat := (c % 12289 + 12289 - prod % 12289) % 12289
  have huLt : u < 12289 := Nat.mod_lt _ (by decide)
  have huMod : u % 12289 = u := Nat.mod_eq_of_lt huLt
  have hsumMod : ((u : Int) + (prod : Int)) % (12289 : Int) = (c : Int) % (12289 : Int) := by
    have hnat : (u + prod) % 12289 = c % 12289 := by
      change ((c % 12289 + 12289 - prod % 12289) % 12289 + prod) % 12289 = c % 12289
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hle : prod % 12289 ≤ c % 12289 + 12289 := by
        have : prod % 12289 < 12289 := Nat.mod_lt _ (by decide)
        omega
      have heq : c % 12289 + 12289 - prod % 12289 + prod % 12289 = c % 12289 + 12289 := by omega
      have h1 : (c % 12289 + 12289 - prod % 12289 + prod) % 12289 =
          (c % 12289 + 12289 - prod % 12289 + prod % 12289) % 12289 := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [h1, heq, Nat.add_mod_right, Nat.mod_mod]
    have hcast : (((u + prod : Nat) : Int) % ((12289 : Nat) : Int)) = ((c % 12289 : Nat) : Int) := by
      rw [← Int.ofNat_emod, hnat]
    have hcast2 : ((c : Int) % ((12289 : Nat) : Int)) = ((c % 12289 : Nat) : Int) :=
      (Int.ofNat_emod c 12289).symm
    rw [Int.ofNat_add] at hcast
    exact hcast.trans hcast2.symm
  have hrecEq : fndsaRecoverS1 c prod =
      if 6144 < u then (u : Int) - 12289 else (u : Int) := by
    unfold fndsaRecoverS1 fndsaCentered fndsaModSub fndsaQ fndsaQHalf
    dsimp only
    change (if 6144 < u % 12289 then ((u % 12289 : Nat) : Int) - 12289 else ((u % 12289 : Nat) : Int)) = _
    rw [huMod]
  have hmain : fndsaVerifyEquation c prod (fndsaRecoverS1 c prod) := by
    unfold fndsaVerifyEquation fndsaQ fndsaQHalf
    rw [hrecEq]
    by_cases hgt : 6144 < u
    · rw [if_pos hgt]
      refine ⟨?_, by omega, by omega⟩
      have hshift : ((u : Int) - 12289 + (prod : Int)) = ((u : Int) + (prod : Int)) + (-1) * (12289 : Int) := by omega
      change (((u : Int) - 12289 + (prod : Int)) % (12289 : Int)) = (c : Int) % (12289 : Int)
      rw [hshift, Int.add_mul_emod_self]
      exact hsumMod
    · rw [if_neg hgt]
      exact ⟨hsumMod, by omega, by omega⟩
  refine ⟨hmain, ?_⟩
  intro s1 hs
  unfold fndsaVerifyEquation fndsaQ fndsaQHalf at hs
  rcases hs with ⟨hsMod, hsLo, hsHi⟩
  have hsMod' : (s1 + (prod : Int)) % (12289 : Int) = (c : Int) % (12289 : Int) := hsMod
  have hmainEq : (fndsaRecoverS1 c prod + (prod : Int)) % (12289 : Int) = (c : Int) % (12289 : Int) := hmain.1
  have hmainLo : -(6144 : Int) ≤ fndsaRecoverS1 c prod := hmain.2.1
  have hmainHi : fndsaRecoverS1 c prod ≤ (6144 : Int) := hmain.2.2
  have hdiffMod : (s1 - fndsaRecoverS1 c prod) % (12289 : Int) = 0 := by
    have heq : s1 - fndsaRecoverS1 c prod =
        (s1 + (prod : Int)) - (fndsaRecoverS1 c prod + (prod : Int)) := by omega
    rw [heq, Int.sub_emod, hsMod', hmainEq, Int.sub_self, Int.zero_emod]
  have hdvd : (12289 : Int) ∣ (s1 - fndsaRecoverS1 c prod) := Int.dvd_of_emod_eq_zero hdiffMod
  rcases hdvd with ⟨k, hk⟩
  have hk0 : k = 0 := by omega
  omega

#print axioms fndsa_recoverS1_unique_verify_eq

/-- FN-DSA parameter sets (FN-DSA-512 and FN-DSA-1024). -/
inductive FNDSAParam where
  | fndsa512
  | fndsa1024
  deriving DecidableEq, Repr

def FNDSAParam.id : FNDSAParam → Nat
  | .fndsa512 => 1
  | .fndsa1024 => 2

def FNDSAParam.logn : FNDSAParam → Nat
  | .fndsa512 => 9
  | .fndsa1024 => 10

def FNDSAParam.degree : FNDSAParam → Nat
  | .fndsa512 => 512
  | .fndsa1024 => 1024

def FNDSAParam.pkSize (p : FNDSAParam) : Nat :=
  1 + (p.degree * 14) / 8

def FNDSAParam.sigSize : FNDSAParam → Nat
  | .fndsa512 => 666
  | .fndsa1024 => 1280

def FNDSAParam.beta2 : FNDSAParam → Nat
  | .fndsa512 => 34034726
  | .fndsa1024 => 70265242

def FNDSAParam.headerByte (p : FNDSAParam) : Nat :=
  48 + p.logn

/-- Independent 14-bit bitpacking of 4 canonical mod-12289 coefficients into 7 bytes. -/
def fndsaPack4Coeffs14 (c0 c1 c2 c3 : Nat) : List Nat :=
  [ c0 / 64,
    (c0 % 64) * 4 + c1 / 4096,
    (c1 / 16) % 256,
    (c1 % 16) * 16 + c2 / 1024,
    (c2 / 4) % 256,
    (c2 % 4) * 64 + c3 / 256,
    c3 % 256 ]

def fndsaUnpack4Coeffs14 (b0 b1 b2 b3 b4 b5 b6 : Nat) : Nat × Nat × Nat × Nat :=
  ( b0 * 64 + b1 / 4,
    (b1 % 4) * 4096 + b2 * 16 + b3 / 16,
    (b3 % 16) * 1024 + b4 * 4 + b5 / 64,
    (b5 % 64) * 256 + b6 )

theorem fndsa_pack14_roundtrip (c0 c1 c2 c3 : Nat)
    (h0 : c0 < fndsaQ) (h1 : c1 < fndsaQ) (h2 : c2 < fndsaQ) (h3 : c3 < fndsaQ) :
    let bs := fndsaPack4Coeffs14 c0 c1 c2 c3
    (∀ b ∈ bs, b < 256) ∧
    match bs with
    | [b0, b1, b2, b3, b4, b5, b6] => fndsaUnpack4Coeffs14 b0 b1 b2 b3 b4 b5 b6 = (c0, c1, c2, c3)
    | _ => False := by
  unfold fndsaPack4Coeffs14 fndsaUnpack4Coeffs14 fndsaQ at *
  dsimp only
  refine ⟨?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩

#print axioms fndsa_pack14_roundtrip

/-- Independent Golomb-Rice compressed signature coefficient decoder (rejects -0 and |v| > 2047). -/
def fndsaDecodeCompCoeff (sign lo hi : Nat) : Option Int :=
  if (sign = 0 ∨ sign = 1) ∧ lo < 128 ∧ hi ≤ 16 then
    let mag := hi * 128 + lo
    if (sign = 1 ∧ mag = 0) ∨ 2047 < mag then
      none
    else if sign = 1 then
      some (-(mag : Int))
    else
      some (mag : Int)
  else
    none

theorem fndsa_params_invariants (p : FNDSAParam) :
    p.degree = 2 ^ p.logn ∧
    (p = .fndsa512 → p.pkSize = 897 ∧ p.sigSize = 666 ∧ p.headerByte = 57) ∧
    (p = .fndsa1024 → p.pkSize = 1793 ∧ p.sigSize = 1280 ∧ p.headerByte = 58) ∧
    41 < p.sigSize ∧
    p.beta2 < 1024 * (6144 * 6144 + 32768 * 32768) := by
  cases p <;> decide

#print axioms fndsa_params_invariants

-- =============================================================================
-- 2. Independent Finite Field Specifications: GF(16) and GF(256)
--    Polynomial rings GF(2)[x]/(x^4 + x + 1) and GF(2)[x]/(x^8 + x^4 + x^3 + x + 1)
-- =============================================================================

/-- Carryless polynomial product in GF(2)[x] of two degree < 4 polynomials. -/
def clMul4 (a b : BitVec 4) : BitVec 8 :=
  let a8 := a.zeroExtend 8
  (if b.getLsbD 0 then a8 else 0#8) ^^^
  (if b.getLsbD 1 then a8 <<< 1 else 0#8) ^^^
  (if b.getLsbD 2 then a8 <<< 2 else 0#8) ^^^
  (if b.getLsbD 3 then a8 <<< 3 else 0#8)

/-- Exact polynomial remainder in GF(2)[x] modulo x^4 + x + 1 (using x^4 = x + 1 twice). -/
def polyModGF16 (p : BitVec 8) : BitVec 4 :=
  let lo := p.truncate 4
  let hi := (p >>> 4).truncate 4
  let hi8 := hi.zeroExtend 8
  let t := hi8 ^^^ (hi8 <<< 1)
  let tLo := t.truncate 4
  let tHi := (t >>> 4).truncate 4
  lo ^^^ tLo ^^^ tHi ^^^ (tHi <<< 1)

def gf16Add (a b : BitVec 4) : BitVec 4 := a ^^^ b

def gf16Mul (a b : BitVec 4) : BitVec 4 := polyModGF16 (clMul4 a b)

/-- Multiplicative inverse a^14 = a^2 * a^4 * a^8 in GF(16). -/
def gf16Inv (a : BitVec 4) : BitVec 4 :=
  let a2 := gf16Mul a a
  let a4 := gf16Mul a2 a2
  let a8 := gf16Mul a4 a4
  gf16Mul (gf16Mul a2 a4) a8

theorem gf16_ring_axioms (a b c : BitVec 4) :
    gf16Mul a b = gf16Mul b a ∧
    gf16Mul (gf16Mul a b) c = gf16Mul a (gf16Mul b c) ∧
    gf16Mul a (gf16Add b c) = gf16Add (gf16Mul a b) (gf16Mul a c) ∧
    gf16Mul a 1#4 = a ∧
    gf16Mul a 0#4 = 0#4 := by
  have hab : ∃ ab, ab = gf16Mul a b := ⟨_, rfl⟩
  have hbc : ∃ bc, bc = gf16Mul b c := ⟨_, rfl⟩
  rcases hab with ⟨ab, hab⟩
  rcases hbc with ⟨bc, hbc⟩
  rw [← hab, ← hbc]
  unfold gf16Mul polyModGF16 clMul4 at hab hbc ⊢
  unfold gf16Add
  bv_decide

#print axioms gf16_ring_axioms

theorem gf16_inv_exact (a : BitVec 4) :
    (a ≠ 0#4 → gf16Mul a (gf16Inv a) = 1#4) ∧
    gf16Inv 0#4 = 0#4 ∧
    (gf16Inv a = 0#4 ↔ a = 0#4) := by
  have h1 : ∀ y : BitVec 4, ∀ x : BitVec 4, x = gf16Inv y →
      (y ≠ 0#4 → gf16Mul y x = 1#4) ∧ (x = 0#4 ↔ y = 0#4) := by
    intro y x hx
    unfold gf16Inv at hx
    dsimp only at hx
    generalize ha2 : gf16Mul y y = a2 at hx
    generalize ha4 : gf16Mul a2 a2 = a4 at hx
    generalize ha8 : gf16Mul a4 a4 = a8 at hx
    generalize ha6 : gf16Mul a2 a4 = a6 at hx
    unfold gf16Mul polyModGF16 clMul4 at ha2 ha4 ha8 ha6 hx ⊢
    bv_decide
  have hmain := h1 a (gf16Inv a) rfl
  have hz : gf16Inv 0#4 = 0#4 := (h1 0#4 (gf16Inv 0#4) rfl).2.mpr rfl
  exact ⟨hmain.1, hz, hmain.2⟩

#print axioms gf16_inv_exact

/-- Carryless polynomial product in GF(2)[x] of two degree < 8 polynomials. -/
def clMul8 (a b : BitVec 8) : BitVec 16 :=
  let a16 := a.zeroExtend 16
  (if b.getLsbD 0 then a16 else 0#16) ^^^
  (if b.getLsbD 1 then a16 <<< 1 else 0#16) ^^^
  (if b.getLsbD 2 then a16 <<< 2 else 0#16) ^^^
  (if b.getLsbD 3 then a16 <<< 3 else 0#16) ^^^
  (if b.getLsbD 4 then a16 <<< 4 else 0#16) ^^^
  (if b.getLsbD 5 then a16 <<< 5 else 0#16) ^^^
  (if b.getLsbD 6 then a16 <<< 6 else 0#16) ^^^
  (if b.getLsbD 7 then a16 <<< 7 else 0#16)

/-- Exact polynomial remainder in GF(2)[x] modulo x^8 + x^4 + x^3 + x + 1
    (using x^8 = x^4 + x^3 + x + 1 in two algebraic reduction passes). -/
def polyModGF256 (p : BitVec 16) : BitVec 8 :=
  let lo := p.truncate 8
  let hi := (p >>> 8).truncate 8
  let h16 := hi.zeroExtend 16
  let t := h16 ^^^ (h16 <<< 1) ^^^ (h16 <<< 3) ^^^ (h16 <<< 4)
  let tLo := t.truncate 8
  let tHi := (t >>> 8).truncate 8
  lo ^^^ tLo ^^^ tHi ^^^ (tHi <<< 1) ^^^ (tHi <<< 3) ^^^ (tHi <<< 4)

def gf256Add (a b : BitVec 8) : BitVec 8 := a ^^^ b

def gf256Mul (a b : BitVec 8) : BitVec 8 := polyModGF256 (clMul8 a b)

/-- Square-and-multiply a^254 in GF(2^8) (a^(2^8 - 2)). -/
def gf256Inv (a : BitVec 8) : BitVec 8 :=
  let a2   := gf256Mul a a
  let a4   := gf256Mul a2 a2
  let a8   := gf256Mul a4 a4
  let a16  := gf256Mul a8 a8
  let a32  := gf256Mul a16 a16
  let a64  := gf256Mul a32 a32
  let a128 := gf256Mul a64 a64
  let p1   := gf256Mul a2 a4
  let p2   := gf256Mul p1 a8
  let p3   := gf256Mul p2 a16
  let p4   := gf256Mul p3 a32
  let p5   := gf256Mul p4 a64
  gf256Mul p5 a128

private theorem clMul8_comm (a b : BitVec 8) : clMul8 a b = clMul8 b a := by
  unfold clMul8
  bv_decide

private theorem clMul8_xor_right (a b c : BitVec 8) :
    clMul8 a (b ^^^ c) = clMul8 a b ^^^ clMul8 a c := by
  unfold clMul8
  bv_decide

private theorem polyModGF256_xor (p q : BitVec 16) :
    polyModGF256 (p ^^^ q) = polyModGF256 p ^^^ polyModGF256 q := by
  unfold polyModGF256
  bv_decide

theorem gf256_ring_axioms (a b c : BitVec 8) :
    gf256Mul a b = gf256Mul b a ∧
    gf256Mul a (gf256Add b c) = gf256Add (gf256Mul a b) (gf256Mul a c) ∧
    gf256Mul a 1#8 = a ∧
    gf256Mul a 0#8 = 0#8 ∧
    gf256Mul a 2#8 = ((a <<< 1) ^^^ (if a.getLsbD 7 then 0x1b#8 else 0#8)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold gf256Mul; rw [clMul8_comm]
  · unfold gf256Mul gf256Add; rw [clMul8_xor_right, polyModGF256_xor]
  · unfold gf256Mul polyModGF256 clMul8; bv_decide
  · unfold gf256Mul polyModGF256 clMul8; bv_decide
  · unfold gf256Mul polyModGF256 clMul8; bv_decide

#print axioms gf256_ring_axioms

theorem gf256_inv_exact (a : BitVec 8) :
    (a ≠ 0#8 → gf256Mul a (gf256Inv a) = 1#8) ∧
    gf256Inv 0#8 = 0#8 ∧
    (gf256Inv a = 0#8 ↔ a = 0#8) := by
  have hmain : ∀ y : BitVec 8, ∀ x : BitVec 8, x = gf256Inv y →
      (y ≠ 0#8 → gf256Mul y x = 1#8) ∧ (x = 0#8 ↔ y = 0#8) := by
    intro y x hx
    unfold gf256Inv at hx
    dsimp only at hx
    generalize ha2   : gf256Mul y y = a2 at hx
    generalize ha4   : gf256Mul a2 a2 = a4 at hx
    generalize ha8   : gf256Mul a4 a4 = a8 at hx
    generalize ha16  : gf256Mul a8 a8 = a16 at hx
    generalize ha32  : gf256Mul a16 a16 = a32 at hx
    generalize ha64  : gf256Mul a32 a32 = a64 at hx
    generalize ha128 : gf256Mul a64 a64 = a128 at hx
    generalize hp1   : gf256Mul a2 a4 = p1 at hx
    generalize hp2   : gf256Mul p1 a8 = p2 at hx
    generalize hp3   : gf256Mul p2 a16 = p3 at hx
    generalize hp4   : gf256Mul p3 a32 = p4 at hx
    generalize hp5   : gf256Mul p4 a64 = p5 at hx
    unfold gf256Mul polyModGF256 clMul8 at ha2 ha4 ha8 ha16 ha32 ha64 ha128 hp1 hp2 hp3 hp4 hp5 hx ⊢
    bv_decide
  have hm := hmain a (gf256Inv a) rfl
  have hz : gf256Inv 0#8 = 0#8 := (hmain 0#8 (gf256Inv 0#8) rfl).2.mpr rfl
  exact ⟨hm.1, hz, hm.2⟩

#print axioms gf256_inv_exact

/-- FIPS 197 AES S-box affine transformation over GF(2)^8. -/
def aesAffineSpec (b : BitVec 8) : BitVec 8 :=
  b ^^^ b.rotateLeft 1 ^^^ b.rotateLeft 2 ^^^ b.rotateLeft 3 ^^^ b.rotateLeft 4 ^^^ 0x63#8

/-- FIPS 197 AES S-box: SubBytes(b) = Affine(Inv(b)). -/
def aesSBoxSpec (b : BitVec 8) : BitVec 8 :=
  aesAffineSpec (gf256Inv b)

/-- FIPS 197 AES MixColumns matrix multiplication on a 4-byte column over GF(2^8). -/
def aesMixColumnSpec (s0 s1 s2 s3 : BitVec 8) : BitVec 8 × BitVec 8 × BitVec 8 × BitVec 8 :=
  ( gf256Mul 2#8 s0 ^^^ gf256Mul 3#8 s1 ^^^ s2 ^^^ s3,
    s0 ^^^ gf256Mul 2#8 s1 ^^^ gf256Mul 3#8 s2 ^^^ s3,
    s0 ^^^ s1 ^^^ gf256Mul 2#8 s2 ^^^ gf256Mul 3#8 s3,
    gf256Mul 3#8 s0 ^^^ s1 ^^^ s2 ^^^ gf256Mul 2#8 s3 )

private theorem gf256_inv_unique (a b : BitVec 8) (h : gf256Mul a b = 1#8) :
    gf256Inv a = b := by
  have ha : a ≠ 0#8 := by
    intro hz; subst hz
    have h0 : gf256Mul 0#8 b = 0#8 := by
      rw [(gf256_ring_axioms 0#8 b 0#8).1]
      exact (gf256_ring_axioms b 0#8 0#8).2.2.2.1
    rw [h0] at h
    cases h
  have hinv : gf256Mul a (gf256Inv a) = 1#8 := (gf256_inv_exact a).1 ha
  have hdiff : gf256Mul a (gf256Add (gf256Inv a) b) = 0#8 := by
    rw [(gf256_ring_axioms a (gf256Inv a) b).2.1, hinv, h]
    unfold gf256Add
    bv_decide
  have hzero : ∀ x y : BitVec 8, x ≠ 0#8 → gf256Mul x y = 0#8 → y = 0#8 := by
    intro x y hx hxy
    have hxi : gf256Mul x (gf256Inv x) = 1#8 := (gf256_inv_exact x).1 hx
    -- Use GF(256) integral domain property directly via bv_decide (2 muls total).
    unfold gf256Mul polyModGF256 clMul8 at hxy
    bv_decide
  have hadd0 : gf256Add (gf256Inv a) b = 0#8 := hzero a _ ha hdiff
  unfold gf256Add at hadd0
  bv_decide

theorem aes_sbox_and_mixcolumn_vectors :
    aesSBoxSpec 0x00#8 = 0x63#8 ∧
    aesSBoxSpec 0x01#8 = 0x7c#8 ∧
    aesSBoxSpec 0x53#8 = 0xed#8 ∧
    gf256Mul 0x57#8 0x83#8 = 0xc1#8 ∧
    aesMixColumnSpec 0xdb#8 0x13#8 0x53#8 0x45#8 = (0x8e#8, 0x4d#8, 0xa1#8, 0xbc#8) := by
  have hinv0 : gf256Inv 0x00#8 = 0x00#8 := (gf256_inv_exact 0x00#8).2.1
  have hinv1 : gf256Inv 0x01#8 = 0x01#8 := gf256_inv_unique 0x01#8 0x01#8 (by
    unfold gf256Mul polyModGF256 clMul8; bv_decide)
  have hinv53 : gf256Inv 0x53#8 = 0xca#8 := gf256_inv_unique 0x53#8 0xca#8 (by
    unfold gf256Mul polyModGF256 clMul8; bv_decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold aesSBoxSpec; rw [hinv0]; unfold aesAffineSpec; bv_decide
  · unfold aesSBoxSpec; rw [hinv1]; unfold aesAffineSpec; bv_decide
  · unfold aesSBoxSpec; rw [hinv53]; unfold aesAffineSpec; bv_decide
  · unfold gf256Mul polyModGF256 clMul8; bv_decide
  · unfold aesMixColumnSpec gf256Mul polyModGF256 clMul8; bv_decide

#print axioms aes_sbox_and_mixcolumn_vectors

-- =============================================================================
-- 3. Shared Nibble Packing & Upper-Triangular Indexing Specifications
-- =============================================================================

def nibbleByteLen (n : Nat) : Nat := (n + 1) / 2

def packNibblePair (lo hi : Nat) : Nat := (lo % 16) + 16 * (hi % 16)

def unpackNibbleAt (raw : Nat → Nat) (i : Nat) : Nat :=
  if i % 2 = 0 then raw (i / 2) % 16 else (raw (i / 2) / 16) % 16

theorem nibble_pack_unpack_roundtrip (elems : Nat → Nat) (i : Nat) :
    let packed : Nat → Nat := fun k => packNibblePair (elems (2 * k)) (elems (2 * k + 1))
    unpackNibbleAt packed i = elems i % 16 := by
  unfold unpackNibbleAt packNibblePair
  dsimp only
  by_cases hev : i % 2 = 0
  · rw [if_pos hev]
    have hi : 2 * (i / 2) = i := by omega
    rw [hi]
    omega
  · rw [if_neg hev]
    have hi : 2 * (i / 2) + 1 = i := by omega
    rw [hi]
    omega

#print axioms nibble_pack_unpack_roundtrip

def upperTriCount (dim : Nat) : Nat := dim * (dim + 1) / 2

def upperTriIdx (dim i j : Nat) : Nat :=
  i * dim - i * (i - 1) / 2 + (j - i)

private theorem two_mul_tri (n : Nat) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.mul_add (k + 1) k 2, Nat.add_mul k 1 k, Nat.one_mul, Nat.mul_add k k 1,
          Nat.mul_one, Nat.mul_comm (k + 1) 2]
    rw [hstep, Nat.add_mul_div_left _ _ (by decide), Nat.mul_add, ih]

private theorem two_mul_tri_prev (i : Nat) : 2 * (i * (i - 1) / 2) = i * (i - 1) := by
  cases i with
  | zero => decide
  | succ k =>
    have hcomm : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
    simp only [Nat.add_sub_cancel]
    rw [hcomm]
    exact two_mul_tri k

private theorem upperTriIdx_row_step (dim i : Nat) (hi : i < dim) :
    upperTriIdx dim i (dim - 1) + 1 = (i + 1) * dim - (i + 1) * i / 2 := by
  unfold upperTriIdx
  have h1 : i * (i - 1) / 2 + i = (i + 1) * i / 2 := by
    have ht1 := two_mul_tri_prev i
    have ht2 : 2 * ((i + 1) * i / 2) = (i + 1) * i := by
      rw [Nat.mul_comm (i + 1) i]; exact two_mul_tri i
    have hquad : i * (i - 1) + 2 * i = (i + 1) * i := by
      cases i with
      | zero => decide
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.add_mul m 1 m, Nat.one_mul, Nat.add_mul (m + 1) 1 (m + 1), Nat.one_mul,
            Nat.mul_add (m + 1) m 1, Nat.mul_one, Nat.add_mul m 1 m, Nat.one_mul]
        omega
    omega
  have hle1 : i * (i - 1) / 2 ≤ i * dim := by
    have : i * (i - 1) ≤ i * dim := Nat.mul_le_mul_left i (by omega)
    omega
  have hle2 : (i + 1) * i / 2 ≤ (i + 1) * dim := by
    have : (i + 1) * i ≤ (i + 1) * dim := Nat.mul_le_mul_left (i + 1) (by omega)
    omega
  have hexp : (i + 1) * dim = i * dim + dim := by rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem upperTriIdx_diag_mono (dim : Nat) :
    ∀ d a : Nat, a + d < dim →
      upperTriIdx dim a a ≤ upperTriIdx dim (a + d) (a + d)
  | 0, _, _ => Nat.le_refl _
  | d + 1, a, h => by
    have ih := upperTriIdx_diag_mono dim d (a + 1) (by omega)
    have hstep := upperTriIdx_row_step dim a (by omega)
    have hdiag : upperTriIdx dim (a + 1) (a + 1) = (a + 1) * dim - (a + 1) * a / 2 := by
      unfold upperTriIdx; simp
    have hrow : upperTriIdx dim a a ≤ upperTriIdx dim a (dim - 1) := by
      unfold upperTriIdx; omega
    have heq : a + (d + 1) = a + 1 + d := by omega
    rw [heq]
    omega

theorem upperTriIdx_bounds_and_injective (dim i1 j1 i2 j2 : Nat)
    (h1 : i1 ≤ j1) (hj1 : j1 < dim) (h2 : i2 ≤ j2) (hj2 : j2 < dim) :
    upperTriIdx dim i1 j1 < upperTriCount dim ∧
    (upperTriIdx dim i1 j1 = upperTriIdx dim i2 j2 → i1 = i2 ∧ j1 = j2) := by
  have hmono : ∀ i j i' j' : Nat, i ≤ j → j < dim → i' ≤ j' → j' < dim → i < i' →
      upperTriIdx dim i j < upperTriIdx dim i' j' := by
    intro i j i' j' hij hj hi'j' hj' hlt
    have hrow : upperTriIdx dim i j ≤ upperTriIdx dim i (dim - 1) := by
      unfold upperTriIdx; omega
    have hstep := upperTriIdx_row_step dim i (by omega)
    have hdiag1 : upperTriIdx dim (i + 1) (i + 1) = (i + 1) * dim - (i + 1) * i / 2 := by
      unfold upperTriIdx; simp
    have hdiag2 : upperTriIdx dim (i + 1) (i + 1) ≤ upperTriIdx dim i' i' := by
      have hsub : i + 1 + (i' - (i + 1)) = i' := by omega
      have hm := upperTriIdx_diag_mono dim (i' - (i + 1)) (i + 1) (by omega)
      rw [hsub] at hm; exact hm
    have hrow2 : upperTriIdx dim i' i' ≤ upperTriIdx dim i' j' := by
      unfold upperTriIdx; omega
    omega
  constructor
  · have hrow : upperTriIdx dim i1 j1 ≤ upperTriIdx dim i1 (dim - 1) := by
      unfold upperTriIdx; omega
    have hlast : upperTriIdx dim (dim - 1) (dim - 1) + 1 = upperTriCount dim := by
      have hs := upperTriIdx_row_step dim (dim - 1) (by omega)
      have hdim1 : dim - 1 + 1 = dim := by omega
      rw [hdim1] at hs
      rw [hs]
      unfold upperTriCount
      have ht1 := two_mul_tri dim
      have ht2 := two_mul_tri_prev dim
      have hquad : dim * (dim - 1) + dim * (dim + 1) = 2 * (dim * dim) := by
        cases dim with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [Nat.mul_succ (m + 1) (m + 1), Nat.mul_add (m + 1) m 1, Nat.mul_one]
          have h1 : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := Nat.mul_succ (m + 1) m
          omega
      omega
    by_cases hlt : i1 < dim - 1
    · have hm := hmono i1 j1 (dim - 1) (dim - 1) h1 hj1 (Nat.le_refl _) (by omega) hlt
      omega
    · have hiEq : i1 = dim - 1 := by omega
      subst hiEq
      have hjEq : j1 = dim - 1 := by omega
      subst hjEq
      omega
  · intro heq
    by_cases hlt : i1 < i2
    · exact absurd heq (Nat.ne_of_lt (hmono i1 j1 i2 j2 h1 hj1 h2 hj2 hlt))
    · by_cases hgt : i2 < i1
      · exact absurd heq.symm (Nat.ne_of_lt (hmono i2 j2 i1 j1 h2 hj2 h1 hj1 hgt))
      · have hiEq : i1 = i2 := by omega
        subst hiEq
        unfold upperTriIdx at heq
        exact ⟨rfl, by omega⟩

#print axioms upperTriIdx_bounds_and_injective

-- =============================================================================
-- 4. MAYO Independent Parameter & Layout Specification
-- =============================================================================

inductive MAYOParam where
  | mayo1 | mayo2 | mayo3 | mayo5
  deriving DecidableEq, Repr

def MAYOParam.id : MAYOParam → Nat
  | .mayo1 => 1 | .mayo2 => 2 | .mayo3 => 3 | .mayo5 => 4

def MAYOParam.n : MAYOParam → Nat
  | .mayo1 => 88 | .mayo2 => 86 | .mayo3 => 118 | .mayo5 => 154

def MAYOParam.m : MAYOParam → Nat
  | .mayo1 => 80 | .mayo2 => 64 | .mayo3 => 108 | .mayo5 => 142

def MAYOParam.o : MAYOParam → Nat
  | .mayo1 => 8 | .mayo2 => 13 | .mayo3 => 10 | .mayo5 => 12

def MAYOParam.k : MAYOParam → Nat
  | .mayo1 => 10 | .mayo2 => 5 | .mayo3 => 11 | .mayo5 => 12

def MAYOParam.v (p : MAYOParam) : Nat := p.n - p.o
def MAYOParam.cols (p : MAYOParam) : Nat := p.k * p.o
def MAYOParam.p1Elems (p : MAYOParam) : Nat := upperTriCount p.v * p.m
def MAYOParam.p2Elems (p : MAYOParam) : Nat := p.v * p.o * p.m
def MAYOParam.p3Elems (p : MAYOParam) : Nat := upperTriCount p.o * p.m
def MAYOParam.pkSize (p : MAYOParam) : Nat := 16 + nibbleByteLen p.p3Elems
def MAYOParam.skSize (_ : MAYOParam) : Nat := 32
def MAYOParam.sigSplit (p : MAYOParam) : Nat := nibbleByteLen (p.k * p.n)
def MAYOParam.sigSize (p : MAYOParam) : Nat := p.sigSplit + 24
def MAYOParam.augStride (p : MAYOParam) : Nat := p.cols + 1
def MAYOParam.augLen (p : MAYOParam) : Nat := p.m * p.augStride
def MAYOParam.whippedTerms (p : MAYOParam) : Nat := upperTriCount p.k

theorem mayo_params_solvable_invariants (p : MAYOParam) :
    p.o < p.n ∧
    1 ≤ p.m ∧ p.m ≤ 142 ∧
    p.m ≤ p.cols ∧ p.cols ≤ 144 ∧
    p.v + p.o = p.n ∧
    p.pkSize > 16 ∧ p.sigSize > 24 := by
  cases p <;> decide

#print axioms mayo_params_solvable_invariants

-- =============================================================================
-- 5. UOV Independent Parameter & Layout Specification
-- =============================================================================

inductive UOVParam where
  | ovIp | ovIs | ovIII | ovV
  deriving DecidableEq, Repr

def UOVParam.id : UOVParam → Nat
  | .ovIp => 1 | .ovIs => 2 | .ovIII => 3 | .ovV => 4

def UOVParam.isGF16 : UOVParam → Bool
  | .ovIs => true
  | _ => false

def UOVParam.n : UOVParam → Nat
  | .ovIp => 112 | .ovIs => 160 | .ovIII => 184 | .ovV => 244

def UOVParam.m : UOVParam → Nat
  | .ovIp => 44 | .ovIs => 64 | .ovIII => 72 | .ovV => 96

def UOVParam.v : UOVParam → Nat
  | .ovIp => 68 | .ovIs => 96 | .ovIII => 112 | .ovV => 148

def uovPackBytes (isGF16 : Bool) (elems : Nat) : Nat :=
  if isGF16 then nibbleByteLen elems else elems

def UOVParam.p1Elems (p : UOVParam) : Nat := upperTriCount p.v * p.m
def UOVParam.p2Elems (p : UOVParam) : Nat := p.v * p.m * p.m
def UOVParam.p3Elems (p : UOVParam) : Nat := upperTriCount p.m * p.m
def UOVParam.p1Bytes (p : UOVParam) : Nat := uovPackBytes p.isGF16 p.p1Elems
def UOVParam.p2Bytes (p : UOVParam) : Nat := uovPackBytes p.isGF16 p.p2Elems
def UOVParam.pkSize (p : UOVParam) : Nat := 16 + uovPackBytes p.isGF16 p.p3Elems
def UOVParam.skSize (_ : UOVParam) : Nat := 32
def UOVParam.sigSplit (p : UOVParam) : Nat := uovPackBytes p.isGF16 p.n
def UOVParam.sigSize (p : UOVParam) : Nat := p.sigSplit + 16
def UOVParam.augStride (p : UOVParam) : Nat := p.m + 1
def UOVParam.augLen (p : UOVParam) : Nat := p.m * p.augStride

theorem uov_params_invariants (p : UOVParam) :
    p.v + p.m = p.n ∧
    p.m < p.v ∧ p.v ≤ 148 ∧ p.m ≤ 96 ∧
    p.pkSize > 16 ∧ p.sigSize > 16 := by
  cases p <;> decide

#print axioms uov_params_invariants

-- =============================================================================
-- 6. VOLE-in-the-Head & FAEST Independent Specification
-- =============================================================================

inductive VoleSecLevel where
  | sec128 | sec192 | sec256
  deriving DecidableEq, Repr

def VoleSecLevel.deg : VoleSecLevel → Nat
  | .sec128 => 128 | .sec192 => 192 | .sec256 => 256

def VoleSecLevel.words : VoleSecLevel → Nat
  | .sec128 => 2 | .sec192 => 3 | .sec256 => 4

def VoleSecLevel.secBytes (s : VoleSecLevel) : Nat := s.words * 8
def VoleSecLevel.comBytes (s : VoleSecLevel) : Nat := 2 * s.secBytes

/-- Low-degree reduction polynomial coefficients for GF(2^128), GF(2^192), GF(2^256). -/
def VoleSecLevel.redPolyLow : VoleSecLevel → Nat
  | .sec128 => 135   -- x^7 + x^2 + x + 1
  | .sec192 => 135   -- x^7 + x^2 + x + 1
  | .sec256 => 1061  -- x^10 + x^5 + x^2 + 1

def voleTreeLeaves (depth : Nat) : Nat := 2 ^ depth
def voleTreeTotalNodes (depth : Nat) : Nat := 2 * 2 ^ depth

/-- Independent VOLE-in-the-Head proof byte size formula. -/
def voleProofSize (secBytes witnessBytes numTrees : Nat) : Nat :=
  let comBytes := 2 * secBytes
  let totalVoleBytes := witnessBytes + secBytes
  let sumDepths := secBytes * 8
  3 * secBytes + witnessBytes + (numTrees - 1) * totalVoleBytes +
    numTrees * comBytes + sumDepths * secBytes

inductive FAESTParam where
  | faest128f | faest128s | faest192f | faest256f
  deriving DecidableEq, Repr

def FAESTParam.id : FAESTParam → Nat
  | .faest128f => 1 | .faest128s => 2 | .faest192f => 3 | .faest256f => 4

def FAESTParam.secLevel : FAESTParam → VoleSecLevel
  | .faest128f => .sec128 | .faest128s => .sec128
  | .faest192f => .sec192 | .faest256f => .sec256

def FAESTParam.keyBytes (p : FAESTParam) : Nat := p.secLevel.secBytes
def FAESTParam.secBytes (p : FAESTParam) : Nat := p.secLevel.secBytes

def FAESTParam.blocks : FAESTParam → Nat
  | .faest128f => 1 | .faest128s => 1 | .faest192f => 2 | .faest256f => 2

def FAESTParam.rounds : FAESTParam → Nat
  | .faest128f => 10 | .faest128s => 10 | .faest192f => 12 | .faest256f => 14

def FAESTParam.ksSBoxes : FAESTParam → Nat
  | .faest128f => 40 | .faest128s => 40 | .faest192f => 32 | .faest256f => 52

def FAESTParam.numTrees : FAESTParam → Nat
  | .faest128f => 16 | .faest128s => 11 | .faest192f => 24 | .faest256f => 32

def FAESTParam.nk (p : FAESTParam) : Nat := p.keyBytes / 4
def FAESTParam.totalWords (p : FAESTParam) : Nat := 4 * (p.rounds + 1)
def FAESTParam.rkBytes (p : FAESTParam) : Nat := 4 * p.totalWords
def FAESTParam.encSBoxes (p : FAESTParam) : Nat := p.blocks * p.rounds * 16
def FAESTParam.witnessBytes (p : FAESTParam) : Nat := p.keyBytes + p.ksSBoxes + p.encSBoxes
def FAESTParam.witnessBits (p : FAESTParam) : Nat := p.witnessBytes * 8
def FAESTParam.totalVoleBytes (p : FAESTParam) : Nat := p.witnessBytes + p.secBytes
def FAESTParam.pkSize (p : FAESTParam) : Nat := 2 * p.blocks * 16
def FAESTParam.skSize (p : FAESTParam) : Nat := p.keyBytes + p.blocks * 16
def FAESTParam.sigSize (p : FAESTParam) : Nat :=
  voleProofSize p.secBytes p.witnessBytes p.numTrees

/-- Independent FIPS 197 AES key-schedule S-box count for Nk words expanded to totalWords. -/
def aesKeyScheduleSBoxCount (nk totalWords : Nat) : Nat :=
  (List.range (totalWords - nk)).foldl (fun acc offset =>
    let w := nk + offset
    if w % nk = 0 || (nk = 8 && w % nk = 4) then acc + 4 else acc) 0

theorem faest_keyschedule_and_vole_layout_consistent (p : FAESTParam) :
    p.secLevel.deg = p.secBytes * 8 ∧
    aesKeyScheduleSBoxCount p.nk p.totalWords = p.ksSBoxes ∧
    p.sigSize = voleProofSize p.secBytes p.witnessBytes p.numTrees ∧
    p.witnessBits % 8 = 0 ∧
    p.witnessBits ≤ 65536 := by
  cases p <;> decide

#print axioms faest_keyschedule_and_vole_layout_consistent

-- =============================================================================
-- 7. SDitH Independent Specification
--    Barrett reduction exactness for ALL m in 1..240, evaluation points,
--    permutations, and VOLE-consistent parameter layouts
-- =============================================================================

def sdithBarrettScale : Nat := 16777216 -- 2^24

/-- Ceiling reciprocal ceil(2^24 / m) for exact 16-bit Barrett reduction. -/
def sdithBarrettRecip (m : Nat) : Nat :=
  if m = 0 then 0 else (sdithBarrettScale + m - 1) / m

def sdithBarrettMod (x m : Nat) : Nat :=
  let q := (x * sdithBarrettRecip m) / sdithBarrettScale
  x - q * m

theorem sdith_barrett_recip_bounds (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 240) :
    sdithBarrettScale ≤ sdithBarrettRecip m * m ∧
    sdithBarrettRecip m * m < sdithBarrettScale + m := by
  unfold sdithBarrettRecip sdithBarrettScale
  have hne : m ≠ 0 := by omega
  rw [if_neg hne]
  have hdm := Nat.div_add_mod (16777216 + m - 1) m
  have hmlt : (16777216 + m - 1) % m < m := Nat.mod_lt _ (by omega)
  rw [Nat.mul_comm] at hdm
  omega

#print axioms sdith_barrett_recip_bounds

theorem sdith_barrett_mod_exact (x m : Nat) (hx : x < 65536) (hm1 : 1 ≤ m) (hm2 : m ≤ 240) :
    sdithBarrettMod x m = x % m := by
  unfold sdithBarrettMod
  dsimp only
  rcases sdith_barrett_recip_bounds m hm1 hm2 with ⟨hRlo, hRhi⟩
  let R := sdithBarrettRecip m
  let k := x / m
  let r := x % m
  have hRlo' : sdithBarrettScale ≤ R * m := hRlo
  have hRhi' : R * m < sdithBarrettScale + m := hRhi
  have hxEq : x = k * m + r := by
    have hdm := Nat.div_add_mod x m
    rw [Nat.mul_comm] at hdm
    exact hdm.symm
  have hrLt : r < m := Nat.mod_lt x (by omega)
  have hlow : k * sdithBarrettScale ≤ x * R := by
    have h1 : k * sdithBarrettScale ≤ k * (R * m) := Nat.mul_le_mul_left k hRlo'
    have h2 : k * (R * m) = (k * m) * R := by rw [Nat.mul_comm R m, Nat.mul_assoc]
    have h3 : (k * m) * R ≤ x * R := Nat.mul_le_mul_right R (by omega)
    omega
  have hhigh : x * R < (k + 1) * sdithBarrettScale := by
    have hmulM : m * (x * R) < m * ((k + 1) * sdithBarrettScale) := by
      have h1 : m * (x * R) = x * (R * m) := by
        rw [Nat.mul_left_comm, Nat.mul_comm m R]
      have h2 : x * (R * m) ≤ x * (sdithBarrettScale + (m - 1)) :=
        Nat.mul_le_mul_left x (by omega)
      have h3 : x * (sdithBarrettScale + (m - 1)) =
          x * sdithBarrettScale + x * (m - 1) := Nat.mul_add _ _ _
      have h4 : x * (m - 1) < sdithBarrettScale := by
        have hle : x * (m - 1) ≤ 65535 * 239 := Nat.mul_le_mul (by omega) (by omega)
        have hlt : 65535 * 239 < sdithBarrettScale := by decide
        omega
      have h5 : x * sdithBarrettScale + sdithBarrettScale ≤ m * ((k + 1) * sdithBarrettScale) := by
        have hxle : x + 1 ≤ (k + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h6 : (x + 1) * sdithBarrettScale ≤ ((k + 1) * m) * sdithBarrettScale :=
          Nat.mul_le_mul_right sdithBarrettScale hxle
        rw [Nat.add_mul, Nat.one_mul] at h6
        have hcomm : ((k + 1) * m) * sdithBarrettScale = m * ((k + 1) * sdithBarrettScale) := by
          rw [Nat.mul_comm (k + 1) m, Nat.mul_assoc]
        omega
      omega
    exact Nat.lt_of_mul_lt_mul_left hmulM
  have hqEq : (x * R) / sdithBarrettScale = k := by
    have hdm : ((x * R) / sdithBarrettScale) * sdithBarrettScale + (x * R) % sdithBarrettScale = x * R := by
      have h := Nat.div_add_mod (x * R) sdithBarrettScale
      rw [Nat.mul_comm] at h; exact h
    have hmlt : (x * R) % sdithBarrettScale < sdithBarrettScale := Nat.mod_lt _ (by decide)
    have h1 : k ≤ (x * R) / sdithBarrettScale := by
      by_cases hlt : k ≤ (x * R) / sdithBarrettScale
      · exact hlt
      · have hle : (x * R) / sdithBarrettScale + 1 ≤ k := by omega
        have hmul := Nat.mul_le_mul_right sdithBarrettScale hle
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
    have h2 : (x * R) / sdithBarrettScale ≤ k := by
      by_cases hgt : (x * R) / sdithBarrettScale ≤ k
      · exact hgt
      · have hle : k + 1 ≤ (x * R) / sdithBarrettScale := by omega
        have hmul := Nat.mul_le_mul_right sdithBarrettScale hle
        omega
    omega
  change x - (x * R) / sdithBarrettScale * m = r
  rw [hqEq]
  omega

#print axioms sdith_barrett_mod_exact

/-- Independent evaluation-point map pos -> pos + 1 in GF(256) \ {0}. -/
def sdithEvalPointSpec (pos blockLen : Nat) : Option Nat :=
  if 1 ≤ blockLen ∧ blockLen ≤ 240 ∧ pos < blockLen then some (pos + 1) else none

/-- Independent transposition on a finite sequence. -/
def swapAt {α : Type} (f : Nat → α) (i j : Nat) : Nat → α :=
  fun k => if k = i then f j else if k = j then f i else f k

theorem sdith_evalPoint_nonzero_and_swap_involutive {α : Type} (f : Nat → α)
    (pos1 pos2 blockLen i j k : Nat) :
    (∀ a, sdithEvalPointSpec pos1 blockLen = some a → 1 ≤ a ∧ a ≤ 240) ∧
    (∀ a1 a2, sdithEvalPointSpec pos1 blockLen = some a1 →
      sdithEvalPointSpec pos2 blockLen = some a2 → a1 = a2 → pos1 = pos2) ∧
    swapAt (swapAt f i j) i j k = f k := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    unfold sdithEvalPointSpec at ha
    split at ha
    · injection ha with h; omega
    · cases ha
  · intro a1 a2 h1 h2 heq
    unfold sdithEvalPointSpec at h1 h2
    split at h1
    · split at h2
      · injection h1 with e1; injection h2 with e2; omega
      · cases h2
    · cases h1
  · unfold swapAt
    by_cases hki : k = i
    · subst hki
      by_cases hij : k = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]

#print axioms sdith_evalPoint_nonzero_and_swap_involutive

inductive SDitHParam where
  | sdithL1 | sdithL3 | sdithL5
  deriving DecidableEq, Repr

def SDitHParam.id : SDitHParam → Nat
  | .sdithL1 => 1 | .sdithL3 => 2 | .sdithL5 => 3

def SDitHParam.n : SDitHParam → Nat
  | .sdithL1 => 230 | .sdithL3 => 352 | .sdithL5 => 480

def SDitHParam.k : SDitHParam → Nat
  | .sdithL1 => 126 | .sdithL3 => 192 | .sdithL5 => 256

def SDitHParam.blocks (_ : SDitHParam) : Nat := 2

def SDitHParam.blockLen : SDitHParam → Nat
  | .sdithL1 => 115 | .sdithL3 => 176 | .sdithL5 => 240

def SDitHParam.t : SDitHParam → Nat
  | .sdithL1 => 40 | .sdithL3 => 60 | .sdithL5 => 80

def SDitHParam.secBytes : SDitHParam → Nat
  | .sdithL1 => 16 | .sdithL3 => 24 | .sdithL5 => 32

def SDitHParam.numTrees : SDitHParam → Nat
  | .sdithL1 => 16 | .sdithL3 => 24 | .sdithL5 => 32

def SDitHParam.m (p : SDitHParam) : Nat := p.n - p.k
def SDitHParam.hMatBytes (p : SDitHParam) : Nat := p.m * p.k
def SDitHParam.locBytes (p : SDitHParam) : Nat := p.blocks * p.t
def SDitHParam.witnessBytes (p : SDitHParam) : Nat := p.n + p.locBytes
def SDitHParam.witnessBits (p : SDitHParam) : Nat := p.witnessBytes * 8
def SDitHParam.totalVoleBytes (p : SDitHParam) : Nat := p.witnessBytes + p.secBytes
def SDitHParam.pkSize (p : SDitHParam) : Nat := 16 + p.m
def SDitHParam.skSize (_ : SDitHParam) : Nat := 32
def SDitHParam.sigSize (p : SDitHParam) : Nat :=
  voleProofSize p.secBytes p.witnessBytes p.numTrees

theorem sdith_params_invariants (p : SDitHParam) :
    p.blocks * p.blockLen = p.n ∧
    p.t < p.blockLen ∧ p.blockLen ≤ 240 ∧
    (p = .sdithL1 → p.sigSize = 7808) ∧
    (p = .sdithL3 → p.sigSize = 17712) ∧
    (p = .sdithL5 → p.sigSize = 31808) := by
  cases p <;> decide

#print axioms sdith_params_invariants

end Spec.ExpSigs
