namespace Spec.ProbabilisticCT

-- =============================================================================
-- 0. Pure Lean 4.16.0 core helpers (finite counting, modular uniqueness,
--    and exact finite-horizon discard-and-resample uniformity)
-- =============================================================================

def boolToNat : Bool → Nat
  | true => 1
  | false => 0

def countRange : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => countRange n p + boolToNat (p n)

def countList {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => boolToNat (p x) + countList p xs

def sumWeight {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + sumWeight w xs

def validWeight {α : Type} (w : α → Nat) (valid : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if valid x = true then w x else 0) + validWeight w valid xs

def rejectWeight {α : Type} (w : α → Nat) (valid : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if valid x = true then 0 else w x) + rejectWeight w valid xs

-- Exact finite-horizon multiplier sum_{k=0}^{T} (Wtot - Wval)^k * Wtot^(T - k)
-- for (T + 1) independent fresh-entropy trials with total weight Wtot and valid weight Wval.
def acceptWithin (Wtot Wval : Nat) : Nat → Nat
  | 0 => 1
  | T + 1 => Wtot ^ (T + 1) + (Wtot - Wval) * acceptWithin Wtot Wval T

def acceptMassWeighted {α : Type} (D : List α) (w : α → Nat) (valid : α → Bool)
    (T : Nat) (u : α) : Nat :=
  if valid u = true then w u * acceptWithin (sumWeight w D) (validWeight w valid D) T else 0

-- Operational (T + 1)-trial discard-and-resample unnormalized probability mass for outputting u:
-- trial 0 either accepts u (leaving T + 1 unused independent draws of total weight sumWeight w D)
-- or draws an invalid candidate (total weight rejectWeight w valid D) and independently resamples.
def resampleMassAt {α : Type} (D : List α) (w : α → Nat) (valid : α → Bool) :
    Nat → α → Nat
  | 0, u => if valid u = true then w u else 0
  | T + 1, u =>
    (if valid u = true then w u * (sumWeight w D) ^ (T + 1) else 0) +
    rejectWeight w valid D * resampleMassAt D w valid T u

private theorem ite_true_of {P : Prop} [inst : Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd h hnp

private theorem ite_false_of {P : Prop} [inst : Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

private theorem prod_eq_mk {α β : Type} (p : α × β) (a : α) (b : β)
    (h1 : p.1 = a) (h2 : p.2 = b) : p = (a, b) := by
  cases p with
  | mk x y =>
    have hx : x = a := h1
    have hy : y = b := h2
    rw [hx, hy]

private theorem int_nonneg_exists_nat (x : Int) (hx : 0 ≤ x) : ∃ n : Nat, (n : Int) = x := by
  cases x with
  | ofNat n => exact ⟨n, rfl⟩
  | negSucc _ => omega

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

private theorem int_mul_le_mul_left (a : Int) {b c : Int} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  have h : 0 ≤ a * (c + -b) := int_mul_nonneg a (c + -b) ha (by omega)
  rw [Int.mul_add, Int.mul_neg] at h
  omega

private theorem int_div_mod_unique (a b q r : Int) (hb : 0 < b)
    (heq : a = b * q + r) (hr0 : 0 ≤ r) (hr1 : r < b) :
    a / b = q ∧ a % b = r := by
  have hdm := Int.ediv_add_emod a b
  have hbnz : b ≠ 0 := by omega
  have hmod0 : 0 ≤ a % b := Int.emod_nonneg a hbnz
  have hmod1 : a % b < b := Int.emod_lt_of_pos a hb
  have hdiff : a % b - r = b * (q - a / b) := by
    rw [Int.mul_sub]
    omega
  by_cases hpos : 1 ≤ q - a / b
  · have hm : b * 1 ≤ b * (q - a / b) := int_mul_le_mul_left b (by omega) hpos
    rw [Int.mul_one] at hm
    omega
  · by_cases hneg : q - a / b ≤ -1
    · have hm : b * (q - a / b) ≤ b * (-1) := int_mul_le_mul_left b (by omega) hneg
      rw [Int.mul_neg, Int.mul_one] at hm
      omega
    · have hqeq : a / b = q := by omega
      have hz : q - a / b = 0 := by omega
      rw [hz, Int.mul_zero] at hdiff
      exact ⟨hqeq, by omega⟩

private theorem int_mod_eq_self (x b : Int) (hb : 0 < b) (h0 : 0 ≤ x) (h1 : x < b) :
    x % b = x := by
  have heq : x = b * 0 + x := by
    rw [Int.mul_zero, Int.zero_add]
  exact (int_div_mod_unique x b 0 x hb heq h0 h1).2

private theorem int_mod_neg_shift (x b : Int) (hb : 0 < b) (h0 : -b ≤ x) (h1 : x < 0) :
    x % b = x + b := by
  have heq : x = b * (-1) + (x + b) := by
    rw [Int.mul_neg, Int.mul_one]
    omega
  exact (int_div_mod_unique x b (-1) (x + b) hb heq (by omega) (by omega)).2

private theorem int_mod_pos_shift (x b : Int) (hb : 0 < b) (h0 : b ≤ x) (h1 : x < 2 * b) :
    x % b = x - b := by
  have heq : x = b * 1 + (x - b) := by
    rw [Int.mul_one]
    omega
  exact (int_div_mod_unique x b 1 (x - b) hb heq (by omega) (by omega)).2

private theorem int_ofNat_mod (a b : Nat) (hb : 0 < b) :
    (a : Int) % (b : Int) = ((a % b : Nat) : Int) := by
  have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
  have hlt : a % b < b := Nat.mod_lt a hb
  have heq : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
    have h1 : ((b * (a / b) + a % b : Nat) : Int) = (a : Int) := congrArg Int.ofNat hdm
    rw [Int.ofNat_add, Int.ofNat_mul] at h1
    exact h1.symm
  exact (int_div_mod_unique (a : Int) (b : Int) ((a / b : Nat) : Int) ((a % b : Nat) : Int)
    (by omega) heq (by omega) (by omega)).2

private theorem nat_one_pow : ∀ k : Nat, 1 ^ k = 1
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, nat_one_pow k, Nat.mul_one]

private theorem countRange_congr (p q : Nat → Bool) :
    ∀ (n : Nat), (∀ k : Nat, k < n → p k = q k) → countRange n p = countRange n q
  | 0, _ => rfl
  | n + 1, h => by
    have ih := countRange_congr p q n (fun k hk => h k (by omega))
    have hlast : p n = q n := h n (by omega)
    simp only [countRange, ih, hlast]

private theorem countRange_all_true (p : Nat → Bool) :
    ∀ (n : Nat), (∀ k : Nat, k < n → p k = true) → countRange n p = n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := countRange_all_true p n (fun k hk => h k (by omega))
    have hlast : p n = true := h n (by omega)
    simp only [countRange, ih, hlast, boolToNat]

private theorem countRange_all_false (p : Nat → Bool) :
    ∀ (n : Nat), (∀ k : Nat, k < n → p k = false) → countRange n p = 0
  | 0, _ => rfl
  | n + 1, h => by
    have ih := countRange_all_false p n (fun k hk => h k (by omega))
    have hlast : p n = false := h n (by omega)
    simp only [countRange, ih, hlast, boolToNat]

private theorem countRange_add (p : Nat → Bool) (a : Nat) :
    ∀ (b : Nat), countRange (a + b) p = countRange a p + countRange b (fun k => p (a + k))
  | 0 => rfl
  | b + 1 => by
    have ih := countRange_add p a b
    have h1 : countRange (a + (b + 1)) p = countRange (a + b) p + boolToNat (p (a + b)) := rfl
    have h2 : countRange (b + 1) (fun k => p (a + k)) =
        countRange b (fun k => p (a + k)) + boolToNat (p (a + b)) := rfl
    omega

private theorem countRange_mul (p : Nat → Bool) (n c : Nat)
    (hblock : ∀ q : Nat, countRange n (fun k => p (q * n + k)) = c) :
    ∀ (m : Nat), countRange (m * n) p = m * c
  | 0 => by simp only [Nat.zero_mul, countRange]
  | m + 1 => by
    have ih := countRange_mul p n c hblock m
    have hmul1 : (m + 1) * n = m * n + n := by rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : (m + 1) * c = m * c + c := by rw [Nat.add_mul, Nat.one_mul]
    rw [hmul1, hmul2, countRange_add p (m * n) n, ih, hblock m]

private theorem countRange_compl (p : Nat → Bool) :
    ∀ (n : Nat), countRange n p + countRange n (fun k => !(p k)) = n
  | 0 => rfl
  | n + 1 => by
    have ih := countRange_compl p n
    have h1 : countRange (n + 1) p = countRange n p + boolToNat (p n) := rfl
    have h2 : countRange (n + 1) (fun k => !(p k)) =
        countRange n (fun k => !(p k)) + boolToNat (!(p n)) := rfl
    have hb : boolToNat (p n) + boolToNat (!(p n)) = 1 := by
      cases p n <;> rfl
    omega

private theorem countRange_interval (total lo hi : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ total) :
    countRange total (fun k => if lo ≤ k ∧ k < hi then true else false) = hi - lo := by
  let p : Nat → Bool := fun k => if lo ≤ k ∧ k < hi then true else false
  have htot : total = lo + (hi - lo) + (total - hi) := by omega
  have hsplit1 : countRange (lo + (hi - lo) + (total - hi)) p =
      countRange (lo + (hi - lo)) p + countRange (total - hi) (fun k => p (lo + (hi - lo) + k)) :=
    countRange_add p (lo + (hi - lo)) (total - hi)
  have hsplit2 : countRange (lo + (hi - lo)) p =
      countRange lo p + countRange (hi - lo) (fun k => p (lo + k)) :=
    countRange_add p lo (hi - lo)
  have h1 : countRange lo p = 0 := by
    apply countRange_all_false
    intro k hk
    have hn : ¬ (lo ≤ k ∧ k < hi) := by omega
    exact ite_false_of hn
  have h2 : countRange (hi - lo) (fun k => p (lo + k)) = hi - lo := by
    apply countRange_all_true
    intro k hk
    have hp : lo ≤ lo + k ∧ lo + k < hi := by omega
    exact ite_true_of hp
  have h3 : countRange (total - hi) (fun k => p (lo + (hi - lo) + k)) = 0 := by
    apply countRange_all_false
    intro k hk
    have hn : ¬ (lo ≤ lo + (hi - lo) + k ∧ lo + (hi - lo) + k < hi) := by omega
    exact ite_false_of hn
  change countRange total p = hi - lo
  rw [htot, hsplit1, hsplit2, h1, h2, h3]
  omega

private theorem countRange_eq_point (n r : Nat) (hr : r < n) :
    countRange n (fun k => if k = r then true else false) = 1 := by
  have hcongr : countRange n (fun k => if k = r then true else false) =
      countRange n (fun k => if r ≤ k ∧ k < r + 1 then true else false) := by
    apply countRange_congr
    intro k _
    by_cases h : k = r
    · have h2 : r ≤ k ∧ k < r + 1 := by omega
      rw [ite_true_of h, ite_true_of h2]
    · have h2 : ¬ (r ≤ k ∧ k < r + 1) := by omega
      rw [ite_false_of h, ite_false_of h2]
  have hint := countRange_interval n r (r + 1) (by omega) (by omega)
  omega

private theorem countRange_cyclic_shift (M t : Nat) (ht : t < M) (f : Nat → Bool) :
    countRange M (fun k => f ((k + t) % M)) = countRange M f := by
  have hM1 : M = (M - t) + t := by omega
  have hM2 : M = t + (M - t) := by omega
  have hL : countRange ((M - t) + t) (fun k => f ((k + t) % M)) =
      countRange (M - t) (fun k => f ((k + t) % M)) +
      countRange t (fun j => f (((M - t) + j + t) % M)) :=
    countRange_add (fun k => f ((k + t) % M)) (M - t) t
  have hR : countRange (t + (M - t)) f =
      countRange t f + countRange (M - t) (fun k => f (t + k)) :=
    countRange_add f t (M - t)
  have h1 : countRange (M - t) (fun k => f ((k + t) % M)) =
      countRange (M - t) (fun k => f (t + k)) := by
    apply countRange_congr
    intro k hk
    have hlt : k + t < M := by omega
    have heq : (k + t) % M = t + k := by
      rw [Nat.mod_eq_of_lt hlt]
      omega
    rw [heq]
  have h2 : countRange t (fun j => f (((M - t) + j + t) % M)) = countRange t f := by
    apply countRange_congr
    intro j hj
    have hsum : (M - t) + j + t = j + M := by omega
    have hmod : (j + M) % M = j := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsum, hmod]
  rw [← hM1] at hL
  rw [← hM2] at hR
  omega

private theorem countRange_add_point (p : Nat → Bool) (x : Nat) :
    ∀ (n : Nat), x < n → p x = false →
      countRange n (fun k => if k = x then true else p k) = countRange n p + 1
  | 0, hx, _ => by omega
  | n + 1, hx, hpx => by
    by_cases hxn : n = x
    · have hlt : countRange n (fun k => if k = x then true else p k) = countRange n p := by
        apply countRange_congr
        intro k hk
        have hne : k ≠ x := by omega
        exact ite_false_of hne
      have htop : (if n = x then true else p n) = true := ite_true_of hxn
      have hpn : p n = false := by
        rw [hxn]
        exact hpx
      have h1 : countRange (n + 1) (fun k => if k = x then true else p k) =
          countRange n (fun k => if k = x then true else p k) + 1 := by
        simp only [countRange, htop, boolToNat]
      have h2 : countRange (n + 1) p = countRange n p + 0 := by
        simp only [countRange, hpn, boolToNat]
      omega
    · have hlt : x < n := by omega
      have ih := countRange_add_point p x n hlt hpx
      have htop : (if n = x then true else p n) = p n := ite_false_of hxn
      have h1 : countRange (n + 1) (fun k => if k = x then true else p k) =
          countRange n (fun k => if k = x then true else p k) + boolToNat (p n) := by
        simp only [countRange, htop]
      have h2 : countRange (n + 1) p = countRange n p + boolToNat (p n) := rfl
      omega

private theorem countList_congr {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x : α, p x = q x) → countList p xs = countList q xs
  | [], _ => rfl
  | x :: xs, h => by
    have ih := countList_congr p q xs h
    simp only [countList, h x, ih]

private theorem countList_compl {α : Type} (p : α → Bool) :
    ∀ (xs : List α), countList p xs + countList (fun x => !(p x)) xs = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := countList_compl p xs
    have h1 : countList p (x :: xs) = boolToNat (p x) + countList p xs := rfl
    have h2 : countList (fun y => !(p y)) (x :: xs) =
        boolToNat (!(p x)) + countList (fun y => !(p y)) xs := rfl
    have h3 : (x :: xs).length = xs.length + 1 := rfl
    have hb : boolToNat (p x) + boolToNat (!(p x)) = 1 := by
      cases p x <;> rfl
    omega

private theorem countList_le_length {α : Type} (p : α → Bool) (xs : List α) :
    countList p xs ≤ xs.length := by
  have h := countList_compl p xs
  omega

private theorem acceptWithin_mass_conservation (N M : Nat) (hMN : M ≤ N) :
    ∀ (T : Nat), M * acceptWithin N M T + (N - M) ^ (T + 1) = N ^ (T + 1)
  | 0 => by
    simp only [acceptWithin, Nat.mul_one, Nat.zero_add, Nat.pow_one]
    omega
  | T + 1 => by
    have ih := acceptWithin_mass_conservation N M hMN T
    have hstep : acceptWithin N M (T + 1) = N ^ (T + 1) + (N - M) * acceptWithin N M T := rfl
    have hpowR : (N - M) ^ (T + 2) = (N - M) ^ (T + 1) * (N - M) := Nat.pow_succ (N - M) (T + 1)
    have hpowN : N ^ (T + 2) = N ^ (T + 1) * N := Nat.pow_succ N (T + 1)
    have hmul : M * (N ^ (T + 1) + (N - M) * acceptWithin N M T) =
        M * N ^ (T + 1) + M * ((N - M) * acceptWithin N M T) :=
      Nat.mul_add M (N ^ (T + 1)) ((N - M) * acceptWithin N M T)
    have hcomm1 : M * ((N - M) * acceptWithin N M T) = (N - M) * (M * acceptWithin N M T) := by
      rw [Nat.mul_left_comm]
    have hcomm2 : (N - M) ^ (T + 1) * (N - M) = (N - M) * (N - M) ^ (T + 1) :=
      Nat.mul_comm ((N - M) ^ (T + 1)) (N - M)
    have hdist : (N - M) * (M * acceptWithin N M T) + (N - M) * (N - M) ^ (T + 1) =
        (N - M) * (M * acceptWithin N M T + (N - M) ^ (T + 1)) :=
      (Nat.mul_add (N - M) (M * acceptWithin N M T) ((N - M) ^ (T + 1))).symm
    have hsum : M * N ^ (T + 1) + (N - M) * N ^ (T + 1) = (M + (N - M)) * N ^ (T + 1) :=
      (Nat.add_mul M (N - M) (N ^ (T + 1))).symm
    have hMNsum : M + (N - M) = N := by omega
    have hNcomm : N * N ^ (T + 1) = N ^ (T + 1) * N := Nat.mul_comm N (N ^ (T + 1))
    have h1 : M * acceptWithin N M (T + 1) + (N - M) ^ (T + 2) =
        M * N ^ (T + 1) + ((N - M) * (M * acceptWithin N M T) + (N - M) * (N - M) ^ (T + 1)) := by
      rw [hstep, hpowR, hmul, hcomm1, hcomm2]
      omega
    rw [hdist, ih, hsum, hMNsum, hNcomm] at h1
    rw [hpowN]
    exact h1

private theorem weight_partition {α : Type} (w : α → Nat) (valid : α → Bool) :
    ∀ (D : List α), validWeight w valid D + rejectWeight w valid D = sumWeight w D
  | [] => rfl
  | x :: xs => by
    have ih := weight_partition w valid xs
    cases h : valid x
    · simp only [validWeight, rejectWeight, sumWeight, h, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [validWeight, rejectWeight, sumWeight, h, ↓reduceIte]
      omega

private theorem resampleMassAt_eq_weighted {α : Type} (D : List α) (w : α → Nat)
    (valid : α → Bool) (u : α) :
    ∀ (T : Nat), resampleMassAt D w valid T u = acceptMassWeighted D w valid T u
  | 0 => by
    simp only [resampleMassAt, acceptMassWeighted, acceptWithin, Nat.mul_one]
  | T + 1 => by
    have ih := resampleMassAt_eq_weighted D w valid u T
    have hpart := weight_partition w valid D
    have hrej : rejectWeight w valid D = sumWeight w D - validWeight w valid D := by omega
    by_cases hv : valid u = true
    · simp only [resampleMassAt, acceptMassWeighted, acceptWithin, ih, hv, ↓reduceIte, hrej]
      rw [Nat.mul_add, Nat.mul_left_comm (w u) (sumWeight w D - validWeight w valid D)]
    · simp only [resampleMassAt, acceptMassWeighted, ih, hv, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]

private theorem discard_resample_preserves_target_dist {Cand : Type}
    (D : List Cand) (w : Cand → Nat) (valid : Cand → Bool)
    (T : Nat) (u1 u2 : Cand) (hu1 : valid u1 = true) (hu2 : valid u2 = true) :
    validWeight w valid D + rejectWeight w valid D = sumWeight w D ∧
    resampleMassAt D w valid T u1 =
      w u1 * acceptWithin (sumWeight w D) (validWeight w valid D) T ∧
    validWeight w valid D * acceptWithin (sumWeight w D) (validWeight w valid D) T +
      (rejectWeight w valid D) ^ (T + 1) = (sumWeight w D) ^ (T + 1) ∧
    resampleMassAt D w valid T u1 * w u2 = resampleMassAt D w valid T u2 * w u1 ∧
    (w u1 = w u2 → resampleMassAt D w valid T u1 = resampleMassAt D w valid T u2) ∧
    (∀ u : Cand, valid u = false → resampleMassAt D w valid T u = 0) := by
  have hpart := weight_partition w valid D
  have hle : validWeight w valid D ≤ sumWeight w D := by omega
  have hrej : rejectWeight w valid D = sumWeight w D - validWeight w valid D := by omega
  have hmass := acceptWithin_mass_conservation (sumWeight w D) (validWeight w valid D) hle T
  rw [← hrej] at hmass
  have hm1 : resampleMassAt D w valid T u1 =
      w u1 * acceptWithin (sumWeight w D) (validWeight w valid D) T := by
    rw [resampleMassAt_eq_weighted, acceptMassWeighted, ite_true_of hu1]
  have hm2 : resampleMassAt D w valid T u2 =
      w u2 * acceptWithin (sumWeight w D) (validWeight w valid D) T := by
    rw [resampleMassAt_eq_weighted, acceptMassWeighted, ite_true_of hu2]
  have hratio : resampleMassAt D w valid T u1 * w u2 = resampleMassAt D w valid T u2 * w u1 := by
    rw [hm1, hm2]
    rw [Nat.mul_right_comm (w u1) (acceptWithin (sumWeight w D) (validWeight w valid D) T) (w u2)]
    rw [Nat.mul_comm (w u1) (w u2)]
    rw [Nat.mul_right_comm (w u2) (w u1) (acceptWithin (sumWeight w D) (validWeight w valid D) T)]
  refine ⟨hpart, hm1, hmass, hratio, ?_, ?_⟩
  · intro hweq
    rw [hm1, hm2, hweq]
  · intro u huf
    rw [resampleMassAt_eq_weighted, acceptMassWeighted]
    have hne : ¬ (valid u = true) := by
      rw [huf]
      decide
    exact ite_false_of hne

-- =============================================================================
-- 1. FIPS 204 ML-DSA z-norm rejection sampling (sign/mldsa/core_verified_sign.go)
-- =============================================================================

def mldsa44Gamma1 : Nat := 131072 -- 2^17
def mldsa44Beta   : Nat := 78
def mldsa65Gamma1 : Nat := 524288 -- 2^19
def mldsa65Beta   : Nat := 196
def mldsa87Gamma1 : Nat := 524288 -- 2^19
def mldsa87Beta   : Nat := 120

-- Bijection indexing y in [-(gamma1 - 1), gamma1] by k in [0, 2 * gamma1).
def mldsaMaskCoeff (gamma1 k : Nat) : Int :=
  (k : Int) - ((gamma1 : Int) - 1)

def mldsaZAccept (gamma1 beta : Nat) (shift : Int) (k : Nat) : Bool :=
  let z := mldsaMaskCoeff gamma1 k + shift
  let bound : Int := (gamma1 : Int) - (beta : Int)
  if -bound < z ∧ z < bound then true else false

private theorem mldsa_z_rejection_general (gamma1 beta : Nat) (hbg : beta < gamma1)
    (shift : Int) (hlo : -(beta : Int) ≤ shift) (hhi : shift ≤ (beta : Int)) :
    countRange (2 * gamma1) (mldsaZAccept gamma1 beta shift) = 2 * (gamma1 - beta) - 1 ∧
    (∀ z : Int, -((gamma1 : Int) - (beta : Int)) < z → z < (gamma1 : Int) - (beta : Int) →
      ∃ k : Nat, k < 2 * gamma1 ∧ mldsaMaskCoeff gamma1 k + shift = z ∧
        ∀ k' : Nat, mldsaMaskCoeff gamma1 k' + shift = z → k' = k) := by
  constructor
  · have hnonneg : 0 ≤ (beta : Int) - shift := by omega
    cases int_nonneg_exists_nat ((beta : Int) - shift) hnonneg with
    | intro lo hloEq =>
      let hi : Nat := lo + (2 * (gamma1 - beta) - 1)
      have hcongr : countRange (2 * gamma1) (mldsaZAccept gamma1 beta shift) =
          countRange (2 * gamma1) (fun k => if lo ≤ k ∧ k < hi then true else false) := by
        apply countRange_congr
        intro k _
        simp only [mldsaZAccept, mldsaMaskCoeff]
        by_cases hacc : -((gamma1 : Int) - (beta : Int)) < ((k : Int) - ((gamma1 : Int) - 1)) + shift ∧
            ((k : Int) - ((gamma1 : Int) - 1)) + shift < (gamma1 : Int) - (beta : Int)
        · have hint : lo ≤ k ∧ k < hi := by omega
          rw [ite_true_of hacc, ite_true_of hint]
        · have hint : ¬ (lo ≤ k ∧ k < hi) := by omega
          rw [ite_false_of hacc, ite_false_of hint]
      have hcnt : countRange (2 * gamma1) (fun k => if lo ≤ k ∧ k < hi then true else false) = hi - lo :=
        countRange_interval (2 * gamma1) lo hi (by omega) (by omega)
      omega
  · intro z hzlo hzhi
    have hnonneg : 0 ≤ z - shift + ((gamma1 : Int) - 1) := by omega
    cases int_nonneg_exists_nat (z - shift + ((gamma1 : Int) - 1)) hnonneg with
    | intro k hkEq =>
      refine ⟨k, by omega, ?_, ?_⟩
      · simp only [mldsaMaskCoeff]
        omega
      · intro k' hk'
        simp only [mldsaMaskCoeff] at hk'
        omega

-- Exact uniform-shift bijection over [-(gamma1 - 1), gamma1] onto (-(gamma1 - beta), gamma1 - beta)
-- with shift-invariant accepted cardinality 2 * (gamma1 - beta) - 1 for all 3 FIPS 204 parameter sets.
theorem mldsa_z_rejection_independent :
    mldsa44Gamma1 = 2 ^ 17 ∧ mldsa65Gamma1 = 2 ^ 19 ∧ mldsa87Gamma1 = 2 ^ 19 ∧
    (∀ shift : Int, -(mldsa44Beta : Int) ≤ shift → shift ≤ (mldsa44Beta : Int) →
      countRange (2 * mldsa44Gamma1) (mldsaZAccept mldsa44Gamma1 mldsa44Beta shift) = 261987 ∧
      ∀ z : Int, -((mldsa44Gamma1 : Int) - (mldsa44Beta : Int)) < z →
        z < (mldsa44Gamma1 : Int) - (mldsa44Beta : Int) →
        ∃ k : Nat, k < 2 * mldsa44Gamma1 ∧ mldsaMaskCoeff mldsa44Gamma1 k + shift = z ∧
          ∀ k' : Nat, mldsaMaskCoeff mldsa44Gamma1 k' + shift = z → k' = k) ∧
    (∀ shift : Int, -(mldsa65Beta : Int) ≤ shift → shift ≤ (mldsa65Beta : Int) →
      countRange (2 * mldsa65Gamma1) (mldsaZAccept mldsa65Gamma1 mldsa65Beta shift) = 1048183 ∧
      ∀ z : Int, -((mldsa65Gamma1 : Int) - (mldsa65Beta : Int)) < z →
        z < (mldsa65Gamma1 : Int) - (mldsa65Beta : Int) →
        ∃ k : Nat, k < 2 * mldsa65Gamma1 ∧ mldsaMaskCoeff mldsa65Gamma1 k + shift = z ∧
          ∀ k' : Nat, mldsaMaskCoeff mldsa65Gamma1 k' + shift = z → k' = k) ∧
    (∀ shift : Int, -(mldsa87Beta : Int) ≤ shift → shift ≤ (mldsa87Beta : Int) →
      countRange (2 * mldsa87Gamma1) (mldsaZAccept mldsa87Gamma1 mldsa87Beta shift) = 1048335 ∧
      ∀ z : Int, -((mldsa87Gamma1 : Int) - (mldsa87Beta : Int)) < z →
        z < (mldsa87Gamma1 : Int) - (mldsa87Beta : Int) →
        ∃ k : Nat, k < 2 * mldsa87Gamma1 ∧ mldsaMaskCoeff mldsa87Gamma1 k + shift = z ∧
          ∀ k' : Nat, mldsaMaskCoeff mldsa87Gamma1 k' + shift = z → k' = k) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro shift hlo hhi
    exact mldsa_z_rejection_general mldsa44Gamma1 mldsa44Beta (by decide) shift hlo hhi
  · intro shift hlo hhi
    exact mldsa_z_rejection_general mldsa65Gamma1 mldsa65Beta (by decide) shift hlo hhi
  · intro shift hlo hhi
    exact mldsa_z_rejection_general mldsa87Gamma1 mldsa87Beta (by decide) shift hlo hhi

#print axioms mldsa_z_rejection_independent

-- =============================================================================
-- 2. FIPS 204 ML-DSA r0 / LowBits shift invariance and r = q - 1 wraparound
--    boundary (matching Spec/Scalar.lean mldsaDecomposeReference)
-- =============================================================================

def mldsaQ : Int := 8380417
def mldsaGamma2Low : Nat := 95232
def mldsaGamma2High : Nat := 261888
def mldsaMLow : Int := 44
def mldsaMHigh : Int := 16

def centeredMod2G (gamma2 : Nat) (x : Int) : Int :=
  let twoG : Int := 2 * (gamma2 : Int)
  let rem := x % twoG
  if (gamma2 : Int) < rem then rem - twoG else rem

def mldsaLowBitsAccept (gamma2 beta : Nat) (shift : Int) (k : Nat) : Bool :=
  let r0 := centeredMod2G gamma2 ((k : Int) + shift)
  let bound : Int := (gamma2 : Int) - (beta : Int)
  if -bound < r0 ∧ r0 < bound then true else false

-- Exact integer FIPS 204 Algorithm 36 Decompose(r, gamma2) matching Spec/Scalar.lean.
def mldsaDecomposeInt (gamma2 : Int) (r : Int) : Int × Int :=
  let twoG := 2 * gamma2
  let rem := r % twoG
  let r0Base := if gamma2 < rem then rem - twoG else rem
  let diff := r - r0Base
  if diff = mldsaQ - 1 then
    (0, r0Base - 1)
  else
    (diff / twoG, r0Base)

def mldsaHighBitsInt (gamma2 : Int) (r : Int) : Int :=
  (mldsaDecomposeInt gamma2 r).1

def mldsaLowBitsInt (gamma2 : Int) (r : Int) : Int :=
  (mldsaDecomposeInt gamma2 r).2

private theorem centeredMod2G_mod_eq (gamma2 : Nat) (hg : 0 < gamma2) (x : Int) :
    centeredMod2G gamma2 x % (2 * (gamma2 : Int)) = x % (2 * (gamma2 : Int)) := by
  simp only [centeredMod2G]
  have hpos : (0 : Int) < 2 * (gamma2 : Int) := by omega
  have hrem0 : 0 ≤ x % (2 * (gamma2 : Int)) := Int.emod_nonneg x (by omega)
  have hrem1 : x % (2 * (gamma2 : Int)) < 2 * (gamma2 : Int) := Int.emod_lt_of_pos x hpos
  by_cases hgt : (gamma2 : Int) < x % (2 * (gamma2 : Int))
  · rw [ite_true_of hgt]
    have hshift := int_mod_neg_shift (x % (2 * (gamma2 : Int)) - 2 * (gamma2 : Int))
      (2 * (gamma2 : Int)) hpos (by omega) (by omega)
    rw [hshift]
    omega
  · rw [ite_false_of hgt]
    exact int_mod_eq_self (x % (2 * (gamma2 : Int))) (2 * (gamma2 : Int)) hpos hrem0 hrem1

private theorem centeredMod2G_shift_invariance (gamma2 beta : Nat)
    (hb : 0 < beta) (hbg : beta < gamma2) (shift : Int) :
    countRange (2 * gamma2) (mldsaLowBitsAccept gamma2 beta shift) = 2 * (gamma2 - beta) - 1 ∧
    (∀ r0 : Int, -((gamma2 : Int) - (beta : Int)) < r0 → r0 < (gamma2 : Int) - (beta : Int) →
      ∃ k : Nat, k < 2 * gamma2 ∧ centeredMod2G gamma2 ((k : Int) + shift) = r0 ∧
        ∀ k' : Nat, k' < 2 * gamma2 → centeredMod2G gamma2 ((k' : Int) + shift) = r0 → k' = k) := by
  have hposI : (0 : Int) < 2 * (gamma2 : Int) := by omega
  have hMcast : ((2 * gamma2 : Nat) : Int) = 2 * (gamma2 : Int) := Int.ofNat_mul 2 gamma2
  constructor
  · have hs0 : 0 ≤ shift % (2 * (gamma2 : Int)) := Int.emod_nonneg shift (by omega)
    have hs1 : shift % (2 * (gamma2 : Int)) < 2 * (gamma2 : Int) := Int.emod_lt_of_pos shift hposI
    cases int_nonneg_exists_nat (shift % (2 * (gamma2 : Int))) hs0 with
    | intro t htEq =>
      have htLt : t < 2 * gamma2 := by omega
      let M : Nat := 2 * gamma2
      let B : Nat := gamma2 - beta
      let f : Nat → Bool := fun u => if u < B ∨ M - B < u then true else false
      have hcongr : countRange M (mldsaLowBitsAccept gamma2 beta shift) =
          countRange M (fun k => f ((k + t) % M)) := by
        apply countRange_congr
        intro k hk
        have hmodK : ((k : Int) + shift) % (2 * (gamma2 : Int)) = (((k + t) % M : Nat) : Int) := by
          rw [Int.add_emod (k : Int) shift (2 * (gamma2 : Int))]
          rw [int_mod_eq_self (k : Int) (2 * (gamma2 : Int)) hposI (by omega) (by omega)]
          rw [← htEq, ← Int.ofNat_add k t, ← hMcast]
          exact int_ofNat_mod (k + t) M (by omega)
        have huLt : (k + t) % M < M := Nat.mod_lt (k + t) (by omega)
        simp only [mldsaLowBitsAccept, centeredMod2G, hmodK]
        by_cases hhi : (gamma2 : Int) < (((k + t) % M : Nat) : Int)
        · rw [ite_true_of hhi]
          by_cases hacc : -((gamma2 : Int) - (beta : Int)) <
                (((k + t) % M : Nat) : Int) - 2 * (gamma2 : Int) ∧
              (((k + t) % M : Nat) : Int) - 2 * (gamma2 : Int) < (gamma2 : Int) - (beta : Int)
          · have hf : (k + t) % M < B ∨ M - B < (k + t) % M := by omega
            rw [ite_true_of hacc]
            exact (ite_true_of hf).symm
          · have hf : ¬ ((k + t) % M < B ∨ M - B < (k + t) % M) := by omega
            rw [ite_false_of hacc]
            exact (ite_false_of hf).symm
        · rw [ite_false_of hhi]
          by_cases hacc : -((gamma2 : Int) - (beta : Int)) < (((k + t) % M : Nat) : Int) ∧
              (((k + t) % M : Nat) : Int) < (gamma2 : Int) - (beta : Int)
          · have hf : (k + t) % M < B ∨ M - B < (k + t) % M := by omega
            rw [ite_true_of hacc]
            exact (ite_true_of hf).symm
          · have hf : ¬ ((k + t) % M < B ∨ M - B < (k + t) % M) := by omega
            rw [ite_false_of hacc]
            exact (ite_false_of hf).symm
      have hshift := countRange_cyclic_shift M t htLt f
      have hMsplit : M = B + (M - 2 * B + 1) + (B - 1) := by omega
      have hsp1 : countRange (B + (M - 2 * B + 1) + (B - 1)) f =
          countRange (B + (M - 2 * B + 1)) f +
          countRange (B - 1) (fun j => f (B + (M - 2 * B + 1) + j)) :=
        countRange_add f (B + (M - 2 * B + 1)) (B - 1)
      have hsp2 : countRange (B + (M - 2 * B + 1)) f =
          countRange B f + countRange (M - 2 * B + 1) (fun j => f (B + j)) :=
        countRange_add f B (M - 2 * B + 1)
      have hf1 : countRange B f = B := by
        apply countRange_all_true
        intro j hj
        exact ite_true_of (Or.inl hj)
      have hf2 : countRange (M - 2 * B + 1) (fun j => f (B + j)) = 0 := by
        apply countRange_all_false
        intro j hj
        have hnot : ¬ (B + j < B ∨ M - B < B + j) := by omega
        exact ite_false_of hnot
      have hf3 : countRange (B - 1) (fun j => f (B + (M - 2 * B + 1) + j)) = B - 1 := by
        apply countRange_all_true
        intro j hj
        have hok : B + (M - 2 * B + 1) + j < B ∨ M - B < B + (M - 2 * B + 1) + j := by omega
        exact ite_true_of hok
      rw [← hMsplit] at hsp1
      change countRange M (mldsaLowBitsAccept gamma2 beta shift) = 2 * B - 1
      rw [hcongr, hshift, hsp1, hsp2, hf1, hf2, hf3]
      omega
  · intro r0 hr0lo hr0hi
    have hu0 : 0 ≤ (r0 - shift) % (2 * (gamma2 : Int)) := Int.emod_nonneg (r0 - shift) (by omega)
    have hu1 : (r0 - shift) % (2 * (gamma2 : Int)) < 2 * (gamma2 : Int) :=
      Int.emod_lt_of_pos (r0 - shift) hposI
    cases int_nonneg_exists_nat ((r0 - shift) % (2 * (gamma2 : Int))) hu0 with
    | intro k hkEq =>
      have hkLt : k < 2 * gamma2 := by omega
      have hmod : ((k : Int) + shift) % (2 * (gamma2 : Int)) = r0 % (2 * (gamma2 : Int)) := by
        rw [Int.add_emod (k : Int) shift (2 * (gamma2 : Int))]
        rw [int_mod_eq_self (k : Int) (2 * (gamma2 : Int)) hposI (by omega) (by omega)]
        rw [hkEq, ← Int.add_emod (r0 - shift) shift (2 * (gamma2 : Int))]
        have hcan : (r0 - shift) + shift = r0 := by omega
        rw [hcan]
      have hval : centeredMod2G gamma2 ((k : Int) + shift) = r0 := by
        simp only [centeredMod2G]
        rw [hmod]
        by_cases hneg : r0 < 0
        · have hm := int_mod_neg_shift r0 (2 * (gamma2 : Int)) hposI (by omega) hneg
          have hgt : (gamma2 : Int) < r0 + 2 * (gamma2 : Int) := by omega
          rw [hm, ite_true_of hgt]
          omega
        · have hm := int_mod_eq_self r0 (2 * (gamma2 : Int)) hposI (by omega) (by omega)
          have hle : ¬ ((gamma2 : Int) < r0) := by omega
          rw [hm, ite_false_of hle]
      refine ⟨k, hkLt, hval, ?_⟩
      intro k' hk'Lt hk'Val
      have hmeq : ((k' : Int) + shift) % (2 * (gamma2 : Int)) =
          ((k : Int) + shift) % (2 * (gamma2 : Int)) := by
        rw [← centeredMod2G_mod_eq gamma2 (by omega) ((k' : Int) + shift),
            ← centeredMod2G_mod_eq gamma2 (by omega) ((k : Int) + shift), hk'Val, hval]
      have hsub0 : ((k' : Int) - (k : Int)) % (2 * (gamma2 : Int)) = 0 := by
        have hs : (k' : Int) - (k : Int) = ((k' : Int) + shift) - ((k : Int) + shift) := by omega
        rw [hs, Int.sub_emod, hmeq, Int.sub_self, Int.zero_emod]
      by_cases hlt : (k' : Int) - (k : Int) < 0
      · have hneg := int_mod_neg_shift ((k' : Int) - (k : Int)) (2 * (gamma2 : Int)) hposI
          (by omega) hlt
        omega
      · have hpos := int_mod_eq_self ((k' : Int) - (k : Int)) (2 * (gamma2 : Int)) hposI
          (by omega) (by omega)
        omega

private theorem mldsaDecomposeInt_spec (gamma2 m r : Int)
    (hg : 2 ≤ gamma2) (hm : 3 ≤ m) (hq : mldsaQ = m * (2 * gamma2) + 1)
    (hr0 : 0 ≤ r) (hr1 : r < mldsaQ) :
    let p := mldsaDecomposeInt gamma2 r
    (0 ≤ p.1 ∧ p.1 < m) ∧
    (-gamma2 ≤ p.2 ∧ p.2 ≤ gamma2) ∧
    (r < mldsaQ - gamma2 → p.1 * (2 * gamma2) + p.2 = r ∧ -gamma2 < p.2) ∧
    (mldsaQ - gamma2 ≤ r → p.1 = 0 ∧ p.2 = r - mldsaQ ∧ p.2 ≤ -1) := by
  have htwoGpos : 0 < 2 * gamma2 := by omega
  have hdm := Int.ediv_add_emod r (2 * gamma2)
  have hrem0 : 0 ≤ r % (2 * gamma2) := Int.emod_nonneg r (by omega)
  have hrem1 : r % (2 * gamma2) < 2 * gamma2 := Int.emod_lt_of_pos r htwoGpos
  have hd0 : 0 ≤ r / (2 * gamma2) := by
    by_cases hneg : r / (2 * gamma2) ≤ -1
    · have hle := int_mul_le_mul_left (2 * gamma2) (by omega) hneg
      rw [Int.mul_neg, Int.mul_one] at hle
      omega
    · omega
  have hdmLe : r / (2 * gamma2) ≤ m := by
    by_cases hgt : m + 1 ≤ r / (2 * gamma2)
    · have hle := int_mul_le_mul_left (2 * gamma2) (by omega) hgt
      rw [Int.mul_add, Int.mul_one, Int.mul_comm (2 * gamma2) m] at hle
      omega
    · omega
  simp only [mldsaDecomposeInt]
  by_cases hhi : gamma2 < r % (2 * gamma2)
  · rw [ite_true_of hhi]
    have hdLtM : r / (2 * gamma2) < m := by
      by_cases heqM : r / (2 * gamma2) = m
      · rw [heqM, Int.mul_comm (2 * gamma2) m] at hdm
        omega
      · omega
    have hdiffEq : r - (r % (2 * gamma2) - 2 * gamma2) =
        2 * gamma2 * (r / (2 * gamma2) + 1) := by
      rw [Int.mul_add, Int.mul_one]
      omega
    by_cases hwrap : r / (2 * gamma2) + 1 = m
    · have hdiffWrap : r - (r % (2 * gamma2) - 2 * gamma2) = mldsaQ - 1 := by
        rw [hdiffEq, hwrap, Int.mul_comm (2 * gamma2) m]
        omega
      rw [ite_true_of hdiffWrap]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        fun hcontra => absurd hcontra (by omega),
        fun _ => ⟨rfl, by omega, by omega⟩⟩
    · have hleM1 : r / (2 * gamma2) + 1 ≤ m - 1 := by omega
      have hdiffLe : 2 * gamma2 * (r / (2 * gamma2) + 1) ≤ 2 * gamma2 * (m - 1) :=
        int_mul_le_mul_left (2 * gamma2) (by omega) hleM1
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm (2 * gamma2) m] at hdiffLe
      have hdiffNe : r - (r % (2 * gamma2) - 2 * gamma2) ≠ mldsaQ - 1 := by omega
      have hdivEq : (r - (r % (2 * gamma2) - 2 * gamma2)) / (2 * gamma2) =
          r / (2 * gamma2) + 1 := by
        have heq0 : r - (r % (2 * gamma2) - 2 * gamma2) =
            2 * gamma2 * (r / (2 * gamma2) + 1) + 0 := by omega
        exact (int_div_mod_unique _ (2 * gamma2) (r / (2 * gamma2) + 1) 0 htwoGpos heq0
          (by omega) htwoGpos).1
      rw [ite_false_of hdiffNe, hdivEq]
      dsimp only
      have hrec : (r / (2 * gamma2) + 1) * (2 * gamma2) + (r % (2 * gamma2) - 2 * gamma2) = r := by
        rw [Int.mul_comm (r / (2 * gamma2) + 1) (2 * gamma2)]
        omega
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        fun _ => ⟨hrec, by omega⟩,
        fun hcontra => absurd hcontra (by omega)⟩
  · rw [ite_false_of hhi]
    have hdiffEq : r - r % (2 * gamma2) = 2 * gamma2 * (r / (2 * gamma2)) := by omega
    by_cases hwrap : r / (2 * gamma2) = m
    · have hdiffWrap : r - r % (2 * gamma2) = mldsaQ - 1 := by
        rw [hdiffEq, hwrap, Int.mul_comm (2 * gamma2) m]
        omega
      rw [ite_true_of hdiffWrap]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        fun hcontra => absurd hcontra (by omega),
        fun _ => ⟨rfl, by omega, by omega⟩⟩
    · have hleM1 : r / (2 * gamma2) ≤ m - 1 := by omega
      have hdiffLe : 2 * gamma2 * (r / (2 * gamma2)) ≤ 2 * gamma2 * (m - 1) :=
        int_mul_le_mul_left (2 * gamma2) (by omega) hleM1
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm (2 * gamma2) m] at hdiffLe
      have hdiffNe : r - r % (2 * gamma2) ≠ mldsaQ - 1 := by omega
      have hdivEq : (r - r % (2 * gamma2)) / (2 * gamma2) = r / (2 * gamma2) := by
        have heq0 : r - r % (2 * gamma2) = 2 * gamma2 * (r / (2 * gamma2)) + 0 := by omega
        exact (int_div_mod_unique _ (2 * gamma2) (r / (2 * gamma2)) 0 htwoGpos heq0
          (by omega) htwoGpos).1
      rw [ite_false_of hdiffNe, hdivEq]
      dsimp only
      have hrec : (r / (2 * gamma2)) * (2 * gamma2) + r % (2 * gamma2) = r := by
        rw [Int.mul_comm (r / (2 * gamma2)) (2 * gamma2)]
        omega
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        fun _ => ⟨hrec, by omega⟩,
        fun hcontra => absurd hcontra (by omega)⟩

private theorem mldsaDecomposeInt_unique (gamma2 m r a1 a0 : Int)
    (hg : 2 ≤ gamma2) (hm : 3 ≤ m) (hq : mldsaQ = m * (2 * gamma2) + 1)
    (hr0 : 0 ≤ r) (hr1 : r < mldsaQ)
    (_ha1lo : 0 ≤ a1) (ha1hi : a1 < m)
    (ha0lo : -gamma2 ≤ a0) (ha0hi : a0 ≤ gamma2)
    (hspec : (a1 * (2 * gamma2) + a0 = r ∧ -gamma2 < a0) ∨
             (a1 = 0 ∧ a0 = r - mldsaQ ∧ a0 ≤ -1)) :
    mldsaDecomposeInt gamma2 r = (a1, a0) := by
  have hdec := mldsaDecomposeInt_spec gamma2 m r hg hm hq hr0 hr1
  cases hspec with
  | inl hnorm =>
    have ha1mul := int_mul_le_mul_left (2 * gamma2) (by omega)
      (b := a1) (c := m - 1) (by omega)
    rw [Int.mul_sub, Int.mul_one, Int.mul_comm (2 * gamma2) a1, Int.mul_comm (2 * gamma2) m] at ha1mul
    have hrlt : r < mldsaQ - gamma2 := by omega
    have hp := hdec.2.2.1 hrlt
    have hdiff : (2 * gamma2) * ((mldsaDecomposeInt gamma2 r).1 - a1) =
        a0 - (mldsaDecomposeInt gamma2 r).2 := by
      rw [Int.mul_sub, Int.mul_comm (2 * gamma2) (mldsaDecomposeInt gamma2 r).1,
          Int.mul_comm (2 * gamma2) a1]
      omega
    have hp1eq : (mldsaDecomposeInt gamma2 r).1 = a1 := by
      by_cases hgt : 1 ≤ (mldsaDecomposeInt gamma2 r).1 - a1
      · have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) hgt
        rw [Int.mul_one] at hm1
        omega
      · by_cases hlt : (mldsaDecomposeInt gamma2 r).1 - a1 ≤ -1
        · have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) hlt
          rw [Int.mul_neg, Int.mul_one] at hm1
          omega
        · omega
    have hp2eq : (mldsaDecomposeInt gamma2 r).2 = a0 := by
      rw [hp1eq] at hp
      omega
    exact prod_eq_mk (mldsaDecomposeInt gamma2 r) a1 a0 hp1eq hp2eq
  | inr hwrap =>
    have hrge : mldsaQ - gamma2 ≤ r := by omega
    have hp := hdec.2.2.2 hrge
    exact prod_eq_mk (mldsaDecomposeInt gamma2 r) a1 a0 (by omega) (by omega)

def mldsaWrapBucket0Elem (gamma2 j : Nat) : Int :=
  (mldsaQ - (gamma2 : Int) + (j : Int)) % mldsaQ

def mldsaWrapBucket0ShiftedAccept (gamma2 beta : Nat) (shift : Int) (j : Nat) : Bool :=
  let r := (mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ
  let r0 := mldsaLowBitsInt (gamma2 : Int) r
  let bound : Int := (gamma2 : Int) - (beta : Int)
  if -bound < r0 ∧ r0 < bound then true else false

private theorem mldsaDecomposeInt_wrapBucket0_shift (gamma2 beta : Nat) (m : Int)
    (hb : 0 < beta) (h2bg : 2 * beta < gamma2) (hm : 3 ≤ m)
    (hq : mldsaQ = m * (2 * (gamma2 : Int)) + 1)
    (shift : Int) (hslo : -(beta : Int) ≤ shift) (hshi : shift ≤ (beta : Int))
    (j : Nat) (hj : j < 2 * gamma2 + 1) :
    let r := (mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ
    let s := ((j : Int) - (gamma2 : Int)) + shift
    (s < -(gamma2 : Int) → mldsaDecomposeInt (gamma2 : Int) r = (m - 1, 2 * (gamma2 : Int) + 1 + s)) ∧
    (-(gamma2 : Int) ≤ s → s ≤ (gamma2 : Int) → mldsaDecomposeInt (gamma2 : Int) r = (0, s)) ∧
    ((gamma2 : Int) < s → mldsaDecomposeInt (gamma2 : Int) r = (1, s - 2 * (gamma2 : Int))) := by
  have hqpos : 0 < mldsaQ := by decide
  have hg2 : (2 : Int) ≤ (gamma2 : Int) := by omega
  have hmge3 : (2 * (gamma2 : Int)) * 3 ≤ (2 * (gamma2 : Int)) * m :=
    int_mul_le_mul_left (2 * (gamma2 : Int)) (by omega) hm
  rw [Int.mul_comm (2 * (gamma2 : Int)) m] at hmge3
  let s : Int := ((j : Int) - (gamma2 : Int)) + shift
  have hrEq : (mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ = s % mldsaQ := by
    simp only [mldsaWrapBucket0Elem]
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hsum : (mldsaQ - (gamma2 : Int) + (j : Int)) + shift = s + mldsaQ * 1 := by
      rw [Int.mul_one]
      omega
    rw [hsum, Int.add_mul_emod_self_left]
  have hr0 : 0 ≤ (mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ :=
    Int.emod_nonneg _ (by omega)
  have hr1 : (mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ < mldsaQ :=
    Int.emod_lt_of_pos _ hqpos
  refine ⟨?_, ?_, ?_⟩
  · intro hsLow
    have hmod : (mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ = s + mldsaQ := by
      rw [hrEq]
      exact int_mod_neg_shift s mldsaQ hqpos (by omega) (by omega)
    have hrew : (m - 1) * (2 * (gamma2 : Int)) + (2 * (gamma2 : Int) + 1 + s) = s + mldsaQ := by
      rw [Int.sub_mul, Int.one_mul]
      omega
    exact mldsaDecomposeInt_unique (gamma2 : Int) m _ (m - 1) (2 * (gamma2 : Int) + 1 + s)
      hg2 hm hq hr0 hr1 (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by omega, by omega⟩)
  · intro hsGe hsLe
    by_cases hsNeg : s < 0
    · have hmod : (mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ = s + mldsaQ := by
        rw [hrEq]
        exact int_mod_neg_shift s mldsaQ hqpos (by omega) hsNeg
      exact mldsaDecomposeInt_unique (gamma2 : Int) m _ 0 s
        hg2 hm hq hr0 hr1 (by omega) (by omega) hsGe hsLe
        (Or.inr ⟨rfl, by omega, by omega⟩)
    · have hmod : (mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ = s := by
        rw [hrEq]
        exact int_mod_eq_self s mldsaQ hqpos (by omega) (by omega)
      exact mldsaDecomposeInt_unique (gamma2 : Int) m _ 0 s
        hg2 hm hq hr0 hr1 (by omega) (by omega) hsGe hsLe
        (Or.inl ⟨by rw [Int.zero_mul, Int.zero_add]; exact hmod.symm, by omega⟩)
  · intro hsHi
    have hmod : (mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ = s := by
      rw [hrEq]
      exact int_mod_eq_self s mldsaQ hqpos (by omega) (by omega)
    have hrew : (1 : Int) * (2 * (gamma2 : Int)) + (s - 2 * (gamma2 : Int)) = s := by
      rw [Int.one_mul]
      omega
    exact mldsaDecomposeInt_unique (gamma2 : Int) m _ 1 (s - 2 * (gamma2 : Int))
      hg2 hm hq hr0 hr1 (by omega) (by omega) (by omega) (by omega)
      (Or.inl ⟨by omega, by omega⟩)

private theorem mldsa_wraparound_bucket0_shifted (gamma2 beta : Nat) (m : Int)
    (hb : 0 < beta) (h2bg : 2 * beta < gamma2) (hm : 3 ≤ m)
    (hq : mldsaQ = m * (2 * (gamma2 : Int)) + 1)
    (shift : Int) (hslo : -(beta : Int) ≤ shift) (hshi : shift ≤ (beta : Int)) :
    mldsaWrapBucket0ShiftedAccept gamma2 beta shift 0 = false ∧
    mldsaWrapBucket0ShiftedAccept gamma2 beta shift (2 * gamma2) = false ∧
    (shift < 0 →
      mldsaDecomposeInt (gamma2 : Int) ((mldsaWrapBucket0Elem gamma2 0 + shift) % mldsaQ) =
        (m - 1, (gamma2 : Int) + 1 + shift)) ∧
    (0 ≤ shift →
      mldsaDecomposeInt (gamma2 : Int) ((mldsaWrapBucket0Elem gamma2 0 + shift) % mldsaQ) =
        (0, -(gamma2 : Int) + shift)) ∧
    countRange (2 * gamma2 + 1) (mldsaWrapBucket0ShiftedAccept gamma2 beta shift) =
      2 * (gamma2 - beta) - 1 ∧
    (∀ r0 : Int, -((gamma2 : Int) - (beta : Int)) < r0 → r0 < (gamma2 : Int) - (beta : Int) →
      ∃ j : Nat, j < 2 * gamma2 + 1 ∧
        mldsaDecomposeInt (gamma2 : Int) ((mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ) = (0, r0) ∧
        ∀ j' : Nat, j' < 2 * gamma2 + 1 →
          mldsaDecomposeInt (gamma2 : Int) ((mldsaWrapBucket0Elem gamma2 j' + shift) % mldsaQ) = (0, r0) →
          j' = j) := by
  have hdec0 := mldsaDecomposeInt_wrapBucket0_shift gamma2 beta m hb h2bg hm hq shift hslo hshi 0 (by omega)
  have hdecTop := mldsaDecomposeInt_wrapBucket0_shift gamma2 beta m hb h2bg hm hq shift hslo hshi (2 * gamma2) (by omega)
  have h0neg : shift < 0 →
      mldsaDecomposeInt (gamma2 : Int) ((mldsaWrapBucket0Elem gamma2 0 + shift) % mldsaQ) =
        (m - 1, (gamma2 : Int) + 1 + shift) := by
    intro hlt
    have h := hdec0.1 (by omega)
    have hrhs : 2 * (gamma2 : Int) + 1 + (((0 : Nat) : Int) - (gamma2 : Int) + shift) =
        (gamma2 : Int) + 1 + shift := by omega
    rw [hrhs] at h
    exact h
  have h0pos : 0 ≤ shift →
      mldsaDecomposeInt (gamma2 : Int) ((mldsaWrapBucket0Elem gamma2 0 + shift) % mldsaQ) =
        (0, -(gamma2 : Int) + shift) := by
    intro hge
    have h := hdec0.2.1 (by omega) (by omega)
    have hrhs : ((0 : Nat) : Int) - (gamma2 : Int) + shift = -(gamma2 : Int) + shift := by omega
    rw [hrhs] at h
    exact h
  have hrej0 : mldsaWrapBucket0ShiftedAccept gamma2 beta shift 0 = false := by
    simp only [mldsaWrapBucket0ShiftedAccept, mldsaLowBitsInt]
    by_cases hlt : shift < 0
    · simp only [h0neg hlt]
      exact ite_false_of (by omega)
    · simp only [h0pos (by omega)]
      exact ite_false_of (by omega)
  have hrejTop : mldsaWrapBucket0ShiftedAccept gamma2 beta shift (2 * gamma2) = false := by
    simp only [mldsaWrapBucket0ShiftedAccept, mldsaLowBitsInt]
    by_cases hgt : 0 < shift
    · simp only [hdecTop.2.2 (by omega)]
      exact ite_false_of (by omega)
    · simp only [hdecTop.2.1 (by omega) (by omega)]
      exact ite_false_of (by omega)
  have hcnt : countRange (2 * gamma2 + 1) (mldsaWrapBucket0ShiftedAccept gamma2 beta shift) =
      2 * (gamma2 - beta) - 1 := by
    have hloNN : 0 ≤ (beta : Int) + 1 - shift := by omega
    cases int_nonneg_exists_nat ((beta : Int) + 1 - shift) hloNN with
    | intro lo hloEq =>
      let hi : Nat := lo + (2 * (gamma2 - beta) - 1)
      have hcongr : countRange (2 * gamma2 + 1) (mldsaWrapBucket0ShiftedAccept gamma2 beta shift) =
          countRange (2 * gamma2 + 1) (fun j => if lo ≤ j ∧ j < hi then true else false) := by
        apply countRange_congr
        intro j hj
        have hdj := mldsaDecomposeInt_wrapBucket0_shift gamma2 beta m hb h2bg hm hq shift hslo hshi j hj
        simp only [mldsaWrapBucket0ShiftedAccept, mldsaLowBitsInt]
        by_cases hlow : ((j : Int) - (gamma2 : Int)) + shift < -(gamma2 : Int)
        · simp only [hdj.1 hlow]
          exact (ite_false_of (by omega)).trans (ite_false_of (by omega)).symm
        · by_cases hhi : (gamma2 : Int) < ((j : Int) - (gamma2 : Int)) + shift
          · simp only [hdj.2.2 hhi]
            exact (ite_false_of (by omega)).trans (ite_false_of (by omega)).symm
          · simp only [hdj.2.1 (by omega) (by omega)]
            by_cases hacc : -((gamma2 : Int) - (beta : Int)) < ((j : Int) - (gamma2 : Int)) + shift ∧
                ((j : Int) - (gamma2 : Int)) + shift < (gamma2 : Int) - (beta : Int)
            · have hint : lo ≤ j ∧ j < hi := by omega
              rw [ite_true_of hacc, ite_true_of hint]
            · have hint : ¬ (lo ≤ j ∧ j < hi) := by omega
              rw [ite_false_of hacc, ite_false_of hint]
      have hint := countRange_interval (2 * gamma2 + 1) lo hi (by omega) (by omega)
      omega
  refine ⟨hrej0, hrejTop, h0neg, h0pos, hcnt, ?_⟩
  intro r0 hr0lo hr0hi
  have hjNN : 0 ≤ r0 - shift + (gamma2 : Int) := by omega
  cases int_nonneg_exists_nat (r0 - shift + (gamma2 : Int)) hjNN with
  | intro j hjEq =>
    have hjLt : j < 2 * gamma2 + 1 := by omega
    have hdj := mldsaDecomposeInt_wrapBucket0_shift gamma2 beta m hb h2bg hm hq shift hslo hshi j hjLt
    have hval : mldsaDecomposeInt (gamma2 : Int) ((mldsaWrapBucket0Elem gamma2 j + shift) % mldsaQ) = (0, r0) := by
      have h := hdj.2.1 (by omega) (by omega)
      have hs : ((j : Int) - (gamma2 : Int)) + shift = r0 := by omega
      rw [hs] at h
      exact h
    refine ⟨j, hjLt, hval, ?_⟩
    intro j' hj'Lt hj'Eq
    have hdj' := mldsaDecomposeInt_wrapBucket0_shift gamma2 beta m hb h2bg hm hq shift hslo hshi j' hj'Lt
    by_cases hlow : ((j' : Int) - (gamma2 : Int)) + shift < -(gamma2 : Int)
    · rw [hdj'.1 hlow] at hj'Eq
      have h1 : m - 1 = 0 := congrArg Prod.fst hj'Eq
      omega
    · by_cases hhi : (gamma2 : Int) < ((j' : Int) - (gamma2 : Int)) + shift
      · rw [hdj'.2.2 hhi] at hj'Eq
        have h1 : (1 : Int) = 0 := congrArg Prod.fst hj'Eq
        omega
      · rw [hdj'.2.1 (by omega) (by omega)] at hj'Eq
        have h2 : ((j' : Int) - (gamma2 : Int)) + shift = r0 := congrArg Prod.snd hj'Eq
        omega

-- Exact modular shift bijection on centered residues mod 2 * gamma2 for both FIPS 204
-- gamma2 values (95232 and 261888), plus explicit formalization of the r = q - 1 asymmetric
-- Decompose / LowBits wraparound boundary and full shifted invariance under any nonzero
-- secret shift in [-beta, beta] across the (2 * gamma2 + 1)-element r1 = 0 wraparound bucket.
theorem mldsa_r0_lowbits_boundary_and_invariance :
    -- 1. Modular shift bijection and invariant accepted count mod 2 * gamma2 for all 3 FIPS 204 sets
    (∀ shift : Int,
      countRange (2 * mldsaGamma2Low) (mldsaLowBitsAccept mldsaGamma2Low mldsa44Beta shift) = 190307 ∧
      ∀ r0 : Int, -((mldsaGamma2Low : Int) - (mldsa44Beta : Int)) < r0 →
        r0 < (mldsaGamma2Low : Int) - (mldsa44Beta : Int) →
        ∃ k : Nat, k < 2 * mldsaGamma2Low ∧ centeredMod2G mldsaGamma2Low ((k : Int) + shift) = r0 ∧
          ∀ k' : Nat, k' < 2 * mldsaGamma2Low → centeredMod2G mldsaGamma2Low ((k' : Int) + shift) = r0 → k' = k) ∧
    (∀ shift : Int,
      countRange (2 * mldsaGamma2High) (mldsaLowBitsAccept mldsaGamma2High mldsa65Beta shift) = 523383 ∧
      ∀ r0 : Int, -((mldsaGamma2High : Int) - (mldsa65Beta : Int)) < r0 →
        r0 < (mldsaGamma2High : Int) - (mldsa65Beta : Int) →
        ∃ k : Nat, k < 2 * mldsaGamma2High ∧ centeredMod2G mldsaGamma2High ((k : Int) + shift) = r0 ∧
          ∀ k' : Nat, k' < 2 * mldsaGamma2High → centeredMod2G mldsaGamma2High ((k' : Int) + shift) = r0 → k' = k) ∧
    (∀ shift : Int,
      countRange (2 * mldsaGamma2High) (mldsaLowBitsAccept mldsaGamma2High mldsa87Beta shift) = 523535 ∧
      ∀ r0 : Int, -((mldsaGamma2High : Int) - (mldsa87Beta : Int)) < r0 →
        r0 < (mldsaGamma2High : Int) - (mldsa87Beta : Int) →
        ∃ k : Nat, k < 2 * mldsaGamma2High ∧ centeredMod2G mldsaGamma2High ((k : Int) + shift) = r0 ∧
          ∀ k' : Nat, k' < 2 * mldsaGamma2High → centeredMod2G mldsaGamma2High ((k' : Int) + shift) = r0 → k' = k) ∧
    -- 2. Explicit r = q - 1 and r = q - gamma2 wraparound boundary values
    mldsaDecomposeInt (mldsaGamma2Low : Int) (mldsaQ - 1) = (0, -1) ∧
    mldsaDecomposeInt (mldsaGamma2Low : Int) (mldsaQ - (mldsaGamma2Low : Int)) = (0, -(mldsaGamma2Low : Int)) ∧
    mldsaDecomposeInt (mldsaGamma2High : Int) (mldsaQ - 1) = (0, -1) ∧
    mldsaDecomposeInt (mldsaGamma2High : Int) (mldsaQ - (mldsaGamma2High : Int)) = (0, -(mldsaGamma2High : Int)) ∧
    -- 3. Full Decompose range and wraparound law across [0, q - 1] for both gamma2 values
    (∀ r : Int, 0 ≤ r → r < mldsaQ →
      let p := mldsaDecomposeInt (mldsaGamma2Low : Int) r
      (0 ≤ p.1 ∧ p.1 < mldsaMLow) ∧ (-(mldsaGamma2Low : Int) ≤ p.2 ∧ p.2 ≤ (mldsaGamma2Low : Int)) ∧
      (r < mldsaQ - (mldsaGamma2Low : Int) → p.1 * (2 * (mldsaGamma2Low : Int)) + p.2 = r ∧ -(mldsaGamma2Low : Int) < p.2) ∧
      (mldsaQ - (mldsaGamma2Low : Int) ≤ r → p.1 = 0 ∧ p.2 = r - mldsaQ ∧ p.2 ≤ -1)) ∧
    (∀ r : Int, 0 ≤ r → r < mldsaQ →
      let p := mldsaDecomposeInt (mldsaGamma2High : Int) r
      (0 ≤ p.1 ∧ p.1 < mldsaMHigh) ∧ (-(mldsaGamma2High : Int) ≤ p.2 ∧ p.2 ≤ (mldsaGamma2High : Int)) ∧
      (r < mldsaQ - (mldsaGamma2High : Int) → p.1 * (2 * (mldsaGamma2High : Int)) + p.2 = r ∧ -(mldsaGamma2High : Int) < p.2) ∧
      (mldsaQ - (mldsaGamma2High : Int) ≤ r → p.1 = 0 ∧ p.2 = r - mldsaQ ∧ p.2 ≤ -1)) ∧
    -- 4. Exact shifted wraparound invariance across the (2 * gamma2 + 1)-element r1 = 0 bucket
    --    for any nonzero secret shift in [-beta, beta]: r0 = -gamma2 and r0 = +gamma2 are always
    --    rejected (including wraparound into r1 = m - 1 or r1 = 1), accepted cardinality stays
    --    2 * (gamma2 - beta) - 1, and accepted residues map bijectively onto (-(gamma2 - beta), gamma2 - beta).
    (∀ shift : Int, -(mldsa44Beta : Int) ≤ shift → shift ≤ (mldsa44Beta : Int) →
      mldsaWrapBucket0ShiftedAccept mldsaGamma2Low mldsa44Beta shift 0 = false ∧
      mldsaWrapBucket0ShiftedAccept mldsaGamma2Low mldsa44Beta shift (2 * mldsaGamma2Low) = false ∧
      (shift < 0 →
        mldsaDecomposeInt (mldsaGamma2Low : Int) ((mldsaWrapBucket0Elem mldsaGamma2Low 0 + shift) % mldsaQ) =
          (mldsaMLow - 1, (mldsaGamma2Low : Int) + 1 + shift)) ∧
      (0 ≤ shift →
        mldsaDecomposeInt (mldsaGamma2Low : Int) ((mldsaWrapBucket0Elem mldsaGamma2Low 0 + shift) % mldsaQ) =
          (0, -(mldsaGamma2Low : Int) + shift)) ∧
      countRange (2 * mldsaGamma2Low + 1) (mldsaWrapBucket0ShiftedAccept mldsaGamma2Low mldsa44Beta shift) = 190307 ∧
      ∀ r0 : Int, -((mldsaGamma2Low : Int) - (mldsa44Beta : Int)) < r0 → r0 < (mldsaGamma2Low : Int) - (mldsa44Beta : Int) →
        ∃ j : Nat, j < 2 * mldsaGamma2Low + 1 ∧
          mldsaDecomposeInt (mldsaGamma2Low : Int) ((mldsaWrapBucket0Elem mldsaGamma2Low j + shift) % mldsaQ) = (0, r0) ∧
          ∀ j' : Nat, j' < 2 * mldsaGamma2Low + 1 →
            mldsaDecomposeInt (mldsaGamma2Low : Int) ((mldsaWrapBucket0Elem mldsaGamma2Low j' + shift) % mldsaQ) = (0, r0) →
            j' = j) ∧
    (∀ shift : Int, -(mldsa65Beta : Int) ≤ shift → shift ≤ (mldsa65Beta : Int) →
      mldsaWrapBucket0ShiftedAccept mldsaGamma2High mldsa65Beta shift 0 = false ∧
      mldsaWrapBucket0ShiftedAccept mldsaGamma2High mldsa65Beta shift (2 * mldsaGamma2High) = false ∧
      (shift < 0 →
        mldsaDecomposeInt (mldsaGamma2High : Int) ((mldsaWrapBucket0Elem mldsaGamma2High 0 + shift) % mldsaQ) =
          (mldsaMHigh - 1, (mldsaGamma2High : Int) + 1 + shift)) ∧
      (0 ≤ shift →
        mldsaDecomposeInt (mldsaGamma2High : Int) ((mldsaWrapBucket0Elem mldsaGamma2High 0 + shift) % mldsaQ) =
          (0, -(mldsaGamma2High : Int) + shift)) ∧
      countRange (2 * mldsaGamma2High + 1) (mldsaWrapBucket0ShiftedAccept mldsaGamma2High mldsa65Beta shift) = 523383 ∧
      ∀ r0 : Int, -((mldsaGamma2High : Int) - (mldsa65Beta : Int)) < r0 → r0 < (mldsaGamma2High : Int) - (mldsa65Beta : Int) →
        ∃ j : Nat, j < 2 * mldsaGamma2High + 1 ∧
          mldsaDecomposeInt (mldsaGamma2High : Int) ((mldsaWrapBucket0Elem mldsaGamma2High j + shift) % mldsaQ) = (0, r0) ∧
          ∀ j' : Nat, j' < 2 * mldsaGamma2High + 1 →
            mldsaDecomposeInt (mldsaGamma2High : Int) ((mldsaWrapBucket0Elem mldsaGamma2High j' + shift) % mldsaQ) = (0, r0) →
            j' = j) ∧
    (∀ shift : Int, -(mldsa87Beta : Int) ≤ shift → shift ≤ (mldsa87Beta : Int) →
      mldsaWrapBucket0ShiftedAccept mldsaGamma2High mldsa87Beta shift 0 = false ∧
      mldsaWrapBucket0ShiftedAccept mldsaGamma2High mldsa87Beta shift (2 * mldsaGamma2High) = false ∧
      (shift < 0 →
        mldsaDecomposeInt (mldsaGamma2High : Int) ((mldsaWrapBucket0Elem mldsaGamma2High 0 + shift) % mldsaQ) =
          (mldsaMHigh - 1, (mldsaGamma2High : Int) + 1 + shift)) ∧
      (0 ≤ shift →
        mldsaDecomposeInt (mldsaGamma2High : Int) ((mldsaWrapBucket0Elem mldsaGamma2High 0 + shift) % mldsaQ) =
          (0, -(mldsaGamma2High : Int) + shift)) ∧
      countRange (2 * mldsaGamma2High + 1) (mldsaWrapBucket0ShiftedAccept mldsaGamma2High mldsa87Beta shift) = 523535 ∧
      ∀ r0 : Int, -((mldsaGamma2High : Int) - (mldsa87Beta : Int)) < r0 → r0 < (mldsaGamma2High : Int) - (mldsa87Beta : Int) →
        ∃ j : Nat, j < 2 * mldsaGamma2High + 1 ∧
          mldsaDecomposeInt (mldsaGamma2High : Int) ((mldsaWrapBucket0Elem mldsaGamma2High j + shift) % mldsaQ) = (0, r0) ∧
          ∀ j' : Nat, j' < 2 * mldsaGamma2High + 1 →
            mldsaDecomposeInt (mldsaGamma2High : Int) ((mldsaWrapBucket0Elem mldsaGamma2High j' + shift) % mldsaQ) = (0, r0) →
            j' = j) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro shift
    exact centeredMod2G_shift_invariance mldsaGamma2Low mldsa44Beta (by decide) (by decide) shift
  · intro shift
    exact centeredMod2G_shift_invariance mldsaGamma2High mldsa65Beta (by decide) (by decide) shift
  · intro shift
    exact centeredMod2G_shift_invariance mldsaGamma2High mldsa87Beta (by decide) (by decide) shift
  · intro r hr0 hr1
    exact mldsaDecomposeInt_spec (mldsaGamma2Low : Int) mldsaMLow r (by decide) (by decide) (by decide) hr0 hr1
  · intro r hr0 hr1
    exact mldsaDecomposeInt_spec (mldsaGamma2High : Int) mldsaMHigh r (by decide) (by decide) (by decide) hr0 hr1
  · intro shift hslo hshi
    exact mldsa_wraparound_bucket0_shifted mldsaGamma2Low mldsa44Beta mldsaMLow
      (by decide) (by decide) (by decide) (by decide) shift hslo hshi
  · intro shift hslo hshi
    exact mldsa_wraparound_bucket0_shifted mldsaGamma2High mldsa65Beta mldsaMHigh
      (by decide) (by decide) (by decide) (by decide) shift hslo hshi
  · intro shift hslo hshi
    exact mldsa_wraparound_bucket0_shifted mldsaGamma2High mldsa87Beta mldsaMHigh
      (by decide) (by decide) (by decide) (by decide) shift hslo hshi

#print axioms mldsa_r0_lowbits_boundary_and_invariance

-- =============================================================================
-- 3. Deterministic ct0 bound for ML-DSA-65 and ML-DSA-87 (zero ct0 aborts)
-- =============================================================================

def mldsaD : Nat := 13
def mldsaHalfPowD : Nat := 4096 -- 2^(d - 1) = 2^12
def mldsa44Tau : Nat := 39
def mldsa65Tau : Nat := 49
def mldsa87Tau : Nat := 60

def negacyclicDot : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, _, _ => 0
  | n + 1, c, t => negacyclicDot n c t + c n * t n

def weightCount : Nat → (Nat → Int) → Nat
  | 0, _ => 0
  | n + 1, c => weightCount n c + if c n = 0 then 0 else 1

private theorem negacyclicDot_bound (c t : Nat → Int) (B : Int) (hB : 0 ≤ B) :
    ∀ (n : Nat),
      (∀ j : Nat, j < n → (c j = -1 ∨ c j = 0 ∨ c j = 1) ∧ -B ≤ t j ∧ t j ≤ B) →
      -((weightCount n c : Int) * B) ≤ negacyclicDot n c t ∧
      negacyclicDot n c t ≤ (weightCount n c : Int) * B
  | 0, _ => by
    simp only [weightCount, negacyclicDot]
    have h0 : ((0 : Nat) : Int) * B = 0 := Int.zero_mul B
    rw [h0]
    exact ⟨by omega, by omega⟩
  | n + 1, h => by
    have ih := negacyclicDot_bound c t B hB n (fun j hj => h j (by omega))
    have hn := h n (by omega)
    have hdot : negacyclicDot (n + 1) c t = negacyclicDot n c t + c n * t n := rfl
    have hwt : weightCount (n + 1) c = weightCount n c + if c n = 0 then 0 else 1 := rfl
    cases hn.1 with
    | inl hneg =>
      have hnz : c n ≠ 0 := by omega
      have hite : (if c n = 0 then 0 else 1) = 1 := ite_false_of hnz
      have hmul : c n * t n = -t n := by
        rw [hneg]
        omega
      have hcast : ((weightCount (n + 1) c : Nat) : Int) * B =
          (weightCount n c : Int) * B + B := by
        rw [hwt, hite, Int.ofNat_add, Int.add_mul]
        have h1B : ((1 : Nat) : Int) * B = B := Int.one_mul B
        rw [h1B]
      rw [hcast, hdot, hmul]
      exact ⟨by omega, by omega⟩
    | inr hrest =>
      cases hrest with
      | inl hzero =>
        have hite : (if c n = 0 then 0 else 1) = 0 := ite_true_of hzero
        have hmul : c n * t n = 0 := by
          rw [hzero]
          omega
        have hcast : ((weightCount (n + 1) c : Nat) : Int) * B =
            (weightCount n c : Int) * B := by
          rw [hwt, hite, Nat.add_zero]
        rw [hcast, hdot, hmul]
        exact ⟨by omega, by omega⟩
      | inr hone =>
        have hnz : c n ≠ 0 := by omega
        have hite : (if c n = 0 then 0 else 1) = 1 := ite_false_of hnz
        have hmul : c n * t n = t n := by
          rw [hone]
          omega
        have hcast : ((weightCount (n + 1) c : Nat) : Int) * B =
            (weightCount n c : Int) * B + B := by
          rw [hwt, hite, Int.ofNat_add, Int.add_mul]
          have h1B : ((1 : Nat) : Int) * B = B := Int.one_mul B
          rw [h1B]
        rw [hcast, hdot, hmul]
        exact ⟨by omega, by omega⟩

-- Deterministic infinity-norm bound: tau * 2^(d - 1) < gamma2 for ML-DSA-65 (49 * 4096 = 200704 < 261888)
-- and ML-DSA-87 (60 * 4096 = 245760 < 261888), proving ||c * t0||_inf < gamma2 unconditionally.
-- Also records gamma2 <= 39 * 4096 for ML-DSA-44 (handled under the negligible-tail model below).
theorem mldsa65_87_ct0_never_rejects :
    mldsaHalfPowD = 2 ^ (mldsaD - 1) ∧
    mldsa65Tau * mldsaHalfPowD < mldsaGamma2High ∧
    mldsa87Tau * mldsaHalfPowD < mldsaGamma2High ∧
    mldsaGamma2Low ≤ mldsa44Tau * mldsaHalfPowD ∧
    (∀ (c t : Nat → Int),
      weightCount 256 c ≤ mldsa65Tau →
      (∀ j : Nat, j < 256 → (c j = -1 ∨ c j = 0 ∨ c j = 1) ∧
        -(mldsaHalfPowD : Int) ≤ t j ∧ t j ≤ (mldsaHalfPowD : Int)) →
      -(mldsaGamma2High : Int) < negacyclicDot 256 c t ∧
      negacyclicDot 256 c t < (mldsaGamma2High : Int)) ∧
    (∀ (c t : Nat → Int),
      weightCount 256 c ≤ mldsa87Tau →
      (∀ j : Nat, j < 256 → (c j = -1 ∨ c j = 0 ∨ c j = 1) ∧
        -(mldsaHalfPowD : Int) ≤ t j ∧ t j ≤ (mldsaHalfPowD : Int)) →
      -(mldsaGamma2High : Int) < negacyclicDot 256 c t ∧
      negacyclicDot 256 c t < (mldsaGamma2High : Int)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro c t hw hct
    have hb := negacyclicDot_bound c t (mldsaHalfPowD : Int) (by decide) 256 hct
    have hmul : (weightCount 256 c : Int) * (mldsaHalfPowD : Int) ≤
        (mldsa65Tau : Int) * (mldsaHalfPowD : Int) := by
      have h1 := int_mul_le_mul_left (mldsaHalfPowD : Int) (by decide)
        (b := (weightCount 256 c : Int)) (c := (mldsa65Tau : Int)) (by omega)
      rw [Int.mul_comm (mldsaHalfPowD : Int) (weightCount 256 c : Int),
          Int.mul_comm (mldsaHalfPowD : Int) (mldsa65Tau : Int)] at h1
      exact h1
    have hlt : (mldsa65Tau : Int) * (mldsaHalfPowD : Int) < (mldsaGamma2High : Int) := by decide
    exact ⟨by omega, by omega⟩
  · intro c t hw hct
    have hb := negacyclicDot_bound c t (mldsaHalfPowD : Int) (by decide) 256 hct
    have hmul : (weightCount 256 c : Int) * (mldsaHalfPowD : Int) ≤
        (mldsa87Tau : Int) * (mldsaHalfPowD : Int) := by
      have h1 := int_mul_le_mul_left (mldsaHalfPowD : Int) (by decide)
        (b := (weightCount 256 c : Int)) (c := (mldsa87Tau : Int)) (by omega)
      rw [Int.mul_comm (mldsaHalfPowD : Int) (weightCount 256 c : Int),
          Int.mul_comm (mldsaHalfPowD : Int) (mldsa87Tau : Int)] at h1
      exact h1
    have hlt : (mldsa87Tau : Int) * (mldsaHalfPowD : Int) < (mldsaGamma2High : Int) := by decide
    exact ⟨by omega, by omega⟩

#print axioms mldsa65_87_ct0_never_rejects

-- =============================================================================
-- 4. FIPS 204 ML-DSA MakeHint / UseHint soundness, deterministic uniqueness,
--    public reconstructibility from (w1, z, c, h), and honest classification
--    of ML-DSA-44 ct0 and hintCount > omega under the FIPS 204 security model
-- =============================================================================

def mldsaMakeHintInt (gamma2 z wPrime : Int) : Nat :=
  let r1 := mldsaHighBitsInt gamma2 wPrime
  let v1 := mldsaHighBitsInt gamma2 ((wPrime + z) % mldsaQ)
  if r1 = v1 then 0 else 1

def mldsaUseHintInt (gamma2 m : Int) (h : Nat) (wPrime : Int) : Int :=
  let p := mldsaDecomposeInt gamma2 wPrime
  let r1 := p.1
  let r0 := p.2
  if h = 0 then
    r1
  else if 0 < r0 then
    (r1 + 1) % m
  else
    (r1 + m - 1) % m

private theorem mldsa_hint_soundness_general (gamma2 m wPrime z : Int)
    (hg : 2 ≤ gamma2) (hm : 3 ≤ m) (hq : mldsaQ = m * (2 * gamma2) + 1)
    (hw0 : 0 ≤ wPrime) (hw1 : wPrime < mldsaQ)
    (hz0 : -gamma2 < z) (hz1 : z < gamma2) :
    let v := (wPrime + z) % mldsaQ
    let v1 := mldsaHighBitsInt gamma2 v
    mldsaUseHintInt gamma2 m (mldsaMakeHintInt gamma2 z wPrime) wPrime = v1 ∧
    mldsaUseHintInt gamma2 m 0 wPrime ≠ mldsaUseHintInt gamma2 m 1 wPrime ∧
    (∀ h : Nat, (h = 0 ∨ h = 1) → mldsaUseHintInt gamma2 m h wPrime = v1 →
      h = mldsaMakeHintInt gamma2 z wPrime) := by
  have hqpos : 0 < mldsaQ := by decide
  have hmge3 : (2 * gamma2) * 3 ≤ (2 * gamma2) * m := int_mul_le_mul_left (2 * gamma2) (by omega) hm
  rw [Int.mul_comm (2 * gamma2) m] at hmge3
  have h6g : 6 * gamma2 < mldsaQ := by omega
  have hv0 : 0 ≤ (wPrime + z) % mldsaQ := Int.emod_nonneg (wPrime + z) (by omega)
  have hv1 : (wPrime + z) % mldsaQ < mldsaQ := Int.emod_lt_of_pos (wPrime + z) hqpos
  have hdec := mldsaDecomposeInt_spec gamma2 m wPrime hg hm hq hw0 hw1
  cases hdecEq : mldsaDecomposeInt gamma2 wPrime with
  | mk r1 r0 =>
    rw [hdecEq] at hdec
    dsimp only at hdec
    have hr1lo : 0 ≤ r1 := hdec.1.1
    have hr1hi : r1 < m := hdec.1.2
    have hr0lo : -gamma2 ≤ r0 := hdec.2.1.1
    have hr0hi : r0 ≤ gamma2 := hdec.2.1.2
    have hmpos : 0 < m := by omega
    have hstep : (0 < r0 → mldsaHighBitsInt gamma2 ((wPrime + z) % mldsaQ) = r1 ∨
                    mldsaHighBitsInt gamma2 ((wPrime + z) % mldsaQ) = (r1 + 1) % m) ∧
                 (¬ (0 < r0) → mldsaHighBitsInt gamma2 ((wPrime + z) % mldsaQ) = r1 ∨
                    mldsaHighBitsInt gamma2 ((wPrime + z) % mldsaQ) = (r1 + m - 1) % m) := by
      constructor
      · intro hr0pos
        have hwlt : wPrime < mldsaQ - gamma2 := by
          by_cases hge : mldsaQ - gamma2 ≤ wPrime
          · have hwr := hdec.2.2.2 hge
            omega
          · omega
        have hnorm := hdec.2.2.1 hwlt
        let s := r0 + z
        have hws : wPrime + z = r1 * (2 * gamma2) + s := by omega
        by_cases hsle : s ≤ gamma2
        · left
          by_cases hr10 : r1 = 0 ∧ s < 0
          · have hvEq : (wPrime + z) % mldsaQ = s + mldsaQ := by
              have hlt0 : wPrime + z < 0 := by
                rw [hws, hr10.1, Int.zero_mul, Int.zero_add]
                exact hr10.2
              have hgeNeg : -mldsaQ ≤ wPrime + z := by
                rw [hws, hr10.1, Int.zero_mul, Int.zero_add]
                omega
              have hsh := int_mod_neg_shift (wPrime + z) mldsaQ hqpos hgeNeg hlt0
              rw [hsh, hws, hr10.1, Int.zero_mul, Int.zero_add]
            have hdecV := mldsaDecomposeInt_unique gamma2 m ((wPrime + z) % mldsaQ) 0 s
              hg hm hq hv0 hv1 (by omega) (by omega) (by omega) (by omega)
              (Or.inr ⟨rfl, by omega, by omega⟩)
            simp only [mldsaHighBitsInt]
            rw [hdecV]
            exact hr10.1.symm
          · have hlow : 0 ≤ wPrime + z := by
              by_cases hr1z : r1 = 0
              · rw [hws, hr1z, Int.zero_mul, Int.zero_add]
                omega
              · have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) (b := 1) (c := r1) (by omega)
                rw [Int.mul_one, Int.mul_comm (2 * gamma2) r1] at hm1
                omega
            have hhigh : wPrime + z < mldsaQ := by
              have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) (b := r1) (c := m - 1) (by omega)
              rw [Int.mul_sub, Int.mul_one, Int.mul_comm (2 * gamma2) r1, Int.mul_comm (2 * gamma2) m] at hm1
              omega
            have hvEq : (wPrime + z) % mldsaQ = wPrime + z :=
              int_mod_eq_self (wPrime + z) mldsaQ hqpos hlow hhigh
            have hdecV := mldsaDecomposeInt_unique gamma2 m ((wPrime + z) % mldsaQ) r1 s
              hg hm hq hv0 hv1 hr1lo hr1hi (by omega) hsle
              (Or.inl ⟨by omega, by omega⟩)
            simp only [mldsaHighBitsInt]
            rw [hdecV]
        · right
          by_cases hlast : r1 + 1 = m
          · have hwsWrap : wPrime + z = mldsaQ + (s - 2 * gamma2 - 1) := by
              have hmul : r1 * (2 * gamma2) + 2 * gamma2 = m * (2 * gamma2) := by
                have h1 : (r1 + 1) * (2 * gamma2) = r1 * (2 * gamma2) + 1 * (2 * gamma2) :=
                  Int.add_mul r1 1 (2 * gamma2)
                rw [hlast, Int.one_mul] at h1
                exact h1.symm
              omega
            have hvEq : (wPrime + z) % mldsaQ = wPrime + z :=
              int_mod_eq_self (wPrime + z) mldsaQ hqpos (by omega) (by omega)
            have hdecV := mldsaDecomposeInt_unique gamma2 m ((wPrime + z) % mldsaQ) 0 (s - 2 * gamma2 - 1)
              hg hm hq hv0 hv1 (by omega) (by omega) (by omega) (by omega)
              (Or.inr ⟨rfl, by omega, by omega⟩)
            have hmodM : (r1 + 1) % m = 0 := by
              rw [hlast]
              have hsh := int_mod_pos_shift m m hmpos (by omega) (by omega)
              omega
            simp only [mldsaHighBitsInt]
            rw [hdecV, hmodM]
          · have hrew : wPrime + z = (r1 + 1) * (2 * gamma2) + (s - 2 * gamma2) := by
              have h1 : (r1 + 1) * (2 * gamma2) = r1 * (2 * gamma2) + 1 * (2 * gamma2) :=
                Int.add_mul r1 1 (2 * gamma2)
              rw [Int.one_mul] at h1
              omega
            have hlow : 0 ≤ wPrime + z := by
              have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) (b := 1) (c := r1 + 1) (by omega)
              rw [Int.mul_one, Int.mul_comm (2 * gamma2) (r1 + 1)] at hm1
              omega
            have hhigh : wPrime + z < mldsaQ := by
              have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) (b := r1 + 1) (c := m - 1) (by omega)
              rw [Int.mul_sub, Int.mul_one, Int.mul_comm (2 * gamma2) (r1 + 1), Int.mul_comm (2 * gamma2) m] at hm1
              omega
            have hvEq : (wPrime + z) % mldsaQ = wPrime + z :=
              int_mod_eq_self (wPrime + z) mldsaQ hqpos hlow hhigh
            have hdecV := mldsaDecomposeInt_unique gamma2 m ((wPrime + z) % mldsaQ) (r1 + 1) (s - 2 * gamma2)
              hg hm hq hv0 hv1 (by omega) (by omega) (by omega) (by omega)
              (Or.inl ⟨by omega, by omega⟩)
            have hmodM : (r1 + 1) % m = r1 + 1 := int_mod_eq_self (r1 + 1) m hmpos (by omega) (by omega)
            simp only [mldsaHighBitsInt]
            rw [hdecV, hmodM]
      · intro hr0nonpos
        let s := r0 + z
        by_cases hr1z : r1 = 0
        · have hwsMod : (wPrime + z) % mldsaQ = s % mldsaQ := by
            by_cases hwr : mldsaQ - gamma2 ≤ wPrime
            · have hwp := hdec.2.2.2 hwr
              have hsum : wPrime + z = s + mldsaQ * 1 := by
                rw [Int.mul_one]
                omega
              rw [hsum, Int.add_mul_emod_self_left]
            · have hwn := hdec.2.2.1 (by omega)
              have hsum : wPrime + z = s := by
                rw [hr1z, Int.zero_mul, Int.zero_add] at hwn
                omega
              rw [hsum]
          by_cases hsnonneg : 0 ≤ s
          · left
            have hvEq : (wPrime + z) % mldsaQ = s := by
              rw [hwsMod]
              exact int_mod_eq_self s mldsaQ hqpos hsnonneg (by omega)
            have hdecV := mldsaDecomposeInt_unique gamma2 m ((wPrime + z) % mldsaQ) 0 s
              hg hm hq hv0 hv1 (by omega) (by omega) (by omega) (by omega)
              (Or.inl ⟨by rw [Int.zero_mul, Int.zero_add]; exact hvEq.symm, by omega⟩)
            simp only [mldsaHighBitsInt]
            rw [hdecV, hr1z]
          · have hvEq : (wPrime + z) % mldsaQ = s + mldsaQ := by
              rw [hwsMod]
              exact int_mod_neg_shift s mldsaQ hqpos (by omega) (by omega)
            by_cases hsWrap : -gamma2 ≤ s
            · left
              have hdecV := mldsaDecomposeInt_unique gamma2 m ((wPrime + z) % mldsaQ) 0 s
                hg hm hq hv0 hv1 (by omega) (by omega) hsWrap (by omega)
                (Or.inr ⟨rfl, by omega, by omega⟩)
              simp only [mldsaHighBitsInt]
              rw [hdecV, hr1z]
            · right
              have hrew : (m - 1) * (2 * gamma2) + (2 * gamma2 + 1 + s) = s + mldsaQ := by
                rw [Int.sub_mul, Int.one_mul]
                omega
              have hdecV := mldsaDecomposeInt_unique gamma2 m ((wPrime + z) % mldsaQ)
                (m - 1) (2 * gamma2 + 1 + s) hg hm hq hv0 hv1 (by omega) (by omega) (by omega) (by omega)
                (Or.inl ⟨by omega, by omega⟩)
              have hmodM : (r1 + m - 1) % m = m - 1 := by
                rw [hr1z, Int.zero_add]
                exact int_mod_eq_self (m - 1) m hmpos (by omega) (by omega)
              simp only [mldsaHighBitsInt]
              rw [hdecV, hmodM]
        · have hwlt : wPrime < mldsaQ - gamma2 := by
            by_cases hge : mldsaQ - gamma2 ≤ wPrime
            · have hwr := hdec.2.2.2 hge
              omega
            · omega
          have hnorm := hdec.2.2.1 hwlt
          have hws : wPrime + z = r1 * (2 * gamma2) + s := by omega
          by_cases hstay : -gamma2 < s
          · left
            have hlow : 0 ≤ wPrime + z := by
              have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) (b := 1) (c := r1) (by omega)
              rw [Int.mul_one, Int.mul_comm (2 * gamma2) r1] at hm1
              omega
            have hhigh : wPrime + z < mldsaQ := by
              have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) (b := r1) (c := m - 1) (by omega)
              rw [Int.mul_sub, Int.mul_one, Int.mul_comm (2 * gamma2) r1, Int.mul_comm (2 * gamma2) m] at hm1
              omega
            have hvEq : (wPrime + z) % mldsaQ = wPrime + z :=
              int_mod_eq_self (wPrime + z) mldsaQ hqpos hlow hhigh
            have hdecV := mldsaDecomposeInt_unique gamma2 m ((wPrime + z) % mldsaQ) r1 s
              hg hm hq hv0 hv1 hr1lo hr1hi (by omega) (by omega)
              (Or.inl ⟨by omega, hstay⟩)
            simp only [mldsaHighBitsInt]
            rw [hdecV]
          · right
            have hrew : (r1 - 1) * (2 * gamma2) + (s + 2 * gamma2) = wPrime + z := by
              rw [Int.sub_mul, Int.one_mul]
              omega
            have hlow : 0 ≤ wPrime + z := by
              have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) (b := 0) (c := r1 - 1) (by omega)
              rw [Int.mul_zero, Int.mul_comm (2 * gamma2) (r1 - 1)] at hm1
              omega
            have hhigh : wPrime + z < mldsaQ := by
              have hm1 := int_mul_le_mul_left (2 * gamma2) (by omega) (b := r1 - 1) (c := m - 1) (by omega)
              rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_comm (2 * gamma2) r1, Int.mul_comm (2 * gamma2) m] at hm1
              have hmul1 : (r1 - 1) * (2 * gamma2) = r1 * (2 * gamma2) - 2 * gamma2 := by
                rw [Int.sub_mul, Int.one_mul]
              omega
            have hvEq : (wPrime + z) % mldsaQ = wPrime + z :=
              int_mod_eq_self (wPrime + z) mldsaQ hqpos hlow hhigh
            have hdecV := mldsaDecomposeInt_unique gamma2 m ((wPrime + z) % mldsaQ)
              (r1 - 1) (s + 2 * gamma2) hg hm hq hv0 hv1 (by omega) (by omega) (by omega) (by omega)
              (Or.inl ⟨by omega, by omega⟩)
            have hmodM : (r1 + m - 1) % m = r1 - 1 := by
              have hsh := int_mod_pos_shift (r1 + m - 1) m hmpos (by omega) (by omega)
              omega
            simp only [mldsaHighBitsInt]
            rw [hdecV, hmodM]
    have h0eq : (0 : Nat) = 0 := rfl
    have h1ne : (1 : Nat) ≠ 0 := by omega
    have hne01 : mldsaUseHintInt gamma2 m 0 wPrime ≠ mldsaUseHintInt gamma2 m 1 wPrime := by
      simp only [mldsaUseHintInt, hdecEq, ↓reduceIte]
      rw [ite_false_of h1ne]
      by_cases hr0pos : 0 < r0
      · rw [ite_true_of hr0pos]
        by_cases hlast : r1 + 1 = m
        · rw [hlast]
          have hsh := int_mod_pos_shift m m hmpos (by omega) (by omega)
          omega
        · have hmd := int_mod_eq_self (r1 + 1) m hmpos (by omega) (by omega)
          omega
      · rw [ite_false_of hr0pos]
        by_cases hr1z : r1 = 0
        · rw [hr1z, Int.zero_add]
          have hmd := int_mod_eq_self (m - 1) m hmpos (by omega) (by omega)
          omega
        · have hsh := int_mod_pos_shift (r1 + m - 1) m hmpos (by omega) (by omega)
          omega
    have hr1def : mldsaHighBitsInt gamma2 wPrime = r1 := by
      simp only [mldsaHighBitsInt, hdecEq]
    have hsound : mldsaUseHintInt gamma2 m (mldsaMakeHintInt gamma2 z wPrime) wPrime =
        mldsaHighBitsInt gamma2 ((wPrime + z) % mldsaQ) := by
      simp only [mldsaMakeHintInt, hr1def]
      by_cases heq : r1 = mldsaHighBitsInt gamma2 ((wPrime + z) % mldsaQ)
      · rw [ite_true_of heq]
        simp only [mldsaUseHintInt, hdecEq, ↓reduceIte]
        exact heq
      · rw [ite_false_of heq]
        simp only [mldsaUseHintInt, hdecEq]
        rw [ite_false_of h1ne]
        by_cases hr0pos : 0 < r0
        · rw [ite_true_of hr0pos]
          cases hstep.1 hr0pos with
          | inl hEq => exact absurd hEq.symm heq
          | inr hAdj => exact hAdj.symm
        · rw [ite_false_of hr0pos]
          cases hstep.2 hr0pos with
          | inl hEq => exact absurd hEq.symm heq
          | inr hAdj => exact hAdj.symm
    refine ⟨hsound, hne01, ?_⟩
    intro h hh huse
    have hmk : mldsaMakeHintInt gamma2 z wPrime = 0 ∨ mldsaMakeHintInt gamma2 z wPrime = 1 := by
      simp only [mldsaMakeHintInt]
      by_cases heq : mldsaHighBitsInt gamma2 wPrime = mldsaHighBitsInt gamma2 ((wPrime + z) % mldsaQ)
      · left
        exact ite_true_of heq
      · right
        exact ite_false_of heq
    cases hh with
    | inl hh0 =>
      cases hmk with
      | inl hm0 => omega
      | inr hm1 =>
        rw [hh0] at huse
        rw [hm1] at hsound
        exact absurd (huse.trans hsound.symm) hne01
    | inr hh1 =>
      cases hmk with
      | inl hm0 =>
        rw [hh1] at huse
        rw [hm0] at hsound
        exact absurd (hsound.trans huse.symm) hne01
      | inr hm1 => omega

private theorem mldsa_hint_weight_public_view (gamma2 : Int) (K : Nat)
    (wPrime z w1 : Nat → Int)
    (hw1 : ∀ i : Nat, i < K → w1 i = mldsaHighBitsInt gamma2 ((wPrime i + z i) % mldsaQ)) :
    countRange K (fun i => if mldsaMakeHintInt gamma2 (z i) (wPrime i) = 1 then true else false) =
    countRange K (fun i => if mldsaHighBitsInt gamma2 (wPrime i) = w1 i then false else true) := by
  apply countRange_congr
  intro i hi
  simp only [mldsaMakeHintInt, ← hw1 i hi]
  by_cases heq : mldsaHighBitsInt gamma2 (wPrime i) = w1 i
  · simp only [heq, ↓reduceIte]
    decide
  · simp only [heq, ↓reduceIte]

-- FIPS 204 UseHint soundness, deterministic uniqueness, and public reconstructibility from
-- (w1, z, c, h) for both gamma2 values (95232 and 261888).
-- Security-model classification:
--   * For ML-DSA-65 and ML-DSA-87, ||c * t0||_inf < gamma2 holds deterministically
--     (mldsa65_87_ct0_never_rejects), so zero ct0 aborts occur.
--   * For ML-DSA-44, ct0 >= gamma2 is possible with negligible probability, and for all 3
--     parameter sets, hintCount > omega (omega in {80, 55, 75}) is a rare-tail rejection
--     event governed by the standard FIPS 204 public-view / negligible-tail Fiat-Shamir
--     with Aborts security model (not unconditional t0-independence on rejected attempts).
theorem mldsa_hint_soundness_and_public_reconstruct :
    (∀ wPrime z : Int, 0 ≤ wPrime → wPrime < mldsaQ →
      -(mldsaGamma2Low : Int) < z → z < (mldsaGamma2Low : Int) →
      let v1 := mldsaHighBitsInt (mldsaGamma2Low : Int) ((wPrime + z) % mldsaQ)
      mldsaUseHintInt (mldsaGamma2Low : Int) mldsaMLow (mldsaMakeHintInt (mldsaGamma2Low : Int) z wPrime) wPrime = v1 ∧
      mldsaUseHintInt (mldsaGamma2Low : Int) mldsaMLow 0 wPrime ≠ mldsaUseHintInt (mldsaGamma2Low : Int) mldsaMLow 1 wPrime ∧
      (∀ h : Nat, (h = 0 ∨ h = 1) → mldsaUseHintInt (mldsaGamma2Low : Int) mldsaMLow h wPrime = v1 →
        h = mldsaMakeHintInt (mldsaGamma2Low : Int) z wPrime)) ∧
    (∀ wPrime z : Int, 0 ≤ wPrime → wPrime < mldsaQ →
      -(mldsaGamma2High : Int) < z → z < (mldsaGamma2High : Int) →
      let v1 := mldsaHighBitsInt (mldsaGamma2High : Int) ((wPrime + z) % mldsaQ)
      mldsaUseHintInt (mldsaGamma2High : Int) mldsaMHigh (mldsaMakeHintInt (mldsaGamma2High : Int) z wPrime) wPrime = v1 ∧
      mldsaUseHintInt (mldsaGamma2High : Int) mldsaMHigh 0 wPrime ≠ mldsaUseHintInt (mldsaGamma2High : Int) mldsaMHigh 1 wPrime ∧
      (∀ h : Nat, (h = 0 ∨ h = 1) → mldsaUseHintInt (mldsaGamma2High : Int) mldsaMHigh h wPrime = v1 →
        h = mldsaMakeHintInt (mldsaGamma2High : Int) z wPrime)) ∧
    (∀ (gamma2 : Int) (K : Nat) (wPrime z w1 : Nat → Int),
      (∀ i : Nat, i < K → w1 i = mldsaHighBitsInt gamma2 ((wPrime i + z i) % mldsaQ)) →
      countRange K (fun i => if mldsaMakeHintInt gamma2 (z i) (wPrime i) = 1 then true else false) =
      countRange K (fun i => if mldsaHighBitsInt gamma2 (wPrime i) = w1 i then false else true)) ∧
    (mldsa65Tau * mldsaHalfPowD < mldsaGamma2High ∧
     mldsa87Tau * mldsaHalfPowD < mldsaGamma2High ∧
     mldsaGamma2Low ≤ mldsa44Tau * mldsaHalfPowD) := by
  refine ⟨?_, ?_, ?_, mldsa65_87_ct0_never_rejects.2.1, mldsa65_87_ct0_never_rejects.2.2.1,
    mldsa65_87_ct0_never_rejects.2.2.2.1⟩
  · intro wPrime z hw0 hw1 hz0 hz1
    exact mldsa_hint_soundness_general (mldsaGamma2Low : Int) mldsaMLow wPrime z
      (by decide) (by decide) (by decide) hw0 hw1 hz0 hz1
  · intro wPrime z hw0 hw1 hz0 hz1
    exact mldsa_hint_soundness_general (mldsaGamma2High : Int) mldsaMHigh wPrime z
      (by decide) (by decide) (by decide) hw0 hw1 hz0 hz1
  · intro gamma2 K wPrime z w1 hw1
    exact mldsa_hint_weight_public_view gamma2 K wPrime z w1 hw1

#print axioms mldsa_hint_soundness_and_public_reconstruct

-- =============================================================================
-- 5. Streamlined NTRU Prime KeyGen invertibility check (kem/sntrup/poly.go)
-- =============================================================================

def sntrupInvertible {Poly : Type} (deltaOf : Poly → Int) (f : Poly) : Bool :=
  if deltaOf f = 0 then true else false

-- Exact finite-horizon conditional target-distribution preservation under independent
-- fresh-entropy discard-and-resample: for any non-negative weight distribution w on finite
-- domain D, rejecting non-invertible candidates (delta != 0) preserves exact target ratios
-- w(u1) : w(u2) (and exact uniformity when w is uniform), conserves total probability mass
-- across (T + 1) trials, and assigns zero mass to non-invertible candidates.
theorem sntrup_recip_check_independent {Poly : Type}
    (D : List Poly) (w : Poly → Nat) (deltaOf : Poly → Int)
    (T : Nat) (u1 u2 : Poly) (hu1 : deltaOf u1 = 0) (hu2 : deltaOf u2 = 0) :
    let valid := sntrupInvertible deltaOf
    validWeight w valid D + rejectWeight w valid D = sumWeight w D ∧
    resampleMassAt D w valid T u1 =
      w u1 * acceptWithin (sumWeight w D) (validWeight w valid D) T ∧
    validWeight w valid D * acceptWithin (sumWeight w D) (validWeight w valid D) T +
      (rejectWeight w valid D) ^ (T + 1) = (sumWeight w D) ^ (T + 1) ∧
    resampleMassAt D w valid T u1 * w u2 = resampleMassAt D w valid T u2 * w u1 ∧
    (w u1 = w u2 → resampleMassAt D w valid T u1 = resampleMassAt D w valid T u2) ∧
    (∀ u : Poly, deltaOf u ≠ 0 → resampleMassAt D w valid T u = 0) := by
  have hv1 : sntrupInvertible deltaOf u1 = true := ite_true_of hu1
  have hv2 : sntrupInvertible deltaOf u2 = true := ite_true_of hu2
  have hbase := discard_resample_preserves_target_dist D w (sntrupInvertible deltaOf) T u1 u2 hv1 hv2
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, ?_⟩
  intro u hne
  exact hbase.2.2.2.2.2 u (ite_false_of hne)

#print axioms sntrup_recip_check_independent

-- =============================================================================
-- 6. Classic McEliece KeyGen singular-matrix retry (kem/mceliece/workspace.go)
-- =============================================================================

-- Full-pass constant-time singularity predicate matching the singularMask accumulation
-- across all k elimination rounds (no early exit leaking pivot row/column index).
def allPivotsNonzero : Nat → (Nat → Nat) → Bool
  | 0, _ => true
  | k + 1, piv => if piv k = 0 then false else allPivotsNonzero k piv

private theorem allPivotsNonzero_iff (piv : Nat → Nat) :
    ∀ (k : Nat), allPivotsNonzero k piv = true ↔ ∀ i : Nat, i < k → piv i ≠ 0
  | 0 => by
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | k + 1 => by
    have ih := allPivotsNonzero_iff piv k
    constructor
    · intro h i hi
      simp only [allPivotsNonzero] at h
      by_cases hz : piv k = 0
      · rw [ite_true_of hz] at h
        cases h
      · rw [ite_false_of hz] at h
        by_cases hik : i = k
        · rw [hik]
          exact hz
        · exact ih.mp h i (by omega)
    · intro h
      simp only [allPivotsNonzero]
      have hnz : piv k ≠ 0 := h k (by omega)
      rw [ite_false_of hnz]
      exact ih.mpr (fun i hi => h i (by omega))

def mcelieceNonsingular {Mat : Type} (rounds : Nat) (pivotOr : Mat → Nat → Nat) (mat : Mat) : Bool :=
  allPivotsNonzero rounds (pivotOr mat)

-- Full-pass singularity characterization (singularMask == 0 iff every round has a nonzero pivot,
-- eliminating row/column index leakage) plus exact finite-horizon weighted discard-and-resample
-- target-distribution preservation over valid systematic/semi-systematic Classic McEliece keys.
theorem mceliece_keygen_singular_retry_independent {Mat : Type}
    (rounds : Nat) (D : List Mat) (w : Mat → Nat) (pivotOr : Mat → Nat → Nat)
    (T : Nat) (m1 m2 : Mat)
    (hm1 : ∀ i : Nat, i < rounds → pivotOr m1 i ≠ 0)
    (hm2 : ∀ i : Nat, i < rounds → pivotOr m2 i ≠ 0) :
    let valid := mcelieceNonsingular rounds pivotOr
    (∀ mat : Mat, valid mat = true ↔ ∀ i : Nat, i < rounds → pivotOr mat i ≠ 0) ∧
    validWeight w valid D + rejectWeight w valid D = sumWeight w D ∧
    resampleMassAt D w valid T m1 =
      w m1 * acceptWithin (sumWeight w D) (validWeight w valid D) T ∧
    validWeight w valid D * acceptWithin (sumWeight w D) (validWeight w valid D) T +
      (rejectWeight w valid D) ^ (T + 1) = (sumWeight w D) ^ (T + 1) ∧
    resampleMassAt D w valid T m1 * w m2 = resampleMassAt D w valid T m2 * w m1 ∧
    (w m1 = w m2 → resampleMassAt D w valid T m1 = resampleMassAt D w valid T m2) ∧
    (∀ mat : Mat, (∃ i : Nat, i < rounds ∧ pivotOr mat i = 0) → resampleMassAt D w valid T mat = 0) := by
  have hv1 : mcelieceNonsingular rounds pivotOr m1 = true :=
    (allPivotsNonzero_iff (pivotOr m1) rounds).mpr hm1
  have hv2 : mcelieceNonsingular rounds pivotOr m2 = true :=
    (allPivotsNonzero_iff (pivotOr m2) rounds).mpr hm2
  have hbase := discard_resample_preserves_target_dist D w (mcelieceNonsingular rounds pivotOr) T m1 m2 hv1 hv2
  refine ⟨fun mat => allPivotsNonzero_iff (pivotOr mat) rounds,
    hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, ?_⟩
  intro mat hex
  cases hex with
  | intro i hi =>
    have hnot : mcelieceNonsingular rounds pivotOr mat ≠ true := by
      intro ht
      have hall := (allPivotsNonzero_iff (pivotOr mat) rounds).mp ht
      exact hall i hi.1 hi.2
    have hfalse : mcelieceNonsingular rounds pivotOr mat = false := by
      cases h : mcelieceNonsingular rounds pivotOr mat
      · rfl
      · exact absurd h hnot
    exact hbase.2.2.2.2.2 mat hfalse

#print axioms mceliece_keygen_singular_retry_independent

-- =============================================================================
-- 7. HQC v5.1 uniform 24-bit rejection modulo n (kem/hqc/gf2x.go)
-- =============================================================================

def hqcSampleSpace : Nat := 16777216 -- 2^24
def hqc1N : Nat := 17669
def hqc3N : Nat := 35851
def hqc5N : Nat := 57637

def hqcBarrettThreshold (n : Nat) : Nat := (hqcSampleSpace / n) * n

private theorem uniform_mod_rejection_general (M n r : Nat) (_hn : 0 < n) (hr : r < n) :
    (M / n) * n ≤ M ∧
    countRange ((M / n) * n) (fun u => if u % n = r then true else false) = M / n := by
  have hdm : n * (M / n) + M % n = M := Nat.div_add_mod M n
  have hcomm : (M / n) * n = n * (M / n) := Nat.mul_comm (M / n) n
  have hle : (M / n) * n ≤ M := by omega
  have hblock : ∀ q : Nat,
      countRange n (fun j => if (q * n + j) % n = r then true else false) = 1 := by
    intro q
    have hcongr : countRange n (fun j => if (q * n + j) % n = r then true else false) =
        countRange n (fun j => if j = r then true else false) := by
      apply countRange_congr
      intro j hj
      have hmod : (q * n + j) % n = j := by
        rw [Nat.mul_comm q n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      rw [hmod]
    rw [hcongr]
    exact countRange_eq_point n r hr
  have hcnt := countRange_mul (fun u => if u % n = r then true else false) n 1 hblock (M / n)
  rw [Nat.mul_one] at hcnt
  exact ⟨hle, hcnt⟩

-- Exact uniformity of u24 % n conditioned on u24 < (2^24 / n) * n for all 3 HQC v5.1
-- code lengths n in {17669, 35851, 57637}: every residue r < n has exact preimage count 2^24 / n.
theorem hqc_uniform_rejection_independent :
    hqcSampleSpace = 2 ^ 24 ∧
    hqcBarrettThreshold hqc1N ≤ hqcSampleSpace ∧
    hqcBarrettThreshold hqc3N ≤ hqcSampleSpace ∧
    hqcBarrettThreshold hqc5N ≤ hqcSampleSpace ∧
    (∀ r : Nat, r < hqc1N →
      countRange (hqcBarrettThreshold hqc1N) (fun u => if u % hqc1N = r then true else false) =
        hqcSampleSpace / hqc1N) ∧
    (∀ r : Nat, r < hqc3N →
      countRange (hqcBarrettThreshold hqc3N) (fun u => if u % hqc3N = r then true else false) =
        hqcSampleSpace / hqc3N) ∧
    (∀ r : Nat, r < hqc5N →
      countRange (hqcBarrettThreshold hqc5N) (fun u => if u % hqc5N = r then true else false) =
        hqcSampleSpace / hqc5N) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro r hr
    exact (uniform_mod_rejection_general hqcSampleSpace hqc1N r (by decide) hr).2
  · intro r hr
    exact (uniform_mod_rejection_general hqcSampleSpace hqc3N r (by decide) hr).2
  · intro r hr
    exact (uniform_mod_rejection_general hqcSampleSpace hqc5N r (by decide) hr).2

#print axioms hqc_uniform_rejection_independent

-- =============================================================================
-- 8. HQC v5.1 KeyGen fixed-weight duplicate rejection (kem/hqc/gf2x.go)
-- =============================================================================

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

def noDupNat : List Nat → Prop
  | [] => True
  | x :: xs => memNat x xs = false ∧ noDupNat xs

def allLt (n : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x < n ∧ allLt n xs

private theorem countRange_memNat (n : Nat) :
    ∀ (S : List Nat), noDupNat S → allLt n S →
      countRange n (fun c => memNat c S) = S.length
  | [], _, _ => countRange_all_false (fun _ => false) n (fun _ _ => rfl)
  | x :: xs, hnd, hlt => by
    have ih := countRange_memNat n xs hnd.2 hlt.2
    have hstep : countRange n (fun c => if c = x then true else memNat c xs) =
        countRange n (fun c => memNat c xs) + 1 :=
      countRange_add_point (fun c => memNat c xs) x n hlt.1 hnd.1
    change countRange n (fun c => if c = x then true else memNat c xs) = xs.length + 1
    omega

-- For any duplicate-free i-element prefix subset S subseteq [0, n) with i < n,
-- the number of fresh elements c < n with c not in S is exactly n - i,
-- strictly invariant to which i secret coordinates appear in S.
theorem hqc_dup_rejection_independent (n i : Nat) (S1 S2 : List Nat)
    (hnd1 : noDupNat S1) (hlt1 : allLt n S1) (hlen1 : S1.length = i)
    (hnd2 : noDupNat S2) (hlt2 : allLt n S2) (hlen2 : S2.length = i)
    (hi : i < n) :
    countRange n (fun c => !(memNat c S1)) = n - i ∧
    countRange n (fun c => !(memNat c S2)) = n - i ∧
    countRange n (fun c => memNat c S1) = i ∧
    countRange n (fun c => memNat c S2) = i ∧
    0 < n - i := by
  have hm1 : countRange n (fun c => memNat c S1) = i := by
    rw [countRange_memNat n S1 hnd1 hlt1, hlen1]
  have hm2 : countRange n (fun c => memNat c S2) = i := by
    rw [countRange_memNat n S2 hnd2 hlt2, hlen2]
  have hc1 := countRange_compl (fun c => memNat c S1) n
  have hc2 := countRange_compl (fun c => memNat c S2) n
  exact ⟨by omega, by omega, hm1, hm2, by omega⟩

#print axioms hqc_dup_rejection_independent

-- =============================================================================
-- 9. SDitH non-zero GF(256) byte rejection (sign/exp/sdith/sdith.go)
-- =============================================================================

def sdithByteNonzero (b : Nat) : Bool :=
  if b = 0 then false else true

-- Exact uniformity over non-zero bytes [1, 255]: 255 accepted out of 256,
-- exact rejection count 1 (rate 1/256), and exact finite-horizon resampling
-- conservation independent of secret state.
theorem sdith_nonzero_byte_rejection_independent (T : Nat) :
    countRange 256 sdithByteNonzero = 255 ∧
    countRange 256 (fun b => !(sdithByteNonzero b)) = 1 ∧
    (∀ v : Nat, 1 ≤ v → v < 256 →
      countRange 256 (fun b => if sdithByteNonzero b = true ∧ b = v then true else false) = 1) ∧
    255 * acceptWithin 256 255 T + 1 = 256 ^ (T + 1) := by
  have hacc : countRange 256 sdithByteNonzero = 255 := by
    have hcongr : countRange 256 sdithByteNonzero =
        countRange 256 (fun b => if 1 ≤ b ∧ b < 256 then true else false) := by
      apply countRange_congr
      intro b hb
      simp only [sdithByteNonzero]
      by_cases h0 : b = 0
      · have hnot : ¬ (1 ≤ b ∧ b < 256) := by omega
        rw [ite_true_of h0, ite_false_of hnot]
      · have hok : 1 ≤ b ∧ b < 256 := by omega
        rw [ite_false_of h0, ite_true_of hok]
    have hint := countRange_interval 256 1 256 (by decide) (by decide)
    omega
  have hcompl := countRange_compl sdithByteNonzero 256
  have hmass := acceptWithin_mass_conservation 256 255 (by decide) T
  have hone : (256 - 255) ^ (T + 1) = 1 := nat_one_pow (T + 1)
  rw [hone] at hmass
  refine ⟨hacc, by omega, ?_, hmass⟩
  intro v hv1 hv2
  have hcongr : countRange 256 (fun b => if sdithByteNonzero b = true ∧ b = v then true else false) =
      countRange 256 (fun b => if b = v then true else false) := by
    apply countRange_congr
    intro b _
    by_cases heq : b = v
    · have hnz : sdithByteNonzero b = true := by
        simp only [sdithByteNonzero]
        have hb0 : b ≠ 0 := by omega
        exact ite_false_of hb0
      rw [ite_true_of ⟨hnz, heq⟩, ite_true_of heq]
    · have hnot : ¬ (sdithByteNonzero b = true ∧ b = v) := fun h => heq h.2
      rw [ite_false_of hnot, ite_false_of heq]
  rw [hcongr]
  exact countRange_eq_point 256 v hv2

#print axioms sdith_nonzero_byte_rejection_independent

-- =============================================================================
-- 10. MAYO and UOV linear-system rank-retry message independence
--     (sign/exp/mayo/math.go and sign/exp/uov/field.go)
-- =============================================================================

-- Augmented linear system [A | rhs] operated on in-place by masked Gaussian elimination.
abbrev AugMatrix (Mat Vec : Type) := Mat × Vec

-- A masked elimination step acts on the full augmented matrix [A | rhs].
structure AugElimStep (Mat Vec : Type) where
  hasPivot : AugMatrix Mat Vec → Bool
  applyStep : AugMatrix Mat Vec → AugMatrix Mat Vec

-- Explicit column-locality invariant: pivot detection (hPivotCols) and coefficient-submatrix
-- update (hCoeffCols) read only the coefficient columns A (columns 0 .. cols - 1), so the
-- augmented RHS column never influences pivot rank or coefficient updates.
def ColLocalStep {Mat Vec : Type} (step : AugElimStep Mat Vec) : Prop :=
  (∀ (A : Mat) (rhs1 rhs2 : Vec), step.hasPivot (A, rhs1) = step.hasPivot (A, rhs2)) ∧
  (∀ (A : Mat) (rhs1 rhs2 : Vec), (step.applyStep (A, rhs1)).1 = (step.applyStep (A, rhs2)).1)

def AllColLocal {Mat Vec : Type} : List (AugElimStep Mat Vec) → Prop
  | [] => True
  | step :: rest => ColLocalStep step ∧ AllColLocal rest

def runAugElim {Mat Vec : Type} :
    List (AugElimStep Mat Vec) → AugMatrix Mat Vec → Nat × AugMatrix Mat Vec
  | [], st => (0, st)
  | step :: rest, st =>
    let piv := step.hasPivot st
    let nextSt := step.applyStep st
    let res := runAugElim rest nextSt
    (boolToNat piv + res.1, res.2)

def augElimFullRank {Mat Vec : Type} (steps : List (AugElimStep Mat Vec)) (m : Nat)
    (A : Mat) (rhs : Vec) : Bool :=
  if (runAugElim steps (A, rhs)).1 = m then true else false

private theorem runAugElim_rhs_independent {Mat Vec : Type} :
    ∀ (steps : List (AugElimStep Mat Vec)), AllColLocal steps →
      ∀ (A : Mat) (rhs1 rhs2 : Vec),
        (runAugElim steps (A, rhs1)).1 = (runAugElim steps (A, rhs2)).1 ∧
        (runAugElim steps (A, rhs1)).2.1 = (runAugElim steps (A, rhs2)).2.1
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | step :: rest, hLoc, A, rhs1, rhs2 => by
    have hPivotCols : step.hasPivot (A, rhs1) = step.hasPivot (A, rhs2) := hLoc.1.1 A rhs1 rhs2
    have hCoeffCols : (step.applyStep (A, rhs1)).1 = (step.applyStep (A, rhs2)).1 :=
      hLoc.1.2 A rhs1 rhs2
    cases hs1 : step.applyStep (A, rhs1) with
    | mk A1 r1 =>
      cases hs2 : step.applyStep (A, rhs2) with
      | mk A2 r2 =>
        rw [hs1, hs2] at hCoeffCols
        have hAeq : A1 = A2 := hCoeffCols
        subst hAeq
        have ih := runAugElim_rhs_independent rest hLoc.2 A1 r1 r2
        constructor
        · simp only [runAugElim, hPivotCols, hs1, hs2, ih.1]
        · simp only [runAugElim, hs1, hs2, ih.2]

-- Concrete augmented-row model matching aug[r * (cols + 1) + c] in mayo/math.go and uov/field.go:
-- columns c < cols store A[r, c] and column c = cols stores rhs[r].
def augRowRead (cols : Nat) (st : AugMatrix (Nat → Nat → Nat) (Nat → Nat)) (r c : Nat) : Nat :=
  if c < cols then st.1 r c else st.2 r

private theorem augRowRead_coeff_col (cols : Nat) (A : Nat → Nat → Nat) (rhs1 rhs2 : Nat → Nat)
    (r c : Nat) (hc : c < cols) :
    augRowRead cols (A, rhs1) r c = augRowRead cols (A, rhs2) r c := by
  simp only [augRowRead, ite_true_of hc]

-- For any fixed secret key sk, vinegar v, and column-local masked Gaussian elimination
-- sequence (AllColLocal steps), the full-row-rank predicate on [A(sk, v) | t - b(sk, v)]
-- and the vinegar-space acceptance count are strictly invariant across any two targets t1, t2.
-- Security-model notes:
--   1. PRF pseudorandomness assumption for vinegar derivation: MAYO and UOV derive vinegar
--      vectors as v = SHAKE256(..., target, salt, ctr). Under the standard PRF / random-oracle
--      assumption on keyed SHAKE256, fresh counter values ctr produce pseudorandom vinegars v
--      computationally indistinguishable from uniform draws independent of target.
--   2. Computational key-indistinguishability assumption: Pr_v[rank(A(sk, v)) = m] matching a
--      random m x cols matrix over GF(q) relies on standard computational UOV / MAYO security
--      (no false unconditional key-independence is claimed here).
theorem mayo_uov_rank_retry_msg_independent {SK Vinegar Mat Vec : Type}
    (A : SK → Vinegar → Mat) (b : SK → Vinegar → Vec) (subVec : Vec → Vec → Vec)
    (steps : List (AugElimStep Mat Vec)) (hLocal : AllColLocal steps) (m : Nat)
    (sk : SK) (V : List Vinegar) (v : Vinegar) (t1 t2 : Vec) :
    (∀ (cols r c : Nat) (M : Nat → Nat → Nat) (rhs1 rhs2 : Nat → Nat),
      c < cols → augRowRead cols (M, rhs1) r c = augRowRead cols (M, rhs2) r c) ∧
    augElimFullRank steps m (A sk v) (subVec t1 (b sk v)) =
      augElimFullRank steps m (A sk v) (subVec t2 (b sk v)) ∧
    countList (fun vin => augElimFullRank steps m (A sk vin) (subVec t1 (b sk vin))) V =
      countList (fun vin => augElimFullRank steps m (A sk vin) (subVec t2 (b sk vin))) V := by
  refine ⟨fun cols r c M rhs1 rhs2 hc => augRowRead_coeff_col cols M rhs1 rhs2 r c hc, ?_, ?_⟩
  · simp only [augElimFullRank,
      (runAugElim_rhs_independent steps hLocal (A sk v) (subVec t1 (b sk v)) (subVec t2 (b sk v))).1]
  · apply countList_congr
    intro vin
    simp only [augElimFullRank,
      (runAugElim_rhs_independent steps hLocal (A sk vin) (subVec t1 (b sk vin)) (subVec t2 (b sk vin))).1]

#print axioms mayo_uov_rank_retry_msg_independent

-- =============================================================================
-- 11. FN-DSA KeyGen NTT-domain invertibility check (sign/exp/internal/fndsaint/ntt.go)
-- =============================================================================

def fndsaQ : Nat := 12289

def nttAllNonzero : Nat → (Nat → Nat) → Bool
  | 0, _ => true
  | k + 1, f => if f k % fndsaQ = 0 then false else nttAllNonzero k f

private theorem nttAllNonzero_iff (f : Nat → Nat) :
    ∀ (n : Nat), nttAllNonzero n f = true ↔ ∀ i : Nat, i < n → f i % fndsaQ ≠ 0
  | 0 => by
    constructor
    · intro _ i hi
      omega
    · intro _
      rfl
  | n + 1 => by
    have ih := nttAllNonzero_iff f n
    constructor
    · intro h i hi
      simp only [nttAllNonzero] at h
      by_cases hz : f n % fndsaQ = 0
      · rw [ite_true_of hz] at h
        cases h
      · rw [ite_false_of hz] at h
        by_cases hin : i = n
        · rw [hin]
          exact hz
        · exact ih.mp h i (by omega)
    · intro h
      simp only [nttAllNonzero]
      have hnz : f n % fndsaQ ≠ 0 := h n (by omega)
      rw [ite_false_of hnz]
      exact ih.mpr (fun i hi => h i (by omega))

-- NTT-domain invertibility characterization (all i < n satisfy ntt_f[i] != 0 mod 12289,
-- with 12289 = 1 mod 2048 so x^n + 1 splits completely for n in {512, 1024}) combined with
-- exact finite-horizon weighted discard-and-resample target-distribution preservation for
-- arbitrary non-uniform discrete-Gaussian weights w on finite candidate domain D:
-- output ratios match w(f1) : w(f2) across (T + 1) independent trials, total probability
-- mass is conserved, and non-invertible candidates receive zero accepted mass.
theorem fndsa_keygen_f_invertible
    (n : Nat) (D : List (Nat → Nat)) (w : (Nat → Nat) → Nat)
    (T : Nat) (f1 f2 : Nat → Nat)
    (hf1 : ∀ i : Nat, i < n → f1 i % fndsaQ ≠ 0)
    (hf2 : ∀ i : Nat, i < n → f2 i % fndsaQ ≠ 0) :
    let valid := nttAllNonzero n
    fndsaQ % 2048 = 1 ∧
    (∀ f : Nat → Nat, valid f = true ↔ ∀ i : Nat, i < n → f i % fndsaQ ≠ 0) ∧
    validWeight w valid D + rejectWeight w valid D = sumWeight w D ∧
    resampleMassAt D w valid T f1 =
      w f1 * acceptWithin (sumWeight w D) (validWeight w valid D) T ∧
    validWeight w valid D * acceptWithin (sumWeight w D) (validWeight w valid D) T +
      (rejectWeight w valid D) ^ (T + 1) = (sumWeight w D) ^ (T + 1) ∧
    resampleMassAt D w valid T f1 * w f2 = resampleMassAt D w valid T f2 * w f1 ∧
    (∀ f : Nat → Nat, (∃ i : Nat, i < n ∧ f i % fndsaQ = 0) → resampleMassAt D w valid T f = 0) := by
  have hv1 : nttAllNonzero n f1 = true := (nttAllNonzero_iff f1 n).mpr hf1
  have hv2 : nttAllNonzero n f2 = true := (nttAllNonzero_iff f2 n).mpr hf2
  have hbase := discard_resample_preserves_target_dist D w (nttAllNonzero n) T f1 f2 hv1 hv2
  refine ⟨by decide, fun f => nttAllNonzero_iff f n,
    hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, ?_⟩
  intro f hex
  cases hex with
  | intro i hi =>
    have hnot : nttAllNonzero n f ≠ true := by
      intro ht
      have hall := (nttAllNonzero_iff f n).mp ht
      exact hall i hi.1 hi.2
    have hfalse : nttAllNonzero n f = false := by
      cases h : nttAllNonzero n f
      · rfl
      · exact absurd h hnot
    exact hbase.2.2.2.2.2 f hfalse

#print axioms fndsa_keygen_f_invertible

end Spec.ProbabilisticCT
