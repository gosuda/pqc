import Std.Tactic.BVDecide

namespace Spec.Decaf448

-- =============================================================================
-- 1. Goldilocks field prime p = 2^448 - 2^224 - 1 and single-subtraction range
-- =============================================================================

def decafP : Nat := 2 ^ 448 - 2 ^ 224 - 1

def decafOrderL : Nat :=
  0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffff7cca23e9c44edb49aed63690216cc2728dc58f552378c292ab5844f3

def decafWideSpace : Nat := 2 ^ 896

theorem decafP_pos : 0 < decafP := by
  decide

#print axioms decafP_pos

theorem decafP_mod_four : decafP % 4 = 3 := by
  decide

#print axioms decafP_mod_four

theorem decafP_odd : decafP % 2 = 1 := by
  decide

#print axioms decafP_odd

theorem decafP_single_sub_bound : decafP < 2 ^ 448 ∧ 2 ^ 448 < 2 * decafP := by
  decide

#print axioms decafP_single_sub_bound

def decafCanonicalize448 (x : Nat) : Nat :=
  if x < decafP then x else x - decafP

private theorem single_sub_mod_aux (p x : Nat) (h2p : x < 2 * p) :
    (if x < p then x else x - p) = x % p ∧ (if x < p then x else x - p) < p := by
  by_cases h : x < p
  · simp only [h, ↓reduceIte]
    exact ⟨(Nat.mod_eq_of_lt h).symm, trivial⟩
  · simp only [h, ↓reduceIte]
    have hlt : x - p < p := by omega
    have heq : x = (x - p) + p := by omega
    have hm : ((x - p) + p) % p = (x - p) % p := Nat.add_mod_right (x - p) p
    rw [← heq] at hm
    rw [hm, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, hlt⟩

theorem decafCanonicalize448_spec (x : Nat) (hx : x < 2 ^ 448) :
    decafCanonicalize448 x = x % decafP ∧ decafCanonicalize448 x < decafP := by
  have h2p : 2 ^ 448 < 2 * decafP := decafP_single_sub_bound.2
  have hlt : x < 2 * decafP := Nat.lt_trans hx h2p
  exact single_sub_mod_aux decafP x hlt

#print axioms decafCanonicalize448_spec

-- =============================================================================
-- 2. RFC 9496 IS_NEGATIVE parity, negation flip, and CT_ABS canonicalization
-- =============================================================================

private def isNegGen (p x : Nat) : Bool :=
  if (x % p) % 2 = 1 then true else false

private def negModGen (p x : Nat) : Nat :=
  if x % p = 0 then 0 else p - x % p

private def ctAbsGen (p x : Nat) : Nat :=
  if (x % p) % 2 = 1 then negModGen p x else x % p

def decafIsNegative (x : Nat) : Bool :=
  isNegGen decafP x

def decafNegModP (x : Nat) : Nat :=
  negModGen decafP x

def decafCTAbs (x : Nat) : Nat :=
  ctAbsGen decafP x

def decafCanonical (x : Nat) : Prop :=
  x < decafP

def decafNonNegative (x : Nat) : Prop :=
  decafCanonical x ∧ x % 2 = 0

private theorem negModGen_lt (p x : Nat) (hp : 0 < p) :
    negModGen p x < p := by
  unfold negModGen
  by_cases h0 : x % p = 0
  · simp only [h0, ↓reduceIte]
    exact hp
  · have hlt : x % p < p := Nat.mod_lt x hp
    simp only [h0, ↓reduceIte]
    omega

theorem decafNegModP_lt_p (x : Nat) : decafNegModP x < decafP :=
  negModGen_lt decafP x decafP_pos

#print axioms decafNegModP_lt_p

private theorem negModGen_parity_flip (p x : Nat) (hp : 0 < p) (hodd : p % 2 = 1)
    (hnz : x % p ≠ 0) :
    (negModGen p x % p) % 2 = 1 - (x % p) % 2 := by
  have hlt : x % p < p := Nat.mod_lt x hp
  have hneg : negModGen p x = p - x % p := by
    unfold negModGen
    simp only [hnz, ↓reduceIte]
  have hnlt : p - x % p < p := by omega
  rw [hneg, Nat.mod_eq_of_lt hnlt]
  omega

theorem decafNegModP_parity_flip (x : Nat) (hnz : x % decafP ≠ 0) :
    (decafNegModP x % decafP) % 2 = 1 - (x % decafP) % 2 :=
  negModGen_parity_flip decafP x decafP_pos decafP_odd hnz

#print axioms decafNegModP_parity_flip

private theorem ctAbsGen_canonical_nonneg (p x : Nat) (hp : 0 < p) (hodd : p % 2 = 1) :
    ctAbsGen p x < p ∧ ctAbsGen p x % 2 = 0 := by
  have hlt : x % p < p := Nat.mod_lt x hp
  unfold ctAbsGen
  by_cases hpar : (x % p) % 2 = 1
  · have hnz : x % p ≠ 0 := by omega
    have hneg : negModGen p x = p - x % p := by
      unfold negModGen
      simp only [hnz, ↓reduceIte]
    simp only [hpar, ↓reduceIte, hneg]
    omega
  · simp only [hpar, ↓reduceIte]
    omega

theorem decafCTAbs_nonNegative (x : Nat) : decafNonNegative (decafCTAbs x) :=
  ctAbsGen_canonical_nonneg decafP x decafP_pos decafP_odd

#print axioms decafCTAbs_nonNegative

theorem decafCTAbs_isNegative_false (x : Nat) :
    decafIsNegative (decafCTAbs x) = false := by
  have h := decafCTAbs_nonNegative x
  have hlt : decafCTAbs x < decafP := h.1
  have hev : decafCTAbs x % 2 = 0 := h.2
  have hne1 : decafCTAbs x % 2 ≠ 1 := by omega
  unfold decafIsNegative isNegGen
  rw [Nat.mod_eq_of_lt hlt]
  simp only [hne1, ↓reduceIte]

#print axioms decafCTAbs_isNegative_false

private theorem ctAbsGen_neg_invariant (p x : Nat) (hp : 0 < p) (hodd : p % 2 = 1) :
    ctAbsGen p (negModGen p x) = ctAbsGen p x := by
  have hlt : x % p < p := Nat.mod_lt x hp
  by_cases h0 : x % p = 0
  · have hneg0 : negModGen p x = 0 := by
      unfold negModGen
      simp only [h0, ↓reduceIte]
    rw [hneg0]
    unfold ctAbsGen
    simp only [Nat.zero_mod, h0, Nat.zero_ne_one, ↓reduceIte]
  · have hneg : negModGen p x = p - x % p := by
      unfold negModGen
      simp only [h0, ↓reduceIte]
    have hnlt : p - x % p < p := by omega
    have hmod : (p - x % p) % p = p - x % p := Nat.mod_eq_of_lt hnlt
    have hnz2 : p - x % p ≠ 0 := by omega
    have hinv : negModGen p (p - x % p) = x % p := by
      unfold negModGen
      rw [hmod]
      simp only [hnz2, ↓reduceIte]
      omega
    rw [hneg]
    unfold ctAbsGen
    by_cases hpar : (x % p) % 2 = 1
    · have hpar2 : ((p - x % p) % p) % 2 ≠ 1 := by
        rw [hmod]
        omega
      simp only [hpar, hpar2, ↓reduceIte]
      rw [hmod, hneg]
    · have hpar2 : ((p - x % p) % p) % 2 = 1 := by
        rw [hmod]
        omega
      simp only [hpar, hpar2, ↓reduceIte]
      rw [hinv]

theorem decafCTAbs_neg_invariant (x : Nat) :
    decafCTAbs (decafNegModP x) = decafCTAbs x :=
  ctAbsGen_neg_invariant decafP x decafP_pos decafP_odd

#print axioms decafCTAbs_neg_invariant

-- =============================================================================
-- 3. Constant-time decode acceptance gate (matching curve/decaf448.decafDecodeCheck)
-- =============================================================================

def decafDecodeGate (canon isNeg wasSquare isZero rejectId : BitVec 8) : BitVec 8 :=
  let nonZeroOK := BitVec.ofNat 8 1 ^^^ (isZero &&& (rejectId &&& BitVec.ofNat 8 1))
  (canon &&& BitVec.ofNat 8 1) &&& (BitVec.ofNat 8 1 ^^^ (isNeg &&& BitVec.ofNat 8 1)) &&&
    (wasSquare &&& BitVec.ofNat 8 1) &&& nonZeroOK

theorem decafDecodeGate_spec (canon isNeg wasSquare isZero rejectId : BitVec 8)
    (hc : BitVec.ule canon (BitVec.ofNat 8 1) = true)
    (hn : BitVec.ule isNeg (BitVec.ofNat 8 1) = true)
    (hw : BitVec.ule wasSquare (BitVec.ofNat 8 1) = true)
    (hz : BitVec.ule isZero (BitVec.ofNat 8 1) = true)
    (hr : BitVec.ule rejectId (BitVec.ofNat 8 1) = true) :
    decafDecodeGate canon isNeg wasSquare isZero rejectId =
      if canon == BitVec.ofNat 8 1 && isNeg == BitVec.ofNat 8 0 &&
         wasSquare == BitVec.ofNat 8 1 &&
         !(isZero == BitVec.ofNat 8 1 && rejectId == BitVec.ofNat 8 1) then
        BitVec.ofNat 8 1
      else
        BitVec.ofNat 8 0 := by
  simp only [decafDecodeGate]
  bv_decide

#print axioms decafDecodeGate_spec

-- =============================================================================
-- 4. Canonical encoding uniqueness and non-identity rejection
-- =============================================================================

def decafDecodeValidNonIdentity (s : Nat) : Prop :=
  decafNonNegative s ∧ s ≠ 0

theorem decafEncode_identity_zero :
    decafCTAbs 0 = 0 ∧ decafIsNegative 0 = false := by
  decide

#print axioms decafEncode_identity_zero

theorem decafEncode_unique (s1 s2 : Nat)
    (h1 : decafNonNegative s1) (h2 : decafNonNegative s2)
    (hmod : s1 % decafP = s2 % decafP) : s1 = s2 := by
  rw [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hmod
  exact hmod

#print axioms decafEncode_unique

theorem decafDecode_rejects_identity :
    ¬ decafDecodeValidNonIdentity 0 := by
  intro h
  exact h.2 rfl

#print axioms decafDecode_rejects_identity

theorem decafDecode_rejects_nonCanonical (s : Nat) (hge : decafP ≤ s) :
    ¬ decafDecodeValidNonIdentity s := by
  intro h
  have hlt : s < decafP := h.1.1
  omega

#print axioms decafDecode_rejects_nonCanonical

theorem decafDecode_rejects_negative (s : Nat) (hodd : s % 2 = 1) :
    ¬ decafDecodeValidNonIdentity s := by
  intro h
  have hev : s % 2 = 0 := h.1.2
  omega

#print axioms decafDecode_rejects_negative

theorem decafDecode_nonIdentity_valid_nonzero (s : Nat)
    (h : decafDecodeValidNonIdentity s) :
    0 < s ∧ s < decafP ∧ decafIsNegative s = false := by
  have hlt : s < decafP := h.1.1
  have hev : s % 2 = 0 := h.1.2
  have hne : s ≠ 0 := h.2
  refine ⟨by omega, hlt, ?_⟩
  unfold decafIsNegative isNegGen
  rw [Nat.mod_eq_of_lt hlt]
  have hne1 : s % 2 ≠ 1 := by omega
  simp only [hne1, ↓reduceIte]

#print axioms decafDecode_nonIdentity_valid_nonzero

-- =============================================================================
-- 5. Wide 112-byte scalar reduction headroom and statistical bias (< 2^-449)
-- =============================================================================

theorem decafOrderL_bounds :
    0 < decafOrderL ∧ 2 ^ 445 < decafOrderL ∧ decafOrderL < 2 ^ 446 := by
  decide

#print axioms decafOrderL_bounds

theorem decafWide112_headroom :
    decafWideSpace / decafOrderL > 2 ^ 449 ∧ 2 ^ 450 ≤ decafWideSpace / decafOrderL := by
  have hLpos : 0 < decafOrderL := decafOrderL_bounds.1
  have hLlt : decafOrderL < 2 ^ 446 := decafOrderL_bounds.2.2
  have hdm : decafOrderL * (decafWideSpace / decafOrderL) + decafWideSpace % decafOrderL = decafWideSpace :=
    Nat.div_add_mod decafWideSpace decafOrderL
  have hmod : decafWideSpace % decafOrderL < decafOrderL := Nat.mod_lt decafWideSpace hLpos
  have hge : 2 ^ 450 ≤ decafWideSpace / decafOrderL := by
    match Nat.lt_or_ge (decafWideSpace / decafOrderL) (2 ^ 450) with
    | Or.inr h => exact h
    | Or.inl hlt =>
      have hq : decafWideSpace / decafOrderL + 1 ≤ 2 ^ 450 := Nat.succ_le_of_lt hlt
      have hstep1 : decafOrderL * (decafWideSpace / decafOrderL) + decafOrderL =
          decafOrderL * (decafWideSpace / decafOrderL + 1) := (Nat.mul_succ decafOrderL _).symm
      have hstep2 : decafOrderL * (decafWideSpace / decafOrderL + 1) ≤ decafOrderL * 2 ^ 450 :=
        Nat.mul_le_mul_left decafOrderL hq
      have hstep3 : decafOrderL * 2 ^ 450 ≤ 2 ^ 446 * 2 ^ 450 :=
        Nat.mul_le_mul_right (2 ^ 450) (Nat.le_of_lt hLlt)
      have hpow : 2 ^ 446 * 2 ^ 450 = decafWideSpace := (Nat.pow_add 2 446 450).symm
      have hlt1 : decafOrderL * (decafWideSpace / decafOrderL) + decafWideSpace % decafOrderL <
          decafOrderL * (decafWideSpace / decafOrderL) + decafOrderL :=
        Nat.add_lt_add_left hmod _
      rw [hdm, hstep1] at hlt1
      have hle1 : decafOrderL * (decafWideSpace / decafOrderL + 1) ≤ decafWideSpace := by
        rw [← hpow]
        exact Nat.le_trans hstep2 hstep3
      exact absurd (Nat.lt_of_lt_of_le hlt1 hle1) (Nat.lt_irrefl _)
  have hpow450 : 2 ^ 450 = 2 ^ 449 * 2 := Nat.pow_succ 2 449
  have hpos449 : 0 < 2 ^ 449 := Nat.pow_pos (by decide)
  have hlt449 : 2 ^ 449 < 2 ^ 450 := by
    have h : 2 ^ 449 + 0 < 2 ^ 449 + 2 ^ 449 := Nat.add_lt_add_left hpos449 (2 ^ 449)
    rw [hpow450, Nat.mul_two]
    exact h
  exact ⟨Nat.lt_of_lt_of_le hlt449 hge, hge⟩

#print axioms decafWide112_headroom

private theorem sq_ge_four_prod (a d : Nat) :
    4 * (a * (a + d)) ≤ (2 * a + d) * (2 * a + d) := by
  have h1 : (2 * a + d) * (2 * a + d) =
      2 * a * (2 * a) + (2 * a * d + d * (2 * a)) + d * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h2 : 2 * a * (2 * a) = 4 * (a * a) := by
    have ha : 2 * a * (2 * a) = (2 * 2) * (a * a) := by ac_rfl
    rw [ha]
  have h3 : 2 * a * d + d * (2 * a) = 4 * (a * d) := by
    have hc : d * (2 * a) = 2 * (a * d) := by ac_rfl
    have hb : 2 * a * d = 2 * (a * d) := by ac_rfl
    rw [hb, hc]
    omega
  have h4 : 4 * (a * (a + d)) = 4 * (a * a) + 4 * (a * d) := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [h1, h2, h3, h4]
  omega

theorem decafUniformModBias_general (L r : Nat) (hr : r ≤ L) :
    4 * (r * (L - r)) ≤ L * L := by
  by_cases h : 2 * r ≤ L
  · have hL : L = 2 * r + (L - 2 * r) := by omega
    have hsub : L - r = r + (L - 2 * r) := by omega
    have hsq := sq_ge_four_prod r (L - 2 * r)
    rw [← hL, ← hsub] at hsq
    exact hsq
  · have hL : L = 2 * (L - r) + (2 * r - L) := by omega
    have hrEq : r = (L - r) + (2 * r - L) := by omega
    have hsq := sq_ge_four_prod (L - r) (2 * r - L)
    rw [← hL, ← hrEq, Nat.mul_comm (L - r) r] at hsq
    exact hsq

#print axioms decafUniformModBias_general

-- Total variation distance TV(U mod L, Uniform(Z_L)) = r*(L - r)/(L*2^896) < 2^-451 < 2^-449.
theorem decafWide112_bias_lt_neg449 :
    2 ^ 449 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL)) <
      decafOrderL * decafWideSpace ∧
    2 ^ 451 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL)) <
      decafOrderL * decafWideSpace := by
  have hLpos : 0 < decafOrderL := decafOrderL_bounds.1
  have hLlt : decafOrderL < 2 ^ 446 := decafOrderL_bounds.2.2
  have hrle : decafWideSpace % decafOrderL ≤ decafOrderL :=
    Nat.le_of_lt (Nat.mod_lt decafWideSpace hLpos)
  have hbias : 4 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL)) ≤
      decafOrderL * decafOrderL :=
    decafUniformModBias_general decafOrderL (decafWideSpace % decafOrderL) hrle
  have h1 : 2 ^ 449 * (4 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL))) ≤
      2 ^ 449 * (decafOrderL * decafOrderL) :=
    Nat.mul_le_mul_left (2 ^ 449) hbias
  have h451 : 2 ^ 451 = 2 ^ 449 * 4 := by
    rw [show (451 : Nat) = 449 + 2 from rfl, Nat.pow_add]
  have hLHS : 2 ^ 451 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL)) =
      2 ^ 449 * (4 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL))) := by
    rw [h451, Nat.mul_assoc]
  have h2 : 2 ^ 449 * decafOrderL ≤ 2 ^ 449 * 2 ^ 446 :=
    Nat.mul_le_mul_left (2 ^ 449) (Nat.le_of_lt hLlt)
  have h895 : 2 ^ 449 * 2 ^ 446 = 2 ^ 895 := (Nat.pow_add 2 449 446).symm
  have h3 : 2 ^ 449 * decafOrderL ≤ 2 ^ 895 := by
    rw [← h895]
    exact h2
  have h4 : decafOrderL * (2 ^ 449 * decafOrderL) ≤ decafOrderL * 2 ^ 895 :=
    Nat.mul_le_mul_left decafOrderL h3
  have h5 : 2 ^ 449 * (decafOrderL * decafOrderL) = decafOrderL * (2 ^ 449 * decafOrderL) := by
    ac_rfl
  have h6 : 2 ^ 451 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL)) ≤
      decafOrderL * 2 ^ 895 := by
    rw [hLHS]
    exact Nat.le_trans h1 (by rw [h5]; exact h4)
  have h896 : decafWideSpace = 2 ^ 895 * 2 := by
    unfold decafWideSpace
    exact Nat.pow_succ 2 895
  have hdouble : decafOrderL * decafWideSpace = decafOrderL * 2 ^ 895 * 2 := by
    rw [h896, ← Nat.mul_assoc]
  have h895pos : 0 < 2 ^ 895 := Nat.pow_pos (by decide)
  have hL895 : 1 * 2 ^ 895 ≤ decafOrderL * 2 ^ 895 :=
    Nat.mul_le_mul_right (2 ^ 895) hLpos
  have hL895pos : 0 < decafOrderL * 2 ^ 895 := by
    rw [Nat.one_mul] at hL895
    exact Nat.lt_of_lt_of_le h895pos hL895
  have hltDouble : decafOrderL * 2 ^ 895 < decafOrderL * decafWideSpace := by
    have h := Nat.add_lt_add_left hL895pos (decafOrderL * 2 ^ 895)
    rw [hdouble, Nat.mul_two]
    exact h
  have h451lt : 2 ^ 451 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL)) <
      decafOrderL * decafWideSpace :=
    Nat.lt_of_le_of_lt h6 hltDouble
  have hlePow : 2 ^ 449 ≤ 2 ^ 451 := by
    rw [h451]
    have h : 2 ^ 449 * 1 ≤ 2 ^ 449 * 4 := Nat.mul_le_mul_left (2 ^ 449) (by decide)
    rw [Nat.mul_one] at h
    exact h
  have hleProd : 2 ^ 449 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL)) ≤
      2 ^ 451 * ((decafWideSpace % decafOrderL) * (decafOrderL - decafWideSpace % decafOrderL)) :=
    Nat.mul_le_mul_right _ hlePow
  exact ⟨Nat.lt_of_le_of_lt hleProd h451lt, h451lt⟩

#print axioms decafWide112_bias_lt_neg449

-- =============================================================================
-- 6. Deterministic CPace fixed-generator DH degeneration on G_0(sid) (psk = 0^32)
-- =============================================================================

structure PrimeOrderGroup (G : Type) where
  order : Nat
  smul : Nat → G → G
  smul_assoc : ∀ (a b : Nat) (P : G), smul a (smul b P) = smul (a * b) P
  smul_mod : ∀ (a : Nat) (P : G), smul (a % order) P = smul a P

def cpaceNoPSKGenerator {G ByteSeq : Type}
    (deriveGen : ByteSeq → ByteSeq → ByteSeq → G)
    (pskZero ci sid : ByteSeq) : G :=
  deriveGen pskZero ci sid

theorem cpace_nopsk_generator_deterministic {G ByteSeq : Type}
    (deriveGen : ByteSeq → ByteSeq → ByteSeq → G)
    (pskI pskR ciI ciR sidI sidR : ByteSeq)
    (hPsk : pskI = pskR) (hCI : ciI = ciR) (hSid : sidI = sidR) :
    cpaceNoPSKGenerator deriveGen pskI ciI sidI =
      cpaceNoPSKGenerator deriveGen pskR ciR sidR := by
  unfold cpaceNoPSKGenerator
  rw [hPsk, hCI, hSid]

#print axioms cpace_nopsk_generator_deterministic

theorem cpace_nopsk_dh_degeneration {G ByteSeq : Type}
    (grp : PrimeOrderGroup G)
    (deriveGen : ByteSeq → ByteSeq → ByteSeq → G)
    (pskZero ci sid : ByteSeq) (xI xR : Nat) :
    let g0 := cpaceNoPSKGenerator deriveGen pskZero ci sid
    grp.smul xI (grp.smul xR g0) = grp.smul xR (grp.smul xI g0) := by
  dsimp only
  rw [grp.smul_assoc, grp.smul_assoc, Nat.mul_comm xI xR]

#print axioms cpace_nopsk_dh_degeneration

theorem cpace_nopsk_dh_mod_order {G ByteSeq : Type}
    (grp : PrimeOrderGroup G)
    (deriveGen : ByteSeq → ByteSeq → ByteSeq → G)
    (pskZero ci sid : ByteSeq) (xI xR : Nat) :
    let g0 := cpaceNoPSKGenerator deriveGen pskZero ci sid
    grp.smul (xI % grp.order) (grp.smul (xR % grp.order) g0) =
      grp.smul ((xI * xR) % grp.order) g0 := by
  dsimp only
  rw [grp.smul_mod, grp.smul_mod, grp.smul_assoc, grp.smul_mod]

#print axioms cpace_nopsk_dh_mod_order

def cpaceSInBytes : Nat := 136
def cpaceDSIPrefixedLen : Nat := 14

def cpaceLenZPad (prsPrefixedLen : Nat) : Nat :=
  cpaceSInBytes - 1 - cpaceDSIPrefixedLen - prsPrefixedLen

theorem cpace_zpad_block_aligned (prsPrefixedLen : Nat)
    (hFit : 1 + cpaceDSIPrefixedLen + prsPrefixedLen ≤ cpaceSInBytes) :
    cpaceLenZPad prsPrefixedLen < 128 ∧
      cpaceDSIPrefixedLen + prsPrefixedLen + (1 + cpaceLenZPad prsPrefixedLen) = cpaceSInBytes := by
  simp only [cpaceLenZPad, cpaceSInBytes, cpaceDSIPrefixedLen] at hFit ⊢
  omega

#print axioms cpace_zpad_block_aligned

theorem cpace_zpad_clamps_zero (prsPrefixedLen : Nat)
    (hOver : cpaceSInBytes ≤ 1 + cpaceDSIPrefixedLen + prsPrefixedLen) :
    cpaceLenZPad prsPrefixedLen = 0 := by
  simp only [cpaceLenZPad, cpaceSInBytes, cpaceDSIPrefixedLen] at hOver ⊢
  omega

#print axioms cpace_zpad_clamps_zero

end Spec.Decaf448
