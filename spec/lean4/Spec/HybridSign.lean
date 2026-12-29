namespace Spec.HybridSign

-- =============================================================================
-- 0. Prefix-Free List Helpers
-- =============================================================================

private theorem list_append_eq_of_length_eq {α : Type} :
    ∀ (a b r1 r2 : List α), a.length = b.length → a ++ r1 = b ++ r2 → a = b ∧ r1 = r2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hlen, _ => by cases hlen
  | _ :: _, [], _, _, hlen, _ => by cases hlen
  | x :: xs, y :: ys, r1, r2, hlen, h => by
    have hcons : x :: (xs ++ r1) = y :: (ys ++ r2) := h
    injection hcons with hxy htail
    have hlen' : xs.length = ys.length := by
      have hl : xs.length + 1 = ys.length + 1 := hlen
      omega
    have ih := list_append_eq_of_length_eq xs ys r1 r2 hlen' htail
    exact ⟨by rw [hxy, ih.1], ih.2⟩

private theorem list_append_assoc {α : Type} :
    ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: xs, b, c => by
    show x :: ((xs ++ b) ++ c) = x :: (xs ++ (b ++ c))
    rw [list_append_assoc xs b c]

-- =============================================================================
-- 1. RFC 10073 LAMPS Composite ML-DSA + EdDSA Signature Parameters
-- =============================================================================

inductive CompositeSignSuite where
  | mldsa65Ed25519
  | mldsa87Ed448
  deriving Repr, BEq, DecidableEq

structure CompositeSignParams where
  rootSeedSize : Nat
  pqSeedSize : Nat
  edSeedSize : Nat
  expandedSeedSize : Nat
  pqPKSize : Nat
  edPKSize : Nat
  pkSize : Nat
  pqSigSize : Nat
  edSigSize : Nat
  sigSize : Nat
  prefixLen : Nat
  labelLen : Nat
  maxCtxLen : Nat
  preHashSize : Nat
  mPrimeHeaderLen : Nat
  mPrimeMinLen : Nat
  mPrimeMaxLen : Nat
  deriving Repr, BEq, DecidableEq

def compositeParams : CompositeSignSuite → CompositeSignParams
  | .mldsa65Ed25519 =>
      { rootSeedSize := 32, pqSeedSize := 32, edSeedSize := 32, expandedSeedSize := 64,
        pqPKSize := 1952, edPKSize := 32, pkSize := 1984,
        pqSigSize := 3309, edSigSize := 64, sigSize := 3373,
        prefixLen := 32, labelLen := 30, maxCtxLen := 255, preHashSize := 64,
        mPrimeHeaderLen := 63, mPrimeMinLen := 127, mPrimeMaxLen := 382 }
  | .mldsa87Ed448 =>
      { rootSeedSize := 32, pqSeedSize := 32, edSeedSize := 57, expandedSeedSize := 89,
        pqPKSize := 2592, edPKSize := 57, pkSize := 2649,
        pqSigSize := 4627, edSigSize := 114, sigSize := 4741,
        prefixLen := 32, labelLen := 30, maxCtxLen := 255, preHashSize := 64,
        mPrimeHeaderLen := 63, mPrimeMinLen := 127, mPrimeMaxLen := 382 }

theorem composite_dim_invariants (suite : CompositeSignSuite) :
    let p := compositeParams suite
    p.expandedSeedSize = p.pqSeedSize + p.edSeedSize ∧
      p.pkSize = p.pqPKSize + p.edPKSize ∧
      p.sigSize = p.pqSigSize + p.edSigSize ∧
      p.mPrimeHeaderLen = p.prefixLen + p.labelLen + 1 ∧
      p.mPrimeMinLen = p.mPrimeHeaderLen + p.preHashSize ∧
      p.mPrimeMaxLen = p.mPrimeHeaderLen + p.maxCtxLen + p.preHashSize := by
  cases suite <;> decide

#print axioms Spec.HybridSign.composite_dim_invariants

theorem composite_suites_distinct_wire_sizes :
    let p25519 := compositeParams .mldsa65Ed25519
    let p448 := compositeParams .mldsa87Ed448
    p25519.pkSize ≠ p448.pkSize ∧
      p25519.sigSize ≠ p448.sigSize ∧
      p25519.expandedSeedSize ≠ p448.expandedSeedSize := by
  decide

#print axioms Spec.HybridSign.composite_suites_distinct_wire_sizes

-- =============================================================================
-- 2. RFC 10073 Domain-Separated M' Framing: Prefix || Label || len(ctx) || ctx || PH(M)
-- =============================================================================

-- Big-endian 2-byte length prefix for the 30-byte domain label (0x00, 0x1e).
def compositeLabelLenBE : List Nat := [0, 30]

def buildCompositeMPrime (prefixBytes labelBytes ctxBytes digestBytes : List Nat) : List Nat :=
  prefixBytes ++ labelBytes ++ [ctxBytes.length] ++ ctxBytes ++ digestBytes

theorem buildCompositeMPrime_length_bounds (suite : CompositeSignSuite)
    (prefixBytes labelBytes ctxBytes digestBytes : List Nat)
    (hPre : prefixBytes.length = (compositeParams suite).prefixLen)
    (hLbl : labelBytes.length = (compositeParams suite).labelLen)
    (hCtx : ctxBytes.length ≤ (compositeParams suite).maxCtxLen)
    (hDig : digestBytes.length = (compositeParams suite).preHashSize) :
    let m' := buildCompositeMPrime prefixBytes labelBytes ctxBytes digestBytes
    let p := compositeParams suite
    m'.length = p.mPrimeHeaderLen + ctxBytes.length + p.preHashSize ∧
      p.mPrimeMinLen ≤ m'.length ∧
      m'.length ≤ p.mPrimeMaxLen := by
  cases suite <;> (
    unfold buildCompositeMPrime
    simp only [compositeParams, List.length_append, List.length_cons, List.length_nil] at hPre hLbl hCtx hDig ⊢
    omega)

#print axioms Spec.HybridSign.buildCompositeMPrime_length_bounds

-- Exact injectivity of RFC 10073 M' framing: distinct (prefix, label, ctx, digest) tuples
-- never produce the same M' byte string.
theorem buildCompositeMPrime_injective
    (pre1 lbl1 ctx1 dig1 pre2 lbl2 ctx2 dig2 : List Nat)
    (hPre1 : pre1.length = 32) (hPre2 : pre2.length = 32)
    (hLbl1 : lbl1.length = 30) (hLbl2 : lbl2.length = 30)
    (heq : buildCompositeMPrime pre1 lbl1 ctx1 dig1 =
           buildCompositeMPrime pre2 lbl2 ctx2 dig2) :
    pre1 = pre2 ∧ lbl1 = lbl2 ∧ ctx1 = ctx2 ∧ dig1 = dig2 := by
  unfold buildCompositeMPrime at heq
  rw [list_append_assoc, list_append_assoc, list_append_assoc,
      list_append_assoc, list_append_assoc, list_append_assoc] at heq
  have p1 := list_append_eq_of_length_eq pre1 pre2 _ _ (by omega) heq
  have p2 := list_append_eq_of_length_eq lbl1 lbl2 _ _ (by omega) p1.2
  have hcons : ctx1.length :: (ctx1 ++ dig1) = ctx2.length :: (ctx2 ++ dig2) := p2.2
  injection hcons with hCtxLen htail
  have p3 := list_append_eq_of_length_eq ctx1 ctx2 dig1 dig2 hCtxLen htail
  exact ⟨p1.1, p2.1, p3.1, p3.2⟩

#print axioms Spec.HybridSign.buildCompositeMPrime_injective

-- =============================================================================
-- 3. Seed Split, Public Key / Signature Packing, and Option Validation
-- =============================================================================

def validCompositeOption (ctxLen : Int) (externalMu : Bool) (preHashID hashID : Nat) : Bool :=
  decide (0 ≤ ctxLen) && decide (ctxLen ≤ 255) && !externalMu && (preHashID == 0) && (hashID == 0)

def validCompositeSeedLens (suite : CompositeSignSuite) (pqSeedLen edSeedLen rootSeedLen : Nat) : Bool × Bool :=
  let p := compositeParams suite
  if pqSeedLen != p.pqSeedSize || edSeedLen != p.edSeedSize then
    (false, false)
  else
    (true, rootSeedLen == p.rootSeedSize)

theorem compositeSeedSplit_roundtrip (suite : CompositeSignSuite) (expanded : List Nat)
    (hLen : expanded.length = (compositeParams suite).expandedSeedSize) :
    let p := compositeParams suite
    let pqSeed := expanded.take p.pqSeedSize
    let edSeed := expanded.drop p.pqSeedSize
    pqSeed.length = p.pqSeedSize ∧
      edSeed.length = p.edSeedSize ∧
      pqSeed ++ edSeed = expanded := by
  cases suite <;> (
    simp only [compositeParams, List.length_take, List.length_drop, List.take_append_drop] at hLen ⊢
    rw [hLen]
    exact ⟨by decide, by decide, trivial⟩)

#print axioms Spec.HybridSign.compositeSeedSplit_roundtrip

theorem compositePackPK_split_roundtrip (suite : CompositeSignSuite) (pqPK edPK : List Nat)
    (hpq : pqPK.length = (compositeParams suite).pqPKSize)
    (hed : edPK.length = (compositeParams suite).edPKSize) :
    let p := compositeParams suite
    let packed := pqPK ++ edPK
    packed.length = p.pkSize ∧
      packed.take p.pqPKSize = pqPK ∧
      packed.drop p.pqPKSize = edPK := by
  cases suite <;> (
    simp only [compositeParams] at hpq hed ⊢
    refine ⟨by simp [List.length_append, hpq, hed], ?_, ?_⟩
    · rw [← hpq, List.take_left]
    · rw [← hpq, List.drop_left])

#print axioms Spec.HybridSign.compositePackPK_split_roundtrip

theorem compositePackSig_split_roundtrip (suite : CompositeSignSuite) (pqSig edSig : List Nat)
    (hpq : pqSig.length = (compositeParams suite).pqSigSize)
    (hed : edSig.length = (compositeParams suite).edSigSize) :
    let p := compositeParams suite
    let packed := pqSig ++ edSig
    packed.length = p.sigSize ∧
      packed.take p.pqSigSize = pqSig ∧
      packed.drop p.pqSigSize = edSig := by
  cases suite <;> (
    simp only [compositeParams] at hpq hed ⊢
    refine ⟨by simp [List.length_append, hpq, hed], ?_, ?_⟩
    · rw [← hpq, List.take_left]
    · rw [← hpq, List.drop_left])

#print axioms Spec.HybridSign.compositePackSig_split_roundtrip

theorem validCompositeOption_rejects_externalMu_and_prehash
    (ctxLen : Int) (externalMu : Bool) (preHashID hashID : Nat)
    (h : validCompositeOption ctxLen externalMu preHashID hashID = true) :
    0 ≤ ctxLen ∧ ctxLen ≤ 255 ∧ externalMu = false ∧ preHashID = 0 ∧ hashID = 0 := by
  unfold validCompositeOption at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

#print axioms Spec.HybridSign.validCompositeOption_rejects_externalMu_and_prehash

end Spec.HybridSign
