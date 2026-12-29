namespace Spec.HybridKEM

-- =============================================================================
-- 0. Prefix-Free Concatenation Helper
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
-- 1. X-Wing Hybrid KEM (ML-KEM-768 + X25519, draft-connolly-cfrg-xwing-kem)
-- =============================================================================

-- ASCII label "\./ /^\": 0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c
def xwingLabel : List Nat := [92, 46, 47, 47, 94, 92]

def xwingPQPKSize : Nat := 1184
def xwingPQCTSize : Nat := 1088
def xwingX25519Size : Nat := 32
def xwingPKSize : Nat := xwingPQPKSize + xwingX25519Size
def xwingCTSize : Nat := xwingPQCTSize + xwingX25519Size
def xwingSSSize : Nat := 32
def xwingSeedSize : Nat := 32
def xwingPQSeedSize : Nat := 64
def xwingExpandedSeedSize : Nat := xwingPQSeedSize + xwingX25519Size
def xwingEncapSeedSize : Nat := 64
def xwingCombinerInputSize : Nat := 4 * 32 + xwingLabel.length

def xwingCombinerInput (ssPQ ssX ctX pkX : List Nat) : List Nat :=
  ssPQ ++ ssX ++ ctX ++ pkX ++ xwingLabel

def xwingPackPK (pqPK xPK : List Nat) : List Nat := pqPK ++ xPK
def xwingPackCT (pqCT xCT : List Nat) : List Nat := pqCT ++ xCT

theorem xwing_wire_sizes :
    xwingPKSize = 1216 ∧
      xwingCTSize = 1120 ∧
      xwingExpandedSeedSize = 96 ∧
      xwingCombinerInputSize = 134 ∧
      xwingLabel.length = 6 := by
  decide

#print axioms Spec.HybridKEM.xwing_wire_sizes

theorem xwingCombinerInput_length (ssPQ ssX ctX pkX : List Nat)
    (h1 : ssPQ.length = 32) (h2 : ssX.length = 32)
    (h3 : ctX.length = 32) (h4 : pkX.length = 32) :
    (xwingCombinerInput ssPQ ssX ctX pkX).length = xwingCombinerInputSize := by
  unfold xwingCombinerInput xwingCombinerInputSize xwingLabel
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

#print axioms Spec.HybridKEM.xwingCombinerInput_length

theorem xwingCombinerInput_injective
    (ssPQ1 ssX1 ctX1 pkX1 ssPQ2 ssX2 ctX2 pkX2 : List Nat)
    (h1a : ssPQ1.length = 32) (h2a : ssX1.length = 32)
    (h3a : ctX1.length = 32) (h4a : pkX1.length = 32)
    (h1b : ssPQ2.length = 32) (h2b : ssX2.length = 32)
    (h3b : ctX2.length = 32) (h4b : pkX2.length = 32)
    (heq : xwingCombinerInput ssPQ1 ssX1 ctX1 pkX1 = xwingCombinerInput ssPQ2 ssX2 ctX2 pkX2) :
    ssPQ1 = ssPQ2 ∧ ssX1 = ssX2 ∧ ctX1 = ctX2 ∧ pkX1 = pkX2 := by
  unfold xwingCombinerInput at heq
  rw [list_append_assoc, list_append_assoc, list_append_assoc,
      list_append_assoc, list_append_assoc, list_append_assoc] at heq
  have p1 := list_append_eq_of_length_eq ssPQ1 ssPQ2 _ _ (by omega) heq
  have p2 := list_append_eq_of_length_eq ssX1 ssX2 _ _ (by omega) p1.2
  have p3 := list_append_eq_of_length_eq ctX1 ctX2 _ _ (by omega) p2.2
  have p4 := list_append_eq_of_length_eq pkX1 pkX2 _ _ (by omega) p3.2
  exact ⟨p1.1, p2.1, p3.1, p4.1⟩

#print axioms Spec.HybridKEM.xwingCombinerInput_injective

theorem xwingPackPK_injective (pq1 x1 pq2 x2 : List Nat)
    (hp1 : pq1.length = xwingPQPKSize) (hp2 : pq2.length = xwingPQPKSize)
    (heq : xwingPackPK pq1 x1 = xwingPackPK pq2 x2) :
    pq1 = pq2 ∧ x1 = x2 := by
  unfold xwingPackPK at heq
  exact list_append_eq_of_length_eq pq1 pq2 x1 x2 (by omega) heq

#print axioms Spec.HybridKEM.xwingPackPK_injective

theorem xwingPackCT_injective (pq1 x1 pq2 x2 : List Nat)
    (hp1 : pq1.length = xwingPQCTSize) (hp2 : pq2.length = xwingPQCTSize)
    (heq : xwingPackCT pq1 x1 = xwingPackCT pq2 x2) :
    pq1 = pq2 ∧ x1 = x2 := by
  unfold xwingPackCT at heq
  exact list_append_eq_of_length_eq pq1 pq2 x1 x2 (by omega) heq

#print axioms Spec.HybridKEM.xwingPackCT_injective

-- =============================================================================
-- 2. MLKEM768-P256 and MLKEM1024-P384 Hybrid KEM Combiner & Wire Invariants
-- =============================================================================

inductive MLKEMECDHSuite where
  | mlkem768P256
  | mlkem1024P384
  deriving Repr, BEq, DecidableEq

structure MLKEMECDHParams where
  id : Nat
  pqPKSize : Nat
  pqCTSize : Nat
  ecPointSize : Nat
  ecdhSize : Nat
  pkSize : Nat
  ctSize : Nat
  encSeedSize : Nat
  label : List Nat
  combinerSize : Nat
  deriving Repr, BEq, DecidableEq

-- ASCII "MLKEM768-P256"
def mlkem768P256Label : List Nat :=
  [77, 76, 75, 69, 77, 55, 54, 56, 45, 80, 50, 53, 54]

-- ASCII "MLKEM1024-P384"
def mlkem1024P384Label : List Nat :=
  [77, 76, 75, 69, 77, 49, 48, 50, 52, 45, 80, 51, 56, 52]

def mlkemECDHParams : MLKEMECDHSuite → MLKEMECDHParams
  | .mlkem768P256 =>
      { id := 1, pqPKSize := 1184, pqCTSize := 1088, ecPointSize := 65, ecdhSize := 32,
        pkSize := 1249, ctSize := 1153, encSeedSize := 64,
        label := mlkem768P256Label, combinerSize := 207 }
  | .mlkem1024P384 =>
      { id := 2, pqPKSize := 1568, pqCTSize := 1568, ecPointSize := 97, ecdhSize := 48,
        pkSize := 1665, ctSize := 1665, encSeedSize := 80,
        label := mlkem1024P384Label, combinerSize := 288 }

def mlkemECDHSSSize : Nat := 32

def mlkemECDHCombinerInput (suite : MLKEMECDHSuite) (ssPQ ssT ctT pkT : List Nat) : List Nat :=
  ssPQ ++ ssT ++ ctT ++ pkT ++ (mlkemECDHParams suite).label

theorem mlkemECDH_dim_invariants (suite : MLKEMECDHSuite) :
    let p := mlkemECDHParams suite
    p.pkSize = p.pqPKSize + p.ecPointSize ∧
      p.ctSize = p.pqCTSize + p.ecPointSize ∧
      p.combinerSize = mlkemECDHSSSize + p.ecdhSize + 2 * p.ecPointSize + p.label.length ∧
      p.encSeedSize = 32 + p.ecdhSize := by
  cases suite <;> decide

#print axioms Spec.HybridKEM.mlkemECDH_dim_invariants

theorem mlkemECDHCombinerInput_length (suite : MLKEMECDHSuite) (ssPQ ssT ctT pkT : List Nat)
    (h1 : ssPQ.length = mlkemECDHSSSize)
    (h2 : ssT.length = (mlkemECDHParams suite).ecdhSize)
    (h3 : ctT.length = (mlkemECDHParams suite).ecPointSize)
    (h4 : pkT.length = (mlkemECDHParams suite).ecPointSize) :
    (mlkemECDHCombinerInput suite ssPQ ssT ctT pkT).length = (mlkemECDHParams suite).combinerSize := by
  cases suite <;> (
    unfold mlkemECDHCombinerInput
    simp only [mlkemECDHParams, mlkem768P256Label, mlkem1024P384Label, mlkemECDHSSSize,
      List.length_append, List.length_cons, List.length_nil] at h1 h2 h3 h4 ⊢
    omega)

#print axioms Spec.HybridKEM.mlkemECDHCombinerInput_length

theorem mlkemECDHCombinerInput_injective (suite : MLKEMECDHSuite)
    (ssPQ1 ssT1 ctT1 pkT1 ssPQ2 ssT2 ctT2 pkT2 : List Nat)
    (h1a : ssPQ1.length = mlkemECDHSSSize)
    (h2a : ssT1.length = (mlkemECDHParams suite).ecdhSize)
    (h3a : ctT1.length = (mlkemECDHParams suite).ecPointSize)
    (h4a : pkT1.length = (mlkemECDHParams suite).ecPointSize)
    (h1b : ssPQ2.length = mlkemECDHSSSize)
    (h2b : ssT2.length = (mlkemECDHParams suite).ecdhSize)
    (h3b : ctT2.length = (mlkemECDHParams suite).ecPointSize)
    (h4b : pkT2.length = (mlkemECDHParams suite).ecPointSize)
    (heq : mlkemECDHCombinerInput suite ssPQ1 ssT1 ctT1 pkT1 =
           mlkemECDHCombinerInput suite ssPQ2 ssT2 ctT2 pkT2) :
    ssPQ1 = ssPQ2 ∧ ssT1 = ssT2 ∧ ctT1 = ctT2 ∧ pkT1 = pkT2 := by
  unfold mlkemECDHCombinerInput at heq
  rw [list_append_assoc, list_append_assoc, list_append_assoc,
      list_append_assoc, list_append_assoc, list_append_assoc] at heq
  have p1 := list_append_eq_of_length_eq ssPQ1 ssPQ2 _ _ (by omega) heq
  have p2 := list_append_eq_of_length_eq ssT1 ssT2 _ _ (by omega) p1.2
  have p3 := list_append_eq_of_length_eq ctT1 ctT2 _ _ (by omega) p2.2
  have p4 := list_append_eq_of_length_eq pkT1 pkT2 _ _ (by omega) p3.2
  exact ⟨p1.1, p2.1, p3.1, p4.1⟩

#print axioms Spec.HybridKEM.mlkemECDHCombinerInput_injective

theorem mlkemECDHCombiner_cross_suite_disjoint
    (ssPQ1 ssT1 ctT1 pkT1 ssPQ2 ssT2 ctT2 pkT2 : List Nat)
    (h1a : ssPQ1.length = mlkemECDHSSSize) (h2a : ssT1.length = 32)
    (h3a : ctT1.length = 65) (h4a : pkT1.length = 65)
    (h1b : ssPQ2.length = mlkemECDHSSSize) (h2b : ssT2.length = 48)
    (h3b : ctT2.length = 97) (h4b : pkT2.length = 97) :
    mlkemECDHCombinerInput .mlkem768P256 ssPQ1 ssT1 ctT1 pkT1 ≠
      mlkemECDHCombinerInput .mlkem1024P384 ssPQ2 ssT2 ctT2 pkT2 := by
  intro heq
  have hl := congrArg List.length heq
  have hl1 := mlkemECDHCombinerInput_length .mlkem768P256 ssPQ1 ssT1 ctT1 pkT1 h1a h2a h3a h4a
  have hl2 := mlkemECDHCombinerInput_length .mlkem1024P384 ssPQ2 ssT2 ctT2 pkT2 h1b h2b h3b h4b
  rw [hl1, hl2] at hl
  exact (by decide : (mlkemECDHParams .mlkem768P256).combinerSize ≠ (mlkemECDHParams .mlkem1024P384).combinerSize) hl

#print axioms Spec.HybridKEM.mlkemECDHCombiner_cross_suite_disjoint

-- =============================================================================
-- 3. OpenSSH Hybrid KEM (sntrup761x25519-sha512)
-- =============================================================================

def opensshSNTRUPPKSize : Nat := 1158
def opensshSNTRUPCTSize : Nat := 1039
def opensshSNTRUPSSSize : Nat := 32
def opensshX25519Size : Nat := 32
def opensshPKSize : Nat := opensshSNTRUPPKSize + opensshX25519Size
def opensshCTSize : Nat := opensshSNTRUPCTSize + opensshX25519Size
def opensshSSSize : Nat := 64
def opensshCombinerInputSize : Nat := opensshSNTRUPSSSize + opensshX25519Size
def opensshSeedSize : Nat := 32
def opensshExpandedSeedSize : Nat := 64
def opensshEncapSeedSize : Nat := 64

def opensshCombinerInput (pqSS xSS : List Nat) : List Nat := pqSS ++ xSS
def opensshPackPK (pqPK xPK : List Nat) : List Nat := pqPK ++ xPK
def opensshPackCT (pqCT xCT : List Nat) : List Nat := pqCT ++ xCT

theorem openssh_wire_sizes :
    opensshPKSize = 1190 ∧
      opensshCTSize = 1071 ∧
      opensshCombinerInputSize = 64 ∧
      opensshSSSize = 64 ∧
      opensshExpandedSeedSize = 64 := by
  decide

#print axioms Spec.HybridKEM.openssh_wire_sizes

theorem opensshCombinerInput_injective (pq1 x1 pq2 x2 : List Nat)
    (h1 : pq1.length = opensshSNTRUPSSSize) (h2 : pq2.length = opensshSNTRUPSSSize)
    (heq : opensshCombinerInput pq1 x1 = opensshCombinerInput pq2 x2) :
    pq1 = pq2 ∧ x1 = x2 := by
  unfold opensshCombinerInput at heq
  exact list_append_eq_of_length_eq pq1 pq2 x1 x2 (by omega) heq

#print axioms Spec.HybridKEM.opensshCombinerInput_injective

theorem opensshPackPK_split_roundtrip (pqPK xPK : List Nat)
    (hpq : pqPK.length = opensshSNTRUPPKSize) (hx : xPK.length = opensshX25519Size) :
    let packed := opensshPackPK pqPK xPK
    packed.length = opensshPKSize ∧
      packed.take opensshSNTRUPPKSize = pqPK ∧
      packed.drop opensshSNTRUPPKSize = xPK := by
  unfold opensshPackPK opensshPKSize
  simp only [List.length_append, hpq, hx]
  refine ⟨trivial, ?_, ?_⟩
  · rw [← hpq, List.take_left]
  · rw [← hpq, List.drop_left]

#print axioms Spec.HybridKEM.opensshPackPK_split_roundtrip

theorem opensshPackCT_split_roundtrip (pqCT xCT : List Nat)
    (hpq : pqCT.length = opensshSNTRUPCTSize) (hx : xCT.length = opensshX25519Size) :
    let packed := opensshPackCT pqCT xCT
    packed.length = opensshCTSize ∧
      packed.take opensshSNTRUPCTSize = pqCT ∧
      packed.drop opensshSNTRUPCTSize = xCT := by
  unfold opensshPackCT opensshCTSize
  simp only [List.length_append, hpq, hx]
  refine ⟨trivial, ?_, ?_⟩
  · rw [← hpq, List.take_left]
  · rw [← hpq, List.drop_left]

#print axioms Spec.HybridKEM.opensshPackCT_split_roundtrip

-- =============================================================================
-- 4. Cross-Scheme Wire Size Separation
-- =============================================================================

theorem hybridKEM_all_schemes_distinct_combiner_and_pk_sizes :
    let p768 := mlkemECDHParams .mlkem768P256
    let p1024 := mlkemECDHParams .mlkem1024P384
    xwingPKSize ≠ p768.pkSize ∧
      xwingPKSize ≠ p1024.pkSize ∧
      xwingPKSize ≠ opensshPKSize ∧
      p768.pkSize ≠ p1024.pkSize ∧
      p768.pkSize ≠ opensshPKSize ∧
      p1024.pkSize ≠ opensshPKSize ∧
      xwingCombinerInputSize ≠ p768.combinerSize ∧
      xwingCombinerInputSize ≠ p1024.combinerSize ∧
      xwingCombinerInputSize ≠ opensshCombinerInputSize := by
  decide

#print axioms Spec.HybridKEM.hybridKEM_all_schemes_distinct_combiner_and_pk_sizes

end Spec.HybridKEM
