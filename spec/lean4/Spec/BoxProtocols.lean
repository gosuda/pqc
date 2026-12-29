import Std.Tactic.BVDecide

namespace Spec.BoxProtocols

-- =============================================================================
-- 1. C2SP XAES-256-GCM: CMAC K1 GF(2^128) Doubling & KDF Block Domain Separation
-- =============================================================================

-- NIST SP 800-38B / C2SP XAES-256-GCM big-endian doubling in GF(2^128)
-- modulo x^128 + x^7 + x^2 + x + 1 (reduction polynomial 0x87).
def gf128Double (x : BitVec 128) : BitVec 128 :=
  if x.msb then
    (x <<< 1) ^^^ BitVec.ofNat 128 0x87
  else
    x <<< 1

-- C2SP XAES-256-GCM KDF blocks:
-- M1 = (0x00 || 0x01 || 'X' || 0x00 || N1) XOR K1
-- M2 = (0x00 || 0x02 || 'X' || 0x00 || N1) XOR K1
def xaesKDFBlock1 (k1 : BitVec 128) (n1 : BitVec 96) : BitVec 128 :=
  ((BitVec.ofNat 128 0x00015800 <<< 96) ||| n1.zeroExtend 128) ^^^ k1

def xaesKDFBlock2 (k1 : BitVec 128) (n1 : BitVec 96) : BitVec 128 :=
  ((BitVec.ofNat 128 0x00025800 <<< 96) ||| n1.zeroExtend 128) ^^^ k1

theorem gf128Double_linear (a b : BitVec 128) :
    gf128Double (a ^^^ b) = gf128Double a ^^^ gf128Double b := by
  unfold gf128Double
  bv_decide

#print axioms Spec.BoxProtocols.gf128Double_linear

theorem gf128Double_zero :
    gf128Double (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 := by
  unfold gf128Double
  bv_decide

#print axioms Spec.BoxProtocols.gf128Double_zero

theorem gf128Double_msb_basis :
    gf128Double (BitVec.ofNat 128 1 <<< 127) = BitVec.ofNat 128 0x87 := by
  unfold gf128Double
  bv_decide

#print axioms Spec.BoxProtocols.gf128Double_msb_basis

theorem xaesKDFBlocks_distinct (k1 : BitVec 128) (n1 : BitVec 96) :
    xaesKDFBlock1 k1 n1 ≠ xaesKDFBlock2 k1 n1 ∧
      (xaesKDFBlock1 k1 n1 ^^^ xaesKDFBlock2 k1 n1) = (BitVec.ofNat 128 0x00030000 <<< 96) := by
  unfold xaesKDFBlock1 xaesKDFBlock2
  bv_decide

#print axioms Spec.BoxProtocols.xaesKDFBlocks_distinct

theorem xaesKDFBlocks_injective_nonce (k1 : BitVec 128) (n1 n2 : BitVec 96)
    (hne : n1 ≠ n2) :
    xaesKDFBlock1 k1 n1 ≠ xaesKDFBlock1 k1 n2 ∧
      xaesKDFBlock2 k1 n1 ≠ xaesKDFBlock2 k1 n2 := by
  unfold xaesKDFBlock1 xaesKDFBlock2
  bv_decide

#print axioms Spec.BoxProtocols.xaesKDFBlocks_injective_nonce

-- =============================================================================
-- 2. BoxAEAD Frame, Suite, Nonce, AAD, and Stream State Machine Specs
-- =============================================================================

structure BoxAEADSuiteSpec where
  aeadID : Nat
  nonceSize : Nat
  tagSize : Nat
  noncePrefixLen : Nat
  autoRekeyAt : Nat
  autoRekeyBytes : Nat
  maxPlaintext : Nat
  maxAAD : Nat
  streamAllowed : Bool
  usesCTX : Bool
  deriving Repr, BEq, DecidableEq

def boxMaxUint64 : Nat := 2 ^ 64 - 1

def lookupBoxAEADSuiteSpec (id : Nat) : Option BoxAEADSuiteSpec :=
  match id with
  | 1 => some { aeadID := 1, nonceSize := 32, tagSize := 32, noncePrefixLen := 23,
                autoRekeyAt := 0, autoRekeyBytes := 0,
                maxPlaintext := 2305843009213693951, maxAAD := boxMaxUint64,
                streamAllowed := true, usesCTX := false }
  | 2 => some { aeadID := 2, nonceSize := 24, tagSize := 48, noncePrefixLen := 15,
                autoRekeyAt := 0, autoRekeyBytes := 0,
                maxPlaintext := 274877906880, maxAAD := boxMaxUint64,
                streamAllowed := true, usesCTX := true }
  | 5 => some { aeadID := 5, nonceSize := 12, tagSize := 48, noncePrefixLen := 0,
                autoRekeyAt := 0, autoRekeyBytes := 0,
                maxPlaintext := 68719476736, maxAAD := 68719476736,
                streamAllowed := false, usesCTX := true }
  | 6 => some { aeadID := 6, nonceSize := 24, tagSize := 48, noncePrefixLen := 15,
                autoRekeyAt := 8388608, autoRekeyBytes := 17179869184,
                maxPlaintext := 68719476704, maxAAD := 2305843009213693951,
                streamAllowed := true, usesCTX := true }
  | _ => none

def validBoxFrameType (ft : Nat) : Bool :=
  ft == 0 || ft == 1 || ft == 2 || ft == 3

def encodeU32BE4 (v : Nat) : List Nat :=
  [(v / 16777216) % 256, (v / 65536) % 256, (v / 256) % 256, v % 256]

def encodeU64BE8 (v : Nat) : List Nat :=
  [(v / 2 ^ 56) % 256, (v / 2 ^ 48) % 256, (v / 2 ^ 40) % 256, (v / 2 ^ 32) % 256,
   (v / 2 ^ 24) % 256, (v / 2 ^ 16) % 256, (v / 2 ^ 8) % 256, v % 256]

def decodeU32BE4 (b0 b1 b2 b3 : Nat) : Nat :=
  b0 * 16777216 + b1 * 65536 + b2 * 256 + b3

def encodeBoxFrameHeader (ptLen frameType : Nat) : List Nat :=
  encodeU32BE4 ptLen ++ [frameType]

def buildBoxStreamAAD (epoch seq frameType ptLen : Nat) : List Nat :=
  encodeU64BE8 epoch ++ encodeU64BE8 seq ++ [frameType] ++ encodeU32BE4 ptLen

def buildBoxStreamNonce (prefixBytes : List Nat) (seq frameType : Nat) : List Nat :=
  prefixBytes ++ encodeU64BE8 seq ++ [frameType]

theorem decodeU32BE4_encodeU32BE4 (v : Nat) (hv : v < 2 ^ 32) :
    decodeU32BE4 ((v / 16777216) % 256) ((v / 65536) % 256) ((v / 256) % 256) (v % 256) = v := by
  unfold decodeU32BE4
  omega

#print axioms Spec.BoxProtocols.decodeU32BE4_encodeU32BE4

theorem boxAEAD_streamSuites_nonceLen_invariant (id : Nat) (s : BoxAEADSuiteSpec)
    (h : lookupBoxAEADSuiteSpec id = some s) (hs : s.streamAllowed = true) :
    s.noncePrefixLen + 9 = s.nonceSize := by
  unfold lookupBoxAEADSuiteSpec at h
  match id with
  | 1 => injection h with h'; subst h'; decide
  | 2 => injection h with h'; subst h'; decide
  | 5 => injection h with h'; subst h'; simp at hs
  | 6 => injection h with h'; subst h'; decide
  | 0 | 3 | 4 | _ + 7 => simp at h

#print axioms Spec.BoxProtocols.boxAEAD_streamSuites_nonceLen_invariant

structure BoxStreamModel where
  epoch : Nat
  seq : Nat
  epochBytes : Nat
  autoRekeyBytes : Nat
  lastWasRekey : Bool
  finalSeen : Bool
  closed : Bool
  deriving Repr, BEq, DecidableEq

def boxStreamActive (st : BoxStreamModel) : Bool :=
  !st.closed && !st.finalSeen

def boxAdvanceEpochBytes (epochBytes autoRekeyBytes ptLen : Nat) : Nat :=
  if autoRekeyBytes == 0 then epochBytes
  else if boxMaxUint64 - ptLen < epochBytes then boxMaxUint64
  else epochBytes + ptLen

def boxStepStream (st : BoxStreamModel) (frameType ptLen : Nat) : BoxStreamModel × Bool :=
  if !boxStreamActive st || !validBoxFrameType frameType then
    ({ st with closed := true }, false)
  else if frameType == 2 then
    if st.lastWasRekey || boxMaxUint64 ≤ st.epoch then
      ({ st with closed := true }, false)
    else
      ({ st with epoch := st.epoch + 1, seq := 0, epochBytes := 0, lastWasRekey := true }, true)
  else if frameType == 1 then
    ({ st with lastWasRekey := false, finalSeen := true, closed := true }, true)
  else
    if boxMaxUint64 ≤ st.seq then
      ({ st with closed := true }, false)
    else
      ({ st with lastWasRekey := false, seq := st.seq + 1,
                 epochBytes := boxAdvanceEpochBytes st.epochBytes st.autoRekeyBytes ptLen }, true)

theorem boxStepStream_final_absorbs (st : BoxStreamModel) (ft ptLen : Nat)
    (hFin : st.finalSeen = true ∨ st.closed = true) :
    (boxStepStream st ft ptLen).2 = false ∧ (boxStepStream st ft ptLen).1.closed = true := by
  have hact : boxStreamActive st = false := by
    unfold boxStreamActive
    rcases hFin with h | h <;> simp [h]
  unfold boxStepStream
  simp [hact]

#print axioms Spec.BoxProtocols.boxStepStream_final_absorbs

theorem boxStepStream_epoch_seq_lex_monotonic (st : BoxStreamModel) (ft ptLen : Nat)
    (hok : (boxStepStream st ft ptLen).2 = true) :
    let next := (boxStepStream st ft ptLen).1
    (ft = 2 ∧ next.epoch = st.epoch + 1 ∧ next.seq = 0) ∨
      (ft = 1 ∧ next.finalSeen = true ∧ next.closed = true) ∨
      ((ft = 0 ∨ ft = 3) ∧ next.epoch = st.epoch ∧ next.seq = st.seq + 1) := by
  unfold boxStepStream at hok ⊢
  by_cases hact : (!boxStreamActive st || !validBoxFrameType ft) = true
  · simp [hact] at hok
  · simp only [hact, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hft : validBoxFrameType ft = true := by
      cases hv : validBoxFrameType ft
      · simp [hv] at hact
      · rfl
    by_cases h2 : (ft == 2) = true
    · simp only [h2, ↓reduceIte] at hok ⊢
      by_cases hg : (st.lastWasRekey || decide (boxMaxUint64 ≤ st.epoch)) = true
      · simp [hg] at hok
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
        exact Or.inl ⟨beq_iff_eq.mp h2, trivial, trivial⟩
    · by_cases h1 : (ft == 1) = true
      · simp only [h2, h1, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr (Or.inl ⟨beq_iff_eq.mp h1, trivial, trivial⟩)
      · simp only [h2, h1, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hg : boxMaxUint64 ≤ st.seq
        · simp [hg] at hok
        · simp only [hg, ↓reduceIte]
          unfold validBoxFrameType at hft
          simp only [Bool.or_eq_true, beq_iff_eq] at hft
          have h03 : ft = 0 ∨ ft = 3 := by
            have hn2 : ft ≠ 2 := fun heq => h2 (beq_iff_eq.mpr heq)
            have hn1 : ft ≠ 1 := fun heq => h1 (beq_iff_eq.mpr heq)
            omega
          exact Or.inr (Or.inr ⟨h03, trivial, trivial⟩)

#print axioms Spec.BoxProtocols.boxStepStream_epoch_seq_lex_monotonic

-- =============================================================================
-- 3. AuthBox Stream State Machine & Single-Shot Open Spec
-- =============================================================================

structure AuthStreamModel where
  expectDelegate : Bool
  delegated : Bool
  finalSeen : Bool
  closed : Bool
  chunkSeq : Nat
  deriving Repr, BEq, DecidableEq

def authInit (ephemeralDelegate : Bool) : AuthStreamModel :=
  { expectDelegate := ephemeralDelegate, delegated := false,
    finalSeen := false, closed := false, chunkSeq := 0 }

def authStepDelegate (st : AuthStreamModel) (aeadOK sigOK : Bool) : AuthStreamModel × Bool × Bool :=
  if !aeadOK || !st.expectDelegate || st.delegated || st.finalSeen || st.closed || st.chunkSeq != 0 then
    ({ st with closed := true }, false, false)
  else if !sigOK then
    ({ st with closed := true }, true, false)
  else
    ({ st with expectDelegate := false, delegated := true }, true, true)

def authStepDataOrFinal (st : AuthStreamModel) (frameType : Nat) (aeadOK sigOK : Bool) :
    AuthStreamModel × Bool × Bool × Bool :=
  if !aeadOK || st.expectDelegate || st.finalSeen || st.closed ||
     (frameType != 0 && frameType != 1) || boxMaxUint64 ≤ st.chunkSeq then
    ({ st with closed := true }, false, false, false)
  else if !sigOK then
    ({ st with closed := true }, true, false, false)
  else
    let next := { st with chunkSeq := st.chunkSeq + 1,
                          finalSeen := if frameType == 1 then true else st.finalSeen }
    (next, true, true, true)

def authStepRekey (st : AuthStreamModel) (aeadOK : Bool) : AuthStreamModel × Bool :=
  if !aeadOK || st.expectDelegate || st.finalSeen || st.closed then
    ({ st with closed := true }, false)
  else
    (st, true)

def authCheckEOF (st : AuthStreamModel) (hasTrailing : Bool) : Nat :=
  if !st.finalSeen then 2 else if hasTrailing then 3 else 0

theorem authStream_delegate_required_before_data (st : AuthStreamModel) (ft : Nat) (aeadOK sigOK : Bool)
    (hExp : st.expectDelegate = true) :
    (authStepDataOrFinal st ft aeadOK sigOK).2.2.2 = false ∧
      (authStepDataOrFinal st ft aeadOK sigOK).2.2.1 = false := by
  unfold authStepDataOrFinal
  simp [hExp]

#print axioms Spec.BoxProtocols.authStream_delegate_required_before_data

theorem authStream_delegate_at_most_once (st : AuthStreamModel) (aeadOK sigOK : Bool)
    (hDel : st.delegated = true) :
    (authStepDelegate st aeadOK sigOK).2.2 = false := by
  unfold authStepDelegate
  simp [hDel]

#print axioms Spec.BoxProtocols.authStream_delegate_at_most_once

theorem authStream_dataOrFinal_monotonic_and_final (st : AuthStreamModel) (ft : Nat) (aeadOK sigOK : Bool)
    (hok : (authStepDataOrFinal st ft aeadOK sigOK).2.2.2 = true) :
    let r := authStepDataOrFinal st ft aeadOK sigOK
    r.1.chunkSeq = st.chunkSeq + 1 ∧
      r.2.1 = true ∧ r.2.2.1 = true ∧
      aeadOK = true ∧ sigOK = true ∧
      (ft = 1 → r.1.finalSeen = true) := by
  unfold authStepDataOrFinal at hok ⊢
  cases ha : aeadOK <;> cases hs : sigOK
  · simp [ha] at hok
  · simp [ha] at hok
  · simp only [ha, hs, Bool.not_true, Bool.not_false, Bool.false_or] at hok
    by_cases hg : (st.expectDelegate || st.finalSeen || st.closed ||
        ((ft != 0) && (ft != 1)) || decide (boxMaxUint64 ≤ st.chunkSeq)) = true
    · simp [hg] at hok
    · simp [hg] at hok
  · simp only [ha, hs, Bool.not_true, Bool.false_or] at hok ⊢
    by_cases hg : (st.expectDelegate || st.finalSeen || st.closed ||
        ((ft != 0) && (ft != 1)) || decide (boxMaxUint64 ≤ st.chunkSeq)) = true
    · simp [hg] at hok
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, trivial, trivial, trivial, trivial, ?_⟩
      intro h1
      subst h1
      rfl

#print axioms Spec.BoxProtocols.authStream_dataOrFinal_monotonic_and_final

theorem authStream_final_rejects_further_frames (st : AuthStreamModel) (ft : Nat) (aeadOK sigOK : Bool)
    (hFin : st.finalSeen = true) :
    (authStepDataOrFinal st ft aeadOK sigOK).2.2.2 = false ∧
      (authStepRekey st aeadOK).2 = false ∧
      (authStepDelegate st aeadOK sigOK).2.2 = false := by
  unfold authStepDataOrFinal authStepRekey authStepDelegate
  simp [hFin]

#print axioms Spec.BoxProtocols.authStream_final_rejects_further_frames

-- =============================================================================
-- 4. BoxCascade Stage Progression State Machine Spec
-- =============================================================================

structure CascadeStageModel where
  totalStages : Nat
  stageIndex : Nat
  stage0Done : Bool
  stage1Done : Bool
  stage2Done : Bool
  hasPSK : Bool
  pskMixed : Bool
  sealed : Bool
  failed : Bool
  deriving Repr, BEq, DecidableEq

def cascadeAllComplete (st : CascadeStageModel) : Bool :=
  st.stage0Done && st.stage1Done && (st.stageIndex == st.totalStages) &&
    ((st.totalStages == 2) || st.stage2Done) && (!st.hasPSK || st.pskMixed)

def cascadeValid (st : CascadeStageModel) : Bool :=
  ((st.totalStages == 2) || (st.totalStages == 3)) &&
    decide (st.stageIndex ≤ st.totalStages) &&
    (!st.failed || !st.sealed) &&
    (st.stage0Done == decide (1 ≤ st.stageIndex)) &&
    (st.stage1Done == decide (2 ≤ st.stageIndex)) &&
    (st.stage2Done == decide (3 ≤ st.stageIndex)) &&
    (!st.sealed || (!st.failed && cascadeAllComplete st))

def cascadeCanUseDEM (st : CascadeStageModel) : Bool :=
  !st.failed && st.sealed && cascadeAllComplete st

theorem cascade_dem_requires_all_stages (st : CascadeStageModel)
    (h : cascadeCanUseDEM st = true) :
    st.failed = false ∧ st.sealed = true ∧ st.stage0Done = true ∧ st.stage1Done = true ∧
      st.stageIndex = st.totalStages ∧ (st.totalStages = 2 ∨ st.stage2Done = true) ∧
      (st.hasPSK = true → st.pskMixed = true) := by
  unfold cascadeCanUseDEM cascadeAllComplete at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2, h.2.1.1.1.1, h.2.1.1.1.2, h.2.1.1.2, h.2.1.2, ?_⟩
  intro hpsk
  rcases h.2.2 with hno | hmix
  · rw [hpsk] at hno; cases hno
  · exact hmix

#print axioms Spec.BoxProtocols.cascade_dem_requires_all_stages

-- =============================================================================
-- 5. CascadePQS v2 Replay Window, Handshake, and Session/Ratchet Specs
-- =============================================================================

structure ReplayWindowModel where
  size : Nat
  initialized : Bool
  highest : Nat
  bitmap : BitVec 128
  deriving Repr, BEq, DecidableEq

def replayNewModel (size : Nat) : ReplayWindowModel :=
  let s := if size == 0 || 128 < size then 128 else size
  { size := s, initialized := false, highest := 0, bitmap := BitVec.ofNat 128 0 }

def replayCheckModel (w : ReplayWindowModel) (counter : Nat) : Bool :=
  if !w.initialized || w.highest < counter then
    true
  else
    let diff := w.highest - counter
    if w.size ≤ diff then
      false
    else
      !(w.bitmap.getLsbD diff)

def replayMarkModel (w : ReplayWindowModel) (counter : Nat) : ReplayWindowModel :=
  if !w.initialized then
    { w with initialized := true, highest := counter, bitmap := BitVec.ofNat 128 1 }
  else if w.highest < counter then
    let shift := counter - w.highest
    let shifted := if 128 ≤ shift then BitVec.ofNat 128 0 else w.bitmap <<< shift
    { w with highest := counter, bitmap := shifted ||| BitVec.ofNat 128 1 }
  else
    let diff := w.highest - counter
    if w.size ≤ diff then
      w
    else
      { w with bitmap := w.bitmap ||| (BitVec.ofNat 128 1 <<< diff) }

theorem replayCheckModel_rejects_below_window (w : ReplayWindowModel) (counter : Nat)
    (hInit : w.initialized = true) (hLe : counter ≤ w.highest) (hOld : w.size ≤ w.highest - counter) :
    replayCheckModel w counter = false := by
  unfold replayCheckModel
  have hnot : ¬ (w.highest < counter) := by omega
  simp [hInit, hnot, hOld]

#print axioms Spec.BoxProtocols.replayCheckModel_rejects_below_window

theorem replayMarkModel_rejects_duplicate (w : ReplayWindowModel) (counter : Nat)
    (hSize : 1 ≤ w.size ∧ w.size ≤ 128)
    (hAcc : replayCheckModel w counter = true) :
    replayCheckModel (replayMarkModel w counter) counter = false := by
  unfold replayCheckModel at hAcc ⊢
  unfold replayMarkModel
  by_cases hInit : w.initialized = true
  · by_cases hGt : w.highest < counter
    · simp only [hInit, hGt, Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte,
        decide_true, Nat.lt_irrefl, Nat.sub_self]
      have hns : ¬ (w.size ≤ 0) := by omega
      simp only [hns, ↓reduceIte]
      have hb0 : ((if 128 ≤ counter - w.highest then BitVec.ofNat 128 0
          else w.bitmap <<< (counter - w.highest)) ||| BitVec.ofNat 128 1).getLsbD 0 = true := by
        rw [BitVec.getLsbD_or]
        have h1 : (BitVec.ofNat 128 1).getLsbD 0 = true := by decide
        rw [h1, Bool.or_true]
      rw [hb0]
      rfl
    · simp only [hInit, hGt, Bool.not_true, Bool.false_eq_true, Bool.false_or, decide_false,
        ↓reduceIte] at hAcc ⊢
      by_cases hOld : w.size ≤ w.highest - counter
      · simp [hOld] at hAcc
      · simp only [hOld, ↓reduceIte]
        have hdiffLt : w.highest - counter < 128 := by omega
        have hb : (w.bitmap ||| (BitVec.ofNat 128 1 <<< (w.highest - counter))).getLsbD
            (w.highest - counter) = true := by
          rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
          have h1 : (BitVec.ofNat 128 1).getLsbD 0 = true := by decide
          simp [hdiffLt, Nat.sub_self, h1]
        rw [hb]
        simp [hGt]
  · have hF : w.initialized = false := by
      cases hw : w.initialized
      · rfl
      · exact absurd hw hInit
    simp only [hF, Bool.not_false, Bool.not_true, Bool.false_or, ↓reduceIte,
      Nat.lt_irrefl, Nat.sub_self]
    have hns : ¬ (w.size ≤ 0) := by omega
    simp only [hns, ↓reduceIte]
    have h1 : (BitVec.ofNat 128 1).getLsbD 0 = true := by decide
    rw [h1]
    rfl

#print axioms Spec.BoxProtocols.replayMarkModel_rejects_duplicate

theorem replayMarkModel_highest_monotonic (w : ReplayWindowModel) (counter : Nat)
    (hInit : w.initialized = true) :
    w.highest ≤ (replayMarkModel w counter).highest := by
  unfold replayMarkModel
  by_cases hGt : w.highest < counter
  · simp only [hInit, hGt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [hInit, hGt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hOld : w.size ≤ w.highest - counter
    · simp [hOld]
    · simp [hOld]

#print axioms Spec.BoxProtocols.replayMarkModel_highest_monotonic

def pqsValidFlightBound (pattern flight : Nat) : Bool :=
  ((pattern == 1) && decide (flight ≤ 4)) || ((pattern == 2) && decide (flight ≤ 2))

def pqsEpochSlotsValid (hasPrev hasPending : Bool) : Bool :=
  !(hasPrev && hasPending)

def pqsModeSlotsValid (mode : Nat) (hasWriter hasReader : Bool) : Bool :=
  (mode == 0 && !hasWriter && !hasReader) ||
    (mode == 1 && !hasWriter && !hasReader) ||
    (mode == 2 && (hasWriter || hasReader))

-- =============================================================================
-- 6. Conservative Suites Registry Metadata Invariants
-- =============================================================================

structure ConsSuiteSpec where
  suiteID : Nat
  family : Nat
  stageCount : Nat
  classicalPKSize : Nat
  kemPKSize : Nat
  encOrSaltSize : Nat
  tagSize : Nat
  sigPKSize : Nat
  sigSKSize : Nat
  sigSize : Nat
  isAuthBox : Bool
  deriving Repr, BEq, DecidableEq

def conservativeSuiteIDs : List Nat :=
  [18, 34, 49, 50, 67, 68, 69, 70, 71, 72, 131, 132, 133]

def lookupConsSuiteSpec (id : Nat) : Option ConsSuiteSpec :=
  match id with
  | 18  => some { suiteID := 18,  family := 2, stageCount := 2, classicalPKSize := 56,  kemPKSize := 1624,   encOrSaltSize := 0,     tagSize := 16, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 34  => some { suiteID := 34,  family := 2, stageCount := 2, classicalPKSize := 56,  kemPKSize := 2123,   encOrSaltSize := 0,     tagSize := 32, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 49  => some { suiteID := 49,  family := 2, stageCount := 3, classicalPKSize := 56,  kemPKSize := 8861,   encOrSaltSize := 0,     tagSize := 32, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 50  => some { suiteID := 50,  family := 2, stageCount := 3, classicalPKSize := 56,  kemPKSize := 9360,   encOrSaltSize := 0,     tagSize := 32, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 67  => some { suiteID := 67,  family := 3, stageCount := 2, classicalPKSize := 56,  kemPKSize := 2123,   encOrSaltSize := 1935,  tagSize := 32, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 68  => some { suiteID := 68,  family := 3, stageCount := 3, classicalPKSize := 56,  kemPKSize := 8861,   encOrSaltSize := 16109, tagSize := 32, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 69  => some { suiteID := 69,  family := 3, stageCount := 3, classicalPKSize := 56,  kemPKSize := 9360,   encOrSaltSize := 16388, tagSize := 32, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 70  => some { suiteID := 70,  family := 3, stageCount := 2, classicalPKSize := 56,  kemPKSize := 15688,  encOrSaltSize := 15880, tagSize := 32, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 71  => some { suiteID := 71,  family := 3, stageCount := 3, classicalPKSize := 56,  kemPKSize := 16846,  encOrSaltSize := 16951, tagSize := 32, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 72  => some { suiteID := 72,  family := 3, stageCount := 2, classicalPKSize := 56,  kemPKSize := 524216, encOrSaltSize := 244,   tagSize := 32, sigPKSize := 0,    sigSKSize := 0,  sigSize := 0,    isAuthBox := false }
  | 131 => some { suiteID := 131, family := 4, stageCount := 2, classicalPKSize := 133, kemPKSize := 1701,   encOrSaltSize := 1749,  tagSize := 48, sigPKSize := 2649, sigSKSize := 32, sigSize := 4741, isAuthBox := true }
  | 132 => some { suiteID := 132, family := 4, stageCount := 3, classicalPKSize := 56,  kemPKSize := 8861,   encOrSaltSize := 16109, tagSize := 32, sigPKSize := 2649, sigSKSize := 32, sigSize := 4741, isAuthBox := true }
  | 133 => some { suiteID := 133, family := 4, stageCount := 3, classicalPKSize := 56,  kemPKSize := 9360,   encOrSaltSize := 16388, tagSize := 32, sigPKSize := 2649, sigSKSize := 32, sigSize := 4741, isAuthBox := true }
  | _   => none

def consSuiteOverheadSpec (m : ConsSuiteSpec) : Nat × Nat :=
  let hdr := 2 + m.encOrSaltSize
  let overhead :=
    if m.family == 2 then 10 + m.tagSize
    else if m.isAuthBox then hdr + m.tagSize + m.sigSize
    else hdr + m.tagSize
  (hdr, overhead)

private def allPairwiseDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allPairwiseDistinct xs

theorem conservativeSuiteIDs_unique_and_valid_wire_bytes :
    conservativeSuiteIDs.length = 13 ∧
      allPairwiseDistinct conservativeSuiteIDs = true ∧
      conservativeSuiteIDs.all (fun id => decide (1 ≤ id) && decide (id ≤ 239)) = true := by
  decide

#print axioms Spec.BoxProtocols.conservativeSuiteIDs_unique_and_valid_wire_bytes

theorem conservativeSuites_all_metadata_consistent :
    conservativeSuiteIDs.all (fun id =>
      match lookupConsSuiteSpec id with
      | none => false
      | some m =>
        (m.suiteID == id) &&
        ((m.stageCount == 2) || (m.stageCount == 3)) &&
        decide (m.classicalPKSize < m.kemPKSize) &&
        (if m.isAuthBox then (m.family == 4) && (m.sigPKSize == 2649) && (m.sigSize == 4741)
         else (m.sigPKSize == 0) && (m.sigSize == 0))) = true := by
  decide

#print axioms Spec.BoxProtocols.conservativeSuites_all_metadata_consistent

-- =============================================================================
-- 7. X.509 DER TLV Canonical Length, Tag, and Span Specifications (ITU-T X.690)
-- =============================================================================

def derMaxLen : Nat := 2147483647
def derTagInteger : Nat := 2
def derTagBitString : Nat := 3
def derTagOctetString : Nat := 4
def derTagOID : Nat := 6
def derTagSequence : Nat := 48
def derTagImplicit1 : Nat := 129

def derEncodeLength (n : Nat) : Option (List Nat) :=
  if n > derMaxLen then none
  else if n < 128 then some [n]
  else if n < 256 then some [129, n]
  else if n < 65536 then some [130, n / 256, n % 256]
  else if n < 16777216 then some [131, n / 65536, (n % 65536) / 256, n % 256]
  else some [132, n / 16777216, (n % 16777216) / 65536, (n % 65536) / 256, n % 256]

-- Canonical DER length decoder returning (decodedLen, lengthFieldByteCount).
-- Enforces X.690 Section 10.1: definite form, minimal byte count (no leading zero, long form >= 128).
def derDecodeLength : List Nat → Option (Nat × Nat)
  | [] => none
  | b0 :: rest =>
    if b0 ≥ 256 then none
    else if b0 < 128 then some (b0, 1)
    else if b0 == 128 then none -- indefinite form forbidden in DER
    else
      let numBytes := b0 - 128
      if numBytes == 0 || numBytes > 4 || rest.length < numBytes then none
      else
        match rest with
        | [] => none
        | first :: _ =>
          if first == 0 then none -- non-minimal leading zero forbidden
          else
            let bs := rest.take numBytes
            if !(bs.all (fun x => decide (x < 256))) then none
            else
              let val := bs.foldl (fun acc b => acc * 256 + b) 0
              if val < 128 || val > derMaxLen then none
              else some (val, 1 + numBytes)

def validDERSpan (startIdx endIdx total : Nat) : Prop :=
  startIdx ≤ endIdx ∧ endIdx ≤ total

theorem derDecodeLength_encodeLength_roundtrip (n : Nat) (rest : List Nat)
    (hn : n ≤ derMaxLen) :
    match derEncodeLength n with
    | none => False
    | some enc => derDecodeLength (enc ++ rest) = some (n, enc.length) := by
  unfold derEncodeLength
  unfold derMaxLen at hn ⊢
  have hnot : ¬ (n > 2147483647) := by omega
  simp only [hnot, ↓reduceIte]
  by_cases h1 : n < 128
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, derDecodeLength]
    have hlt256 : ¬ (n ≥ 256) := by omega
    simp only [hlt256, ↓reduceIte, h1, List.length_cons, List.length_nil]
  · by_cases h2 : n < 256
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append, derDecodeLength]
      have hn0 : (n == 0) = false := by
        cases hq : (n == 0)
        · rfl
        · have := beq_iff_eq.mp hq; omega
      have hlt256 : decide (n < 256) = true := decide_eq_true (by omega)
      have hge128 : ¬ (n < 128) := h1
      have hleMax : ¬ (n > 2147483647) := by omega
      simp [hn0, hlt256, hge128, hleMax, derMaxLen]
    · by_cases h3 : n < 65536
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append, derDecodeLength]
        have hhi0 : (n / 256 == 0) = false := by
          cases hq : (n / 256 == 0)
          · rfl
          · have := beq_iff_eq.mp hq; omega
        have hhiLt : decide (n / 256 < 256) = true := decide_eq_true (by omega)
        have hloLt : decide (n % 256 < 256) = true := decide_eq_true (by omega)
        have hrec : n / 256 * 256 + n % 256 = n := by omega
        have hleMax : ¬ (n > 2147483647) := by omega
        simp [hhi0, hhiLt, hloLt, hrec, h1, hleMax, derMaxLen]
      · by_cases h4 : n < 16777216
        · simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append, List.nil_append, derDecodeLength]
          have hb20 : (n / 65536 == 0) = false := by
            cases hq : (n / 65536 == 0)
            · rfl
            · have := beq_iff_eq.mp hq; omega
          have hb2Lt : decide (n / 65536 < 256) = true := decide_eq_true (by omega)
          have hb1Lt : decide (n % 65536 / 256 < 256) = true := decide_eq_true (by omega)
          have hb0Lt : decide (n % 256 < 256) = true := decide_eq_true (by omega)
          have hrec : (n / 65536 * 256 + n % 65536 / 256) * 256 + n % 256 = n := by omega
          have hleMax : ¬ (n > 2147483647) := by omega
          simp [hb20, hb2Lt, hb1Lt, hb0Lt, hrec, h1, hleMax, derMaxLen]
        · simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append, List.nil_append, derDecodeLength]
          have hb30 : (n / 16777216 == 0) = false := by
            cases hq : (n / 16777216 == 0)
            · rfl
            · have := beq_iff_eq.mp hq; omega
          have hb3Lt : decide (n / 16777216 < 256) = true := decide_eq_true (by omega)
          have hb2Lt : decide (n % 16777216 / 65536 < 256) = true := decide_eq_true (by omega)
          have hb1Lt : decide (n % 65536 / 256 < 256) = true := decide_eq_true (by omega)
          have hb0Lt : decide (n % 256 < 256) = true := decide_eq_true (by omega)
          have hrec : ((n / 16777216 * 256 + n % 16777216 / 65536) * 256 +
              n % 65536 / 256) * 256 + n % 256 = n := by omega
          have hleMax : ¬ (n > 2147483647) := by omega
          simp [hb30, hb3Lt, hb2Lt, hb1Lt, hb0Lt, hrec, h1, hleMax, derMaxLen]

#print axioms Spec.BoxProtocols.derDecodeLength_encodeLength_roundtrip

theorem derDecodeLength_rejects_indefinite (rest : List Nat) :
    derDecodeLength (128 :: rest) = none := by
  unfold derDecodeLength
  simp

#print axioms Spec.BoxProtocols.derDecodeLength_rejects_indefinite

theorem derDecodeLength_rejects_nonminimal_leading_zero (k : Nat) (rest : List Nat)
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    derDecodeLength ((128 + k) :: 0 :: rest) = none := by
  unfold derDecodeLength
  have hlt256 : ¬ (128 + k ≥ 256) := by omega
  have hge128 : ¬ (128 + k < 128) := by omega
  have hne128 : (128 + k == 128) = false := by
    cases hq : (128 + k == 128)
    · rfl
    · have := beq_iff_eq.mp hq; omega
  have hsub : 128 + k - 128 = k := by omega
  simp only [hlt256, hge128, hne128, Bool.false_eq_true, ↓reduceIte, hsub]
  by_cases hlen : (k == 0 || decide (k > 4) || decide ((0 :: rest).length < k)) = true
  · simp [hlen]
  · simp [hlen]

#print axioms Spec.BoxProtocols.derDecodeLength_rejects_nonminimal_leading_zero

theorem derDecodeLength_rejects_nonminimal_short_in_long (b : Nat) (rest : List Nat)
    (hb : b < 128) :
    derDecodeLength (129 :: b :: rest) = none := by
  unfold derDecodeLength
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hne0 : (b == 0) = false := by
      cases hq : (b == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp hq) hb0
    have hlt256 : decide (b < 256) = true := decide_eq_true (by omega)
    simp [hne0, hlt256, hb]

#print axioms Spec.BoxProtocols.derDecodeLength_rejects_nonminimal_short_in_long

end Spec.BoxProtocols
