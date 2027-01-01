import Spec.BoxProtocols
import Spec.GoModel.BoxAEAD
import Spec.GoModel.AuthBox
import Spec.Refinement.RootProtocols

set_option autoImplicit false

namespace Spec.Refinement.StreamHistory

open Spec.GoModel
open Spec.BoxProtocols
open Spec.Refinement.RootProtocols (boxStateToModel authStateToModel
  boxaead_streamStateMachine_refines_spec authbox_streamStateMachine_refines_spec)

/-- One decoded header and the abstract results of opening its body and checking the
    signed payload. `sigOK` includes acceptance of the signed payload layout. The
    trace does not model byte I/O, EOF probes, key erasure or application buffers. -/
structure Frame where
  kind : UInt8
  length : UInt32
  aeadOK : Bool
  sigOK : Bool

inductive Event where
  | delegate | data | rekey | final | rejected | closed
  deriving DecidableEq, Repr

/-- A release event, not a count of bytes returned by `Read`. Final can be empty. -/
def Event.releases : Event → Bool
  | .data | .final => true
  | _ => false

abbrev GoState := BoxAEAD.streamCoreState × AuthBox.authStreamState

structure Model where
  box : Spec.BoxProtocols.BoxStreamModel
  auth : Spec.BoxProtocols.AuthStreamModel
  maxPayload : Nat
  autoRekeyAt : Nat
  deriving DecidableEq, Repr

def toModel (st : GoState) : Model :=
  ⟨boxStateToModel st.1, authStateToModel st.2, st.1.MaxFramePayload.toNat,
    st.1.AutoRekeyAt.toNat⟩

private def goReject (box : BoxAEAD.streamCoreState) (auth : AuthBox.authStreamState) :
    GoState × Event :=
  (({ box with Closed := true }, { auth with Closed := true }), .rejected)

/-- The extracted reader-core steps in dispatch order. An AEAD failure never commits
    a transport step. After a successful open, an AuthBox rejection retains any
    transport advancement already made, then closes both sides. -/
def goStep (st : GoState) (f : Frame) : GoState × Event :=
  if st.1.Closed || st.2.Closed then (st, .closed)
  else if !(BoxAEAD.validateReadFrameHeaderCore st.1 ⟨f.length, f.kind⟩ st.2.ExpectDelegate).2 ||
      !f.aeadOK then
    goReject st.1 (AuthBox.stepDataOrFinalFrame st.2 f.kind false false).1
  else
    let box := BoxAEAD.stepStreamAfterFrameCore st.1 f.kind f.length
    if !box.2.2.2 then goReject box.1 st.2
    else if f.kind == 3 then
      let auth := AuthBox.stepDelegateFrame st.2 true f.sigOK
      if auth.2.2 then ((box.1, auth.1), .delegate) else goReject box.1 auth.1
    else if f.kind == 2 then
      let auth := AuthBox.stepRekeyFrame st.2 true
      if auth.2 then ((box.1, auth.1), .rekey) else goReject box.1 auth.1
    else
      let auth := AuthBox.stepDataOrFinalFrame st.2 f.kind true f.sigOK
      if auth.2.2.2 && auth.2.2.1 then
        ((box.1, auth.1), if f.kind == 1 then .final else .data)
      else goReject box.1 auth.1

private def lengthOK (kind length : Nat) (allowDelegate : Bool) : Bool :=
  if kind == 0 then decide (0 < length)
  else if kind == 1 then true
  else if kind == 2 then length == 0
  else if kind == 3 then allowDelegate && decide (0 < length)
  else false

private def headerOK (st : Model) (kind length : Nat) : Bool :=
  let b := st.box
  let atLimit := (st.autoRekeyAt != 0 && decide (st.autoRekeyAt ≤ b.seq)) ||
    (b.autoRekeyBytes != 0 && decide (b.autoRekeyBytes ≤ b.epochBytes))
  let countersOK := !((kind == 2) && (b.lastWasRekey || decide (boxMaxUint64 ≤ b.epoch))) &&
    !(((kind == 0) || (kind == 3)) && decide (boxMaxUint64 ≤ b.seq))
  boxStreamActive b && decide (length ≤ st.maxPayload) &&
    lengthOK kind length st.auth.expectDelegate && countersOK && !((kind != 2) && atLimit)

private def modelReject (st : Model) : Model × Event :=
  ({ st with box := { st.box with closed := true }, auth := { st.auth with closed := true } },
    .rejected)

/-- Independent Nat counters and `Spec.BoxProtocols` transitions. -/
def modelStep (st : Model) (f : Frame) : Model × Event :=
  let kind := f.kind.toNat
  if st.box.closed || st.auth.closed then (st, .closed)
  else if !headerOK st kind f.length.toNat || !f.aeadOK then modelReject st
  else
    let (box, ok) := boxStepStream st.box kind f.length.toNat
    let next := { st with box := box }
    if !ok then modelReject next
    else if kind == 3 then
      let (auth, _, ok) := authStepDelegate st.auth true f.sigOK
      let next := { next with auth := auth }
      if ok then (next, .delegate) else modelReject next
    else if kind == 2 then
      let (auth, ok) := authStepRekey st.auth true
      let next := { next with auth := auth }
      if ok then (next, .rekey) else modelReject next
    else
      let (auth, _, emit, ok) := authStepDataOrFinal st.auth kind true f.sigOK
      let next := { next with auth := auth }
      if ok && emit then (next, if kind == 1 then .final else .data) else modelReject next

private def run {S : Type} (step : S → Frame → S × Event) (st : S) :
    List Frame → S × List Event
  | [] => (st, [])
  | f :: fs =>
    let (next, ev) := step st f
    let (last, evs) := run step next fs
    (last, ev :: evs)

def runGo := run goStep

def runModel := run modelStep

private theorem u8Beq (a b : UInt8) : (a == b) = (a.toNat == b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [UInt8.toNat_inj]

private theorem u64Beq (a b : UInt64) : (a == b) = (a.toNat == b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [UInt64.toNat_inj]

private theorem goHeader_eq (b : BoxAEAD.streamCoreState) (a : AuthBox.authStreamState)
    (f : Frame) (hv : BoxAEAD.validStreamCoreState b = true) :
    (BoxAEAD.validateReadFrameHeaderCore b ⟨f.length, f.kind⟩ a.ExpectDelegate).2 =
      headerOK (toModel (b, a)) f.kind.toNat f.length.toNat := by
  have hlen : (Spec.GoModel.Runtime.u32ToInt f.length) = (f.length.toNat : Int) := rfl
  have hc : (18446744073709551615 : UInt64).toNat = boxMaxUint64 := rfl
  have hn : ¬ (f.length.toNat : Int) < 0 := by omega
  have hp : (0 : Int) < (f.length.toNat : Int) ↔ 0 < f.length.toNat := by omega
  have hz : ((f.length.toNat : Int) == 0) = (f.length.toNat == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  simp only [BoxAEAD.validateReadFrameHeaderCore, BoxAEAD.streamActiveCore, hv, Bool.true_and,
    BoxAEAD.streamCountersCanAdvanceCore, BoxAEAD.needsAutoRekeyCore,
    BoxAEAD.frameLenAllowedCore, hlen, hn, hp, hz, decide_false,
    Bool.false_eq_true, ↓reduceIte, u8Beq, u64Beq, bne, UInt32.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, hc, headerOK, toModel, boxStateToModel, authStateToModel,
    boxStreamActive, lengthOK, UInt8.reduceToNat, UInt64.reduceToNat, Nat.not_lt]
  have hw : decide (b.MaxFramePayload.toNat < f.length.toNat) =
      !decide (f.length.toNat ≤ b.MaxFramePayload.toNat) := by
    by_cases h : f.length.toNat ≤ b.MaxFramePayload.toNat <;> simp [h] <;> omega
  rw [hw]
  generalize (!b.Closed && !b.FinalSeen) = active
  generalize decide (f.length.toNat ≤ b.MaxFramePayload.toNat) = within
  generalize (if f.kind.toNat == 0 then decide (0 < f.length.toNat)
    else if f.kind.toNat == 1 then true
    else if f.kind.toNat == 2 then f.length.toNat == 0
    else if f.kind.toNat == 3 then a.ExpectDelegate && decide (0 < f.length.toNat)
    else false) = lenOK
  generalize (!((f.kind.toNat == 2) && (b.LastWasRekey || decide (boxMaxUint64 ≤ b.Epoch.toNat))) &&
    !(((f.kind.toNat == 0) || (f.kind.toNat == 3)) && decide (boxMaxUint64 ≤ b.Seq.toNat))) = countOK
  generalize (!(f.kind.toNat == 2) && (!(b.AutoRekeyAt.toNat == 0) &&
    decide (b.AutoRekeyAt.toNat ≤ b.Seq.toNat) || !(b.AutoRekeyBytes.toNat == 0) &&
    decide (b.AutoRekeyBytes.toNat ≤ b.EpochBytes.toNat))) = mustRekey
  cases active <;> cases within <;> cases lenOK <;> cases countOK <;> cases mustRekey <;> rfl

private theorem modelHeader_advances (s : Model) (f : Frame)
    (h : headerOK s f.kind.toNat f.length.toNat = true) :
    (boxStepStream s.box f.kind.toNat f.length.toNat).2 = true := by
  let k := f.kind.toNat
  change headerOK s k f.length.toNat = true at h
  change (boxStepStream s.box k f.length.toNat).2 = true
  simp only [headerOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hactive, _⟩, hlen⟩, hcounts⟩, _⟩ := h
  have hkind : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    by_cases h0 : k = 0
    · exact Or.inl h0
    by_cases h1 : k = 1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : k = 2
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : k = 3
    · exact Or.inr (Or.inr (Or.inr h3))
    · simp [lengthOK, h0, h1, h2, h3] at hlen
  rcases hkind with h0 | h1 | h2 | h3
  · have hseq : ¬ boxMaxUint64 ≤ s.box.seq := by simpa [h0] using hcounts
    simp [boxStepStream, validBoxFrameType, hactive, h0, hseq]
  · simp [boxStepStream, validBoxFrameType, hactive, h1]
  · have hr : (s.box.lastWasRekey || decide (boxMaxUint64 ≤ s.box.epoch)) = false := by
      simpa [h2] using hcounts.1
    simp [boxStepStream, validBoxFrameType, hactive, h2, hr]
  · have hseq : ¬ boxMaxUint64 ≤ s.box.seq := by simpa [h3] using hcounts
    simp [boxStepStream, validBoxFrameType, hactive, h3, hseq]

/-- After accepting a header, transport counter validation cannot reject the
    same frame again in the post-open transport step. This does not assume AEAD succeeds. -/
theorem accepted_header_can_advance
    (box : Spec.GoModel.BoxAEAD.streamCoreState) (auth : Spec.GoModel.AuthBox.authStreamState)
    (hv : BoxAEAD.validStreamCoreState box = true) (f : Frame)
    (h : (BoxAEAD.validateReadFrameHeaderCore box ⟨f.length, f.kind⟩ auth.ExpectDelegate).2 = true) :
    (Spec.GoModel.BoxAEAD.stepStreamAfterFrameCore box f.kind f.length).2.2.2 = true ∧
    (Spec.BoxProtocols.boxStepStream (boxStateToModel box) f.kind.toNat f.length.toNat).2 = true := by
  rw [goHeader_eq box auth f hv] at h
  have hs := modelHeader_advances (toModel (box, auth)) f h
  have he := (boxaead_streamStateMachine_refines_spec box hv f.kind f.length 0 0).2.1
  exact ⟨he.trans hs, hs⟩

#print axioms Spec.Refinement.StreamHistory.accepted_header_can_advance

private theorem close_valid (b : BoxAEAD.streamCoreState)
    (hv : BoxAEAD.validStreamCoreState b = true) :
    BoxAEAD.validStreamCoreState { b with Closed := true } = true := by
  simp [BoxAEAD.validStreamCoreState] at hv ⊢
  exact hv.1

private theorem step_config (b : BoxAEAD.streamCoreState) (f : Frame) :
    let next := (BoxAEAD.stepStreamAfterFrameCore b f.kind f.length).1
    next.MaxFramePayload = b.MaxFramePayload ∧ next.AutoRekeyAt = b.AutoRekeyAt := by
  unfold BoxAEAD.stepStreamAfterFrameCore
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩

private theorem reject_eq (b : BoxAEAD.streamCoreState) (a : AuthBox.authStreamState)
    (st : Model) (h : toModel (b, a) = st) :
    (toModel (goReject b a).1, (goReject b a).2) = modelReject st := by
  subst st
  rfl

private theorem goStep_refines (b : BoxAEAD.streamCoreState) (a : AuthBox.authStreamState)
    (f : Frame) (hv : BoxAEAD.validStreamCoreState b = true) :
    let g := goStep (b, a) f
    (toModel g.1, g.2) = modelStep (toModel (b, a)) f ∧
      BoxAEAD.validStreamCoreState g.1.1 = true := by
  let gBox := BoxAEAD.stepStreamAfterFrameCore b f.kind f.length
  let sBox := boxStepStream (boxStateToModel b) f.kind.toNat f.length.toNat
  have ⟨hbox, hok, hvalid, _⟩ :=
    boxaead_streamStateMachine_refines_spec b hv f.kind f.length 0 0
  have ⟨hmax, hat⟩ := step_config b f
  have stateEq (a' : AuthBox.authStreamState) (s : AuthStreamModel)
      (ha : authStateToModel a' = s) :
      toModel (gBox.1, a') = { (toModel (b, a)) with box := sBox.1, auth := s } := by
    simp only [toModel, gBox, sBox, hbox, ha, hmax, hat]
  have ⟨_, hdelegate, hdata, hrekey, _⟩ :=
    authbox_streamStateMachine_refines_spec false a f.kind true f.sigOK false
  have hfailed : (AuthBox.stepDataOrFinalFrame a f.kind false false).1 =
      { a with Closed := true } := by
    simp [AuthBox.stepDataOrFinalFrame, AuthBox.canVerifyDataOrFinalFrame]
  have hheader := goHeader_eq b a f hv
  dsimp only [goStep, modelStep, Prod.fst, Prod.snd]
  simp only [show (toModel (b, a)).box = boxStateToModel b from rfl,
    show (toModel (b, a)).auth = authStateToModel a from rfl,
    show (boxStateToModel b).closed = b.Closed from rfl,
    show (authStateToModel a).closed = a.Closed from rfl, hheader]
  split
  · exact ⟨rfl, hv⟩
  · split
    · simp only [hfailed]
      exact ⟨rfl, close_valid b hv⟩
    · simp only [hok]
      split
      · exact ⟨reject_eq _ _ _ (stateEq a _ rfl), close_valid _ hvalid⟩
      · simp only [u8Beq, UInt8.reduceToNat, hdelegate.2.2, hrekey.2,
          hdata.2.2.2, hdata.2.2.1]
        split
        · split
          · exact ⟨congrArg (·, Event.delegate) (stateEq _ _ hdelegate.1), hvalid⟩
          · exact ⟨reject_eq _ _ _ (stateEq _ _ hdelegate.1), close_valid _ hvalid⟩
        · split
          · split
            · exact ⟨congrArg (·, Event.rekey) (stateEq _ _ hrekey.1), hvalid⟩
            · exact ⟨reject_eq _ _ _ (stateEq _ _ hrekey.1), close_valid _ hvalid⟩
          · split
            · exact ⟨congrArg (·, _) (stateEq _ _ hdata.1), hvalid⟩
            · exact ⟨reject_eq _ _ _ (stateEq _ _ hdata.1), close_valid _ hvalid⟩

def initialModel (suite : BoxAEADSuiteSpec) (maxPayload : Nat)
    (auth : AuthStreamModel) : Model :=
  ⟨⟨0, 0, 0, suite.autoRekeyBytes, false, false, false⟩, auth, maxPayload, suite.autoRekeyAt⟩

private theorem init_preserves (id : UInt16) (limit : UInt32) (ephemeral : Bool)
    (h : (BoxAEAD.initStreamCoreState id limit).2.2 = true) :
    ∃ suite, lookupBoxAEADSuiteSpec id.toNat = some suite ∧ suite.streamAllowed = true ∧
      let b := (BoxAEAD.initStreamCoreState id limit).1
      BoxAEAD.validStreamCoreState b = true ∧
        toModel (b, AuthBox.initAuthStreamState ephemeral) =
          initialModel suite limit.toNat (authInit ephemeral) := by
  by_cases h1 : id = 1
  · subst id
    by_cases hl : (2147483610 : UInt32) < limit
    · simp [BoxAEAD.initStreamCoreState, BoxAEAD.lookupBoxAEADSuiteCore, hl] at h
    · have hle : limit ≤ 2147483610 := by
        simpa only [UInt32.not_lt] using hl
      refine ⟨_, rfl, rfl, ?_⟩
      simp [BoxAEAD.initStreamCoreState, BoxAEAD.lookupBoxAEADSuiteCore,
        BoxAEAD.validStreamCoreState, hl, hle]
      rfl
  · by_cases h2 : id = 2
    · subst id
      by_cases hl : (2147483594 : UInt32) < limit
      · simp [BoxAEAD.initStreamCoreState, BoxAEAD.lookupBoxAEADSuiteCore, hl] at h
      · have hle : limit ≤ 2147483594 := by
          simpa only [UInt32.not_lt] using hl
        refine ⟨_, rfl, rfl, ?_⟩
        simp [BoxAEAD.initStreamCoreState, BoxAEAD.lookupBoxAEADSuiteCore,
          BoxAEAD.validStreamCoreState, hl, hle]
        rfl
    · by_cases h6 : id = 6
      · subst id
        by_cases hl : (2147483594 : UInt32) < limit
        · simp [BoxAEAD.initStreamCoreState, BoxAEAD.lookupBoxAEADSuiteCore,
            BoxAEAD.lookupAESCTXSuiteCore, hl] at h
        · have hle : limit ≤ 2147483594 := by
            simpa only [UInt32.not_lt] using hl
          refine ⟨_, rfl, rfl, ?_⟩
          simp [BoxAEAD.initStreamCoreState, BoxAEAD.lookupBoxAEADSuiteCore,
            BoxAEAD.lookupAESCTXSuiteCore, BoxAEAD.validStreamCoreState, hl, hle]
          rfl
      · by_cases h5 : id = 5 <;>
          simp [BoxAEAD.initStreamCoreState, BoxAEAD.lookupBoxAEADSuiteCore,
            BoxAEAD.lookupAESCTXSuiteCore, h1, h2, h5, h6] at h

/-- Counters are tied to distinct events: signed release counts Data and Final
    only; accepting a transport rekey resets its counters without touching AuthBox. -/
structure FrameLaws (st : Model) (f : Frame) (next : Model) (e : Event) : Prop where
  signedCount : next.auth.chunkSeq = st.auth.chunkSeq + (if e.releases then 1 else 0)
  release : e.releases = true →
    f.aeadOK = true ∧ f.sigOK = true ∧ st.auth.expectDelegate = false ∧
      next.box.epoch = st.box.epoch ∧ (f.kind = 0 ∨ f.kind = 1)
  delegate : e = .delegate →
    f.kind = 3 ∧ f.aeadOK = true ∧ f.sigOK = true ∧ st.auth.expectDelegate = true ∧
      next.auth.expectDelegate = false ∧ next.auth.delegated = true
  delegateNotRearmed : next.auth.expectDelegate = true → st.auth.expectDelegate = true
  rekey : e = .rekey →
    f.kind = 2 ∧ f.aeadOK = true ∧ next.box.epoch = st.box.epoch + 1 ∧ next.box.seq = 0 ∧
      next.box.epochBytes = 0 ∧ next.box.lastWasRekey = true ∧ next.auth = st.auth
  final : e = .final → next.box.finalSeen = true ∧ next.auth.finalSeen = true ∧ next.box.closed = true
  rejected : e = .rejected → next.box.closed = true ∧ next.auth.closed = true
  absorbed : e = .closed → next = st ∧ (st.box.closed || st.auth.closed) = true

private theorem kindEq (f : Frame) (k : UInt8) (h : f.kind.toNat = k.toNat) : f.kind = k :=
  UInt8.toNat_inj.mp h

private theorem modelStep_laws (s : Model) (f : Frame) :
    let (next, e) := modelStep s f
    FrameLaws s f next e := by
  dsimp only [modelStep]
  split
  · rename_i h
    constructor <;> simp [Event.releases, h]
  · split
    · exact ⟨by simp [modelReject, Event.releases], by simp [modelReject, Event.releases],
        by simp [modelReject], id, by simp [modelReject], by simp [modelReject],
        fun _ => ⟨rfl, rfl⟩, by simp [modelReject]⟩
    · rename_i hgate
      have hae : f.aeadOK = true := by cases h : f.aeadOK <;> simp_all
      have hactive : boxStreamActive s.box = true := by
        simp [headerOK, Bool.and_eq_true] at hgate
        exact hgate.1.1.1.1.1
      generalize hb : boxStepStream s.box f.kind.toNat f.length.toNat = transport
      obtain ⟨b, ok⟩ := transport
      dsimp only
      split
      · exact ⟨by simp [modelReject, Event.releases], by simp [modelReject, Event.releases],
          by simp [modelReject], id, by simp [modelReject], by simp [modelReject],
          fun _ => ⟨rfl, rfl⟩, by simp [modelReject]⟩
      · rename_i htransport
        have hok : (boxStepStream s.box f.kind.toNat f.length.toNat).2 = true := by
          rw [hb]
          cases ok <;> simp_all
        split
        · rename_i hdel
          have h3 : f.kind = 3 := kindEq f 3 (eq_of_beq hdel)
          unfold authStepDelegate
          simp only [Bool.not_true, Bool.false_or]
          split
          · constructor <;> simp [modelReject, Event.releases]
          · rename_i hguard
            have hx : s.auth.expectDelegate = true := by
              cases he : s.auth.expectDelegate <;> simp_all
            cases hs : f.sigOK
            · constructor <;> simp [hs, modelReject, Event.releases]
            · constructor <;> simp [hs, modelReject, Event.releases, hx, h3, hae]
        · split
          · rename_i hr
            have h2 : f.kind = 2 := kindEq f 2 (eq_of_beq hr)
            have hnat : f.kind.toNat = 2 := eq_of_beq hr
            have hguard : (s.box.lastWasRekey || decide (boxMaxUint64 ≤ s.box.epoch)) = false := by
              cases h : (s.box.lastWasRekey || decide (boxMaxUint64 ≤ s.box.epoch))
              · rfl
              · simp [boxStepStream, hactive, hnat, validBoxFrameType, h] at hok
            have hbox : b = { s.box with
                epoch := s.box.epoch + 1, seq := 0, epochBytes := 0, lastWasRekey := true } := by
              have he := congrArg Prod.fst hb
              simpa [boxStepStream, hactive, hnat, validBoxFrameType, hguard] using he.symm
            unfold authStepRekey
            simp only [Bool.not_true, Bool.false_or]
            split <;> constructor <;>
              simp [h2, hae, hbox, modelReject, Event.releases]
          · unfold authStepDataOrFinal
            simp only [Bool.not_true, Bool.false_or]
            split
            · constructor <;> simp [modelReject, Event.releases]
            · rename_i hguard
              have hx : s.auth.expectDelegate = false := by
                cases he : s.auth.expectDelegate <;> simp_all
              have hkind : f.kind.toNat = 0 ∨ f.kind.toNat = 1 := by
                by_cases h0 : f.kind.toNat = 0
                · exact Or.inl h0
                · by_cases h1 : f.kind.toNat = 1
                  · exact Or.inr h1
                  · simp [bne, h0, h1] at hguard
              cases hs : f.sigOK
              · constructor <;> simp [hs, modelReject, Event.releases]
              · rcases hkind with h0 | h1
                · have hf : f.kind = 0 := kindEq f 0 h0
                  have hseq : ¬ boxMaxUint64 ≤ s.box.seq := by
                    intro hm
                    simp [boxStepStream, validBoxFrameType, hactive, h0, hm] at hok
                  have hEpoch : b.epoch = s.box.epoch := by
                    have he := congrArg (fun p => p.1.epoch) hb
                    simpa [boxStepStream, validBoxFrameType, hactive, h0, hseq] using he.symm
                  constructor <;> simp [hs, h0, hf, hae, hx, hEpoch, Event.releases]
                · have hf : f.kind = 1 := kindEq f 1 h1
                  have hbox : b = { s.box with
                      lastWasRekey := false, finalSeen := true, closed := true } := by
                    have he := congrArg Prod.fst hb
                    simpa [boxStepStream, validBoxFrameType, hactive, h1] using he.symm
                  constructor <;> simp [hs, h1, hf, hae, hx, hbox, Event.releases]

/-- Every input, including every attempted input after closure, has a step and an event. -/
inductive TraceLaws : Model → List Frame → Model → List Event → Prop
  | nil (st : Model) : TraceLaws st [] st []
  | cons {st next last : Model} {f : Frame} {fs : List Frame} {e : Event} {es : List Event} :
      modelStep st f = (next, e) →
      FrameLaws st f next e →
      TraceLaws next fs last es →
      TraceLaws st (f :: fs) last (e :: es)

private theorem modelRun_laws (st : Model) (frames : List Frame) :
    let r := runModel st frames
    TraceLaws st frames r.1 r.2 ∧ r.1.auth.chunkSeq = st.auth.chunkSeq +
      (r.2.filter Event.releases).length := by
  induction frames generalizing st with
  | nil => exact ⟨TraceLaws.nil st, by simp [runModel, run]⟩
  | cons f fs ih =>
    generalize h : modelStep st f = result
    rcases result with ⟨next, e⟩
    have hs := modelStep_laws st f
    rw [h] at hs
    obtain ⟨ht, hc⟩ := ih next
    simp only [runModel, run, h]
    refine ⟨TraceLaws.cons h hs ht, ?_⟩
    change (runModel next fs).1.auth.chunkSeq =
      st.auth.chunkSeq + ((e :: (runModel next fs).2).filter Event.releases).length
    rw [hc, hs.signedCount]
    cases he : e.releases <;> simp [he, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem goRun_refines (st : GoState) (frames : List Frame)
    (hv : BoxAEAD.validStreamCoreState st.1 = true) :
    let g := runGo st frames
    (toModel g.1, g.2) = runModel (toModel st) frames ∧
      BoxAEAD.validStreamCoreState g.1.1 = true := by
  induction frames generalizing st with
  | nil => exact ⟨rfl, hv⟩
  | cons f fs ih =>
    have hs := goStep_refines st.1 st.2 f hv
    change (toModel (goStep st f).1, (goStep st f).2) = modelStep (toModel st) f ∧
      BoxAEAD.validStreamCoreState (goStep st f).1.1 = true at hs
    generalize h : goStep st f = result
    rcases result with ⟨next, e⟩
    rw [h] at hs
    obtain ⟨he, hval⟩ := hs
    obtain ⟨ht, hv'⟩ := ih next hval
    simp only [runGo, runModel, run, h, ← he]
    exact ⟨congrArg (fun r : Model × List Event => (r.1, e :: r.2)) ht, hv'⟩

/-- Every finite history from a successful transport and authentication initialization
    matches the independent replay, event for event and in its entire final state.
    The same induction establishes the per-frame laws and the cumulative signed count. -/
theorem initialized_history_refines (id : UInt16) (limit : UInt32) (ephemeral : Bool)
    (frames : List Frame) (h : (Spec.GoModel.BoxAEAD.initStreamCoreState id limit).2.2 = true) :
    ∃ suite, Spec.BoxProtocols.lookupBoxAEADSuiteSpec id.toNat = some suite ∧
      suite.streamAllowed = true ∧
      let st := initialModel suite limit.toNat (Spec.BoxProtocols.authInit ephemeral)
      let g := runGo ((Spec.GoModel.BoxAEAD.initStreamCoreState id limit).1,
        Spec.GoModel.AuthBox.initAuthStreamState ephemeral) frames
      (toModel g.1, g.2) = runModel st frames ∧
      TraceLaws st frames (toModel g.1) g.2 ∧
      g.1.2.ChunkSeq.toNat = (g.2.filter Event.releases).length ∧
      Spec.GoModel.BoxAEAD.validStreamCoreState g.1.1 = true := by
  obtain ⟨suite, hlookup, hstream, hv, hinit⟩ := init_preserves id limit ephemeral h
  obtain ⟨hr, hlast⟩ := goRun_refines
    ((BoxAEAD.initStreamCoreState id limit).1, AuthBox.initAuthStreamState ephemeral) frames hv
  rw [hinit] at hr
  obtain ⟨ht, hc⟩ := modelRun_laws (initialModel suite limit.toNat (authInit ephemeral)) frames
  rw [← hr] at ht hc
  exact ⟨suite, hlookup, hstream, hr, ht, by simpa [initialModel, authInit, toModel, authStateToModel]
    using hc, hlast⟩

#print axioms Spec.Refinement.StreamHistory.initialized_history_refines

private theorem run_append {S : Type} (step : S → Frame → S × Event) (st : S)
    (pre suffix : List Frame) :
    run step st (pre ++ suffix) =
      let first := run step st pre
      let last := run step first.1 suffix
      (last.1, first.2 ++ last.2) := by
  induction pre generalizing st with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.cons_append, run, ih]

private theorem goRun_closed (st : GoState) (suffix : List Frame)
    (h : (st.1.Closed || st.2.Closed) = true) :
    runGo st suffix = (st, List.replicate suffix.length .closed) := by
  induction suffix with
  | nil => rfl
  | cons f fs ih =>
    simp [runGo, run, goStep, h, show run goStep st fs = _ from ih, List.replicate_succ]

/-- Rejection or Final at the next position makes all subsequent frames inert,
    regardless of their contents or authentication bits. -/
theorem terminal_suffix
    (box : Spec.GoModel.BoxAEAD.streamCoreState) (auth : Spec.GoModel.AuthBox.authStreamState)
    (hv : BoxAEAD.validStreamCoreState box = true) (pre suffix : List Frame) (f : Frame)
    (h : let e := (goStep (runGo (box, auth) pre).1 f).2
      e = .rejected ∨ e = .final) :
    let g := runGo (box, auth) (pre ++ [f])
    let nextBox : Spec.BoxProtocols.BoxStreamModel := boxStateToModel g.1.1
    nextBox.closed = true ∧
      runGo (box, auth) (pre ++ f :: suffix) =
        (g.1, g.2 ++ List.replicate suffix.length .closed) := by
  have hp := (goRun_refines (box, auth) pre hv).2
  let before := (runGo (box, auth) pre).1
  let next := goStep before f
  have hr := (goStep_refines before.1 before.2 f hp).1
  change (toModel next.1, next.2) = modelStep (toModel before) f at hr
  have hl := modelStep_laws (toModel before) f
  rw [← hr] at hl
  have hclosed : next.1.1.Closed = true := by
    rcases h with he | he
    · exact (hl.rejected he).1
    · exact (hl.final he).2.2
  have hs := goRun_closed next.1 suffix (by simp [hclosed])
  change (boxStateToModel (run goStep (box, auth) (pre ++ [f])).1.1).closed = true ∧
    run goStep (box, auth) (pre ++ f :: suffix) =
      ((run goStep (box, auth) (pre ++ [f])).1,
        (run goStep (box, auth) (pre ++ [f])).2 ++ List.replicate suffix.length .closed)
  rw [run_append goStep _ pre [f], run_append goStep _ pre (f :: suffix)]
  change next.1.1.Closed = true ∧
    ((runGo next.1 suffix).1, (runGo (box, auth) pre).2 ++ next.2 :: (runGo next.1 suffix).2) =
    (next.1, ((runGo (box, auth) pre).2 ++ [next.2]) ++ List.replicate suffix.length .closed)
  simp [hclosed, hs, List.append_assoc]

#print axioms Spec.Refinement.StreamHistory.terminal_suffix

private def suite6 : BoxAEADSuiteSpec := (lookupBoxAEADSuiteSpec 6).get (by decide)

private def dataFrame : Frame := ⟨0, 3400, true, true⟩
private def finalFrame : Frame := ⟨1, 3397, true, true⟩
private def rekeyFrame : Frame := ⟨2, 0, true, false⟩
private def delegateFrame : Frame := ⟨3, 5400, true, true⟩

private def agrees (g : GoState × List Event) (s : Model × List Event) : Prop :=
  (toModel g.1, g.2) = s

/-- Direct signing and delegated signing both reach Final. In the delegated case,
    two real rekeys reset the transport sequence without resetting the signed count. -/
theorem successful_histories :
    let direct := [dataFrame, finalFrame]
    let delegated := [delegateFrame, dataFrame, rekeyFrame, dataFrame, rekeyFrame,
      dataFrame, finalFrame, dataFrame]
    let b := Spec.GoModel.BoxAEAD.initStreamCoreState 6 8192
    let d := runGo (b.1, Spec.GoModel.AuthBox.initAuthStreamState false) direct
    let e := runGo (b.1, Spec.GoModel.AuthBox.initAuthStreamState true) delegated
    b.2.2 = true ∧
    agrees d (runModel (initialModel suite6 8192 (Spec.BoxProtocols.authInit false)) direct) ∧
    agrees e (runModel (initialModel suite6 8192 (Spec.BoxProtocols.authInit true)) delegated) ∧
    d.2 = [.data, .final] ∧ d.1.2.ChunkSeq = 2 ∧ !d.1.2.Delegated = true ∧
    e.2 = [.delegate, .data, .rekey, .data, .rekey, .data, .final, .closed] ∧
    e.1.1.Epoch = 2 ∧ e.1.1.Seq = 1 ∧ e.1.1.EpochBytes = 3400 ∧ e.1.2.ChunkSeq = 4 ∧
    e.1.2.Delegated = true ∧ e.1.1.Closed = true ∧ e.1.2.FinalSeen = true := by
  dsimp only
  refine ⟨by decide, rfl, rfl, ?_⟩
  decide

#print axioms Spec.Refinement.StreamHistory.successful_histories

/-- Failed authentication never releases the failed chunk or a later frame.
    The transport sequence distinguishes an AEAD failure from a signature failure. -/
theorem authentication_failure_histories :
    let aeadBad := [dataFrame, { dataFrame with aeadOK := false }, finalFrame]
    let sigBad := [dataFrame, { dataFrame with sigOK := false }, finalFrame]
    let finalBad := [dataFrame, { finalFrame with sigOK := false }, dataFrame]
    let b := (Spec.GoModel.BoxAEAD.initStreamCoreState 6 8192).1
    let a := Spec.GoModel.AuthBox.initAuthStreamState false
    let s := initialModel suite6 8192 (Spec.BoxProtocols.authInit false)
    let x := runGo (b, a) aeadBad
    let y := runGo (b, a) sigBad
    let z := runGo (b, a) finalBad
    agrees x (runModel s aeadBad) ∧ agrees y (runModel s sigBad) ∧ agrees z (runModel s finalBad) ∧
    x.2 = [.data, .rejected, .closed] ∧ y.2 = x.2 ∧ z.2 = x.2 ∧
    x.1.1.Seq = 1 ∧ y.1.1.Seq = 2 ∧
    x.1.2.ChunkSeq = 1 ∧ y.1.2.ChunkSeq = 1 ∧ z.1.2.ChunkSeq = 1 ∧
    x.1.1.Closed = true ∧ x.1.2.Closed = true ∧ y.1.1.Closed = true ∧ y.1.2.Closed = true ∧
    z.1.1.FinalSeen = true ∧ z.1.2.FinalSeen = false ∧ z.1.2.Closed = true := by
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  decide

#print axioms Spec.Refinement.StreamHistory.authentication_failure_histories

/-- Missing, forged and duplicate delegation, consecutive rekeys, and an invalid
    header all terminate without releasing another chunk. -/
theorem protocol_rejection_histories :
    let b := (Spec.GoModel.BoxAEAD.initStreamCoreState 6 8192).1
    let a := Spec.GoModel.AuthBox.initAuthStreamState true
    let s := initialModel suite6 8192 (Spec.BoxProtocols.authInit true)
    let missing := [dataFrame, delegateFrame, finalFrame]
    let forged := [{ delegateFrame with sigOK := false }, dataFrame]
    let duplicate := [delegateFrame, delegateFrame, dataFrame]
    let repeated := [delegateFrame, rekeyFrame, rekeyFrame, finalFrame]
    let earlyRekey := [rekeyFrame, delegateFrame, dataFrame]
    let badHeader := [{ dataFrame with kind := 4 }, delegateFrame, finalFrame]
    let w := runGo (b, a) missing
    let x := runGo (b, a) forged
    let y := runGo (b, a) duplicate
    let z := runGo (b, a) repeated
    let q := runGo (b, a) earlyRekey
    let r := runGo (b, a) badHeader
    agrees w (runModel s missing) ∧ agrees x (runModel s forged) ∧
    agrees y (runModel s duplicate) ∧ agrees z (runModel s repeated) ∧
    agrees q (runModel s earlyRekey) ∧ agrees r (runModel s badHeader) ∧
    w.2 = [.rejected, .closed, .closed] ∧ x.2 = [.rejected, .closed] ∧
    y.2 = [.delegate, .rejected, .closed] ∧ z.2 = [.delegate, .rekey, .rejected, .closed] ∧
    q.2 = [.rejected, .closed, .closed] ∧ r.2 = [.rejected, .closed, .closed] ∧
    w.1.2.ChunkSeq = 0 ∧ x.1.2.Delegated = false ∧ y.1.1.Seq = 1 ∧
    z.1.1.Epoch = 1 ∧ z.1.1.Seq = 0 ∧ z.1.2.ChunkSeq = 0 ∧
    q.1.1.Epoch = 1 ∧ q.1.2.ChunkSeq = 0 ∧ r.1.1.Seq = 0 := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide

#print axioms Spec.Refinement.StreamHistory.protocol_rejection_histories

end Spec.Refinement.StreamHistory
