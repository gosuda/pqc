import Spec.Refinement.RootProtocols
import Spec.BoxProtocols
import Spec.GoModel.CascadeV3

set_option autoImplicit false

namespace Spec.BoxProtocols

-- Independent receive-epoch transition, with natural-number slot identifiers
-- and grace counts. No dependency on generated records, flags or arithmetic.
structure CascadeReceiveModel where
  current : Nat
  previous : Option (Nat × Nat)
  pending : Option Nat
  confirmed : Bool

inductive CascadeReceiveSlot where
  | current | previous | pending

def cascadeReceiveCommit (s : CascadeReceiveModel) (slot : CascadeReceiveSlot)
    (window : Nat) : Option CascadeReceiveModel :=
  match slot with
  | .current =>
    let prev := s.previous.bind fun (epoch, grace) =>
      if grace ≤ 1 then none else some (epoch, grace - 1)
    some { s with previous := prev, confirmed := true }
  | .previous => s.previous.map fun _ => { s with confirmed := true }
  | .pending => s.pending.map fun epoch => ⟨epoch, some (s.current, 2 * window), none, true⟩

end Spec.BoxProtocols

namespace Spec.Refinement.CascadeHistory

open Spec.GoModel.CascadeV3
open Spec.BoxProtocols
open Spec.Refinement.RootProtocols (replayToModel cascadev3_replayWindow_refines_spec)

-- One session's receive direction. The other peer has its own history and bitmap.
-- An input names a decoded full epoch, not the two masked epoch bits on the wire.
-- Go supplies the tag, framing and ratchet validation decisions. This model
-- observes committed core output, not bytes or key copies. Failed tag/parse/
-- confirmation checks can change a candidate cipher cache, or be preceded by a
-- mode acquisition, neither of which marks replay or promotes a slot.
-- The authenticated transition projects the successful slot/key installation
-- path. Post-authentication backend installation errors (which can follow a
-- real mark), pending StreamReader bytes, I/O, locking and erasure stay in Go.
structure Slot where
  replay : replayWindow
  segment : pqsEpochRecvState := {}

private def Slot.input (slot : Slot) (seq : UInt64) (auth : Bool) : pqsEpochOpenInput :=
  { PktSeq := seq, ReplayWindow := slot.replay.size, AEADOK := auth }

private def Slot.core (slot : Slot) (epoch : UInt32) : pqsEpochRecvState :=
  { slot.segment with
    Active := true
    Epoch := epoch
    ReplayInitialized := slot.replay.initialized
    ReplayHighest := slot.replay.highest }

structure State where
  session : pqsSessionCoreState
  recv : pqsStreamCoreState := {}
  send : pqsStreamCoreState := {}
  -- Indexed by full epoch: changing slot roles moves the associated bitmap and
  -- segment state, never resets them. Retired values are inaccessible.
  slots : UInt32 → Slot

inductive Input where
  | datagramMode
  | streamRole (writer : Bool)
  | nextPSK
  | openPacket (epoch : UInt32) (seq : UInt64) (auth frameOK : Bool)
  | recvInit (epoch : UInt32) (seq : UInt64) (auth parsed : Bool)
      (id : UInt32) (localStaticLower : Bool)
  | recvResponse (epoch : UInt32) (seq : UInt64) (auth parsed : Bool)
      (id newEpoch : UInt32) (confirmOK : Bool)
  | sendInit (id : UInt32)
  | sendResponse (id : UInt32)
  | seal (auth : Bool)
  | streamFrame (writer : Bool) (frame : UInt8) (auth : Bool)
  | endStream (writer : Bool)
  | destroy

inductive Output where
  | none
  | psk
  | packet (epoch : UInt32) (seq : UInt64)
  | sealed
  | stream (writer : Bool)
  deriving DecidableEq

def initial (hs : pqsHandshakeState) (window : UInt64) : State :=
  { session := (stepHandshakeSplitCore hs).2
    slots := fun _ => { replay := newReplayWindow window } }

private def put (slots : UInt32 → Slot) (epoch : UInt32) (slot : Slot) : UInt32 → Slot :=
  fun e => if e = epoch then slot else slots e

inductive Kind where
  | current | previous | pending
  deriving DecidableEq

private def route (s : pqsSessionCoreState) (epoch : UInt32) : Option Kind :=
  if s.HasPendingRecvEpoch && epoch == s.PendingRecvEpoch then some .pending
  else if epoch == s.CurEpoch then some .current
  else if s.HasPrevEpoch && epoch == s.PrevEpoch then some .previous
  else none

private def epochAuth (s : pqsSessionCoreState) (kind : Kind) (window : UInt64) : pqsSessionStep :=
  match kind with
  | .pending => stepDatagramPromotePendingCore s window
  | .current => stepDatagramEpochAuthCore s false
  | .previous => stepDatagramEpochAuthCore s true

inductive Control where
  | ordinary
  | init (id : UInt32) (localStaticLower : Bool)
  | response (id epoch : UInt32) (confirmOK : Bool)

def receiveModel (s : pqsSessionCoreState) : CascadeReceiveModel :=
  ⟨s.CurEpoch.toNat,
   if s.HasPrevEpoch then some (s.PrevEpoch.toNat, s.PrevEpochGraceLeft.toNat) else none,
   if s.HasPendingRecvEpoch then some s.PendingRecvEpoch.toNat else none,
   s.PeerConfirmed⟩

private def Kind.spec (kind : Kind) : CascadeReceiveSlot :=
  match kind with
  | .current => .current
  | .previous => .previous
  | .pending => .pending

/-- After header matching and authentication, the extracted core agrees with
    the independent slot transition on acceptance, epoch IDs, confirmation and
    grace. The caller's mode and liveness gate precedes this transition. -/
theorem epoch_commit_simulates_spec (s : Spec.GoModel.CascadeV3.pqsSessionCoreState) (kind : Kind)
    (window : UInt64) (bound : window.toNat ≤ 128)
    (live : s.Failed = false) (mode : s.Mode = modeCoreDatagram) :
    let out := epochAuth s kind window
    (if out.Accepted then some (receiveModel out.Next) else none) =
      Spec.BoxProtocols.cascadeReceiveCommit (receiveModel s) kind.spec window.toNat := by
  have h2 : (2 * window).toNat = 2 * window.toNat := by
    rw [UInt64.toNat_mul]
    change 2 * window.toNat % 18446744073709551616 = 2 * window.toNat
    exact Nat.mod_eq_of_lt (by omega)
  have sub (h : ¬ (s.PrevEpochGraceLeft ≤ 1)) :
      (s.PrevEpochGraceLeft - 1).toNat = s.PrevEpochGraceLeft.toNat - 1 := by
    rw [UInt64.le_iff_toNat_le] at h
    rw [UInt64.toNat_sub]
    have hlim : s.PrevEpochGraceLeft.toNat < 2 ^ 64 := s.PrevEpochGraceLeft.toBitVec.isLt
    have hone : (1 : UInt64).toNat = 1 := rfl
    rw [hone]
    rw [show (2 ^ 64 - 1 + s.PrevEpochGraceLeft.toNat) =
      2 ^ 64 + (s.PrevEpochGraceLeft.toNat - 1) by change ¬ s.PrevEpochGraceLeft.toNat ≤ 1 at h; omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  cases kind with
  | current =>
    by_cases hp : s.HasPrevEpoch = true
    · by_cases hgrace : s.PrevEpochGraceLeft ≤ 1
      · have hg : s.PrevEpochGraceLeft.toNat ≤ 1 := UInt64.le_iff_toNat_le.mp hgrace
        simp [epochAuth, Kind.spec, stepDatagramEpochAuthCore, live, mode, modeCoreDatagram,
          receiveModel, cascadeReceiveCommit, hp, hgrace, hg]
      · have hg : ¬ s.PrevEpochGraceLeft.toNat ≤ 1 :=
          fun h => hgrace (UInt64.le_iff_toNat_le.mpr h)
        simp [epochAuth, Kind.spec, stepDatagramEpochAuthCore, live, mode, modeCoreDatagram,
          receiveModel, cascadeReceiveCommit, hp, hgrace, hg, sub hgrace]
    · simp [epochAuth, Kind.spec, stepDatagramEpochAuthCore, live, mode, modeCoreDatagram,
        receiveModel, cascadeReceiveCommit, Bool.eq_false_iff.mpr hp]
  | previous =>
    cases hp : s.HasPrevEpoch <;> simp [epochAuth, Kind.spec, stepDatagramEpochAuthCore,
      live, mode, modeCoreDatagram, receiveModel, cascadeReceiveCommit, hp]
  | pending =>
    have hwin : ¬ ((128 : UInt64) < window) := fun h => by
      have hlt : (128 : UInt64).toNat < window.toNat := UInt64.lt_iff_toNat_lt.mp h
      change 128 < window.toNat at hlt
      omega
    cases hp : s.HasPendingRecvEpoch <;> cases hs : s.PendingSwitchSend <;>
      simp [epochAuth, Kind.spec, stepDatagramPromotePendingCore, live, mode, modeCoreDatagram,
        receiveModel, cascadeReceiveCommit, hp, hs, h2, hwin]

#print axioms Spec.Refinement.CascadeHistory.epoch_commit_simulates_spec

private def dispatch (s : pqsSessionCoreState) (kind : Kind) (control : Control) : pqsSessionStep :=
  match control with
  | .ordinary => { Next := s, Accepted := true }
  | .init id lower =>
    if kind = .previous then { Next := s, Accepted := true }
    else stepKEMRatchetInitRecvCore s id lower
  | .response id epoch confirm =>
    if kind = .previous then { Next := s }
    else stepKEMRatchetRespRecvCore s id epoch confirm

-- The Go wrapper checks the bitmap before calling the epoch-open core, with
-- AlreadySeen=false. A speculative control transition is committed only once
-- its validation and authentication gates have passed.
private def packet (s : State) (epoch : UInt32) (seq : UInt64) (auth parsed : Bool)
    (control : Control) : State × Output :=
  match route s.session epoch with
  | none => (s, .none)
  | some kind =>
    let slot := s.slots epoch
    let opened := stepEpochRecvOpenCore (slot.core epoch) (slot.input seq auth)
    let next := epochAuth s.session kind slot.replay.size
    let dispatched := dispatch next.Next kind control
    if parsed && replayWindow_check slot.replay seq && opened.Accepted && next.Accepted &&
        dispatched.Accepted then
      ({ s with
         session := dispatched.Next
         slots := put s.slots epoch ⟨replayWindow_mark slot.replay seq, opened.Next⟩ }, .packet epoch seq)
    else (s, .none)

private def stream (s : State) (writer : Bool) (frame : UInt8) (auth : Bool) : State × Output :=
  if s.session.Mode != modeCoreStream || !(if writer then s.session.HasStreamWriter else s.session.HasStreamReader) then
    (s, .none)
  else if writer then
    let step := stepStreamSendFrameCore s.send frame auth
    ({ s with send := step.Next }, if step.Accepted && !step.NoOp then .stream true else .none)
  else
    let step := stepStreamRecvFrameCore s.recv frame auth
    ({ s with recv := step.Next, session := { s.session with
      PeerConfirmed := s.session.PeerConfirmed || step.PeerJustConfirmed } },
      if step.Accepted && frame == frameCoreData then .stream false else .none)

-- The Go front end can reject an input without calling the core. Stream
-- half-close affects only its role; a datagram Close is an event, not session
-- destruction. SendInit/SendResponse model ratchet state commits, not their
-- enclosing seal/I/O; a receive observes the authenticated commit, not payload.
def step (s : State) (input : Input) : State × Output :=
  if s.session.Failed then (s, .none)
  else match input with
  | .datagramMode => ({ s with session := (stepAcquireDatagramModeCore s.session).Next }, .none)
  | .streamRole writer => ({ s with session := (stepAcquireStreamRoleCore s.session writer).Next }, .none)
  | .nextPSK => (s, if canExportNextPSKCore s.session then .psk else .none)
  | .openPacket epoch seq auth parsed => packet s epoch seq auth parsed .ordinary
  | .recvInit epoch seq auth parsed id lower => packet s epoch seq auth parsed (.init id lower)
  | .recvResponse epoch seq auth parsed id newEpoch confirm =>
    packet s epoch seq auth parsed (.response id newEpoch confirm)
  | .sendInit id => ({ s with session := (stepKEMRatchetInitSendCore s.session id).Next }, .none)
  | .sendResponse id => ({ s with session := (stepKEMRatchetRespSendCore s.session id).Next }, .none)
  | .seal auth =>
    let next := stepDatagramSealCore s.session auth
    -- A send failure terminates that direction, not PSK export on the Go
    -- Session. Keep the receive/session flags separate from the send failure.
    if s.send.Failed then (s, .none)
    else ({ s with
            session := { next.Next with Failed := false }
            send := { s.send with Failed := next.Next.Failed } },
          if next.Accepted then .sealed else .none)
  | .streamFrame writer frame auth => stream s writer frame auth
  | .endStream writer =>
    if s.session.Mode != modeCoreStream ||
        !(if writer then s.session.HasStreamWriter else s.session.HasStreamReader) then (s, .none)
    else if writer then ({ s with send := { s.send with Closed := true } }, .none)
    else ({ s with recv := { s.recv with Closed := true } }, .none)
  | .destroy => ({ s with session := { s.session with Failed := true } }, .none)

-- Post-split trace. The initial successful split is not a trusted arbitrary
-- session state. Run retains both the final state and the observations in order.
def run (s : State) : List Input → State × List Output
  | [] => (s, [])
  | i :: is =>
    let (next, obs) := step s i
    let (last, rest) := run next is
    (last, obs :: rest)

private theorem mark_preserves_rejection (w : ReplayWindowModel) (old current : Nat)
    (hsize : w.size ≤ 128) (hreject : replayCheckModel w old = false) :
    replayCheckModel (replayMarkModel w current) old = false := by
  unfold replayCheckModel at hreject
  split at hreject
  · contradiction
  rename_i hstarted
  have hi : w.initialized = true := by cases h : w.initialized <;> simp_all
  have ho : old ≤ w.highest := by
    simp [hi] at hstarted
    omega
  have lowOrBit : w.size ≤ w.highest - old ∨ w.bitmap.getLsbD (w.highest - old) = true := by
    dsimp at hreject
    by_cases h : w.size ≤ w.highest - old
    · exact Or.inl h
    · exact Or.inr (by simpa [h] using hreject)
  by_cases advance : w.highest < current
  · have hco : old ≤ current := by omega
    simp only [replayMarkModel, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, advance,
      replayCheckModel, show ¬ current < old by omega, decide_false, Bool.false_or]
    by_cases low : w.size ≤ current - old
    · simp [low]
    · have hshift : ¬ 128 ≤ current - w.highest := by omega
      have hdiff : current - old < 128 := by omega
      have hd : current - old - (current - w.highest) = w.highest - old := by omega
      have hb := lowOrBit.resolve_left (by omega)
      have hs : ¬ current - old < current - w.highest := by omega
      simp [low, hshift, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hdiff, hd, hb, hs]
  · simp only [replayMarkModel, hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, advance]
    by_cases hl : w.size ≤ w.highest - old
    · split <;> simp [replayCheckModel, hi, show ¬ w.highest < old by omega, hl]
    · have hb := lowOrBit.resolve_left hl
      split <;> simp [replayCheckModel, hi, show ¬ w.highest < old by omega, hl, hb, BitVec.getLsbD_or]

private def Shape (w : replayWindow) : Prop :=
  w.bitmap.size = 2 ∧ 1 ≤ w.size.toNat ∧ w.size.toNat ≤ 128

private theorem new_shape (window : UInt64) : Shape (newReplayWindow window) := by
  unfold newReplayWindow
  split
  · exact ⟨rfl, by decide, by decide⟩
  · rename_i h
    simp [Bool.or_eq_false_iff, UInt64.lt_iff_toNat_lt] at h
    have h0 : window.toNat ≠ 0 := by
      intro hz
      exact h.1 (UInt64.toNat_inj.mp hz)
    change _ ∧ 1 ≤ window.toNat ∧ window.toNat ≤ 128
    exact ⟨rfl, by omega, by omega⟩

private theorem mark_shape (w : replayWindow) (seq : UInt64) (h : Shape w) :
    Shape (replayWindow_mark w seq) := by
  have sets : ∀ (a : Array UInt64) (i : Int) (x : UInt64),
      (Spec.GoModel.Runtime.setArr a i x).size = a.size := by
    intro a i x
    unfold Spec.GoModel.Runtime.setArr
    split <;> simp [Array.size_setIfInBounds]
  unfold replayWindow_mark
  split
  · simpa [Shape, sets] using h
  · split
    · unfold replayWindow_shiftLeft
      split
      · simpa [Shape, sets] using h
      · split <;> simpa [Shape, sets] using h
    · dsimp only
      split
      · exact h
      · split <;> simpa [Shape, sets] using h

private theorem open_requires_auth (slot : Slot) (epoch : UInt32) (seq : UInt64) :
    (stepEpochRecvOpenCore (slot.core epoch) (slot.input seq false)).Accepted = false := by
  simp only [stepEpochRecvOpenCore, Slot.core, Slot.input, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

private def Epochs (s : pqsSessionCoreState) : Prop :=
  (s.HasPrevEpoch = true → s.PrevEpoch.toNat < s.CurEpoch.toNat) ∧
  (s.HasPendingRecvEpoch = true → s.CurEpoch.toNat < s.PendingRecvEpoch.toNat) ∧
  pqsEpochSlotsValid s.HasPrevEpoch s.HasPendingRecvEpoch = true

private theorem next_epoch_gt (epoch : UInt32) (h : ¬ (4294967295 : UInt32) ≤ epoch) :
    epoch.toNat < (epoch + 1).toNat := by
  rw [UInt32.le_iff_toNat_le] at h
  rw [UInt32.toNat_add]
  change ¬ 4294967295 ≤ epoch.toNat at h
  change epoch.toNat < (epoch.toNat + 1) % 4294967296
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private def Evolution (s t : pqsSessionCoreState) : Prop :=
  t.Mode = s.Mode ∧ t.HasStreamWriter = s.HasStreamWriter ∧ t.HasStreamReader = s.HasStreamReader ∧
    s.CurEpoch.toNat ≤ t.CurEpoch.toNat ∧ (Epochs s → Epochs t)

private theorem evolution_self (s : pqsSessionCoreState) : Evolution s s :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, id⟩

private theorem Evolution.trans {s t u : pqsSessionCoreState}
    (h : Evolution s t) (h' : Evolution t u) : Evolution s u :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1,
    Nat.le_trans h.2.2.2.1 h'.2.2.2.1, h'.2.2.2.2 ∘ h.2.2.2.2⟩

private theorem init_send_evolution (s : pqsSessionCoreState) (id : UInt32) :
    Evolution s (stepKEMRatchetInitSendCore s id).Next := by
  unfold stepKEMRatchetInitSendCore
  split <;> first | exact evolution_self s | (split <;> first | exact evolution_self s |
    (split <;> first | exact evolution_self s | (split <;> exact evolution_self s)))

private theorem init_recv_evolution (s : pqsSessionCoreState) (id : UInt32) (lower : Bool) :
    Evolution s (stepKEMRatchetInitRecvCore s id lower).Next := by
  unfold stepKEMRatchetInitRecvCore
  split <;> first | exact evolution_self s | (split <;> first | exact evolution_self s |
    (split <;> first | exact evolution_self s | (split <;> first | exact evolution_self s |
    (split <;> first | exact evolution_self s | (cases e : s.OutboundInitActive <;>
      simpa only [e, Bool.false_eq_true, ↓reduceIte] using evolution_self s)))))

private theorem resp_send_evolution (s : pqsSessionCoreState) (id : UInt32) :
    Evolution s (stepKEMRatchetRespSendCore s id).Next := by
  unfold stepKEMRatchetRespSendCore
  split <;> first | exact evolution_self s | (split <;> first | exact evolution_self s |
    (split <;> first | exact evolution_self s | (split <;> first | exact evolution_self s |
    skip)))
  rename_i bound
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ =>
    ⟨by simp, fun _ => next_epoch_gt s.CurEpoch (by simpa using bound), rfl⟩⟩

private theorem resp_recv_evolution (s : pqsSessionCoreState) (id epoch : UInt32) (confirm : Bool) :
    Evolution s (stepKEMRatchetRespRecvCore s id epoch confirm).Next := by
  unfold stepKEMRatchetRespRecvCore
  split <;> first | exact evolution_self s | (split <;> first | exact evolution_self s |
    (split <;> first | exact evolution_self s | (split <;> first | exact evolution_self s |
    skip)))
  rename_i bound matched
  have hb := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr bound)).2
  have hm := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr matched)).1).2
  have he : epoch = s.CurEpoch + 1 := by simpa using hm
  exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ =>
    ⟨by simp, fun _ => he ▸ next_epoch_gt s.CurEpoch (of_decide_eq_false hb), rfl⟩⟩

private theorem dispatch_evolution (s : pqsSessionCoreState) (kind : Kind) (c : Control) :
    Evolution s (dispatch s kind c).Next := by
  cases c with
  | ordinary => exact evolution_self s
  | init id lower => cases kind <;> first | exact evolution_self s | exact init_recv_evolution s id lower
  | response id epoch confirm =>
    cases kind <;> first | exact evolution_self s | exact resp_recv_evolution s id epoch confirm

private theorem route_current {s : pqsSessionCoreState} {epoch : UInt32}
    (h : route s epoch = some .current) : epoch = s.CurEpoch := by
  unfold route at h
  split at h
  · contradiction
  · split at h
    · rename_i he
      exact eq_of_beq he
    · split at h <;> contradiction

private theorem route_previous {s : pqsSessionCoreState} {epoch : UInt32}
    (h : route s epoch = some .previous) : s.HasPrevEpoch = true ∧ epoch = s.PrevEpoch := by
  unfold route at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · rename_i he
        simpa using he
      · contradiction

private theorem route_pending {s : pqsSessionCoreState} {epoch : UInt32}
    (h : route s epoch = some .pending) : s.HasPendingRecvEpoch = true ∧ epoch = s.PendingRecvEpoch := by
  unfold route at h
  split at h
  · rename_i he
    simpa using he
  · split at h
    · contradiction
    · split at h <;> contradiction

private theorem epoch_auth (s : pqsSessionCoreState) (kind : Kind) (epoch : UInt32) (window : UInt64)
    (routed : route s epoch = some kind) (valid : Epochs s)
    (acc : (epochAuth s kind window).Accepted = true) :
    Evolution s (epochAuth s kind window).Next ∧ epoch.toNat ≤ (epochAuth s kind window).Next.CurEpoch.toNat := by
  have mode : s.Failed = false ∧ s.Mode = modeCoreDatagram := by
    cases kind <;> simp only [epochAuth, stepDatagramPromotePendingCore, stepDatagramEpochAuthCore] at acc <;>
      split at acc <;> first | contradiction | (split at acc <;> first | contradiction |
        rename_i h1 h2
        exact ⟨Bool.eq_false_iff.mpr h1, by simpa [modeCoreDatagram] using h2⟩)
  obtain ⟨hf, hm⟩ := mode
  cases kind with
  | pending =>
    obtain ⟨hp, rfl⟩ := route_pending routed
    have lt := valid.2.1 hp
    by_cases hrw : (128 : UInt64) < window
    · simp [epochAuth, stepDatagramPromotePendingCore, hf, hm, modeCoreDatagram, hp, hrw] at acc
    · simp only [epochAuth, stepDatagramPromotePendingCore, hf, hm, modeCoreDatagram, hp, hrw,
        decide_false, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hs : s.PendingSwitchSend <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨⟨hm.symm, rfl, rfl, Nat.le_of_lt lt, fun _ => ⟨fun _ => lt, by simp, rfl⟩⟩, Nat.le_refl _⟩
  | previous =>
    obtain ⟨hp, rfl⟩ := route_previous routed
    simp only [epochAuth, stepDatagramEpochAuthCore, hf, hm, modeCoreDatagram, hp,
      bne_self_eq_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨hm.symm, rfl, rfl, Nat.le_refl _, fun h => by simpa [Epochs, hp] using h⟩,
      Nat.le_of_lt (valid.1 hp)⟩
  | current =>
    obtain rfl := route_current routed
    simp only [epochAuth, stepDatagramEpochAuthCore, hf, hm, modeCoreDatagram,
      bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases hp : s.HasPrevEpoch <;> simp only [hp, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨⟨hm.symm, rfl, rfl, Nat.le_refl _, fun h => by simpa [Epochs, hp] using h⟩, Nat.le_refl _⟩
    · split
      · exact ⟨⟨hm.symm, rfl, rfl, Nat.le_refl _, fun h => ⟨by simp, h.2.1, rfl⟩⟩, Nat.le_refl _⟩
      · exact ⟨⟨hm.symm, rfl, rfl, Nat.le_refl _, fun h => by simpa [Epochs, hp] using h⟩, Nat.le_refl _⟩

private def blank (window : UInt64) : Slot := { replay := newReplayWindow window }

private def Valid (window : UInt64) (s : State) : Prop :=
  Epochs s.session ∧ validSessionModeCore s.session = true ∧
  (∀ e, Shape (s.slots e).replay) ∧
  (∀ e : UInt32, s.session.CurEpoch.toNat < e.toNat → s.slots e = blank window)

private def blocked (s : State) (epoch : UInt32) (seq : UInt64) : Prop :=
  replayCheckModel (replayToModel (s.slots epoch).replay) seq.toNat = false

private def Progress (window : UInt64) (s : State) (out : State × Output) : Prop :=
  Valid window out.1 ∧
  (∀ epoch seq, blocked s epoch seq →
    blocked out.1 epoch seq ∧ out.2 ≠ .packet epoch seq) ∧
  (∀ epoch seq, out.2 = .packet epoch seq → blocked out.1 epoch seq)

private theorem no_packet {window : UInt64} {s t : State} {o : Output}
    (h : Valid window s) (epochs : Epochs t.session) (mode : validSessionModeCore t.session = true)
    (mono : s.session.CurEpoch.toNat ≤ t.session.CurEpoch.toNat) (slots : t.slots = s.slots)
    (notPacket : ∀ epoch seq, o ≠ .packet epoch seq) : Progress window s (t, o) := by
  refine ⟨⟨epochs, mode, ?_, ?_⟩, ?_, ?_⟩
  · exact fun e => slots ▸ h.2.2.1 e
  · intro e he
    exact slots ▸ h.2.2.2 e (Nat.lt_of_le_of_lt mono he)
  · exact fun e q hb => ⟨by simpa [blocked, slots] using hb, notPacket e q⟩
  · exact fun e q he => False.elim (notPacket e q he)

private theorem unmodified {window : UInt64} {s : State} (h : Valid window s) :
    Progress window s (s, .none) :=
  no_packet h h.1 h.2.1 (Nat.le_refl _) rfl (fun _ _ h => by cases h)

private theorem Evolution.mode {s t : pqsSessionCoreState} (h : Evolution s t) :
    validSessionModeCore t = validSessionModeCore s := by
  unfold validSessionModeCore
  rw [h.1, h.2.1, h.2.2.1]

private theorem packet_progress (window : UInt64) (s : State) (epoch : UInt32) (seq : UInt64)
    (auth parsed : Bool) (control : Control) (hv : Valid window s) :
    Progress window s (packet s epoch seq auth parsed control) := by
  unfold packet
  split
  · exact unmodified hv
  · rename_i kind routed
    dsimp only
    split
    · rename_i success
      simp only [Bool.and_eq_true] at success
      have h := epoch_auth s.session kind epoch (s.slots epoch).replay.size routed hv.1 success.1.2
      let t := (epochAuth s.session kind (s.slots epoch).replay.size).Next
      have hd := dispatch_evolution t kind control
      have evol := h.1.trans hd
      have le : epoch.toNat ≤ (dispatch t kind control).Next.CurEpoch.toNat := Nat.le_trans h.2 hd.2.2.2.1
      have hr := hv.2.2.1 epoch
      have ref := cascadev3_replayWindow_refines_spec (s.slots epoch).replay hr.1 hr.2
      have accepted : replayCheckModel (replayToModel (s.slots epoch).replay) seq.toNat = true :=
        (ref 0 seq).2.1 ▸ success.1.1.1.2
      refine ⟨⟨evol.2.2.2.2 hv.1, evol.mode.trans hv.2.1, ?_, ?_⟩, ?_, ?_⟩
      · intro e
        by_cases he : e = epoch
        · simp only [put, he, ↓reduceIte]
          exact mark_shape _ _ hr
        · simpa [put, he] using hv.2.2.1 e
      · intro e future
        have he : e ≠ epoch := by intro eq; subst e; exact Nat.not_lt_of_ge le future
        simpa [put, he] using hv.2.2.2 e (Nat.lt_of_le_of_lt evol.2.2.2.1 future)
      · intro e q old
        refine ⟨?_, ?_⟩
        · by_cases he : e = epoch
          · subst e
            simp only [blocked, put, ↓reduceIte]
            rw [(ref 0 seq).2.2.1]
            exact mark_preserves_rejection _ _ _ hr.2.2 old
          · simpa [blocked, put, he] using old
        · intro same
          cases same
          cases old.symm.trans accepted
      · intro e q same
        cases same
        simp only [blocked, put, ↓reduceIte]
        rw [(ref 0 seq).2.2.1]
        exact replayMarkModel_rejects_duplicate _ _ hr.2 accepted
    · exact unmodified hv

private theorem mode_datagram (s : pqsSessionCoreState) (h : validSessionModeCore s = true) :
    validSessionModeCore (stepAcquireDatagramModeCore s).Next = true := by
  simp only [stepAcquireDatagramModeCore, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact h
  · split
    · exact h
    · rename_i hn
      simp only [validSessionModeCore, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        Bool.not_eq_true'] at h ⊢
      rcases h with (⟨⟨_, hw⟩, hr⟩ | ⟨⟨_, hw⟩, hr⟩) | ⟨hm, _⟩
      · exact Or.inl (Or.inr ⟨⟨True.intro, hw⟩, hr⟩)
      · exact Or.inl (Or.inr ⟨⟨True.intro, hw⟩, hr⟩)
      · exact False.elim (hn (beq_iff_eq.mpr hm))

private theorem mode_stream (s : pqsSessionCoreState) (w : Bool) (h : validSessionModeCore s = true) :
    validSessionModeCore (stepAcquireStreamRoleCore s w).Next = true := by
  simp only [stepAcquireStreamRoleCore, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · exact h
  · split
    · exact h
    · cases w <;> simp [validSessionModeCore]

private theorem step_progress (window : UInt64) (s : State) (i : Input) (hv : Valid window s) :
    Progress window s (step s i) := by
  unfold step
  split
  · exact unmodified hv
  · cases i
    case openPacket => exact packet_progress _ _ _ _ _ _ _ hv
    case recvInit => exact packet_progress _ _ _ _ _ _ _ hv
    case recvResponse => exact packet_progress _ _ _ _ _ _ _ hv
    case datagramMode =>
      have hmod := mode_datagram s.session hv.2.1
      simp only [stepAcquireDatagramModeCore, hv.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
      by_cases f : s.session.Failed = true <;> by_cases m : (s.session.Mode == 2) = true <;>
        simp only [f, m, ↓reduceIte] at hmod ⊢ <;>
        exact no_packet hv hv.1 hmod (Nat.le_refl _) rfl (fun _ _ h => by cases h)
    case streamRole w =>
      have hmod := mode_stream s.session w hv.2.1
      simp only [stepAcquireStreamRoleCore, hv.2.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmod ⊢
      by_cases f : s.session.Failed = true <;>
        by_cases m : (!canAcquireStreamRoleCore s.session w) = true <;> cases w <;>
        simp only [f, m, ↓reduceIte, Bool.false_eq_true] at hmod ⊢ <;>
        exact no_packet hv hv.1 hmod (Nat.le_refl _) rfl (fun _ _ h => by cases h)
    case nextPSK =>
      dsimp only
      split <;> exact no_packet hv hv.1 hv.2.1 (Nat.le_refl _) rfl (fun _ _ h => by cases h)
    case sendInit id =>
      have he := init_send_evolution s.session id
      exact no_packet hv (he.2.2.2.2 hv.1) (he.mode.trans hv.2.1) he.2.2.2.1 rfl (fun _ _ h => by cases h)
    case sendResponse id =>
      have he := resp_send_evolution s.session id
      exact no_packet hv (he.2.2.2.2 hv.1) (he.mode.trans hv.2.1) he.2.2.2.1 rfl (fun _ _ h => by cases h)
    case «seal» auth =>
      dsimp only
      split
      · exact unmodified hv
      · unfold stepDatagramSealCore
        split <;> (try split) <;> (try split) <;>
          exact no_packet hv hv.1 hv.2.1 (Nat.le_refl _) rfl (fun _ _ h => by cases h)
    case streamFrame writer frame auth =>
      change Progress window s (stream s writer frame auth)
      simp only [stream]
      by_cases hg : (s.session.Mode != modeCoreStream ||
          !(if writer then s.session.HasStreamWriter else s.session.HasStreamReader)) = true
      · simpa only [hg, ↓reduceIte] using unmodified hv
      · simp only [hg, ↓reduceIte]
        cases writer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
          exact no_packet hv hv.1 hv.2.1 (Nat.le_refl _) rfl (fun _ _ h => by cases h)
    case endStream writer =>
      cases writer <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
        exact no_packet hv hv.1 hv.2.1 (Nat.le_refl _) rfl (fun _ _ h => by cases h)
    case destroy =>
      exact no_packet hv hv.1 hv.2.1 (Nat.le_refl _) rfl (fun _ _ h => by cases h)

private theorem valid_initial (hs : pqsHandshakeState) (window : UInt64) : Valid window (initial hs window) := by
  unfold initial stepHandshakeSplitCore
  split <;> (try split) <;> (try split) <;> refine ⟨⟨by simp, by simp, rfl⟩, rfl, fun _ => new_shape _, fun _ _ => rfl⟩

def deliveries : List Output → List (UInt32 × UInt64)
  | [] => []
  | .packet epoch seq :: rest => (epoch, seq) :: deliveries rest
  | _ :: rest => deliveries rest

private theorem run_progress (window : UInt64) (s : State) (actions : List Input) (hv : Valid window s) :
    Valid window (run s actions).1 ∧ (deliveries (run s actions).2).Nodup ∧
      (∀ epoch seq, blocked s epoch seq → (epoch, seq) ∉ deliveries (run s actions).2) := by
  induction actions generalizing s with
  | nil => simp [run, deliveries, hv]
  | cons i rest ih =>
    have p := step_progress window s i hv
    have tail := ih (step s i).1 p.1
    refine ⟨tail.1, ?_, ?_⟩
    · change (deliveries ((step s i).2 :: (run (step s i).1 rest).2)).Nodup
      cases ho : (step s i).2 <;> simp only [deliveries, List.nodup_cons]
      all_goals first | exact tail.2.1 | exact ⟨tail.2.2 _ _ (p.2.2 _ _ ho), tail.2.1⟩
    · intro e q hb
      obtain ⟨hn, diff⟩ := p.2.1 e q hb
      have nt := tail.2.2 e q hn
      change (e, q) ∉ deliveries ((step s i).2 :: (run (step s i).1 rest).2)
      cases ho : (step s i).2 <;> simp only [deliveries, List.mem_cons, not_or]
      all_goals first | exact nt | exact ⟨fun same => by cases same; exact diff ho, nt⟩

private theorem rejected_packet (s : State) (epoch : UInt32) (seq : UInt64) (auth parsed : Bool)
    (c : Control)
    (fail : auth = false ∨ parsed = false ∨ ∃ id ep, c = .response id ep false) :
    packet s epoch seq auth parsed c = (s, .none) := by
  unfold packet
  split
  · rfl
  · dsimp only
    rcases fail with ha | hp | ⟨id, ep, rfl⟩
    · subst auth
      simp [open_requires_auth]
    · simp [hp]
    · rename_i kind _
      have hd (t : pqsSessionCoreState) : (dispatch t kind (.response id ep false)).Accepted = false := by
        cases kind <;> simp only [dispatch, stepKEMRatchetRespRecvCore, Kind.noConfusion,
          reduceCtorEq, ↓reduceIte, Bool.not_false, Bool.or_true] <;>
          first | rfl | (split <;> (try split) <;> (try split) <;> rfl)
      simp [hd]

private theorem mode_matches (s : pqsSessionCoreState) (h : validSessionModeCore s = true) :
    pqsModeSlotsValid s.Mode.toNat s.HasStreamWriter s.HasStreamReader = true := by
  unfold validSessionModeCore at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with (⟨⟨m, w⟩, r⟩ | ⟨⟨m, w⟩, r⟩) | ⟨m, roles⟩
  · simp [pqsModeSlotsValid, m, w, r]
  · simp [pqsModeSlotsValid, m, w, r]
  · simp [pqsModeSlotsValid, m, roles]

private theorem destroyed_run (s : State) (h : s.session.Failed = true) (actions : List Input) :
    run s actions = (s, List.replicate actions.length .none) := by
  induction actions with
  | nil => rfl
  | cons i rest ih => simp [run, step, h, ih, List.replicate_succ]

private theorem terminated_stream (s : State) (w : Bool) (frame : UInt8) (auth : Bool)
    (h : (if w then s.send.Failed || s.send.Closed else s.recv.Failed || s.recv.Closed) = true) :
    step s (.streamFrame w frame auth) = (s, .none) := by
  by_cases hf : s.session.Failed = true
  · simp [step, hf]
  · simp only [step, hf, ↓reduceIte, stream]
    cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    · simp only [stepStreamRecvFrameCore, h, ↓reduceIte, Bool.or_false, Bool.false_and, Bool.false_eq_true]
      split
      · rfl
      · rw [← Bool.eq_false_iff.mpr hf]
    · simp only [stepStreamSendFrameCore, h, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
      exact ite_self _

/-- In each receive direction, no committed authenticated `(epoch, seq)` repeats.
    A pending epoch has the independent initial replay state until its first
    accepted packet, which moves the marked bitmap into the current epoch. -/
theorem no_duplicate_delivery (hs : Spec.GoModel.CascadeV3.pqsHandshakeState) (window : UInt64)
    (actions : List Input) :
    let result := run (initial hs window) actions
    (deliveries result.2).Nodup ∧
      (∀ e : UInt32, result.1.session.CurEpoch.toNat < e.toNat →
        replayToModel (result.1.slots e).replay = Spec.BoxProtocols.replayNewModel window.toNat) := by
  have h := run_progress window (initial hs window) actions (valid_initial hs window)
  refine ⟨h.2.1, ?_⟩
  intro e future
  rw [h.1.2.2.2 e future]
  exact (cascadev3_replayWindow_refines_spec _ (new_shape window).1 (new_shape window).2 window 0).1

private theorem stream_confirmation_accepted (s : pqsStreamCoreState) (frame : UInt8) (auth : Bool)
    (hc : (stepStreamRecvFrameCore s frame auth).PeerJustConfirmed = true) :
    (stepStreamRecvFrameCore s frame auth).Accepted = true := by
  by_cases closed : (s.Failed || s.Closed) = true
  · simp [stepStreamRecvFrameCore, closed] at hc
  by_cases hv : (!validStreamCoreState s) = true
  · simp only [stepStreamRecvFrameCore, closed, hv, Bool.false_eq_true, ↓reduceIte] at hc
  by_cases truth : (!auth) = true
  · simp only [stepStreamRecvFrameCore, closed, hv, truth, Bool.false_eq_true, ↓reduceIte,
      failStreamCore] at hc
  by_cases allowed : (!isAllowedStreamFrameCore frame) = true
  · simp only [stepStreamRecvFrameCore, closed, hv, truth, allowed, Bool.false_eq_true, ↓reduceIte,
      failStreamCore] at hc
  by_cases repeatRekey : ((frame == 3) && s.LastWasRekey) = true
  · simp only [stepStreamRecvFrameCore, closed, hv, truth, allowed, repeatRekey, Bool.false_eq_true,
      ↓reduceIte, failStreamCore] at hc
  simp only [stepStreamRecvFrameCore, closed, hv, truth, allowed, repeatRekey, Bool.false_eq_true,
    ↓reduceIte, commitStreamFrameCore] at hc ⊢
  by_cases rekey : (frame == 3) = true
  · by_cases overflow : decide ((70368744177663 : UInt64) ≤ s.CurSeg) = true
    · simp only [rekey, overflow, ↓reduceIte, failStreamCore] at hc
      contradiction
    · simp only [rekey, overflow, Bool.false_eq_true, ↓reduceIte]
  · by_cases close : (frame == 6) = true
    · simp only [rekey, close, Bool.false_eq_true, ↓reduceIte]
    · by_cases overflow : decide ((18446744073709551615 : UInt64) ≤ s.NextSeq) = true
      · simp only [rekey, close, overflow, Bool.false_eq_true, ↓reduceIte, failStreamCore] at hc
      · simp only [rekey, close, overflow, Bool.false_eq_true, ↓reduceIte]

/-- An actually committed inbound datagram, or the reader's confirmation
    signal on an accepted stream frame, including a non-Data frame. -/
def confirming (s : State) (i : Input) : Prop :=
  match i with
  | .openPacket e q _ _ | .recvInit e q _ _ _ _ | .recvResponse e q _ _ _ _ _ =>
    (step s i).2 = .packet e q
  | .streamFrame false frame auth =>
    s.session.Failed = false ∧ s.session.Mode = modeCoreStream ∧ s.session.HasStreamReader = true ∧
      (stepStreamRecvFrameCore s.recv frame auth).Accepted = true ∧
      (stepStreamRecvFrameCore s.recv frame auth).PeerJustConfirmed = true
  | _ => False

def confirmedDuring (s : State) : List Input → Prop
  | [] => False
  | i :: rest => confirming s i ∨ confirmedDuring (step s i).1 rest

private theorem packet_no_event (s : State) (e : UInt32) (q : UInt64) (a p : Bool) (c : Control)
    (h : (packet s e q a p c).2 ≠ .packet e q) : packet s e q a p c = (s, .none) := by
  unfold packet at h ⊢
  split
  · rfl
  · rename_i kind hr
    simp only [hr] at h
    dsimp only at h ⊢
    split
    · rename_i hs
      exact False.elim (h (by rw [if_pos hs]))
    · rfl

private theorem quiet_step (s : State) (i : Input) (quiet : ¬ confirming s i) :
    (step s i).1.session.PeerConfirmed = s.session.PeerConfirmed := by
  by_cases hf : s.session.Failed = true
  · simp [step, hf]
  cases i with
  | datagramMode =>
    simp only [step, hf, ↓reduceIte, stepAcquireDatagramModeCore]
    split <;> (try split) <;> (try split) <;> rfl
  | streamRole w =>
    simp only [step, hf, ↓reduceIte, stepAcquireStreamRoleCore]
    split <;> (try split) <;> (try split) <;> cases w <;> rfl
  | nextPSK => simp [step, hf]
  | openPacket e q a p =>
    simp only [confirming, step, hf, Bool.false_eq_true, ↓reduceIte] at quiet ⊢
    rw [packet_no_event _ _ _ _ _ _ quiet]
  | recvInit e q a p id lower =>
    simp only [confirming, step, hf, Bool.false_eq_true, ↓reduceIte] at quiet ⊢
    rw [packet_no_event _ _ _ _ _ _ quiet]
  | recvResponse e q a p id ne c =>
    simp only [confirming, step, hf, Bool.false_eq_true, ↓reduceIte] at quiet ⊢
    rw [packet_no_event _ _ _ _ _ _ quiet]
  | sendInit id =>
    simp only [step, hf, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetInitSendCore]
    split <;> (try split) <;> (try split) <;> rfl
  | sendResponse id =>
    simp only [step, hf, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetRespSendCore]
    split <;> (try split) <;> (try split) <;> rfl
  | «seal» auth =>
    simp only [step, hf, ↓reduceIte]
    split
    · rfl
    · unfold stepDatagramSealCore
      split <;> (try split) <;> (try split) <;> rfl
  | streamFrame writer frame auth =>
    cases writer
    · simp only [step, hf, ↓reduceIte, stream, Bool.false_eq_true]
      by_cases hm : s.session.Mode = modeCoreStream
      · by_cases hr : s.session.HasStreamReader = true
        · have hj : (stepStreamRecvFrameCore s.recv frame auth).PeerJustConfirmed = false :=
            Bool.eq_false_iff.mpr (fun h =>
              quiet ⟨Bool.eq_false_iff.mpr hf, hm, hr, stream_confirmation_accepted _ _ _ h, h⟩)
          simp [hm, hr, hj]
        · simp [hm, Bool.eq_false_iff.mpr hr]
      · simp [hm]
    · simp only [step, hf, Bool.false_eq_true, ↓reduceIte, stream]
      split <;> rfl
  | endStream writer =>
    cases writer <;> simp only [step, hf, Bool.false_eq_true, ↓reduceIte] <;> split <;> rfl
  | destroy => simp [step, hf]

private theorem confirmation_origin (s : State) (actions : List Input) :
    (run s actions).1.session.PeerConfirmed = true →
      s.session.PeerConfirmed = true ∨ confirmedDuring s actions := by
  induction actions generalizing s with
  | nil => exact Or.inl
  | cons i rest ih =>
    intro h
    change (run (step s i).1 rest).1.session.PeerConfirmed = true at h
    rcases ih _ h with hn | occurred
    · by_cases e : confirming s i
      · exact Or.inr (Or.inl e)
      · exact Or.inl ((quiet_step s i e).symm.trans hn)
    · exact Or.inr (Or.inr occurred)

private theorem responder_initial (hs : pqsHandshakeState) (window : UInt64)
    (responder : hs.Initiator = false) : (initial hs window).session.PeerConfirmed = false := by
  unfold initial stepHandshakeSplitCore
  split <;> (try split) <;> (try split) <;> first | rfl | exact responder

/-- Export is an observation of live confirmation, never of mere split or
    successful acquisition of a transport role. -/
theorem no_psk_before_confirmation (hs : Spec.GoModel.CascadeV3.pqsHandshakeState) (window : UInt64)
    (before : List Input) :
    let s := (run (initial hs window) before).1
    Spec.BoxProtocols.pqsModeSlotsValid s.session.Mode.toNat s.session.HasStreamWriter s.session.HasStreamReader = true ∧
    ((step s .nextPSK).2 = .psk ↔ s.session.Failed = false ∧ s.session.PeerConfirmed = true) ∧
    (hs.Initiator = false → (initial hs window).session.PeerConfirmed = false ∧
      ((step s .nextPSK).2 = .psk → confirmedDuring (initial hs window) before)) := by
  have h := run_progress window (initial hs window) before (valid_initial hs window)
  refine ⟨mode_matches _ h.1.2.1, ?_, ?_⟩
  · dsimp only
    simp only [step, canExportNextPSKCore]
    split
    · simp_all
    · rename_i hf
      simp [Bool.eq_false_iff.mpr hf]
  · intro responder
    have h0 := responder_initial hs window responder
    refine ⟨h0, ?_⟩
    intro exported
    have live : (run (initial hs window) before).1.session.PeerConfirmed = true := by
      simp only [step, canExportNextPSKCore] at exported
      split at exported
      · contradiction
      · split at exported
        · rename_i ha
          exact (Bool.and_eq_true_iff.mp ha).2
        · contradiction
    exact (confirmation_origin _ _ live).resolve_left (by rw [h0]; decide)

-- Rejected epoch checks are not speculative commits. In particular, calling
-- the extracted open core with AEADOK=false does not change the segment.
private theorem rejected_epoch_core (ep : pqsEpochRecvState) (inp : pqsEpochOpenInput)
    (rejected : (stepEpochRecvOpenCore ep inp).Accepted = false) :
    (stepEpochRecvOpenCore ep inp).Next = ep ∧
    (stepEpochRecvOpenCore ep inp).PromoteNextSeg = false := by
  by_cases ha : (((!ep.Active || decide ((70368744177663 : UInt64) < ep.CurSeg)) ||
      decide (inp.ReplayWindow < (1 : UInt64))) || decide ((128 : UInt64) < inp.ReplayWindow)) = true
  · simp [stepEpochRecvOpenCore, ha]
  by_cases hr : (!isValidCandidateSegCore ep (Spec.GoModel.Runtime.divU64 inp.PktSeq 262144) ||
      isEpochReplayRejectedCore ep inp) = true
  · simp [stepEpochRecvOpenCore, ha, hr]
  by_cases hc : (!inp.AEADOK) = true
  · simp [stepEpochRecvOpenCore, ha, hr, hc]
  simp only [stepEpochRecvOpenCore, ha, hr, hc, Bool.false_eq_true, ↓reduceIte,
    commitEpochRecvOpenCore] at rejected
  contradiction

private theorem rejected_dispatch_core (s : pqsSessionCoreState) (kind : Kind) (c : Control)
    (rejected : (dispatch s kind c).Accepted = false) : (dispatch s kind c).Next = s := by
  cases c with
  | ordinary => contradiction
  | init id lower =>
    by_cases hp : kind = .previous
    · simp [dispatch, hp] at rejected
    · by_cases hf : s.Failed = true
      · simp [dispatch, hp, stepKEMRatchetInitRecvCore, hf]
      by_cases hm : (s.Mode != 1) = true
      · simp only [dispatch, hp, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetInitRecvCore, hf, hm]
      by_cases hi : (!canAcceptRatchetInitRecv s id) = true
      · simp only [dispatch, hp, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetInitRecvCore, hf, hm, hi]
      by_cases hb : decide ((4294967295 : UInt32) ≤ s.CurEpoch) = true
      · simp only [dispatch, hp, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetInitRecvCore, hf, hm, hi, hb]
      by_cases ho : (s.OutboundInitActive && lower) = true
      · simp only [dispatch, hp, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetInitRecvCore, hf, hm, hi, hb, ho]
      simp only [dispatch, hp, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetInitRecvCore, hf, hm, hi, hb, ho] at rejected
      contradiction
  | response id ep confirm =>
    by_cases hp : kind = .previous
    · simp [dispatch, hp]
    · by_cases hf : s.Failed = true
      · simp [dispatch, hp, stepKEMRatchetRespRecvCore, hf]
      by_cases hm : (s.Mode != 1) = true
      · simp only [dispatch, hp, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetRespRecvCore, hf, hm]
      by_cases ho : (!s.OutboundInitActive || s.HasPendingRecvEpoch ||
          decide ((4294967295 : UInt32) ≤ s.CurEpoch)) = true
      · simp only [dispatch, hp, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetRespRecvCore, hf, hm, ho]
      by_cases hc : ((id != s.OutboundRatchetID) || (ep != s.CurEpoch + 1) || !confirm) = true
      · simp only [dispatch, hp, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetRespRecvCore, hf, hm, ho, hc]
      simp only [dispatch, hp, Bool.false_eq_true, ↓reduceIte, stepKEMRatchetRespRecvCore, hf, hm, ho, hc] at rejected
      contradiction

-- Dispatch validates against a prospective post-auth session. Its rejected
-- Next is that prospective state; Go discards the prospect, not the current
-- session. Backend failures *after* a mark are not authentication failures.
theorem rejected_receive_cores_stutter
    (ep : Spec.GoModel.CascadeV3.pqsEpochRecvState) (inp : Spec.GoModel.CascadeV3.pqsEpochOpenInput)
    (s : Spec.GoModel.CascadeV3.pqsSessionCoreState) (kind : Kind) (control : Control)
    (valid : Spec.BoxProtocols.pqsEpochSlotsValid s.HasPrevEpoch s.HasPendingRecvEpoch = true) :
    ((stepEpochRecvOpenCore ep inp).Accepted = false →
      (stepEpochRecvOpenCore ep inp).Next = ep ∧ (stepEpochRecvOpenCore ep inp).PromoteNextSeg = false) ∧
    ((dispatch s kind control).Accepted = false →
      receiveModel (dispatch s kind control).Next = receiveModel s ∧
      Spec.BoxProtocols.pqsEpochSlotsValid (dispatch s kind control).Next.HasPrevEpoch
        (dispatch s kind control).Next.HasPendingRecvEpoch = true) := by
  refine ⟨rejected_epoch_core ep inp, ?_⟩
  intro rejected
  rw [rejected_dispatch_core _ _ _ rejected]
  exact ⟨rfl, valid⟩

#print axioms Spec.Refinement.CascadeHistory.rejected_receive_cores_stutter

/-- Rejected authentication, invalid framing, and bad ratchet confirmation
    stutter: the whole epoch/segment/bitmap state (including pending) survives.
    This does not assert that a failed stream or send leaves that role live. -/
theorem failed_receive_no_mark_or_promote (hs : Spec.GoModel.CascadeV3.pqsHandshakeState)
    (window : UInt64) (before : List Input) (epoch : UInt32) (seq : UInt64)
    (auth parsed lower : Bool) (id newEpoch : UInt32) :
    let s := (run (initial hs window) before).1
    Spec.BoxProtocols.pqsEpochSlotsValid s.session.HasPrevEpoch s.session.HasPendingRecvEpoch = true ∧
    (step s (.openPacket epoch seq false parsed) = (s, .none)) ∧
    (step s (.openPacket epoch seq auth false) = (s, .none)) ∧
    (step s (.recvInit epoch seq false parsed id lower) = (s, .none)) ∧
    (step s (.recvInit epoch seq auth false id lower) = (s, .none)) ∧
    (step s (.recvResponse epoch seq auth parsed id newEpoch false) = (s, .none)) := by
  have h := run_progress window (initial hs window) before (valid_initial hs window)
  refine ⟨h.1.1.2.2, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [step]; by_cases hf : (run (initial hs window) before).1.session.Failed = true
  all_goals simp only [hf, ↓reduceIte]
  · exact rejected_packet _ _ _ _ _ _ (Or.inl rfl)
  · exact rejected_packet _ _ _ _ _ _ (Or.inr (Or.inl rfl))
  · exact rejected_packet _ _ _ _ _ _ (Or.inl rfl)
  · exact rejected_packet _ _ _ _ _ _ (Or.inr (Or.inl rfl))
  · exact rejected_packet _ _ _ _ _ _ (Or.inr (Or.inr ⟨id, newEpoch, rfl⟩))

private theorem packet_keeps_mode (s : State) (epoch : UInt32) (seq : UInt64) (auth parsed : Bool)
    (control : Control) (valid : Epochs s.session) :
    (packet s epoch seq auth parsed control).1.session.Mode = s.session.Mode := by
  unfold packet
  split
  · rfl
  · rename_i kind routed
    dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      have e := epoch_auth _ _ _ _ routed valid h.1.2
      exact ((e.1).trans (dispatch_evolution _ _ _)).1
    · rfl

private theorem step_mode_locked (s : State) (i : Input) (valid : Epochs s.session)
    (bound : s.session.Mode = modeCoreDatagram ∨ s.session.Mode = modeCoreStream) :
    (step s i).1.session.Mode = s.session.Mode := by
  by_cases hf : s.session.Failed = true
  · simp [step, hf]
  cases i with
  | datagramMode =>
    rcases bound with hm | hm <;>
      simp only [step, hf, Bool.false_eq_true, ↓reduceIte, stepAcquireDatagramModeCore,
        hm, modeCoreDatagram, modeCoreStream] <;>
      split <;> simp [hm, modeCoreDatagram, modeCoreStream]
  | streamRole w =>
    rcases bound with hm | hm
    · simp only [step, hf, Bool.false_eq_true, ↓reduceIte, stepAcquireStreamRoleCore,
        canAcquireStreamRoleCore, hm, modeCoreDatagram]
      split <;> simp [hm, modeCoreDatagram]
    · simp only [step, hf, Bool.false_eq_true, ↓reduceIte, stepAcquireStreamRoleCore,
        hm, modeCoreStream]
      split
      · exact hm
      · split
        · exact hm
        · cases w <;> rfl
  | nextPSK => simp [step, hf]
  | openPacket e q a p =>
    simpa [step, hf] using packet_keeps_mode s e q a p .ordinary valid
  | recvInit e q a p id lower =>
    simpa [step, hf] using packet_keeps_mode s e q a p (.init id lower) valid
  | recvResponse e q a p id ep c =>
    simpa [step, hf] using packet_keeps_mode s e q a p (.response id ep c) valid
  | sendInit id => simpa [step, hf] using (init_send_evolution s.session id).1
  | sendResponse id => simpa [step, hf] using (resp_send_evolution s.session id).1
  | «seal» auth =>
    simp only [step, hf, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · unfold stepDatagramSealCore
      split <;> (try split) <;> (try split) <;> rfl
  | streamFrame writer frame auth =>
    cases writer <;> simp only [step, hf, Bool.false_eq_true, ↓reduceIte, stream] <;> split <;> rfl
  | endStream writer =>
    cases writer <;> simp only [step, hf, Bool.false_eq_true, ↓reduceIte] <;> split <;> rfl
  | destroy => simp [step, hf]

private theorem run_mode_locked (window : UInt64) (s : State) (actions : List Input)
    (valid : Valid window s) (bound : s.session.Mode = modeCoreDatagram ∨ s.session.Mode = modeCoreStream) :
    (run s actions).1.session.Mode = s.session.Mode := by
  induction actions generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have h := step_mode_locked s i valid.1 bound
    exact (ih (step s i).1 (step_progress window s i valid).1 (h.symm ▸ bound)).trans h

/-- Modes exclude one another. Destruction suppresses the whole suffix; a
    closed or failed stream direction cannot emit another frame in that role. -/
theorem mode_exclusion_and_termination (hs : Spec.GoModel.CascadeV3.pqsHandshakeState)
    (window : UInt64) (before suffix : List Input) (writer auth : Bool) (frame : UInt8) :
    let s := (run (initial hs window) before).1
    Spec.BoxProtocols.pqsModeSlotsValid s.session.Mode.toNat s.session.HasStreamWriter s.session.HasStreamReader = true ∧
    (s.session.Mode = modeCoreDatagram → step s (.streamRole writer) = (s, .none)) ∧
    (s.session.Mode = modeCoreStream → step s .datagramMode = (s, .none)) ∧
    (s.session.Mode = modeCoreDatagram ∨ s.session.Mode = modeCoreStream →
      (run s suffix).1.session.Mode = s.session.Mode) ∧
    (run (step s .destroy).1 suffix).2 = List.replicate suffix.length .none ∧
    ((if writer then s.send.Failed || s.send.Closed else s.recv.Failed || s.recv.Closed) = true →
      step s (.streamFrame writer frame auth) = (s, .none)) := by
  have h := run_progress window (initial hs window) before (valid_initial hs window)
  refine ⟨mode_matches _ h.1.2.1, ?_, ?_, run_mode_locked window _ suffix h.1, ?_,
    terminated_stream _ _ _ _⟩
  · intro hm
    by_cases hf : (run (initial hs window) before).1.session.Failed = true <;>
      simp [step, stepAcquireStreamRoleCore, canAcquireStreamRoleCore, h.1.2.1, hm, hf, modeCoreDatagram]
  · intro hm
    by_cases hf : (run (initial hs window) before).1.session.Failed = true <;>
      simp [step, stepAcquireDatagramModeCore, h.1.2.1, hm, hf, modeCoreStream]
  · apply congrArg Prod.snd (destroyed_run _ ?_ suffix)
    simp only [step]
    split
    · assumption
    · rfl

/-- `epoch` is the pending *full* epoch. The commit installs its marked window
    as current and keeps the old current window intact in the previous role. -/
theorem pending_promotion_keeps_replay (hs : Spec.GoModel.CascadeV3.pqsHandshakeState)
    (window : UInt64) (before : List Input) (epoch : UInt32) (seq : UInt64)
    (pending : let s := (run (initial hs window) before).1
      s.session.HasPendingRecvEpoch = true ∧ s.session.PendingRecvEpoch = epoch)
    (delivered : (step (run (initial hs window) before).1 (.openPacket epoch seq true true)).2 =
      .packet epoch seq) :
    let s := (run (initial hs window) before).1
    let t := (step s (.openPacket epoch seq true true)).1
    t.session.CurEpoch = epoch ∧ t.session.HasPrevEpoch = true ∧ t.session.PrevEpoch = s.session.CurEpoch ∧
    t.session.HasPendingRecvEpoch = false ∧
    t.slots t.session.PrevEpoch = s.slots s.session.CurEpoch ∧
    replayToModel (t.slots t.session.CurEpoch).replay =
      Spec.BoxProtocols.replayMarkModel (Spec.BoxProtocols.replayNewModel window.toNat) seq.toNat := by
  dsimp only at pending ⊢
  let s := (run (initial hs window) before).1
  change s.session.HasPendingRecvEpoch = true ∧ s.session.PendingRecvEpoch = epoch at pending
  change (step s (.openPacket epoch seq true true)).2 = _ at delivered
  have hv := (run_progress window (initial hs window) before (valid_initial hs window)).1
  have lt : s.session.CurEpoch.toNat < epoch.toNat := pending.2 ▸ hv.1.2.1 pending.1
  have oldNe : s.session.CurEpoch ≠ epoch := fun h => Nat.ne_of_lt lt (congrArg UInt32.toNat h)
  have fresh : s.slots epoch = blank window := hv.2.2.2 epoch lt
  have routed : route s.session epoch = some .pending := by simp [route, pending.1, pending.2]
  have openStep : ∃ t, step s (.openPacket epoch seq true true) =
      ({ s with
         session := (stepDatagramPromotePendingCore s.session (s.slots epoch).replay.size).Next
         slots := put s.slots epoch ⟨replayWindow_mark (s.slots epoch).replay seq, t⟩ },
        .packet epoch seq) ∧ (stepDatagramPromotePendingCore s.session (s.slots epoch).replay.size).Accepted = true := by
    by_cases hf : s.session.Failed = true
    · simp [step, hf] at delivered
    · simp only [step, hf, Bool.false_eq_true, ↓reduceIte, packet, routed, epochAuth, dispatch,
        Bool.true_and, Bool.and_true] at delivered ⊢
      split at delivered
      · rename_i ha
        exact ⟨_, if_pos ha, (Bool.and_eq_true_iff.mp ha).2⟩
      · contradiction
  obtain ⟨_, out, accepted⟩ := openStep
  rw [out]
  simp only [stepDatagramPromotePendingCore, pending.1, pending.2, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] at accepted ⊢
  by_cases hf : s.session.Failed = true
  · simp [hf] at accepted
  by_cases hm : (s.session.Mode != 1) = true
  · simp [hf, hm] at accepted
  by_cases hrw : (128 : UInt64) < (s.slots epoch).replay.size
  · simp [hf, hm, hrw] at accepted
  simp only [hf, hm, hrw, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hw := new_shape window
  have ref := cascadev3_replayWindow_refines_spec (newReplayWindow window) hw.1 hw.2 window seq
  cases switch : s.session.PendingSwitchSend <;>
    simp [switch, put, oldNe, fresh, blank, ref.1, ref.2.2.1] <;> exact ⟨rfl, rfl⟩

/-- Composes the extracted ordinary datagram step with the independent epoch
    and replay transitions. The epoch-open guard abstracts the segment/tag
    check; the independent bitmap check decides whether its mark may commit. -/
theorem ordinary_receive_simulates_spec (hs : Spec.GoModel.CascadeV3.pqsHandshakeState)
    (window : UInt64) (before : List Input) (epoch : UInt32) (seq : UInt64)
    (auth validFrame : Bool) (kind : Kind)
    (live : let s := (run (initial hs window) before).1
      s.session.Failed = false ∧ s.session.Mode = modeCoreDatagram)
    (matched : route (run (initial hs window) before).1.session epoch = some kind) :
    let s := (run (initial hs window) before).1
    let t := step s (.openPacket epoch seq auth validFrame)
    let slot := s.slots epoch
    let bitmap := replayToModel slot.replay
    let gate := (stepEpochRecvOpenCore (slot.core epoch) (slot.input seq auth)).Accepted
    (if t.2 = .packet epoch seq then some (receiveModel t.1.session,
      replayToModel (t.1.slots epoch).replay) else none) =
    (if validFrame && Spec.BoxProtocols.replayCheckModel bitmap seq.toNat && gate then
        (Spec.BoxProtocols.cascadeReceiveCommit (receiveModel s.session) kind.spec slot.replay.size.toNat).map
          (fun next => (next, Spec.BoxProtocols.replayMarkModel bitmap seq.toNat))
      else none) := by
  obtain ⟨alive, mode⟩ := live
  have hv := (run_progress window (initial hs window) before (valid_initial hs window)).1
  let s := (run (initial hs window) before).1
  have hw := hv.2.2.1 epoch
  have sim := epoch_commit_simulates_spec s.session kind (s.slots epoch).replay.size hw.2.2 alive mode
  have ref := cascadev3_replayWindow_refines_spec (s.slots epoch).replay hw.1 hw.2 0 seq
  dsimp only [s] at sim ref
  dsimp only
  rw [← ref.2.1, ← sim]
  simp only [step, alive, Bool.false_eq_true, ↓reduceIte, packet, matched, dispatch]
  by_cases guard : (validFrame && replayWindow_check (s.slots epoch).replay seq &&
      (stepEpochRecvOpenCore ((s.slots epoch).core epoch) ((s.slots epoch).input seq auth)).Accepted) = true
  · by_cases acc : (epochAuth s.session kind (s.slots epoch).replay.size).Accepted = true <;>
      simp only [s] at guard acc <;>
      simp only [guard, acc, ↓reduceIte, Bool.true_and, Bool.and_true, Bool.and_false,
        Bool.false_eq_true, reduceCtorEq, Option.map, put, ref.2.2.1]
  · simp only [s] at guard
    simp only [guard, ↓reduceIte, Bool.false_and, Bool.and_true, Bool.false_eq_true, reduceCtorEq]

#print axioms Spec.Refinement.CascadeHistory.ordinary_receive_simulates_spec

private def ikResponder : pqsHandshakeState :=
  let h := (initHandshakeCore patternCoreIK false).Next
  let h := (stepHandshakeReadF1Core h true).Next
  (stepHandshakeWriteCore h true).Next

-- An authenticated responder transition through the real IK state machine,
-- followed by failed/retried opens, segment promotion, and epoch rotation.
example :
    let actions : List Input :=
      [.nextPSK, .datagramMode, .openPacket 0 262143 false true, .nextPSK,
       .openPacket 0 262143 true true, .nextPSK, .openPacket 0 262144 true true,
       .recvInit 0 262145 true true 7 false, .sendResponse 7,
       .openPacket 1 0 false true, .openPacket 1 0 true true,
       .openPacket 0 262144 true true, .openPacket 0 262142 true true,
       .openPacket 1 0 true true, .destroy, .nextPSK, .seal true]
    let result := run (initial ikResponder 4) actions
    result.2 =
      [.none, .none, .none, .none, .packet 0 262143, .psk, .packet 0 262144,
       .packet 0 262145, .none, .none, .packet 1 0, .none, .packet 0 262142,
       .none, .none, .none, .none] ∧
    result.1.session.CurEpoch = 1 ∧ result.1.session.PrevEpoch = 0 := by
  decide

-- A failed response and a failed pending open make no replay or promotion
-- change. A duplicate Reader cannot reopen a failed stream direction.
example :
    let s := initial ikResponder 4
    let r := run s [.datagramMode, .sendInit 7, .recvResponse 0 0 true true 7 1 false]
    let p := run s [.datagramMode, .recvInit 0 0 true true 7 false,
      .sendResponse 7, .openPacket 1 262144 false true]
    let streamRun := run s [.streamRole false, .datagramMode, .streamFrame false 1 false,
      .streamRole false, .streamFrame false 1 true, .nextPSK]
    r.2 = [.none, .none, .none] ∧ !r.1.session.HasPendingRecvEpoch = true ∧
    replayWindow_check (r.1.slots 0).replay 0 = true ∧
    p.1.session.HasPendingRecvEpoch = true ∧ p.1.session.CurEpoch = 0 ∧
    replayWindow_check (p.1.slots 1).replay 262144 = true ∧
    (p.1.slots 1).segment.CurSeg = 0 ∧
    streamRun.1.recv.Failed = true ∧ streamRun.2 = List.replicate 6 .none := by
  decide

-- A stream Close closes just the reader, not the opposite writer.
example :
    let r := run (initial ikResponder 4)
      [.streamRole false, .streamRole true, .streamFrame false 6 true,
       .streamFrame false 1 true, .streamFrame true 1 true, .nextPSK]
    r.1.recv.Closed = true ∧ r.2 = [.none, .none, .none, .none, .stream true, .psk] := by
  decide

-- Send failure can terminate its direction without reopening it or discarding
-- a successful later receive. EndStream cannot close an unacquired role.
example :
    let s := initial ikResponder 4
    let r := run s [.endStream false, .datagramMode, .seal false, .seal true,
      .openPacket 0 0 true true, .nextPSK]
    r.1.send.Failed = true ∧ r.1.recv.Closed = false ∧
    r.2 = [.none, .none, .none, .none, .packet 0 0, .psk] := by
  decide

#print axioms Spec.Refinement.CascadeHistory.no_duplicate_delivery
#print axioms Spec.Refinement.CascadeHistory.no_psk_before_confirmation
#print axioms Spec.Refinement.CascadeHistory.failed_receive_no_mark_or_promote
#print axioms Spec.Refinement.CascadeHistory.mode_exclusion_and_termination
#print axioms Spec.Refinement.CascadeHistory.pending_promotion_keeps_replay

end Spec.Refinement.CascadeHistory
