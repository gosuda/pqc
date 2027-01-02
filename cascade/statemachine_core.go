package cascade

// Layer 1 Gobra-subset pure state machine for CascadePQS v3: XX/IK flights,
// single-use ephemeral decapsulation, XX Block3A static-decapsulation gating,
// split-only-when-finished, irreversible mode lock, Responder PeerConfirmed/NextPSK
// gating, stream FrameRekey segment-jump, bilateral KEM ratchet + tie-break,
// per-epoch replay/grace bounds, and non-mutating curSeg+1 lookahead.
// Free of imports, sync, runtime, any, clear, and range loops.

const (
	patternCoreXX           uint8  = 1
	patternCoreIK           uint8  = 2
	xxMaxFlights            uint8  = 4
	ikMaxFlights            uint8  = 2
	maxBlock3AFailures      uint8  = 3
	modeCoreUnbound         uint8  = 0
	modeCoreDatagram        uint8  = 1
	modeCoreStream          uint8  = 2
	frameCoreData           uint8  = 1
	frameCoreAppControl     uint8  = 2
	frameCoreRekey          uint8  = 3
	frameCoreKEMRatchetInit uint8  = 4
	frameCoreKEMRatchetResp uint8  = 5
	frameCoreClose          uint8  = 6
	frameCorePadding        uint8  = 7
	maxTransportEpoch       uint32 = 4294967295
	maxTransportSeq         uint64 = 18446744073709551615
	segSizeCore             uint64 = 262144
	maxSegCore              uint64 = 70368744177663
	maxReplayWindowCore     uint64 = 128
	errPQSOK                uint8  = 0
	errPQSInvalidState      uint8  = 1
	errPQSFlightOrder       uint8  = 2
	errPQSCryptoFailed      uint8  = 3
	errPQSNotFinished       uint8  = 4
	errPQSReplayReject      uint8  = 5
	errPQSEpochMismatch     uint8  = 6
	errPQSOverflow          uint8  = 7
	errPQSRatchetState      uint8  = 8
	errPQSModeConflict      uint8  = 9
	errPQSConsecutiveRekey  uint8  = 10
	errPQSBadFrameType      uint8  = 11
)

type pqsHandshakeState struct {
	Pattern, Flight, Block3AFailures              uint8
	Initiator, EphemeralSKConsumed, Block3AAuthed bool
	Finished, SplitDone, Failed                   bool
}

type pqsHandshakeStep struct {
	Next                     pqsHandshakeState
	ZeroizeSecrets, CanSplit bool
	ErrCode                  uint8
}

type pqsSessionCoreState struct {
	Mode                                                       uint8
	HasStreamWriter, HasStreamReader, Initiator, PeerConfirmed bool
	SendEpoch, CurEpoch, PrevEpoch, PendingRecvEpoch           uint32
	OutboundRatchetID, InboundRatchetID                        uint32
	SendSeq, PrevEpochGraceLeft                                uint64
	HasPrevEpoch, HasPendingRecvEpoch, PendingSwitchSend       bool
	OutboundInitActive, InboundReqActive, Failed               bool
}

type pqsSessionStep struct {
	Next                                                                pqsSessionCoreState
	AssignedEpoch                                                       uint32
	AssignedSeq                                                         uint64
	PeerJustConfirmed, SwitchSendEpoch, EvictPrevEpoch, IgnoreAsPadding bool
	ZeroizeOutboundInit, DeliverRatchetInit, ZeroizeSecrets, Accepted   bool
	ErrCode                                                             uint8
}

type pqsEpochRecvState struct {
	Active, ReplayInitialized, HasPrevSeg   bool
	Epoch                                   uint32
	ReplayHighest, CurSeg, PrevSegGraceLeft uint64
}

type pqsEpochOpenInput struct {
	PktSeq, ReplayWindow uint64
	AlreadySeen, AEADOK  bool
}

type pqsEpochOpenStep struct {
	Next                                  pqsEpochRecvState
	PktSeg                                uint64
	PromoteNextSeg, WipePrevSeg, Accepted bool
	ErrCode                               uint8
}

type pqsStreamCoreState struct {
	CurSeg, NextSeq                             uint64
	LastWasRekey, Closed, PeerConfirmed, Failed bool
}

type pqsStreamStep struct {
	Next                                                               pqsStreamCoreState
	AssignedSeg, AssignedSeq                                           uint64
	AdvanceSegChain, NoOp, PeerJustConfirmed, ZeroizeSecrets, Accepted bool
	ErrCode                                                            uint8
}

/*@
pure
decreases
@*/

func isFinalFlight(pattern, flight uint8) bool {
	return (pattern == patternCoreXX && flight == xxMaxFlights) || (pattern == patternCoreIK && flight == ikMaxFlights)
}

/*@
pure
decreases
@*/

func validFlightBound(pattern, flight uint8) bool {
	return (pattern == patternCoreXX && flight <= xxMaxFlights) || (pattern == patternCoreIK && flight <= ikMaxFlights)
}

/*@
pure
decreases
@*/

func validBlock3AFlags(st pqsHandshakeState) bool {
	return st.Block3AFailures <= maxBlock3AFailures && (!st.Block3AAuthed || (st.Pattern == patternCoreXX && !st.Initiator && st.Flight >= uint8(2)))
}

/*@
pure
decreases
@*/

func validHandshakeFlags(st pqsHandshakeState) bool {
	return (!st.Failed || !st.Finished) && (!st.Finished || isFinalFlight(st.Pattern, st.Flight)) && (!st.SplitDone || st.Finished) && validBlock3AFlags(st)
}

/*@
pure
decreases
@*/

func validHandshakeCore(st pqsHandshakeState) bool {
	return (st.Pattern == patternCoreXX || st.Pattern == patternCoreIK) && validFlightBound(st.Pattern, st.Flight) && validHandshakeFlags(st)
}

/*@
pure
decreases
@*/

func isHandshakeTerminal(st pqsHandshakeState) bool {
	return st.Failed || st.Finished || st.SplitDone
}

/*@
pure
decreases
@*/

func isExpectedIKDirection(initiator bool, curFlight uint8, isWrite bool) bool {
	return (curFlight == uint8(0) && initiator == isWrite) || (curFlight == uint8(1) && initiator != isWrite)
}

/*@
pure
decreases
@*/

func isExpectedXXDirection(initiator bool, curFlight uint8, isWrite bool) bool {
	return ((curFlight == uint8(0) || curFlight == uint8(2)) && initiator == isWrite) || ((curFlight == uint8(1) || curFlight == uint8(3)) && initiator != isWrite)
}

/*@
pure
decreases
@*/

func isExpectedFlightDirection(pattern uint8, initiator bool, curFlight uint8, isWrite bool) bool {
	return (pattern == patternCoreIK && isExpectedIKDirection(initiator, curFlight, isWrite)) || (pattern == patternCoreXX && isExpectedXXDirection(initiator, curFlight, isWrite))
}

/*@
pure
decreases
@*/

func canDecapsXXStaticCore(st pqsHandshakeState) bool {
	return st.Pattern == patternCoreXX && !st.Initiator && st.Flight == uint8(2) && st.Block3AAuthed && !isHandshakeTerminal(st)
}

/*@
pure
decreases
@*/

func canExportNextPSKCore(st pqsSessionCoreState) bool {
	return !st.Failed && st.PeerConfirmed
}

/*@
pure
decreases
@*/

func validSessionModeCore(st pqsSessionCoreState) bool {
	return (st.Mode == modeCoreUnbound && !st.HasStreamWriter && !st.HasStreamReader) || (st.Mode == modeCoreDatagram && !st.HasStreamWriter && !st.HasStreamReader) || (st.Mode == modeCoreStream && (st.HasStreamWriter || st.HasStreamReader))
}

/*@
pure
decreases
@*/

func validSessionEpochSlotsCore(st pqsSessionCoreState) bool {
	return !(st.HasPrevEpoch && st.HasPendingRecvEpoch)
}

/*@
pure
decreases
@*/

func isAllowedStreamFrameCore(frameType uint8) bool {
	return frameType == frameCoreData || frameType == frameCoreRekey || frameType == frameCoreClose || frameType == frameCorePadding
}

/*@
pure
decreases
@*/

func isEpochReplayRejectedCore(ep pqsEpochRecvState, inp pqsEpochOpenInput) bool {
	return ep.ReplayInitialized && inp.PktSeq <= ep.ReplayHighest && (inp.PktSeq == ep.ReplayHighest || ep.ReplayHighest-inp.PktSeq >= inp.ReplayWindow || inp.AlreadySeen)
}

/*@
pure
decreases
@*/

func isValidCandidateSegCore(ep pqsEpochRecvState, pktSeg uint64) bool {
	return pktSeg == ep.CurSeg || (ep.HasPrevSeg && ep.CurSeg > uint64(0) && pktSeg == ep.CurSeg-uint64(1)) || (ep.CurSeg < maxSegCore && pktSeg == ep.CurSeg+uint64(1))
}

/*@
pure
decreases
@*/

func canAcceptRatchetInitRecv(st pqsSessionCoreState, ratchetID uint32) bool {
	return !st.HasPendingRecvEpoch && !st.InboundReqActive && ratchetID > uint32(0)
}

/*@
requires true
ensures  ((pattern != patternCoreXX && pattern != patternCoreIK) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((pattern == patternCoreXX || pattern == patternCoreIK) ==> (validHandshakeCore(res.Next) && 0 <= res.Next.Flight && !res.Next.Failed && !res.Next.Finished && !res.Next.SplitDone && res.Next.Flight == uint8(0) && res.Next.Pattern == pattern && res.Next.Initiator == initiator && !res.Next.EphemeralSKConsumed && res.Next.Block3AFailures == uint8(0) && !res.Next.Block3AAuthed && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSOK))
@*/

func initHandshakeCore(pattern uint8, initiator bool) (res pqsHandshakeStep) {
	if pattern != patternCoreXX && pattern != patternCoreIK {
		return pqsHandshakeStep{Next: pqsHandshakeState{Failed: true}, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	return pqsHandshakeStep{Next: pqsHandshakeState{Pattern: pattern, Initiator: initiator}, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.Flight && 0 <= st.Block3AFailures
ensures  validHandshakeCore(res.Next) && res.Next.Failed && !res.Next.Finished && !res.Next.SplitDone && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSCryptoFailed && (validHandshakeCore(st) ==> (res.Next.EphemeralSKConsumed == st.EphemeralSKConsumed && res.Next.Block3AAuthed == st.Block3AAuthed && res.Next.Block3AFailures == st.Block3AFailures))
@*/

func failHandshakeCore(st pqsHandshakeState) (res pqsHandshakeStep) {
	if !validHandshakeCore(st) {
		return pqsHandshakeStep{Next: pqsHandshakeState{Pattern: patternCoreXX, Failed: true}, ZeroizeSecrets: true, ErrCode: errPQSCryptoFailed}
	}
	failed := st
	failed.Failed, failed.Finished, failed.SplitDone = true, false, false
	return pqsHandshakeStep{Next: failed, ZeroizeSecrets: true, ErrCode: errPQSCryptoFailed}
}

/*@
requires 0 <= st.Flight && 0 <= st.Block3AFailures
ensures  validHandshakeCore(res.Next) && (!validHandshakeCore(st) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && isHandshakeTerminal(st)) ==> (res.Next == st && res.ZeroizeSecrets == st.Failed && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !isExpectedFlightDirection(st.Pattern, st.Initiator, st.Flight, true)) ==> (res.Next == st && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSFlightOrder)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && isExpectedFlightDirection(st.Pattern, st.Initiator, st.Flight, true) && !cryptoOK) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSCryptoFailed)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && isExpectedFlightDirection(st.Pattern, st.Initiator, st.Flight, true) && cryptoOK) ==> (!res.Next.Failed && res.Next.Flight == st.Flight+uint8(1) && res.Next.Finished == isFinalFlight(st.Pattern, res.Next.Flight) && res.CanSplit == res.Next.Finished && !res.ZeroizeSecrets && res.ErrCode == errPQSOK))
@*/

func stepHandshakeWriteCore(st pqsHandshakeState, cryptoOK bool) (res pqsHandshakeStep) {
	if !validHandshakeCore(st) {
		return pqsHandshakeStep{Next: pqsHandshakeState{Pattern: patternCoreXX, Failed: true}, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if isHandshakeTerminal(st) {
		return pqsHandshakeStep{Next: st, ZeroizeSecrets: st.Failed, ErrCode: errPQSInvalidState}
	}
	if !isExpectedFlightDirection(st.Pattern, st.Initiator, st.Flight, true) {
		return pqsHandshakeStep{Next: st, ErrCode: errPQSFlightOrder}
	}
	if !cryptoOK {
		return failHandshakeCore(st)
	}
	next := st
	next.Flight = st.Flight + uint8(1)
	if isFinalFlight(st.Pattern, next.Flight) {
		next.Finished = true
	}
	return pqsHandshakeStep{Next: next, CanSplit: next.Finished, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.Flight && 0 <= st.Block3AFailures
ensures  validHandshakeCore(res.Next) && (!validHandshakeCore(st) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && isHandshakeTerminal(st)) ==> (res.Next == st && res.ZeroizeSecrets == st.Failed && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && (st.Initiator || st.Flight != uint8(0))) ==> (res.Next == st && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSFlightOrder)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !st.Initiator && st.Flight == uint8(0) && !cryptoOK) ==> (res.Next == st && !res.Next.Failed && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSCryptoFailed)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !st.Initiator && st.Flight == uint8(0) && cryptoOK) ==> (!res.Next.Failed && res.Next.Flight == uint8(1) && !res.Next.Finished && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSOK))
@*/

func stepHandshakeReadF1Core(st pqsHandshakeState, cryptoOK bool) (res pqsHandshakeStep) {
	if !validHandshakeCore(st) {
		return pqsHandshakeStep{Next: pqsHandshakeState{Pattern: patternCoreXX, Failed: true}, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if isHandshakeTerminal(st) {
		return pqsHandshakeStep{Next: st, ZeroizeSecrets: st.Failed, ErrCode: errPQSInvalidState}
	}
	if st.Initiator || st.Flight != uint8(0) {
		return pqsHandshakeStep{Next: st, ErrCode: errPQSFlightOrder}
	}
	if !cryptoOK {
		return pqsHandshakeStep{Next: st, ErrCode: errPQSCryptoFailed}
	}
	next := st
	next.Flight = uint8(1)
	return pqsHandshakeStep{Next: next, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.Flight && 0 <= st.Block3AFailures
ensures  validHandshakeCore(res.Next) && (!validHandshakeCore(st) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && (isHandshakeTerminal(st) || st.EphemeralSKConsumed)) ==> (res.Next.Failed == st.Failed && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !st.EphemeralSKConsumed && (!st.Initiator || st.Flight != uint8(1))) ==> (res.Next == st && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSFlightOrder)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !st.EphemeralSKConsumed && st.Initiator && st.Flight == uint8(1) && !cryptoOK) ==> (res.Next.EphemeralSKConsumed && res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSCryptoFailed)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !st.EphemeralSKConsumed && st.Initiator && st.Flight == uint8(1) && cryptoOK) ==> (res.Next.EphemeralSKConsumed && !res.Next.Failed && res.Next.Flight == uint8(2) && res.Next.Finished == isFinalFlight(st.Pattern, uint8(2)) && res.CanSplit == res.Next.Finished && !res.ZeroizeSecrets && res.ErrCode == errPQSOK))
@*/

func stepHandshakeConsumeEphemeralF2Core(st pqsHandshakeState, cryptoOK bool) (res pqsHandshakeStep) {
	if !validHandshakeCore(st) {
		return pqsHandshakeStep{Next: pqsHandshakeState{Pattern: patternCoreXX, Failed: true}, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if isHandshakeTerminal(st) || st.EphemeralSKConsumed {
		return pqsHandshakeStep{Next: st, ZeroizeSecrets: st.Failed || st.EphemeralSKConsumed, ErrCode: errPQSInvalidState}
	}
	if !st.Initiator || st.Flight != uint8(1) {
		return pqsHandshakeStep{Next: st, ErrCode: errPQSFlightOrder}
	}
	consumed := st
	consumed.EphemeralSKConsumed = true
	if !cryptoOK {
		return failHandshakeCore(consumed)
	}
	consumed.Flight = uint8(2)
	if isFinalFlight(st.Pattern, consumed.Flight) {
		consumed.Finished = true
	}
	return pqsHandshakeStep{Next: consumed, CanSplit: consumed.Finished, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.Flight && 0 <= st.Block3AFailures
ensures  validHandshakeCore(res.Next) && (!validHandshakeCore(st) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && (isHandshakeTerminal(st) || st.Block3AAuthed)) ==> (res.Next == st && res.ZeroizeSecrets == st.Failed && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !st.Block3AAuthed && (st.Pattern != patternCoreXX || st.Initiator || st.Flight != uint8(2))) ==> (res.Next == st && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSFlightOrder)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !st.Block3AAuthed && st.Pattern == patternCoreXX && !st.Initiator && st.Flight == uint8(2) && !block3AOK && st.Block3AFailures+uint8(1) < maxBlock3AFailures) ==> (!res.Next.Failed && !res.Next.Block3AAuthed && res.Next.Block3AFailures == st.Block3AFailures+uint8(1) && res.Next.Flight == uint8(2) && !res.ZeroizeSecrets && res.ErrCode == errPQSCryptoFailed)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !st.Block3AAuthed && st.Pattern == patternCoreXX && !st.Initiator && st.Flight == uint8(2) && !block3AOK && st.Block3AFailures+uint8(1) >= maxBlock3AFailures) ==> (res.Next.Failed && !res.Next.Block3AAuthed && res.Next.Block3AFailures == maxBlock3AFailures && res.ZeroizeSecrets && res.ErrCode == errPQSCryptoFailed)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && !st.Block3AAuthed && st.Pattern == patternCoreXX && !st.Initiator && st.Flight == uint8(2) && block3AOK) ==> (!res.Next.Failed && res.Next.Block3AAuthed && canDecapsXXStaticCore(res.Next) && res.Next.Flight == uint8(2) && !res.ZeroizeSecrets && res.ErrCode == errPQSOK))
@*/

func stepHandshakeXXF3ACore(st pqsHandshakeState, block3AOK bool) (res pqsHandshakeStep) {
	if !validHandshakeCore(st) {
		return pqsHandshakeStep{Next: pqsHandshakeState{Pattern: patternCoreXX, Failed: true}, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if isHandshakeTerminal(st) || st.Block3AAuthed {
		return pqsHandshakeStep{Next: st, ZeroizeSecrets: st.Failed, ErrCode: errPQSInvalidState}
	}
	if st.Pattern != patternCoreXX || st.Initiator || st.Flight != uint8(2) {
		return pqsHandshakeStep{Next: st, ErrCode: errPQSFlightOrder}
	}
	next := st
	if !block3AOK {
		if st.Block3AFailures+uint8(1) >= maxBlock3AFailures {
			next.Block3AFailures = maxBlock3AFailures
			return failHandshakeCore(next)
		}
		next.Block3AFailures = st.Block3AFailures + uint8(1)
		return pqsHandshakeStep{Next: next, ErrCode: errPQSCryptoFailed}
	}
	next.Block3AAuthed = true
	return pqsHandshakeStep{Next: next, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.Flight && 0 <= st.Block3AFailures
ensures  validHandshakeCore(res.Next) && (!validHandshakeCore(st) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && !canDecapsXXStaticCore(st)) ==> (res.Next == st && res.ZeroizeSecrets == st.Failed && !res.CanSplit && res.ErrCode != errPQSOK)) && ((validHandshakeCore(st) && canDecapsXXStaticCore(st) && !block3BOK) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSCryptoFailed)) && ((validHandshakeCore(st) && canDecapsXXStaticCore(st) && block3BOK) ==> (!res.Next.Failed && res.Next.Flight == uint8(3) && !res.Next.Finished && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSOK))
@*/

func stepHandshakeXXF3BCore(st pqsHandshakeState, block3BOK bool) (res pqsHandshakeStep) {
	if !validHandshakeCore(st) {
		return pqsHandshakeStep{Next: pqsHandshakeState{Pattern: patternCoreXX, Failed: true}, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if !canDecapsXXStaticCore(st) {
		return pqsHandshakeStep{Next: st, ZeroizeSecrets: st.Failed, ErrCode: errPQSInvalidState}
	}
	if !block3BOK {
		return failHandshakeCore(st)
	}
	next := st
	next.Flight = uint8(3)
	return pqsHandshakeStep{Next: next, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.Flight && 0 <= st.Block3AFailures
ensures  validHandshakeCore(res.Next) && (!validHandshakeCore(st) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && isHandshakeTerminal(st)) ==> (res.Next == st && res.ZeroizeSecrets == st.Failed && !res.CanSplit && res.ErrCode == errPQSInvalidState)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && (st.Pattern != patternCoreXX || !st.Initiator || st.Flight != uint8(3))) ==> (res.Next == st && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSFlightOrder)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && st.Pattern == patternCoreXX && st.Initiator && st.Flight == uint8(3) && !cryptoOK) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSCryptoFailed)) && ((validHandshakeCore(st) && !isHandshakeTerminal(st) && st.Pattern == patternCoreXX && st.Initiator && st.Flight == uint8(3) && cryptoOK) ==> (!res.Next.Failed && res.Next.Flight == uint8(4) && res.Next.Finished && res.CanSplit && !res.ZeroizeSecrets && res.ErrCode == errPQSOK))
@*/

func stepHandshakeXXF4Core(st pqsHandshakeState, cryptoOK bool) (res pqsHandshakeStep) {
	if !validHandshakeCore(st) {
		return pqsHandshakeStep{Next: pqsHandshakeState{Pattern: patternCoreXX, Failed: true}, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if isHandshakeTerminal(st) {
		return pqsHandshakeStep{Next: st, ZeroizeSecrets: st.Failed, ErrCode: errPQSInvalidState}
	}
	if st.Pattern != patternCoreXX || !st.Initiator || st.Flight != uint8(3) {
		return pqsHandshakeStep{Next: st, ErrCode: errPQSFlightOrder}
	}
	if !cryptoOK {
		return failHandshakeCore(st)
	}
	next := st
	next.Flight, next.Finished = uint8(4), true
	return pqsHandshakeStep{Next: next, CanSplit: true, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.Flight && 0 <= st.Block3AFailures
ensures  validHandshakeCore(res.Next) && (!validHandshakeCore(st) ==> (res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState && sess.Failed)) && ((validHandshakeCore(st) && (st.Failed || st.SplitDone)) ==> (res.Next == st && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState && sess.Failed)) && ((validHandshakeCore(st) && !st.Failed && !st.SplitDone && !st.Finished) ==> (res.Next == st && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSNotFinished && sess.Failed)) && ((validHandshakeCore(st) && !st.Failed && st.Finished && !st.SplitDone) ==> (!res.Next.Failed && res.Next.Finished && res.Next.SplitDone && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSOK && !sess.Failed && validSessionModeCore(sess) && validSessionEpochSlotsCore(sess) && sess.Mode == modeCoreUnbound && sess.Initiator == st.Initiator && sess.PeerConfirmed == st.Initiator && canExportNextPSKCore(sess) == st.Initiator && sess.SendEpoch == uint32(0) && sess.SendSeq == uint64(0) && sess.CurEpoch == uint32(0) && !sess.HasPrevEpoch && !sess.HasPendingRecvEpoch && !sess.OutboundInitActive && !sess.InboundReqActive))
@*/

func stepHandshakeSplitCore(st pqsHandshakeState) (res pqsHandshakeStep, sess pqsSessionCoreState) {
	if !validHandshakeCore(st) {
		return pqsHandshakeStep{Next: pqsHandshakeState{Pattern: patternCoreXX, Failed: true}, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}, pqsSessionCoreState{Failed: true}
	}
	if st.Failed || st.SplitDone {
		return pqsHandshakeStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}, pqsSessionCoreState{Failed: true}
	}
	if !st.Finished {
		return pqsHandshakeStep{Next: st, ErrCode: errPQSNotFinished}, pqsSessionCoreState{Failed: true}
	}
	next := st
	next.SplitDone = true
	return pqsHandshakeStep{Next: next, ZeroizeSecrets: true, ErrCode: errPQSOK},
		pqsSessionCoreState{Mode: modeCoreUnbound, Initiator: st.Initiator, PeerConfirmed: st.Initiator}
}

/*@
pure
decreases
@*/

func canAcquireStreamRoleCore(st pqsSessionCoreState, isWriter bool) bool {
	return st.Mode != modeCoreDatagram && !(isWriter && st.HasStreamWriter) && !(!isWriter && st.HasStreamReader)
}

/*@
pure
decreases
@*/

func validStreamCoreState(st pqsStreamCoreState) bool {
	return st.CurSeg <= maxSegCore && st.NextSeq/segSizeCore == st.CurSeg
}

/*@
requires true
ensures  ((validSessionModeCore(st) || res.Accepted) ==> validSessionModeCore(res.Next)) && (st.Mode == modeCoreDatagram ==> res.Next.Mode == modeCoreDatagram) && (st.Mode == modeCoreStream ==> res.Next.Mode == modeCoreStream) && ((st.Failed || !validSessionModeCore(st) || st.Mode == modeCoreStream) ==> (!res.Accepted && res.Next == st && res.ErrCode != errPQSOK)) && ((!st.Failed && validSessionModeCore(st) && st.Mode != modeCoreStream) ==> (res.Accepted && res.Next.Mode == modeCoreDatagram && res.ErrCode == errPQSOK))
@*/

func stepAcquireDatagramModeCore(st pqsSessionCoreState) (res pqsSessionStep) {
	if st.Failed {
		return pqsSessionStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if !validSessionModeCore(st) {
		return pqsSessionStep{Next: st, ErrCode: errPQSInvalidState}
	}
	if st.Mode == modeCoreStream {
		return pqsSessionStep{Next: st, ErrCode: errPQSModeConflict}
	}
	next := st
	next.Mode = modeCoreDatagram
	return pqsSessionStep{Next: next, Accepted: true, ErrCode: errPQSOK}
}

/*@
requires true
ensures  ((validSessionModeCore(st) || res.Accepted) ==> validSessionModeCore(res.Next)) && (st.Mode == modeCoreDatagram ==> res.Next.Mode == modeCoreDatagram) && (st.Mode == modeCoreStream ==> res.Next.Mode == modeCoreStream) && ((st.Failed || !validSessionModeCore(st) || !canAcquireStreamRoleCore(st, isWriter)) ==> (!res.Accepted && res.Next == st && res.ErrCode != errPQSOK)) && ((!st.Failed && validSessionModeCore(st) && canAcquireStreamRoleCore(st, isWriter)) ==> (res.Accepted && res.Next.Mode == modeCoreStream && res.ErrCode == errPQSOK && (isWriter ==> (res.Next.HasStreamWriter && res.Next.HasStreamReader == st.HasStreamReader)) && (!isWriter ==> (res.Next.HasStreamReader && res.Next.HasStreamWriter == st.HasStreamWriter))))
@*/

func stepAcquireStreamRoleCore(st pqsSessionCoreState, isWriter bool) (res pqsSessionStep) {
	if st.Failed {
		return pqsSessionStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if !validSessionModeCore(st) {
		return pqsSessionStep{Next: st, ErrCode: errPQSInvalidState}
	}
	if !canAcquireStreamRoleCore(st, isWriter) {
		return pqsSessionStep{Next: st, ErrCode: errPQSModeConflict}
	}
	next := st
	next.Mode = modeCoreStream
	if isWriter {
		next.HasStreamWriter = true
	} else {
		next.HasStreamReader = true
	}
	return pqsSessionStep{Next: next, Accepted: true, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.SendEpoch && 0 <= st.SendSeq
ensures  ((st.Failed || st.Mode != modeCoreDatagram || st.SendSeq == maxTransportSeq || !aeadOK) ==> (!res.Accepted && res.ErrCode != errPQSOK)) && ((!st.Failed && st.Mode == modeCoreDatagram && (st.SendSeq == maxTransportSeq || !aeadOK)) ==> (res.Next.Failed && res.ZeroizeSecrets)) && ((!st.Failed && st.Mode == modeCoreDatagram && st.SendSeq < maxTransportSeq && aeadOK) ==> (!res.Next.Failed && res.Accepted && !res.ZeroizeSecrets && res.ErrCode == errPQSOK && res.AssignedEpoch == st.SendEpoch && res.AssignedSeq == st.SendSeq && res.Next.SendEpoch == st.SendEpoch && res.Next.SendSeq == st.SendSeq+uint64(1)))
@*/

func stepDatagramSealCore(st pqsSessionCoreState, aeadOK bool) (res pqsSessionStep) {
	if st.Failed {
		return pqsSessionStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if st.Mode != modeCoreDatagram {
		return pqsSessionStep{Next: st, ErrCode: errPQSModeConflict}
	}
	if st.SendSeq >= maxTransportSeq || !aeadOK {
		failed := st
		failed.Failed = true
		code := errPQSCryptoFailed
		if st.SendSeq >= maxTransportSeq {
			code = errPQSOverflow
		}
		return pqsSessionStep{Next: failed, ZeroizeSecrets: true, ErrCode: code}
	}
	next := st
	next.SendSeq = st.SendSeq + uint64(1)
	return pqsSessionStep{Next: next, AssignedEpoch: st.SendEpoch, AssignedSeq: st.SendSeq, Accepted: true, ErrCode: errPQSOK}
}

/*@
requires 0 <= ep.Epoch && 0 <= ep.ReplayHighest && 0 <= ep.CurSeg && 0 <= ep.PrevSegGraceLeft && 0 <= inp.PktSeq && 0 <= inp.ReplayWindow
ensures  ((!ep.Active || ep.CurSeg > maxSegCore || inp.ReplayWindow < uint64(1) || inp.ReplayWindow > maxReplayWindowCore || !isValidCandidateSegCore(ep, inp.PktSeq/segSizeCore) || isEpochReplayRejectedCore(ep, inp) || !inp.AEADOK) ==> (!res.Accepted && res.Next == ep && !res.PromoteNextSeg && !res.WipePrevSeg && res.ErrCode != errPQSOK)) && ((!inp.AEADOK) ==> (res.Next == ep && !res.Accepted && !res.PromoteNextSeg && !res.WipePrevSeg)) && ((ep.Active && ep.CurSeg <= maxSegCore && uint64(1) <= inp.ReplayWindow && inp.ReplayWindow <= maxReplayWindowCore && isValidCandidateSegCore(ep, inp.PktSeq/segSizeCore) && !isEpochReplayRejectedCore(ep, inp) && inp.AEADOK) ==> (res.Accepted && res.ErrCode == errPQSOK && res.Next.ReplayInitialized && res.Next.CurSeg <= maxSegCore && (ep.CurSeg < maxSegCore && inp.PktSeq/segSizeCore == ep.CurSeg+uint64(1) ==> (res.PromoteNextSeg && res.Next.CurSeg == ep.CurSeg+uint64(1) && res.Next.HasPrevSeg && res.Next.PrevSegGraceLeft == inp.ReplayWindow)) && (inp.PktSeq/segSizeCore == ep.CurSeg && ep.HasPrevSeg && ep.PrevSegGraceLeft <= uint64(1) ==> (res.WipePrevSeg && !res.Next.HasPrevSeg && res.Next.PrevSegGraceLeft == uint64(0))) && (inp.PktSeq/segSizeCore == ep.CurSeg && ep.HasPrevSeg && ep.PrevSegGraceLeft > uint64(1) ==> (!res.WipePrevSeg && res.Next.HasPrevSeg && res.Next.PrevSegGraceLeft == ep.PrevSegGraceLeft-uint64(1)))))
@*/

func stepEpochRecvOpenCore(ep pqsEpochRecvState, inp pqsEpochOpenInput) (res pqsEpochOpenStep) {
	pktSeg := inp.PktSeq / segSizeCore
	if !ep.Active || ep.CurSeg > maxSegCore || inp.ReplayWindow < uint64(1) || inp.ReplayWindow > maxReplayWindowCore {
		return pqsEpochOpenStep{Next: ep, PktSeg: pktSeg, ErrCode: errPQSInvalidState}
	}
	if !isValidCandidateSegCore(ep, pktSeg) || isEpochReplayRejectedCore(ep, inp) {
		return pqsEpochOpenStep{Next: ep, PktSeg: pktSeg, ErrCode: errPQSReplayReject}
	}
	if !inp.AEADOK {
		return pqsEpochOpenStep{Next: ep, PktSeg: pktSeg, ErrCode: errPQSCryptoFailed}
	}
	return commitEpochRecvOpenCore(ep, inp, pktSeg)
}

/*@
requires ep.Active && 0 <= ep.Epoch && 0 <= ep.ReplayHighest && 0 <= ep.CurSeg && ep.CurSeg <= maxSegCore && 0 <= ep.PrevSegGraceLeft && 0 <= inp.PktSeq && uint64(1) <= inp.ReplayWindow && inp.ReplayWindow <= maxReplayWindowCore && pktSeg == inp.PktSeq/segSizeCore && isValidCandidateSegCore(ep, pktSeg)
ensures  res.Accepted && res.ErrCode == errPQSOK && res.Next.ReplayInitialized && res.Next.CurSeg <= maxSegCore && (ep.CurSeg < maxSegCore && pktSeg == ep.CurSeg+uint64(1) ==> (res.PromoteNextSeg && res.Next.CurSeg == ep.CurSeg+uint64(1) && res.Next.HasPrevSeg && res.Next.PrevSegGraceLeft == inp.ReplayWindow)) && (pktSeg == ep.CurSeg && ep.HasPrevSeg && ep.PrevSegGraceLeft <= uint64(1) ==> (res.WipePrevSeg && !res.Next.HasPrevSeg && res.Next.PrevSegGraceLeft == uint64(0))) && (pktSeg == ep.CurSeg && ep.HasPrevSeg && ep.PrevSegGraceLeft > uint64(1) ==> (!res.WipePrevSeg && res.Next.HasPrevSeg && res.Next.PrevSegGraceLeft == ep.PrevSegGraceLeft-uint64(1)))
@*/

func commitEpochRecvOpenCore(ep pqsEpochRecvState, inp pqsEpochOpenInput, pktSeg uint64) (res pqsEpochOpenStep) {
	next := ep
	if !ep.ReplayInitialized || inp.PktSeq > ep.ReplayHighest {
		next.ReplayInitialized, next.ReplayHighest = true, inp.PktSeq
	}
	promoteNext, wipePrev := false, false
	if ep.CurSeg < maxSegCore && pktSeg == ep.CurSeg+uint64(1) {
		next.CurSeg, next.HasPrevSeg, next.PrevSegGraceLeft = ep.CurSeg+uint64(1), true, inp.ReplayWindow
		promoteNext = true
	} else if pktSeg == ep.CurSeg && ep.HasPrevSeg {
		if ep.PrevSegGraceLeft <= uint64(1) {
			next.HasPrevSeg, next.PrevSegGraceLeft, wipePrev = false, uint64(0), true
		} else {
			next.PrevSegGraceLeft = ep.PrevSegGraceLeft - uint64(1)
		}
	}
	return pqsEpochOpenStep{Next: next, PktSeg: pktSeg, PromoteNextSeg: promoteNext, WipePrevSeg: wipePrev, Accepted: true, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.SendEpoch && 0 <= st.CurEpoch && 0 <= ratchetID
ensures  ((validSessionEpochSlotsCore(st) || res.Accepted) ==> validSessionEpochSlotsCore(res.Next)) && ((st.Failed || st.Mode != modeCoreDatagram || st.HasPendingRecvEpoch || st.OutboundInitActive || st.InboundReqActive || ratchetID == uint32(0) || st.CurEpoch == maxTransportEpoch || st.SendEpoch == maxTransportEpoch) ==> (!res.Accepted && res.Next == st && res.ErrCode != errPQSOK)) && ((!st.Failed && st.Mode == modeCoreDatagram && !st.HasPendingRecvEpoch && !st.OutboundInitActive && !st.InboundReqActive && ratchetID > uint32(0) && st.CurEpoch < maxTransportEpoch && st.SendEpoch < maxTransportEpoch) ==> (res.Accepted && res.ErrCode == errPQSOK && res.Next.OutboundInitActive && res.Next.OutboundRatchetID == ratchetID))
@*/

func stepKEMRatchetInitSendCore(st pqsSessionCoreState, ratchetID uint32) (res pqsSessionStep) {
	if st.Failed {
		return pqsSessionStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if st.Mode != modeCoreDatagram {
		return pqsSessionStep{Next: st, ErrCode: errPQSModeConflict}
	}
	if st.HasPendingRecvEpoch || st.OutboundInitActive || st.InboundReqActive || ratchetID == uint32(0) {
		return pqsSessionStep{Next: st, ErrCode: errPQSRatchetState}
	}
	if st.CurEpoch >= maxTransportEpoch || st.SendEpoch >= maxTransportEpoch {
		return pqsSessionStep{Next: st, ErrCode: errPQSOverflow}
	}
	next := st
	next.OutboundInitActive, next.OutboundRatchetID = true, ratchetID
	return pqsSessionStep{Next: next, AssignedEpoch: st.SendEpoch, Accepted: true, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.CurEpoch && 0 <= ratchetID
ensures  ((validSessionEpochSlotsCore(st) || res.Accepted) ==> validSessionEpochSlotsCore(res.Next)) && ((st.Failed || st.Mode != modeCoreDatagram || !canAcceptRatchetInitRecv(st, ratchetID) || st.CurEpoch == maxTransportEpoch) ==> (!res.Accepted && res.Next == st && res.ErrCode != errPQSOK)) && ((!st.Failed && st.Mode == modeCoreDatagram && canAcceptRatchetInitRecv(st, ratchetID) && st.CurEpoch < maxTransportEpoch && st.OutboundInitActive && localStaticLower) ==> (res.Accepted && res.IgnoreAsPadding && !res.DeliverRatchetInit && !res.ZeroizeOutboundInit && res.Next == st && res.ErrCode == errPQSOK)) && ((!st.Failed && st.Mode == modeCoreDatagram && canAcceptRatchetInitRecv(st, ratchetID) && st.CurEpoch < maxTransportEpoch && st.OutboundInitActive && !localStaticLower) ==> (res.Accepted && !res.IgnoreAsPadding && res.DeliverRatchetInit && res.ZeroizeOutboundInit && !res.Next.OutboundInitActive && res.Next.OutboundRatchetID == uint32(0) && res.Next.InboundReqActive && res.Next.InboundRatchetID == ratchetID && res.ErrCode == errPQSOK)) && ((!st.Failed && st.Mode == modeCoreDatagram && canAcceptRatchetInitRecv(st, ratchetID) && st.CurEpoch < maxTransportEpoch && !st.OutboundInitActive) ==> (res.Accepted && !res.IgnoreAsPadding && res.DeliverRatchetInit && !res.ZeroizeOutboundInit && res.Next.InboundReqActive && res.Next.InboundRatchetID == ratchetID && res.ErrCode == errPQSOK))
@*/

func stepKEMRatchetInitRecvCore(st pqsSessionCoreState, ratchetID uint32, localStaticLower bool) (res pqsSessionStep) {
	if st.Failed {
		return pqsSessionStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if st.Mode != modeCoreDatagram {
		return pqsSessionStep{Next: st, ErrCode: errPQSModeConflict}
	}
	if !canAcceptRatchetInitRecv(st, ratchetID) {
		return pqsSessionStep{Next: st, ErrCode: errPQSRatchetState}
	}
	if st.CurEpoch >= maxTransportEpoch {
		return pqsSessionStep{Next: st, ErrCode: errPQSOverflow}
	}
	if st.OutboundInitActive && localStaticLower {
		return pqsSessionStep{Next: st, IgnoreAsPadding: true, Accepted: true, ErrCode: errPQSOK}
	}
	next := st
	zeroizeOut := st.OutboundInitActive
	if zeroizeOut {
		next.OutboundInitActive, next.OutboundRatchetID = false, uint32(0)
	}
	next.InboundReqActive, next.InboundRatchetID = true, ratchetID
	return pqsSessionStep{Next: next, ZeroizeOutboundInit: zeroizeOut, DeliverRatchetInit: true, Accepted: true, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.SendEpoch && 0 <= st.SendSeq && 0 <= st.CurEpoch && 0 <= ratchetID
ensures  ((validSessionEpochSlotsCore(st) || res.Accepted) ==> validSessionEpochSlotsCore(res.Next)) && ((st.Failed || st.Mode != modeCoreDatagram || !st.InboundReqActive || st.HasPendingRecvEpoch || ratchetID != st.InboundRatchetID || st.CurEpoch == maxTransportEpoch) ==> (!res.Accepted && res.Next == st && res.ErrCode != errPQSOK)) && ((!st.Failed && st.Mode == modeCoreDatagram && st.InboundReqActive && !st.HasPendingRecvEpoch && ratchetID == st.InboundRatchetID && st.CurEpoch < maxTransportEpoch) ==> (res.Accepted && res.ErrCode == errPQSOK && !res.Next.InboundReqActive && res.Next.InboundRatchetID == uint32(0) && !res.Next.HasPrevEpoch && res.EvictPrevEpoch == st.HasPrevEpoch && res.Next.HasPendingRecvEpoch && res.Next.PendingRecvEpoch == st.CurEpoch+uint32(1) && res.Next.PendingSwitchSend && res.AssignedEpoch == st.CurEpoch+uint32(1) && res.Next.SendEpoch == st.SendEpoch && res.Next.SendSeq == st.SendSeq && !res.SwitchSendEpoch))
@*/

func stepKEMRatchetRespSendCore(st pqsSessionCoreState, ratchetID uint32) (res pqsSessionStep) {
	if st.Failed {
		return pqsSessionStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if st.Mode != modeCoreDatagram {
		return pqsSessionStep{Next: st, ErrCode: errPQSModeConflict}
	}
	if !st.InboundReqActive || st.HasPendingRecvEpoch || ratchetID != st.InboundRatchetID {
		return pqsSessionStep{Next: st, ErrCode: errPQSRatchetState}
	}
	if st.CurEpoch >= maxTransportEpoch {
		return pqsSessionStep{Next: st, ErrCode: errPQSOverflow}
	}
	next := st
	evictPrev := st.HasPrevEpoch
	next.InboundReqActive, next.InboundRatchetID = false, uint32(0)
	next.HasPrevEpoch, next.PrevEpoch, next.PrevEpochGraceLeft = false, uint32(0), uint64(0)
	next.HasPendingRecvEpoch, next.PendingRecvEpoch, next.PendingSwitchSend = true, st.CurEpoch+uint32(1), true
	return pqsSessionStep{Next: next, AssignedEpoch: next.PendingRecvEpoch, EvictPrevEpoch: evictPrev, Accepted: true, ErrCode: errPQSOK}
}

/*@
requires 0 <= st.SendEpoch && 0 <= st.CurEpoch && 0 <= ratchetID && 0 <= newEpoch
ensures  ((validSessionEpochSlotsCore(st) || res.Accepted) ==> validSessionEpochSlotsCore(res.Next)) && ((st.Failed || st.Mode != modeCoreDatagram || !st.OutboundInitActive || st.HasPendingRecvEpoch || st.CurEpoch == maxTransportEpoch || ratchetID != st.OutboundRatchetID || newEpoch != st.CurEpoch+uint32(1) || !confirmOK) ==> (!res.Accepted && res.Next == st && res.ErrCode != errPQSOK)) && ((!st.Failed && st.Mode == modeCoreDatagram && st.OutboundInitActive && !st.HasPendingRecvEpoch && st.CurEpoch < maxTransportEpoch && ratchetID == st.OutboundRatchetID && newEpoch == st.CurEpoch+uint32(1) && confirmOK) ==> (res.Accepted && res.ErrCode == errPQSOK && res.ZeroizeOutboundInit && !res.Next.OutboundInitActive && res.Next.OutboundRatchetID == uint32(0) && res.SwitchSendEpoch && res.Next.SendEpoch == newEpoch && res.Next.SendSeq == uint64(0) && !res.Next.HasPrevEpoch && res.EvictPrevEpoch == st.HasPrevEpoch && res.Next.HasPendingRecvEpoch && res.Next.PendingRecvEpoch == newEpoch && !res.Next.PendingSwitchSend && res.Next.CurEpoch == st.CurEpoch))
@*/

func stepKEMRatchetRespRecvCore(st pqsSessionCoreState, ratchetID, newEpoch uint32, confirmOK bool) (res pqsSessionStep) {
	if st.Failed {
		return pqsSessionStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if st.Mode != modeCoreDatagram {
		return pqsSessionStep{Next: st, ErrCode: errPQSModeConflict}
	}
	if !st.OutboundInitActive || st.HasPendingRecvEpoch || st.CurEpoch >= maxTransportEpoch {
		return pqsSessionStep{Next: st, ErrCode: errPQSRatchetState}
	}
	if ratchetID != st.OutboundRatchetID || newEpoch != st.CurEpoch+uint32(1) || !confirmOK {
		return pqsSessionStep{Next: st, ErrCode: errPQSCryptoFailed}
	}
	next := st
	evictPrev := st.HasPrevEpoch
	next.OutboundInitActive, next.OutboundRatchetID = false, uint32(0)
	next.SendEpoch, next.SendSeq = newEpoch, uint64(0)
	next.HasPrevEpoch, next.PrevEpoch, next.PrevEpochGraceLeft = false, uint32(0), uint64(0)
	next.HasPendingRecvEpoch, next.PendingRecvEpoch, next.PendingSwitchSend = true, newEpoch, false
	return pqsSessionStep{Next: next, AssignedEpoch: newEpoch, SwitchSendEpoch: true, EvictPrevEpoch: evictPrev, ZeroizeOutboundInit: true, Accepted: true, ErrCode: errPQSOK}
}

// Total transition matching Spec.Refinement.CascadeHistory.epoch_commit_simulates_spec (window <= 128).
/*@
requires 0 <= st.SendEpoch && 0 <= st.CurEpoch && 0 <= st.PendingRecvEpoch && 0 <= replayWindow
ensures  ((validSessionEpochSlotsCore(st) || res.Accepted) ==> validSessionEpochSlotsCore(res.Next)) && ((st.Failed || st.Mode != modeCoreDatagram || !st.HasPendingRecvEpoch || replayWindow > maxReplayWindowCore) ==> (!res.Accepted && res.Next == st && !res.PeerJustConfirmed && res.ErrCode != errPQSOK)) && ((!st.Failed && st.Mode == modeCoreDatagram && st.HasPendingRecvEpoch && replayWindow <= maxReplayWindowCore) ==> (res.Accepted && res.ErrCode == errPQSOK && res.Next.CurEpoch == st.PendingRecvEpoch && !res.Next.HasPendingRecvEpoch && res.Next.HasPrevEpoch && res.Next.PrevEpoch == st.CurEpoch && res.Next.PrevEpochGraceLeft == uint64(2)*replayWindow && res.Next.PeerConfirmed && res.PeerJustConfirmed == !st.PeerConfirmed && canExportNextPSKCore(res.Next) && (st.PendingSwitchSend ==> (res.SwitchSendEpoch && res.Next.SendEpoch == st.PendingRecvEpoch && res.Next.SendSeq == uint64(0) && !res.Next.PendingSwitchSend)) && (!st.PendingSwitchSend ==> (!res.SwitchSendEpoch && res.Next.SendEpoch == st.SendEpoch && res.Next.SendSeq == st.SendSeq))))
@*/

func stepDatagramPromotePendingCore(st pqsSessionCoreState, replayWindow uint64) (res pqsSessionStep) {
	if st.Failed {
		return pqsSessionStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if st.Mode != modeCoreDatagram {
		return pqsSessionStep{Next: st, ErrCode: errPQSModeConflict}
	}
	if !st.HasPendingRecvEpoch {
		return pqsSessionStep{Next: st, ErrCode: errPQSEpochMismatch}
	}
	if replayWindow > maxReplayWindowCore {
		return pqsSessionStep{Next: st, ErrCode: errPQSOverflow}
	}
	next := st
	justConfirmed := !st.PeerConfirmed
	next.PeerConfirmed = true
	next.HasPrevEpoch, next.PrevEpoch, next.PrevEpochGraceLeft = true, st.CurEpoch, uint64(2)*replayWindow
	next.CurEpoch, next.HasPendingRecvEpoch, next.PendingRecvEpoch = st.PendingRecvEpoch, false, uint32(0)
	switchSend := st.PendingSwitchSend
	if switchSend {
		next.SendEpoch, next.SendSeq, next.PendingSwitchSend = st.PendingRecvEpoch, uint64(0), false
	}
	return pqsSessionStep{Next: next, AssignedEpoch: next.CurEpoch, PeerJustConfirmed: justConfirmed, SwitchSendEpoch: switchSend, Accepted: true, ErrCode: errPQSOK}
}

// Total transition matching Spec.Refinement.CascadeHistory.epoch_commit_simulates_spec.
/*@
requires 0 <= st.PrevEpochGraceLeft
ensures  (validSessionEpochSlotsCore(st) ==> validSessionEpochSlotsCore(res.Next)) && ((st.Failed || st.Mode != modeCoreDatagram || (isPrev && !st.HasPrevEpoch)) ==> (!res.Accepted && res.Next == st && !res.PeerJustConfirmed && res.ErrCode != errPQSOK)) && ((!st.Failed && st.Mode == modeCoreDatagram && (!isPrev || st.HasPrevEpoch)) ==> (res.Accepted && res.ErrCode == errPQSOK && res.Next.PeerConfirmed && res.PeerJustConfirmed == !st.PeerConfirmed && canExportNextPSKCore(res.Next) && (isPrev ==> res.Next.PrevEpochGraceLeft == st.PrevEpochGraceLeft) && (!isPrev && st.HasPrevEpoch && st.PrevEpochGraceLeft <= uint64(1) ==> (res.EvictPrevEpoch && !res.Next.HasPrevEpoch && res.Next.PrevEpochGraceLeft == uint64(0))) && (!isPrev && st.HasPrevEpoch && st.PrevEpochGraceLeft > uint64(1) ==> (!res.EvictPrevEpoch && res.Next.HasPrevEpoch && res.Next.PrevEpochGraceLeft == st.PrevEpochGraceLeft-uint64(1)))))
@*/

func stepDatagramEpochAuthCore(st pqsSessionCoreState, isPrev bool) (res pqsSessionStep) {
	if st.Failed {
		return pqsSessionStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if st.Mode != modeCoreDatagram {
		return pqsSessionStep{Next: st, ErrCode: errPQSModeConflict}
	}
	if isPrev && !st.HasPrevEpoch {
		return pqsSessionStep{Next: st, ErrCode: errPQSEpochMismatch}
	}
	next := st
	justConfirmed := !st.PeerConfirmed
	next.PeerConfirmed = true
	if isPrev {
		return pqsSessionStep{Next: next, AssignedEpoch: st.PrevEpoch, PeerJustConfirmed: justConfirmed, Accepted: true, ErrCode: errPQSOK}
	}
	evictPrev := false
	if st.HasPrevEpoch {
		if st.PrevEpochGraceLeft <= uint64(1) {
			next.HasPrevEpoch, next.PrevEpoch, next.PrevEpochGraceLeft, evictPrev = false, uint32(0), uint64(0), true
		} else {
			next.PrevEpochGraceLeft = st.PrevEpochGraceLeft - uint64(1)
		}
	}
	return pqsSessionStep{Next: next, AssignedEpoch: st.CurEpoch, PeerJustConfirmed: justConfirmed, EvictPrevEpoch: evictPrev, Accepted: true, ErrCode: errPQSOK}
}

/*@
requires uint8(0) < errCode
ensures  !res.Accepted && res.Next.Failed && res.ZeroizeSecrets && res.Next.PeerConfirmed == st.PeerConfirmed && !res.PeerJustConfirmed && res.ErrCode == errCode
@*/

func failStreamCore(st pqsStreamCoreState, errCode uint8) (res pqsStreamStep) {
	failed := st
	failed.Failed = true
	return pqsStreamStep{Next: failed, ZeroizeSecrets: true, ErrCode: errCode}
}

/*@
requires 0 <= st.CurSeg && 0 <= st.NextSeq
ensures  ((st.Failed || st.Closed || !validStreamCoreState(st)) ==> (!res.Accepted && !res.NoOp && res.Next == st && res.ErrCode == errPQSInvalidState)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && !isAllowedStreamFrameCore(frameType)) ==> (!res.Accepted && !res.NoOp && res.Next == st && res.ErrCode == errPQSBadFrameType)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && frameType == frameCoreRekey && st.LastWasRekey) ==> (res.Accepted && res.NoOp && !res.AdvanceSegChain && res.Next == st && res.ErrCode == errPQSOK)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && frameType == frameCoreRekey && !st.LastWasRekey && (!aeadOK || st.CurSeg >= maxSegCore)) ==> (!res.Accepted && res.Next.Failed && res.ZeroizeSecrets && res.ErrCode != errPQSOK)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && frameType == frameCoreRekey && !st.LastWasRekey && aeadOK && st.CurSeg < maxSegCore) ==> (res.Accepted && !res.NoOp && res.AdvanceSegChain && res.AssignedSeg == st.CurSeg && res.AssignedSeq == st.NextSeq && res.Next.CurSeg == st.CurSeg+uint64(1) && res.Next.NextSeq == res.Next.CurSeg*segSizeCore && res.Next.NextSeq/segSizeCore == res.Next.CurSeg && res.Next.NextSeq%segSizeCore == uint64(0) && res.Next.LastWasRekey && res.ErrCode == errPQSOK)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && (frameType == frameCoreData || frameType == frameCorePadding) && aeadOK && st.NextSeq < maxTransportSeq) ==> (res.Accepted && !res.NoOp && !res.Next.LastWasRekey && res.Next.NextSeq == st.NextSeq+uint64(1) && res.Next.CurSeg == res.Next.NextSeq/segSizeCore && res.ErrCode == errPQSOK))
@*/

func stepStreamSendFrameCore(st pqsStreamCoreState, frameType uint8, aeadOK bool) (res pqsStreamStep) {
	if st.Failed || st.Closed {
		return pqsStreamStep{Next: st, ZeroizeSecrets: st.Failed, ErrCode: errPQSInvalidState}
	}
	if !validStreamCoreState(st) {
		return pqsStreamStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if !isAllowedStreamFrameCore(frameType) {
		return pqsStreamStep{Next: st, ErrCode: errPQSBadFrameType}
	}
	if frameType == frameCoreRekey && st.LastWasRekey {
		return pqsStreamStep{Next: st, NoOp: true, Accepted: true, ErrCode: errPQSOK}
	}
	if !aeadOK {
		return failStreamCore(st, errPQSCryptoFailed)
	}
	return commitStreamFrameCore(st, frameType, false)
}

/*@
requires 0 <= st.CurSeg && 0 <= st.NextSeq
ensures  ((st.Failed || st.Closed || !validStreamCoreState(st)) ==> (!res.Accepted && res.Next == st && !res.PeerJustConfirmed && res.ErrCode == errPQSInvalidState)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && !aeadOK) ==> (!res.Accepted && res.Next.Failed && res.ZeroizeSecrets && res.Next.PeerConfirmed == st.PeerConfirmed && !res.PeerJustConfirmed && res.ErrCode == errPQSCryptoFailed)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && aeadOK && !isAllowedStreamFrameCore(frameType)) ==> (!res.Accepted && res.Next.Failed && res.ZeroizeSecrets && res.ErrCode == errPQSBadFrameType)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && aeadOK && frameType == frameCoreRekey && st.LastWasRekey) ==> (!res.Accepted && res.Next.Failed && res.ZeroizeSecrets && res.ErrCode == errPQSConsecutiveRekey)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && aeadOK && frameType == frameCoreRekey && !st.LastWasRekey && st.CurSeg >= maxSegCore) ==> (!res.Accepted && res.Next.Failed && res.ZeroizeSecrets && res.ErrCode == errPQSOverflow)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && aeadOK && frameType == frameCoreRekey && !st.LastWasRekey && st.CurSeg < maxSegCore) ==> (res.Accepted && res.AdvanceSegChain && res.AssignedSeg == st.CurSeg && res.AssignedSeq == st.NextSeq && res.Next.CurSeg == st.CurSeg+uint64(1) && res.Next.NextSeq == res.Next.CurSeg*segSizeCore && res.Next.NextSeq/segSizeCore == res.Next.CurSeg && res.Next.NextSeq%segSizeCore == uint64(0) && res.Next.LastWasRekey && res.Next.PeerConfirmed && res.PeerJustConfirmed == !st.PeerConfirmed && res.ErrCode == errPQSOK)) && ((!st.Failed && !st.Closed && validStreamCoreState(st) && aeadOK && (frameType == frameCoreData || frameType == frameCorePadding) && st.NextSeq < maxTransportSeq) ==> (res.Accepted && !res.Next.LastWasRekey && res.Next.NextSeq == st.NextSeq+uint64(1) && res.Next.CurSeg == res.Next.NextSeq/segSizeCore && res.Next.PeerConfirmed && res.PeerJustConfirmed == !st.PeerConfirmed && res.ErrCode == errPQSOK))
@*/

func stepStreamRecvFrameCore(st pqsStreamCoreState, frameType uint8, aeadOK bool) (res pqsStreamStep) {
	if st.Failed || st.Closed {
		return pqsStreamStep{Next: st, ZeroizeSecrets: st.Failed, ErrCode: errPQSInvalidState}
	}
	if !validStreamCoreState(st) {
		return pqsStreamStep{Next: st, ZeroizeSecrets: true, ErrCode: errPQSInvalidState}
	}
	if !aeadOK {
		return failStreamCore(st, errPQSCryptoFailed)
	}
	if !isAllowedStreamFrameCore(frameType) {
		return failStreamCore(st, errPQSBadFrameType)
	}
	if frameType == frameCoreRekey && st.LastWasRekey {
		return failStreamCore(st, errPQSConsecutiveRekey)
	}
	return commitStreamFrameCore(st, frameType, true)
}

/*@
requires !st.Failed && !st.Closed && validStreamCoreState(st) && isAllowedStreamFrameCore(frameType) && !(frameType == frameCoreRekey && st.LastWasRekey) && 0 <= st.CurSeg && 0 <= st.NextSeq
ensures  ((frameType == frameCoreRekey && st.CurSeg >= maxSegCore) ==> (!res.Accepted && res.Next.Failed && res.ZeroizeSecrets && res.ErrCode == errPQSOverflow)) && ((frameType == frameCoreClose) ==> (res.Accepted && res.Next.Closed && !res.Next.LastWasRekey && res.ZeroizeSecrets && res.ErrCode == errPQSOK && (markConfirm ==> (res.Next.PeerConfirmed && res.PeerJustConfirmed == !st.PeerConfirmed)))) && ((frameType == frameCoreRekey && st.CurSeg < maxSegCore) ==> (res.Accepted && !res.NoOp && res.AdvanceSegChain && res.AssignedSeg == st.CurSeg && res.AssignedSeq == st.NextSeq && res.Next.CurSeg == st.CurSeg+uint64(1) && res.Next.NextSeq == res.Next.CurSeg*segSizeCore && res.Next.NextSeq/segSizeCore == res.Next.CurSeg && res.Next.NextSeq%segSizeCore == uint64(0) && res.Next.LastWasRekey && res.ErrCode == errPQSOK && (markConfirm ==> (res.Next.PeerConfirmed && res.PeerJustConfirmed == !st.PeerConfirmed)))) && (((frameType == frameCoreData || frameType == frameCorePadding) && st.NextSeq == maxTransportSeq) ==> (!res.Accepted && res.Next.Failed && res.ZeroizeSecrets && res.ErrCode == errPQSOverflow)) && (((frameType == frameCoreData || frameType == frameCorePadding) && st.NextSeq < maxTransportSeq) ==> (res.Accepted && !res.NoOp && !res.Next.LastWasRekey && res.Next.NextSeq == st.NextSeq+uint64(1) && res.Next.CurSeg == res.Next.NextSeq/segSizeCore && res.ErrCode == errPQSOK && (markConfirm ==> (res.Next.PeerConfirmed && res.PeerJustConfirmed == !st.PeerConfirmed))))
@*/

func commitStreamFrameCore(st pqsStreamCoreState, frameType uint8, markConfirm bool) (res pqsStreamStep) {
	next := st
	justConfirmed := false
	if markConfirm {
		justConfirmed, next.PeerConfirmed = !st.PeerConfirmed, true
	}
	if frameType == frameCoreRekey {
		if st.CurSeg >= maxSegCore {
			return failStreamCore(st, errPQSOverflow)
		}
		next.CurSeg = st.CurSeg + uint64(1)
		next.NextSeq, next.LastWasRekey = next.CurSeg*segSizeCore, true
		return pqsStreamStep{Next: next, AssignedSeg: st.CurSeg, AssignedSeq: st.NextSeq, AdvanceSegChain: true, PeerJustConfirmed: justConfirmed, Accepted: true, ErrCode: errPQSOK}
	}
	if frameType == frameCoreClose {
		next.Closed, next.LastWasRekey = true, false
		return pqsStreamStep{Next: next, AssignedSeg: st.CurSeg, AssignedSeq: st.NextSeq, PeerJustConfirmed: justConfirmed, ZeroizeSecrets: true, Accepted: true, ErrCode: errPQSOK}
	}
	if st.NextSeq >= maxTransportSeq {
		return failStreamCore(st, errPQSOverflow)
	}
	nextSeq := st.NextSeq + uint64(1)
	nextSeg := nextSeq / segSizeCore
	next.CurSeg, next.NextSeq, next.LastWasRekey = nextSeg, nextSeq, false
	return pqsStreamStep{Next: next, AssignedSeg: st.CurSeg, AssignedSeq: st.NextSeq, AdvanceSegChain: nextSeg > st.CurSeg, PeerJustConfirmed: justConfirmed, Accepted: true, ErrCode: errPQSOK}
}
