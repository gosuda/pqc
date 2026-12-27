package cascade

// Layer 1 Gobra-subset pure state machine for CascadePQS handshake flight progression
// (C-IK 2-flight and C-XX 4-flight), split-only-when-finished enforcement, transport
// ratchet epoch/nonce monotonicity, anti-replay rejection, and fail-closed zeroization.
// Free of sync, runtime, any, clear, and range loops.

const (
	patternCoreCIK uint8 = 1
	patternCoreCXX uint8 = 2

	cikMaxFlights uint8 = 2
	cxxMaxFlights uint8 = 4

	maxTransportEpoch uint32 = 4294967295
	maxTransportSeq   uint64 = 18446744073709551615
	replayWindowCore  uint64 = 128

	errPQSOK            uint8 = 0
	errPQSInvalidState  uint8 = 1
	errPQSFlightOrder   uint8 = 2
	errPQSCryptoFailed  uint8 = 3
	errPQSNotFinished   uint8 = 4
	errPQSReplayReject  uint8 = 5
	errPQSEpochMismatch uint8 = 6
	errPQSOverflow      uint8 = 7
	errPQSRatchetState  uint8 = 8
)

// pqsHandshakeState captures the verified CascadePQS handshake state machine.
type pqsHandshakeState struct {
	Pattern   uint8
	Initiator bool
	Flight    uint8
	Finished  bool
	SplitDone bool
	Failed    bool
}

// pqsHandshakeStep captures one verified handshake state transition.
type pqsHandshakeStep struct {
	Next           pqsHandshakeState
	ZeroizeSecrets bool
	CanSplit       bool
	ErrCode        uint8
}

// pqsTransportState captures the verified CascadePQS transport epoch, sequence,
// KEM ratchet, and sliding anti-replay window state.
type pqsTransportState struct {
	SendEpoch         uint32
	SendSeq           uint64
	RecvEpoch         uint32
	RatchetEpoch      uint32
	RatchetPending    bool
	PendingRatchetID  uint32
	ReplayInitialized bool
	ReplayHighest     uint64
	Failed            bool
}

// pqsOpenInput groups inbound packet metadata and AEAD verification status.
type pqsOpenInput struct {
	Epoch       uint32
	Seq         uint64
	AlreadySeen bool
	AEADOK      bool
}

// pqsTransportStep captures one verified transport or ratchet transition.
type pqsTransportStep struct {
	Next           pqsTransportState
	AssignedEpoch  uint32
	AssignedSeq    uint64
	ZeroizeSecrets bool
	Accepted       bool
	ErrCode        uint8
}

/*@
pure
decreases
@*/

func isFinalFlight(pattern uint8, flight uint8) bool {
	return (pattern == patternCoreCIK && flight == cikMaxFlights) ||
		(pattern == patternCoreCXX && flight == cxxMaxFlights)
}

/*@
pure
decreases
@*/

func validFlightBound(pattern uint8, flight uint8) bool {
	return (pattern == patternCoreCIK && flight <= cikMaxFlights) ||
		(pattern == patternCoreCXX && flight <= cxxMaxFlights)
}

/*@
pure
decreases
@*/

func validHandshakeFlags(st pqsHandshakeState) bool {
	return (!st.Failed || !st.Finished) &&
		(!st.Finished || isFinalFlight(st.Pattern, st.Flight)) &&
		(!st.SplitDone || st.Finished)
}

/*@
pure
decreases
@*/

func validHandshakeCore(st pqsHandshakeState) bool {
	return (st.Pattern == patternCoreCIK || st.Pattern == patternCoreCXX) &&
		validFlightBound(st.Pattern, st.Flight) &&
		validHandshakeFlags(st)
}

/*@
pure
decreases
@*/

func isExpectedCIKDirection(initiator bool, curFlight uint8, isWrite bool) bool {
	return (curFlight == 0 && initiator == isWrite) || (curFlight == 1 && initiator != isWrite)
}

/*@
pure
decreases
@*/

func isExpectedCXXDirection(initiator bool, curFlight uint8, isWrite bool) bool {
	return ((curFlight == 0 || curFlight == 2) && initiator == isWrite) ||
		((curFlight == 1 || curFlight == 3) && initiator != isWrite)
}

/*@
pure
decreases
@*/

func isExpectedFlightDirection(pattern uint8, initiator bool, curFlight uint8, isWrite bool) bool {
	return (pattern == patternCoreCIK && isExpectedCIKDirection(initiator, curFlight, isWrite)) ||
		(pattern == patternCoreCXX && isExpectedCXXDirection(initiator, curFlight, isWrite))
}

/*@
requires true
ensures  (pattern != patternCoreCIK && pattern != patternCoreCXX) ==>
	(res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState)
ensures  (pattern == patternCoreCIK || pattern == patternCoreCXX) ==>
	(validHandshakeCore(res.Next) && 0 <= res.Next.Flight && !res.Next.Failed && !res.Next.Finished && !res.Next.SplitDone &&
		res.Next.Flight == 0 && res.Next.Pattern == pattern && res.Next.Initiator == initiator &&
		!res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSOK)
@*/

func initHandshakeCore(pattern uint8, initiator bool) (res pqsHandshakeStep) {
	if pattern != patternCoreCIK && pattern != patternCoreCXX {
		return pqsHandshakeStep{
			Next:           pqsHandshakeState{Failed: true},
			ZeroizeSecrets: true,
			CanSplit:       false,
			ErrCode:        errPQSInvalidState,
		}
	}
	return pqsHandshakeStep{
		Next: pqsHandshakeState{
			Pattern:   pattern,
			Initiator: initiator,
			Flight:    0,
			Finished:  false,
			SplitDone: false,
			Failed:    false,
		},
		ZeroizeSecrets: false,
		CanSplit:       false,
		ErrCode:        errPQSOK,
	}
}

/*@
requires validHandshakeCore(st) && 0 <= st.Flight && 0 < errCode
ensures  validHandshakeCore(res.Next)
ensures  res.Next.Failed && !res.Next.Finished && !res.Next.SplitDone
ensures  res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errCode
@*/

func failHandshakeCore(st pqsHandshakeState, errCode uint8) (res pqsHandshakeStep) {
	failed := st
	failed.Failed = true
	failed.Finished = false
	failed.SplitDone = false
	return pqsHandshakeStep{
		Next:           failed,
		ZeroizeSecrets: true,
		CanSplit:       false,
		ErrCode:        errCode,
	}
}

/*@
requires validHandshakeCore(st) && 0 <= st.Flight
ensures  validHandshakeCore(res.Next)
ensures  (st.Failed || st.Finished || st.SplitDone) ==>
	(res.Next == st && res.ZeroizeSecrets == st.Failed && !res.CanSplit && res.ErrCode == errPQSInvalidState)
ensures  (!st.Failed && !st.Finished && !st.SplitDone && !isExpectedFlightDirection(st.Pattern, st.Initiator, st.Flight, isWrite)) ==>
	(res.Next == st && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSFlightOrder)
ensures  (!st.Failed && !st.Finished && !st.SplitDone && isExpectedFlightDirection(st.Pattern, st.Initiator, st.Flight, isWrite) && !cryptoOK && !isWrite) ==>
	(res.Next == st && !res.Next.Failed && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSCryptoFailed)
ensures  (!st.Failed && !st.Finished && !st.SplitDone && isExpectedFlightDirection(st.Pattern, st.Initiator, st.Flight, isWrite) && !cryptoOK && isWrite) ==>
	(res.Next.Failed && !res.Next.Finished && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSCryptoFailed)
ensures  (!st.Failed && !st.Finished && !st.SplitDone && isExpectedFlightDirection(st.Pattern, st.Initiator, st.Flight, isWrite) && cryptoOK) ==>
	(!res.Next.Failed && res.Next.Flight == st.Flight + 1 &&
		res.Next.Finished == isFinalFlight(st.Pattern, res.Next.Flight) &&
		res.CanSplit == res.Next.Finished && !res.ZeroizeSecrets && res.ErrCode == errPQSOK)
@*/

func stepHandshakeFlightCore(st pqsHandshakeState, isWrite bool, cryptoOK bool) (res pqsHandshakeStep) {
	if st.Failed || st.Finished || st.SplitDone {
		return pqsHandshakeStep{
			Next:           st,
			ZeroizeSecrets: st.Failed,
			CanSplit:       false,
			ErrCode:        errPQSInvalidState,
		}
	}
	if !isExpectedFlightDirection(st.Pattern, st.Initiator, st.Flight, isWrite) {
		return pqsHandshakeStep{
			Next:           st,
			ZeroizeSecrets: false,
			CanSplit:       false,
			ErrCode:        errPQSFlightOrder,
		}
	}
	if !cryptoOK {
		if !isWrite {
			return pqsHandshakeStep{
				Next:           st,
				ZeroizeSecrets: true,
				CanSplit:       false,
				ErrCode:        errPQSCryptoFailed,
			}
		}
		return failHandshakeCore(st, errPQSCryptoFailed)
	}
	next := st
	next.Flight = st.Flight + 1
	if isFinalFlight(st.Pattern, next.Flight) {
		next.Finished = true
	}
	return pqsHandshakeStep{
		Next:           next,
		ZeroizeSecrets: false,
		CanSplit:       next.Finished,
		ErrCode:        errPQSOK,
	}
}

/*@
requires validHandshakeCore(st) && 0 <= st.Flight
ensures  validHandshakeCore(res.Next)
ensures  (st.Failed || st.SplitDone) ==>
	(res.Next == st && res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSInvalidState && tr.Failed)
ensures  (!st.Failed && !st.SplitDone && !st.Finished) ==>
	(res.Next == st && !res.ZeroizeSecrets && !res.CanSplit && res.ErrCode == errPQSNotFinished && tr.Failed)
ensures  (!st.Failed && st.Finished && !st.SplitDone) ==>
	(!res.Next.Failed && res.Next.Finished && res.Next.SplitDone && res.ZeroizeSecrets &&
		!res.CanSplit && res.ErrCode == errPQSOK &&
		!tr.Failed && tr.SendEpoch == 0 && tr.SendSeq == 0 && tr.RecvEpoch == 0 && tr.RatchetEpoch == 0 &&
		!tr.ReplayInitialized && tr.ReplayHighest == 0 && !tr.RatchetPending)
@*/

func stepHandshakeSplitCore(st pqsHandshakeState) (res pqsHandshakeStep, tr pqsTransportState) {
	if st.Failed || st.SplitDone {
		return pqsHandshakeStep{
			Next:           st,
			ZeroizeSecrets: true,
			CanSplit:       false,
			ErrCode:        errPQSInvalidState,
		}, pqsTransportState{Failed: true}
	}
	if !st.Finished {
		return pqsHandshakeStep{
			Next:           st,
			ZeroizeSecrets: false,
			CanSplit:       false,
			ErrCode:        errPQSNotFinished,
		}, pqsTransportState{Failed: true}
	}
	next := st
	next.SplitDone = true
	return pqsHandshakeStep{
		Next:           next,
		ZeroizeSecrets: true,
		CanSplit:       false,
		ErrCode:        errPQSOK,
	}, pqsTransportState{}
}

/*@
pure
decreases
@*/

func isReplayWindowRejected(initialized bool, highest uint64, counter uint64, alreadySeen bool) bool {
	return initialized && counter <= highest && (counter == highest || highest-counter >= replayWindowCore || alreadySeen)
}

/*@
requires 0 <= st.SendEpoch && 0 <= st.SendSeq && 0 <= st.RecvEpoch && 0 <= st.RatchetEpoch
ensures  (st.Failed || st.SendSeq == maxTransportSeq || !aeadOK) ==>
	(res.Next.Failed && res.ZeroizeSecrets && !res.Accepted && res.ErrCode != errPQSOK)
ensures  (!st.Failed && st.SendSeq < maxTransportSeq && aeadOK) ==>
	(!res.Next.Failed && res.Accepted && !res.ZeroizeSecrets && res.ErrCode == errPQSOK &&
		res.AssignedEpoch == st.SendEpoch && res.AssignedSeq == st.SendSeq &&
		res.Next.SendEpoch == st.SendEpoch && res.Next.SendSeq == st.SendSeq + 1)
@*/

func stepTransportSealCore(st pqsTransportState, aeadOK bool) (res pqsTransportStep) {
	if st.Failed {
		return pqsTransportStep{Next: st, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSInvalidState}
	}
	if st.SendSeq >= maxTransportSeq {
		failed := st
		failed.Failed = true
		return pqsTransportStep{Next: failed, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSOverflow}
	}
	if !aeadOK {
		failed := st
		failed.Failed = true
		return pqsTransportStep{Next: failed, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSCryptoFailed}
	}
	next := st
	next.SendSeq = st.SendSeq + 1
	return pqsTransportStep{
		Next:           next,
		AssignedEpoch:  st.SendEpoch,
		AssignedSeq:    st.SendSeq,
		ZeroizeSecrets: false,
		Accepted:       true,
		ErrCode:        errPQSOK,
	}
}

/*@
requires 0 <= st.RecvEpoch && 0 <= st.ReplayHighest && 0 <= pkt.Epoch && 0 <= pkt.Seq
ensures  (st.Failed || pkt.Epoch != st.RecvEpoch || isReplayWindowRejected(st.ReplayInitialized, st.ReplayHighest, pkt.Seq, pkt.AlreadySeen) || !pkt.AEADOK) ==>
	(!res.Accepted && res.ZeroizeSecrets && res.ErrCode != errPQSOK && res.Next == st &&
		res.Next.Failed == st.Failed && res.Next.ReplayInitialized == st.ReplayInitialized && res.Next.ReplayHighest == st.ReplayHighest)
ensures  (!st.Failed && pkt.Epoch == st.RecvEpoch && !isReplayWindowRejected(st.ReplayInitialized, st.ReplayHighest, pkt.Seq, pkt.AlreadySeen) && pkt.AEADOK) ==>
	(res.Accepted && !res.ZeroizeSecrets && res.ErrCode == errPQSOK && !res.Next.Failed && res.Next.ReplayInitialized &&
		(!st.ReplayInitialized ==> res.Next.ReplayHighest == pkt.Seq) &&
		(st.ReplayInitialized && pkt.Seq > st.ReplayHighest ==> res.Next.ReplayHighest == pkt.Seq) &&
		(st.ReplayInitialized && pkt.Seq < st.ReplayHighest ==> res.Next.ReplayHighest == st.ReplayHighest))
@*/

func stepTransportOpenCore(st pqsTransportState, pkt pqsOpenInput) (res pqsTransportStep) {
	if st.Failed {
		return pqsTransportStep{Next: st, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSInvalidState}
	}
	if pkt.Epoch != st.RecvEpoch {
		return pqsTransportStep{Next: st, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSEpochMismatch}
	}
	if isReplayWindowRejected(st.ReplayInitialized, st.ReplayHighest, pkt.Seq, pkt.AlreadySeen) {
		return pqsTransportStep{Next: st, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSReplayReject}
	}
	if !pkt.AEADOK {
		return pqsTransportStep{Next: st, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSCryptoFailed}
	}
	next := st
	if !st.ReplayInitialized || pkt.Seq > st.ReplayHighest {
		next.ReplayInitialized = true
		next.ReplayHighest = pkt.Seq
	}
	return pqsTransportStep{
		Next:           next,
		AssignedEpoch:  pkt.Epoch,
		AssignedSeq:    pkt.Seq,
		ZeroizeSecrets: false,
		Accepted:       true,
		ErrCode:        errPQSOK,
	}
}

/*@
requires 0 <= st.SendEpoch && 0 <= st.SendSeq
ensures  res.ZeroizeSecrets
ensures  (st.Failed || st.SendEpoch == maxTransportEpoch || !aeadOK) ==>
	(res.Next.Failed && !res.Accepted && res.ErrCode != errPQSOK)
ensures  (!st.Failed && st.SendEpoch < maxTransportEpoch && aeadOK) ==>
	(!res.Next.Failed && res.Accepted && res.ErrCode == errPQSOK &&
		res.Next.SendEpoch == st.SendEpoch + 1 && res.Next.SendSeq == 0)
@*/

func stepSymRekeySendCore(st pqsTransportState, aeadOK bool) (res pqsTransportStep) {
	if st.Failed {
		return pqsTransportStep{Next: st, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSInvalidState}
	}
	if st.SendEpoch >= maxTransportEpoch {
		failed := st
		failed.Failed = true
		return pqsTransportStep{Next: failed, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSOverflow}
	}
	if !aeadOK {
		failed := st
		failed.Failed = true
		return pqsTransportStep{Next: failed, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSCryptoFailed}
	}
	next := st
	next.SendEpoch = st.SendEpoch + 1
	next.SendSeq = 0
	return pqsTransportStep{
		Next:           next,
		AssignedEpoch:  next.SendEpoch,
		AssignedSeq:    0,
		ZeroizeSecrets: true,
		Accepted:       true,
		ErrCode:        errPQSOK,
	}
}

/*@
requires 0 <= st.RecvEpoch && 0 <= st.ReplayHighest
ensures  res.ZeroizeSecrets
ensures  (st.Failed || st.RecvEpoch == maxTransportEpoch) ==>
	(res.Next.Failed && !res.Accepted && res.ErrCode != errPQSOK)
ensures  (!st.Failed && st.RecvEpoch < maxTransportEpoch) ==>
	(!res.Next.Failed && res.Accepted && res.ErrCode == errPQSOK &&
		res.Next.RecvEpoch == st.RecvEpoch + 1 &&
		!res.Next.ReplayInitialized && res.Next.ReplayHighest == 0)
@*/

func stepSymRekeyRecvCore(st pqsTransportState) (res pqsTransportStep) {
	if st.Failed {
		return pqsTransportStep{Next: st, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSInvalidState}
	}
	if st.RecvEpoch >= maxTransportEpoch {
		failed := st
		failed.Failed = true
		return pqsTransportStep{Next: failed, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSOverflow}
	}
	next := st
	next.RecvEpoch = st.RecvEpoch + 1
	next.ReplayInitialized = false
	next.ReplayHighest = 0
	return pqsTransportStep{
		Next:           next,
		AssignedEpoch:  next.RecvEpoch,
		AssignedSeq:    0,
		ZeroizeSecrets: true,
		Accepted:       true,
		ErrCode:        errPQSOK,
	}
}

/*@
requires 0 <= st.RecvEpoch && 0 <= st.SendEpoch && 0 <= st.RatchetEpoch && 0 <= ratchetID
ensures  (st.Failed || ratchetID == 0 || st.SendEpoch == maxTransportEpoch || st.RecvEpoch == maxTransportEpoch || st.RatchetEpoch == maxTransportEpoch) ==>
	(!res.Accepted && res.Next == st && res.ErrCode != errPQSOK)
ensures  (!st.Failed && ratchetID > 0 && st.SendEpoch < maxTransportEpoch && st.RecvEpoch < maxTransportEpoch && st.RatchetEpoch < maxTransportEpoch) ==>
	(!res.Next.Failed && res.Accepted && res.ErrCode == errPQSOK &&
		res.Next.RatchetPending && res.Next.PendingRatchetID == ratchetID)
@*/

func stepKEMRatchetInitCore(st pqsTransportState, ratchetID uint32) (res pqsTransportStep) {
	if st.Failed {
		return pqsTransportStep{Next: st, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSInvalidState}
	}
	if st.SendEpoch >= maxTransportEpoch || st.RecvEpoch >= maxTransportEpoch || st.RatchetEpoch >= maxTransportEpoch {
		return pqsTransportStep{Next: st, ZeroizeSecrets: false, Accepted: false, ErrCode: errPQSOverflow}
	}
	if ratchetID == 0 {
		return pqsTransportStep{Next: st, ZeroizeSecrets: false, Accepted: false, ErrCode: errPQSRatchetState}
	}
	next := st
	next.RatchetPending = true
	next.PendingRatchetID = ratchetID
	return pqsTransportStep{
		Next:           next,
		AssignedEpoch:  next.RatchetEpoch,
		AssignedSeq:    0,
		ZeroizeSecrets: false,
		Accepted:       true,
		ErrCode:        errPQSOK,
	}
}

/*@
requires 0 <= st.RecvEpoch && 0 <= st.SendEpoch && 0 <= st.RatchetEpoch && 0 <= ratchetID
ensures  res.ZeroizeSecrets
ensures  (st.Failed || !kemOK || !aeadOK || st.SendEpoch == maxTransportEpoch || st.RecvEpoch == maxTransportEpoch || st.RatchetEpoch == maxTransportEpoch || (st.RatchetPending && ratchetID != st.PendingRatchetID)) ==>
	(res.Next.Failed && !res.Accepted && res.ErrCode != errPQSOK)
ensures  (!st.Failed && kemOK && aeadOK && st.SendEpoch < maxTransportEpoch && st.RecvEpoch < maxTransportEpoch && st.RatchetEpoch < maxTransportEpoch && (!st.RatchetPending || ratchetID == st.PendingRatchetID)) ==>
	(!res.Next.Failed && res.Accepted && res.ErrCode == errPQSOK &&
		res.Next.RatchetEpoch == st.RatchetEpoch + 1 &&
		res.Next.SendEpoch == st.SendEpoch + 1 &&
		res.Next.RecvEpoch == st.RecvEpoch + 1 &&
		res.Next.SendSeq == 0 &&
		!res.Next.ReplayInitialized && res.Next.ReplayHighest == 0 &&
		!res.Next.RatchetPending && res.Next.PendingRatchetID == 0)
@*/

func stepKEMRatchetCommitCore(st pqsTransportState, ratchetID uint32, kemOK bool, aeadOK bool) (res pqsTransportStep) {
	if st.Failed {
		return pqsTransportStep{Next: st, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSInvalidState}
	}
	if st.SendEpoch >= maxTransportEpoch || st.RecvEpoch >= maxTransportEpoch || st.RatchetEpoch >= maxTransportEpoch {
		failed := st
		failed.Failed = true
		return pqsTransportStep{Next: failed, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSOverflow}
	}
	if st.RatchetPending && ratchetID != st.PendingRatchetID {
		failed := st
		failed.Failed = true
		return pqsTransportStep{Next: failed, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSRatchetState}
	}
	if !kemOK || !aeadOK {
		failed := st
		failed.Failed = true
		return pqsTransportStep{Next: failed, ZeroizeSecrets: true, Accepted: false, ErrCode: errPQSCryptoFailed}
	}
	next := st
	next.RatchetEpoch = st.RatchetEpoch + 1
	next.SendEpoch = st.SendEpoch + 1
	next.RecvEpoch = st.RecvEpoch + 1
	next.SendSeq = 0
	next.ReplayInitialized = false
	next.ReplayHighest = 0
	next.RatchetPending = false
	next.PendingRatchetID = 0
	return pqsTransportStep{
		Next:           next,
		AssignedEpoch:  next.RatchetEpoch,
		AssignedSeq:    0,
		ZeroizeSecrets: true,
		Accepted:       true,
		ErrCode:        errPQSOK,
	}
}
