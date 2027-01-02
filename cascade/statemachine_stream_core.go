package cascade

// Layer 1 Gobra-subset pure stream state machine for CascadePQS v3:
// segment/sequence progression, consecutive-rekey rejection, close finality,
// and peer confirmation tracking.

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

func isAllowedStreamFrameCore(frameType uint8) bool {
	return frameType == frameCoreData || frameType == frameCoreRekey || frameType == frameCoreClose || frameType == frameCorePadding
}

/*@
pure
decreases
@*/

func validStreamCoreState(st pqsStreamCoreState) bool {
	return st.CurSeg <= maxSegCore && st.NextSeq/segSizeCore == st.CurSeg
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
