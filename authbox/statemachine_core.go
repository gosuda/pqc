package authbox

const (
	errCodeOK         uint8 = 0
	errCodeOpenFailed uint8 = 1
	errCodeTruncated  uint8 = 2
	errCodeTrailing   uint8 = 3

	frameTypeData     uint8 = 0x00
	frameTypeFinal    uint8 = 0x01
	frameTypeRekey    uint8 = 0x02
	frameTypeDelegate uint8 = 0x03

	maxChunkSeq uint64 = 18446744073709551615
)

// singleOpenDecision encodes the verified AEAD-first verification and zeroization policy
// for single-shot authbox decryption.
type singleOpenDecision struct {
	CallVerify bool
	ZeroizePT  bool
	ErrCode    uint8
}

/*@
requires true
ensures  !aeadOK ==> (!res.CallVerify && res.ZeroizePT && res.ErrCode == errCodeOpenFailed)
ensures  aeadOK ==> (res.CallVerify && !res.ZeroizePT && res.ErrCode == errCodeOK)
@*/

func decideAfterAEAD(aeadOK bool) (res singleOpenDecision) {
	if !aeadOK {
		return singleOpenDecision{
			CallVerify: false,
			ZeroizePT:  true,
			ErrCode:    errCodeOpenFailed,
		}
	}
	return singleOpenDecision{
		CallVerify: true,
		ZeroizePT:  false,
		ErrCode:    errCodeOK,
	}
}

/*@
requires true
ensures  (!aeadOK || !sigOK) ==> (res.ZeroizePT && res.ErrCode == errCodeOpenFailed)
ensures  (aeadOK && sigOK) ==> (!res.ZeroizePT && res.ErrCode == errCodeOK)
@*/

func decideAfterVerify(aeadOK bool, sigOK bool) (res singleOpenDecision) {
	if !aeadOK || !sigOK {
		return singleOpenDecision{
			CallVerify: aeadOK,
			ZeroizePT:  true,
			ErrCode:    errCodeOpenFailed,
		}
	}
	return singleOpenDecision{
		CallVerify: true,
		ZeroizePT:  false,
		ErrCode:    errCodeOK,
	}
}

// authStreamState captures the verified state machine for chained-chunk authstream readers.
type authStreamState struct {
	ExpectDelegate bool
	Delegated      bool
	FinalSeen      bool
	Closed         bool
	ChunkSeq       uint64
}

/*@
requires true
ensures  st.ExpectDelegate == ephemeralDelegate
ensures  !st.Delegated && !st.FinalSeen && !st.Closed && st.ChunkSeq == 0
@*/

func initAuthStreamState(ephemeralDelegate bool) (st authStreamState) {
	return authStreamState{
		ExpectDelegate: ephemeralDelegate,
		Delegated:      false,
		FinalSeen:      false,
		Closed:         false,
		ChunkSeq:       0,
	}
}

/*@
requires true
ensures  !aeadOK ==> !allow
ensures  (!st.ExpectDelegate || st.Delegated || st.FinalSeen || st.Closed || st.ChunkSeq != 0) ==> !allow
ensures  allow ==> (aeadOK && st.ExpectDelegate && !st.Delegated && !st.FinalSeen && !st.Closed && st.ChunkSeq == 0)
@*/

func canVerifyDelegateFrame(st authStreamState, aeadOK bool) (allow bool) {
	if !aeadOK {
		return false
	}
	if !st.ExpectDelegate || st.Delegated || st.FinalSeen || st.Closed || st.ChunkSeq != 0 {
		return false
	}
	return true
}

/*@
requires true
ensures  !aeadOK ==> (!callVerify && !ok && next.Closed)
ensures  (!st.ExpectDelegate || st.Delegated || st.FinalSeen || st.Closed || st.ChunkSeq != 0) ==> (!callVerify && !ok && next.Closed)
ensures  !sigOK ==> (!ok && next.Closed)
ensures  ok ==> (aeadOK && sigOK && callVerify && !next.ExpectDelegate && next.Delegated && !next.FinalSeen && !next.Closed && next.ChunkSeq == 0)
@*/

func stepDelegateFrame(st authStreamState, aeadOK bool, sigOK bool) (next authStreamState, callVerify bool, ok bool) {
	if !canVerifyDelegateFrame(st, aeadOK) {
		st.Closed = true
		return st, false, false
	}
	if !sigOK {
		st.Closed = true
		return st, true, false
	}
	next = st
	next.ExpectDelegate = false
	next.Delegated = true
	return next, true, true
}

/*@
requires true
ensures  !aeadOK ==> !allow
ensures  (st.ExpectDelegate || st.FinalSeen || st.Closed || (frameType != frameTypeData && frameType != frameTypeFinal) || st.ChunkSeq == maxChunkSeq) ==> !allow
ensures  allow ==> (aeadOK && !st.ExpectDelegate && !st.FinalSeen && !st.Closed && (frameType == frameTypeData || frameType == frameTypeFinal) && st.ChunkSeq < maxChunkSeq)
@*/

func canVerifyDataOrFinalFrame(st authStreamState, frameType uint8, aeadOK bool) (allow bool) {
	if !aeadOK {
		return false
	}
	if st.ExpectDelegate || st.FinalSeen || st.Closed {
		return false
	}
	if frameType != frameTypeData && frameType != frameTypeFinal {
		return false
	}
	if st.ChunkSeq >= maxChunkSeq {
		return false
	}
	return true
}

/*@
requires true
ensures  !aeadOK ==> (!callVerify && !emitPlaintext && !ok && next.Closed)
ensures  (st.ExpectDelegate || st.FinalSeen || st.Closed || (frameType != frameTypeData && frameType != frameTypeFinal) || st.ChunkSeq == maxChunkSeq) ==> (!callVerify && !emitPlaintext && !ok && next.Closed)
ensures  !sigOK ==> (!emitPlaintext && !ok && next.Closed)
ensures  ok ==> (aeadOK && sigOK && callVerify && emitPlaintext && next.ChunkSeq == st.ChunkSeq + 1 && next.FinalSeen == (frameType == frameTypeFinal) && !next.Closed)
@*/

func stepDataOrFinalFrame(st authStreamState, frameType uint8, aeadOK bool, sigOK bool) (next authStreamState, callVerify bool, emitPlaintext bool, ok bool) {
	if !canVerifyDataOrFinalFrame(st, frameType, aeadOK) {
		st.Closed = true
		return st, false, false, false
	}
	if !sigOK {
		st.Closed = true
		return st, true, false, false
	}
	next = st
	next.ChunkSeq = st.ChunkSeq + 1
	if frameType == frameTypeFinal {
		next.FinalSeen = true
	}
	return next, true, true, true
}

/*@
requires true
ensures  (!aeadOK || st.ExpectDelegate || st.FinalSeen || st.Closed) ==> (!ok && next.Closed)
ensures  ok ==> (aeadOK && next.ChunkSeq == st.ChunkSeq && next.Delegated == st.Delegated && !next.FinalSeen && !next.Closed)
@*/

func stepRekeyFrame(st authStreamState, aeadOK bool) (next authStreamState, ok bool) {
	if !aeadOK || st.ExpectDelegate || st.FinalSeen || st.Closed {
		st.Closed = true
		return st, false
	}
	return st, true
}

/*@
requires true
ensures  !st.FinalSeen ==> code == errCodeTruncated
ensures  (st.FinalSeen && hasTrailing) ==> code == errCodeTrailing
ensures  (st.FinalSeen && !hasTrailing) ==> code == errCodeOK
@*/

func checkStreamEOF(st authStreamState, hasTrailing bool) (code uint8) {
	if !st.FinalSeen {
		return errCodeTruncated
	}
	if hasTrailing {
		return errCodeTrailing
	}
	return errCodeOK
}

/*@
requires true
ensures  next.Closed && next.ExpectDelegate == st.ExpectDelegate && next.Delegated == st.Delegated && next.FinalSeen == st.FinalSeen && next.ChunkSeq == st.ChunkSeq
@*/

func closeAuthStream(st authStreamState) (next authStreamState) {
	next = st
	next.Closed = true
	return next
}
