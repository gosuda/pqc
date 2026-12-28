package cascade

import "testing"

func assertCoreBool(t *testing.T, label string, cond bool) {
	t.Helper()
	if !cond {
		t.Fatalf("assertion failed: %s", label)
	}
}

func TestHandshakeCoreXXF1F2(t *testing.T) {
	iSt := initHandshakeCore(patternCoreXX, true).Next
	rSt := initHandshakeCore(patternCoreXX, false).Next

	badPat := initHandshakeCore(99, true)
	assertCoreBool(t, "invalid pattern fails", badPat.Next.Failed)
	assertCoreBool(t, "invalid pattern zeroizes", badPat.ZeroizeSecrets)
	assertCoreBool(t, "invalid pattern err", badPat.ErrCode == errPQSInvalidState)

	rF1Fail := stepHandshakeReadF1Core(rSt, false)
	assertCoreBool(t, "F1 err", rF1Fail.ErrCode == errPQSCryptoFailed)
	assertCoreBool(t, "F1 atomic", rF1Fail.Next == rSt)
	assertCoreBool(t, "F1 not failed", !rF1Fail.Next.Failed)

	iSt = stepHandshakeWriteCore(iSt, true).Next
	rSt = stepHandshakeReadF1Core(rSt, true).Next
	iF2Fail := stepHandshakeConsumeEphemeralF2Core(iSt, false)
	assertCoreBool(t, "F2 fatal", iF2Fail.Next.Failed)
	assertCoreBool(t, "F2 consumes ephemeral", iF2Fail.Next.EphemeralSKConsumed)
	assertCoreBool(t, "F2 zeroizes", iF2Fail.ZeroizeSecrets)
	assertCoreBool(t, "double ephemeral rejected", stepHandshakeConsumeEphemeralF2Core(iF2Fail.Next, true).ErrCode == errPQSInvalidState)

	_ = stepHandshakeWriteCore(rSt, true)
	iF2OK := stepHandshakeConsumeEphemeralF2Core(iSt, true)
	assertCoreBool(t, "XX F2 consumes ephemeral", iF2OK.Next.EphemeralSKConsumed)
	assertCoreBool(t, "XX F2 not finished", !iF2OK.Next.Finished)
}

func TestHandshakeCoreXXBlock3AF4AndSplit(t *testing.T) {
	iSt := stepHandshakeConsumeEphemeralF2Core(stepHandshakeWriteCore(initHandshakeCore(patternCoreXX, true).Next, true).Next, true).Next
	rSt := stepHandshakeWriteCore(stepHandshakeReadF1Core(initHandshakeCore(patternCoreXX, false).Next, true).Next, true).Next

	assertCoreBool(t, "static decaps gated", !canDecapsXXStaticCore(rSt))
	assertCoreBool(t, "Block3B rejected before Block3A", stepHandshakeXXF3BCore(rSt, true).ErrCode == errPQSInvalidState)

	rFail1 := stepHandshakeXXF3ACore(rSt, false)
	rFail2 := stepHandshakeXXF3ACore(rFail1.Next, false)
	rFail3 := stepHandshakeXXF3ACore(rFail2.Next, false)
	assertCoreBool(t, "Block3A fail 1 atomic", !rFail1.Next.Failed)
	assertCoreBool(t, "Block3A fail 2 atomic", !rFail2.Next.Failed)
	assertCoreBool(t, "Block3A fail 2 count", rFail2.Next.Block3AFailures == 2)
	assertCoreBool(t, "Block3A fail 3 fatal", rFail3.Next.Failed)
	assertCoreBool(t, "Block3A fail 3 count", rFail3.Next.Block3AFailures == 3)
	assertCoreBool(t, "Block3A fail 3 zeroizes", rFail3.ZeroizeSecrets)

	r3A := stepHandshakeXXF3ACore(rFail2.Next, true)
	assertCoreBool(t, "Block3A authed", r3A.Next.Block3AAuthed)
	assertCoreBool(t, "Block3A unlocks decaps", canDecapsXXStaticCore(r3A.Next))
	assertCoreBool(t, "Block3B failure fatal", stepHandshakeXXF3BCore(r3A.Next, false).Next.Failed)

	iSt = stepHandshakeWriteCore(iSt, true).Next
	rF4 := stepHandshakeWriteCore(stepHandshakeXXF3BCore(r3A.Next, true).Next, true)
	assertCoreBool(t, "F4 failure fatal", stepHandshakeXXF4Core(iSt, false).Next.Failed)
	iF4 := stepHandshakeXXF4Core(iSt, true)
	assertCoreBool(t, "R can split", rF4.CanSplit)
	assertCoreBool(t, "I can split", iF4.CanSplit)

	iSplit, iSess := stepHandshakeSplitCore(iF4.Next)
	rSplit, rSess := stepHandshakeSplitCore(rF4.Next)
	assertCoreBool(t, "I can export NextPSK", canExportNextPSKCore(iSess))
	assertCoreBool(t, "R blocked before confirm", !canExportNextPSKCore(rSess))
	assertCoreBool(t, "I split ok", iSplit.ErrCode == errPQSOK)
	assertCoreBool(t, "R split ok", rSplit.ErrCode == errPQSOK)
	dup, dupSess := stepHandshakeSplitCore(iSplit.Next)
	assertCoreBool(t, "double split err", dup.ErrCode == errPQSInvalidState)
	assertCoreBool(t, "double split failed", dupSess.Failed)
}

func TestHandshakeCoreIKAndModeLock(t *testing.T) {
	iSt := initHandshakeCore(patternCoreIK, true).Next
	rSt := initHandshakeCore(patternCoreIK, false).Next
	sp, badSess := stepHandshakeSplitCore(iSt)
	assertCoreBool(t, "premature split err", sp.ErrCode == errPQSNotFinished)
	assertCoreBool(t, "premature split failed", badSess.Failed)

	iSt = stepHandshakeWriteCore(iSt, true).Next
	rSt = stepHandshakeReadF1Core(rSt, true).Next
	r2 := stepHandshakeWriteCore(rSt, true)
	i2 := stepHandshakeConsumeEphemeralF2Core(iSt, true)
	assertCoreBool(t, "IK R finishes at F2", r2.Next.Finished)
	assertCoreBool(t, "IK I finishes at F2", i2.Next.Finished)
	_, sess := stepHandshakeSplitCore(r2.Next)

	dg := stepAcquireDatagramModeCore(sess)
	assertCoreBool(t, "datagram acquired", dg.Accepted)
	assertCoreBool(t, "datagram blocks stream", !stepAcquireStreamRoleCore(dg.Next, true).Accepted)

	sw := stepAcquireStreamRoleCore(sess, true)
	assertCoreBool(t, "stream writer acquired", sw.Accepted)
	assertCoreBool(t, "2nd writer blocked", !stepAcquireStreamRoleCore(sw.Next, true).Accepted)
	sr := stepAcquireStreamRoleCore(sw.Next, false)
	assertCoreBool(t, "stream reader acquired", sr.Accepted)
	assertCoreBool(t, "2nd reader blocked", !stepAcquireStreamRoleCore(sr.Next, false).Accepted)
	assertCoreBool(t, "stream blocks datagram", !stepAcquireDatagramModeCore(sr.Next).Accepted)
}

func TestEpochSpeculativeProbeAndGraceCore(t *testing.T) {
	ep := pqsEpochRecvState{Active: true, Epoch: 0, CurSeg: 0}
	const win uint64 = 4

	probe := stepEpochRecvOpenCore(ep, pqsEpochOpenInput{PktSeq: segSizeCore, ReplayWindow: win, AEADOK: false})
	assertCoreBool(t, "probe rejected", !probe.Accepted)
	assertCoreBool(t, "probe immutable", probe.Next == ep)
	assertCoreBool(t, "probe no promote", !probe.PromoteNextSeg)

	prom := stepEpochRecvOpenCore(ep, pqsEpochOpenInput{PktSeq: segSizeCore, ReplayWindow: win, AEADOK: true})
	assertCoreBool(t, "auth promotes", prom.Accepted)
	assertCoreBool(t, "promote flag", prom.PromoteNextSeg)
	assertCoreBool(t, "curSeg=1", prom.Next.CurSeg == 1)
	assertCoreBool(t, "prevSeg grace", prom.Next.PrevSegGraceLeft == win)

	tooFar := stepEpochRecvOpenCore(prom.Next, pqsEpochOpenInput{PktSeq: 3 * segSizeCore, ReplayWindow: win, AEADOK: true})
	assertCoreBool(t, "curSeg+2 rejected", !tooFar.Accepted)
	assertCoreBool(t, "curSeg+2 replay err", tooFar.ErrCode == errPQSReplayReject)

	cur := prom.Next
	for i := uint64(1); i <= win; i++ {
		st := stepEpochRecvOpenCore(cur, pqsEpochOpenInput{PktSeq: segSizeCore + i, ReplayWindow: win, AEADOK: true})
		assertCoreBool(t, "curSeg accepted", st.Accepted)
		assertCoreBool(t, "prevSeg wipe boundary", st.WipePrevSeg == (i == win))
		cur = st.Next
	}
}

func TestBilateralRatchetAndSimultaneousTieBreakCore(t *testing.T) {
	baseI := stepAcquireDatagramModeCore(pqsSessionCoreState{Initiator: true, PeerConfirmed: true}).Next
	baseR := stepAcquireDatagramModeCore(pqsSessionCoreState{Initiator: false, PeerConfirmed: false}).Next

	iInit := stepKEMRatchetInitSendCore(baseI, 1).Next
	rInit := stepKEMRatchetInitSendCore(baseR, 1).Next
	assertCoreBool(t, "duplicate init rejected", !stepKEMRatchetInitSendCore(iInit, 2).Accepted)

	iWin := stepKEMRatchetInitRecvCore(iInit, 1, true)
	assertCoreBool(t, "winner accepts", iWin.Accepted)
	assertCoreBool(t, "winner ignores as padding", iWin.IgnoreAsPadding)
	assertCoreBool(t, "winner state unchanged", iWin.Next == iInit)

	rLose := stepKEMRatchetInitRecvCore(rInit, 1, false)
	assertCoreBool(t, "loser accepts", rLose.Accepted)
	assertCoreBool(t, "loser zeroizes outbound", rLose.ZeroizeOutboundInit)
	assertCoreBool(t, "loser delivers init", rLose.DeliverRatchetInit)
	assertCoreBool(t, "loser inbound active", rLose.Next.InboundReqActive)

	rResp := stepKEMRatchetRespSendCore(rLose.Next, 1)
	assertCoreBool(t, "resp accepted", rResp.Accepted)
	assertCoreBool(t, "resp defers send switch", !rResp.SwitchSendEpoch)
	assertCoreBool(t, "resp keeps SendEpoch=0", rResp.Next.SendEpoch == 0)
	assertCoreBool(t, "resp marks PendingSwitchSend", rResp.Next.PendingSwitchSend)

	iResp := stepKEMRatchetRespRecvCore(iWin.Next, 1, 1, true)
	assertCoreBool(t, "init resp accepted", iResp.Accepted)
	assertCoreBool(t, "init switches send now", iResp.SwitchSendEpoch)
	assertCoreBool(t, "init SendEpoch=1", iResp.Next.SendEpoch == 1)
	assertCoreBool(t, "init has pending recv", iResp.Next.HasPendingRecvEpoch)

	rProm := stepDatagramPromotePendingCore(rResp.Next, 4)
	assertCoreBool(t, "resp promotes", rProm.Accepted)
	assertCoreBool(t, "resp switches send", rProm.SwitchSendEpoch)
	assertCoreBool(t, "resp peer confirmed", rProm.PeerJustConfirmed)
	assertCoreBool(t, "resp prevEpoch grace=8", rProm.Next.PrevEpochGraceLeft == 8)

	iProm := stepDatagramPromotePendingCore(iResp.Next, 4)
	assertCoreBool(t, "init promotes", iProm.Accepted)
	assertCoreBool(t, "init no re-switch", !iProm.SwitchSendEpoch)
	assertCoreBool(t, "init no re-confirm", !iProm.PeerJustConfirmed)
	assertCoreBool(t, "init prevEpoch grace=8", iProm.Next.PrevEpochGraceLeft == 8)
}

func TestStreamFrameRekeyJumpCore(t *testing.T) {
	var sw, sr pqsStreamCoreState
	sw = stepStreamSendFrameCore(sw, frameCoreData, true).Next
	srData := stepStreamRecvFrameCore(sr, frameCoreData, true)
	assertCoreBool(t, "first stream recv accepted", srData.Accepted)
	assertCoreBool(t, "first stream recv confirms", srData.PeerJustConfirmed)
	sr = srData.Next

	swRK := stepStreamSendFrameCore(sw, frameCoreRekey, true)
	assertCoreBool(t, "writer rekey accepted", swRK.Accepted)
	assertCoreBool(t, "writer rekey advances seg", swRK.AdvanceSegChain)
	assertCoreBool(t, "writer rekey jumps seq", swRK.Next.NextSeq == segSizeCore)
	assertCoreBool(t, "writer sets LastWasRekey", swRK.Next.LastWasRekey)

	swRK2 := stepStreamSendFrameCore(swRK.Next, frameCoreRekey, true)
	assertCoreBool(t, "writer 2nd rekey accepted", swRK2.Accepted)
	assertCoreBool(t, "writer 2nd rekey no-op", swRK2.NoOp)
	assertCoreBool(t, "writer 2nd rekey unchanged", swRK2.Next == swRK.Next)

	srRK := stepStreamRecvFrameCore(sr, frameCoreRekey, true)
	assertCoreBool(t, "reader rekey accepted", srRK.Accepted)
	assertCoreBool(t, "reader rekey advances seg", srRK.AdvanceSegChain)
	assertCoreBool(t, "reader rekey jumps seq", srRK.Next.NextSeq == segSizeCore)
	assertCoreBool(t, "reader rekey no re-confirm", !srRK.PeerJustConfirmed)
	assertCoreBool(t, "consecutive wire rekey rejected", stepStreamRecvFrameCore(srRK.Next, frameCoreRekey, true).ErrCode == errPQSConsecutiveRekey)

	srPad := stepStreamRecvFrameCore(srRK.Next, frameCorePadding, true)
	assertCoreBool(t, "FramePadding accepted", srPad.Accepted)
	assertCoreBool(t, "FramePadding clears LastWasRekey", !srPad.Next.LastWasRekey)

	maxSt := pqsStreamCoreState{CurSeg: maxSegCore, NextSeq: maxSegCore * segSizeCore}
	assertCoreBool(t, "maxSeg FrameRekey fails closed", stepStreamSendFrameCore(maxSt, frameCoreRekey, true).ErrCode == errPQSOverflow)
}
