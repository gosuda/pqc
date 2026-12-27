package cascade

import "testing"

func assertHSFail(t *testing.T, label string, res pqsHandshakeStep, wantErr uint8) {
	t.Helper()
	if res.ErrCode != wantErr || !res.ZeroizeSecrets || !res.Next.Failed || res.CanSplit {
		t.Fatalf("%s did not fail closed (want err=%d): %+v", label, wantErr, res)
	}
}

func assertTrReject(t *testing.T, label string, res pqsTransportStep, wantErr uint8) {
	t.Helper()
	if res.Accepted || !res.ZeroizeSecrets || res.ErrCode != wantErr {
		t.Fatalf("%s did not reject (want err=%d): %+v", label, wantErr, res)
	}
}

func assertFlightOK(t *testing.T, label string, res pqsHandshakeStep, wantFlight uint8) pqsHandshakeState {
	t.Helper()
	if res.ErrCode != errPQSOK || res.ZeroizeSecrets || res.Next.Flight != wantFlight {
		t.Fatalf("%s failed (want flight=%d): %+v", label, wantFlight, res)
	}
	return res.Next
}

func TestPQSHandshakeCoreCIK(t *testing.T) {
	initSt := assertFlightOK(t, "init", initHandshakeCore(patternCoreCIK, true), 0)
	respSt := assertFlightOK(t, "resp", initHandshakeCore(patternCoreCIK, false), 0)

	badSplit, badTr := stepHandshakeSplitCore(initSt)
	assertHSFail(t, "premature_split", badSplit, errPQSNotFinished)
	if !badTr.Failed {
		t.Fatal("premature split transport state must be Failed")
	}
	assertHSFail(t, "wrong_dir", stepHandshakeFlightCore(initSt, false, true), errPQSFlightOrder)

	i1 := assertFlightOK(t, "iF1", stepHandshakeFlightCore(initSt, true, true), 1)
	r1 := assertFlightOK(t, "rF1", stepHandshakeFlightCore(respSt, false, true), 1)
	r2 := stepHandshakeFlightCore(r1, true, true)
	i2 := stepHandshakeFlightCore(i1, false, true)
	if !i2.CanSplit || !r2.CanSplit {
		t.Fatalf("F2 did not become splittable: %+v / %+v", i2, r2)
	}

	isplit, itr := stepHandshakeSplitCore(i2.Next)
	if isplit.ErrCode != errPQSOK || !isplit.ZeroizeSecrets || itr.Failed {
		t.Fatalf("split failed: %+v / %+v", isplit, itr)
	}
	dupSplit, dupTr := stepHandshakeSplitCore(isplit.Next)
	assertHSFail(t, "double_split", dupSplit, errPQSInvalidState)
	if !dupTr.Failed {
		t.Fatal("double split transport state must be Failed")
	}
}

func TestPQSHandshakeCoreCXX(t *testing.T) {
	i := initHandshakeCore(patternCoreCXX, true).Next
	r := initHandshakeCore(patternCoreCXX, false).Next

	turns := [4]bool{true, false, true, false}
	for idx, initWrites := range turns {
		wantFlight := uint8(idx + 1)
		i = assertFlightOK(t, "iCXX", stepHandshakeFlightCore(i, initWrites, true), wantFlight)
		r = assertFlightOK(t, "rCXX", stepHandshakeFlightCore(r, !initWrites, true), wantFlight)
	}
	if !i.Finished || !r.Finished {
		t.Fatalf("CXX did not finish after 4 flights: %+v / %+v", i, r)
	}

	assertHSFail(t, "invalid_pattern", initHandshakeCore(99, true), errPQSInvalidState)
	assertHSFail(t, "crypto_fail", stepHandshakeFlightCore(initHandshakeCore(patternCoreCXX, true).Next, true, false), errPQSCryptoFailed)
}

func TestPQSTransportSealCore(t *testing.T) {
	var tr pqsTransportState
	s0 := stepTransportSealCore(tr, true)
	if !s0.Accepted || s0.AssignedSeq != 0 {
		t.Fatalf("seal 0 failed: %+v", s0)
	}
	s1 := stepTransportSealCore(s0.Next, true)
	if !s1.Accepted || s1.AssignedSeq != 1 || s1.Next.SendSeq != 2 {
		t.Fatalf("seal 1 monotonicity broken: %+v", s1)
	}

	ovf := stepTransportSealCore(pqsTransportState{SendSeq: maxTransportSeq}, true)
	assertTrReject(t, "seq_overflow", ovf, errPQSOverflow)
	if !ovf.Next.Failed {
		t.Fatal("overflow must fail transport state")
	}
}

func TestPQSTransportSymRekeyCore(t *testing.T) {
	rk := stepSymRekeySendCore(pqsTransportState{SendEpoch: 0, SendSeq: 2}, true)
	if !rk.Accepted || !rk.ZeroizeSecrets {
		t.Fatalf("sym rekey rejected: %+v", rk)
	}
	if rk.Next.SendEpoch != 1 || rk.Next.SendSeq != 0 {
		t.Fatalf("sym rekey epoch/seq mismatch: %+v", rk.Next)
	}
}

func TestPQSTransportReplayWindowCore(t *testing.T) {
	var tr pqsTransportState
	rw := newReplayWindow(DefaultReplayWindow)

	badAEAD := stepTransportOpenCore(tr, pqsOpenInput{Epoch: 0, Seq: 200, AlreadySeen: !rw.check(200), AEADOK: false})
	assertTrReject(t, "aead_fail", badAEAD, errPQSCryptoFailed)
	if badAEAD.Next.ReplayInitialized {
		t.Fatal("AEAD failure mutated replay window")
	}

	ok200 := stepTransportOpenCore(tr, pqsOpenInput{Epoch: 0, Seq: 200, AlreadySeen: !rw.check(200), AEADOK: true})
	if !ok200.Accepted || !ok200.Next.ReplayInitialized || ok200.Next.ReplayHighest != 200 {
		t.Fatalf("seq 200 rejected: %+v", ok200)
	}
	rw.mark(200)

	assertTrReject(t, "dup_200", stepTransportOpenCore(ok200.Next, pqsOpenInput{Epoch: 0, Seq: 200, AEADOK: true}), errPQSReplayReject)
	assertTrReject(t, "stale_72", stepTransportOpenCore(ok200.Next, pqsOpenInput{Epoch: 0, Seq: 72, AEADOK: true}), errPQSReplayReject)

	ok150 := stepTransportOpenCore(ok200.Next, pqsOpenInput{Epoch: 0, Seq: 150, AlreadySeen: !rw.check(150), AEADOK: true})
	if !ok150.Accepted || ok150.Next.ReplayHighest != 200 {
		t.Fatalf("unseen in-window seq 150 rejected: %+v", ok150)
	}
	rw.mark(150)

	assertTrReject(t, "dup_150", stepTransportOpenCore(ok150.Next, pqsOpenInput{Epoch: 0, Seq: 150, AlreadySeen: !rw.check(150), AEADOK: true}), errPQSReplayReject)
	assertTrReject(t, "bad_epoch", stepTransportOpenCore(ok150.Next, pqsOpenInput{Epoch: 1, Seq: 201, AEADOK: true}), errPQSEpochMismatch)
}

func assertRatchetCommitted(t *testing.T, res pqsTransportStep, wantEpochs [3]uint32) {
	t.Helper()
	if !res.Accepted || !res.ZeroizeSecrets {
		t.Fatalf("KEM ratchet commit rejected: %+v", res)
	}
	if res.Next.RatchetEpoch != wantEpochs[0] || res.Next.SendEpoch != wantEpochs[1] || res.Next.RecvEpoch != wantEpochs[2] {
		t.Fatalf("KEM ratchet commit epoch mismatch: %+v", res.Next)
	}
	if res.Next.SendSeq != 0 || res.Next.ReplayInitialized || res.Next.RatchetPending {
		t.Fatalf("KEM ratchet commit did not reset seq/replay/pending: %+v", res.Next)
	}
}

func TestPQSTransportKEMRatchetCommitCore(t *testing.T) {
	pending := pqsTransportState{
		SendEpoch:         2,
		SendSeq:           9,
		RecvEpoch:         1,
		RatchetEpoch:      0,
		RatchetPending:    true,
		PendingRatchetID:  7,
		ReplayInitialized: true,
		ReplayHighest:     200,
	}

	badRID := stepKEMRatchetCommitCore(pending, 8, true, true)
	assertTrReject(t, "mismatched_ratchet_id", badRID, errPQSRatchetState)
	if !badRID.Next.Failed {
		t.Fatal("mismatched ratchetID must fail transport state")
	}

	ok := stepKEMRatchetCommitCore(pending, 7, true, true)
	assertRatchetCommitted(t, ok, [3]uint32{1, 3, 2})
}
