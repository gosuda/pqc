package cascade_test

import (
	"bytes"
	"errors"
	"os"
	"strconv"
	"sync"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/exp/cascade"
	"gosuda.org/pqc/kem/mlkem"
)

func customThreeStageSuite(t *testing.T) cascade.Suite {
	t.Helper()
	params := mlkem.MLKEM1024()
	stage2 := cascade.StageKEM{
		Name:           "ML-KEM-1024-Stage2",
		SeedSize:       mlkem.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		GenerateKey: func() ([]byte, any, error) {
			sk, err := mlkem.GenerateKey(params)
			if err != nil {
				return nil, nil, err
			}
			return sk.PublicKey().Bytes(), sk, nil
		},
		DeriveKeyPair: func(seed []byte) ([]byte, any, error) {
			sk, err := mlkem.NewPrivateKey(params, seed)
			if err != nil {
				return nil, nil, err
			}
			return sk.PublicKey().Bytes(), sk, nil
		},
		ValidatePublicKey: func(pk []byte) error {
			_, err := mlkem.NewPublicKey(params, pk)
			return err
		},
		DestroyKey: func(sk any) {
			if k, ok := sk.(*mlkem.PrivateKey); ok {
				k.Destroy()
			}
		},
		Encapsulate: func(pk []byte) ([]byte, []byte, error) {
			pub, err := mlkem.NewPublicKey(params, pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := pub.Encapsulate()
			return ss, ct, nil
		},
		Decapsulate: func(sk any, ct []byte) ([]byte, error) {
			k, ok := sk.(*mlkem.PrivateKey)
			if !ok {
				return nil, pqc.ErrInvalidKey
			}
			return k.Decapsulate(ct)
		},
	}
	s, err := cascade.NewThreeStageSuite(0xE801, cascade.SuiteX448MLKEM1024AEGIS256(), stage2)
	if err != nil {
		t.Fatalf("NewThreeStageSuite: %v", err)
	}
	return s
}

func TestCascadePQSAllSuitesCIKAndCXX(t *testing.T) {
	suites := []cascade.Suite{
		cascade.SuiteX448MLKEM1024AEGIS256(),
		cascade.SuiteP384MLKEM1024AES256GCM(),
		customThreeStageSuite(t),
	}
	for _, s := range suites {
		t.Run(s.Name()+"/C-IK", func(t *testing.T) {
			runCIKRoundTrip(t, s)
		})
		t.Run(s.Name()+"/C-XX", func(t *testing.T) {
			runCXXRoundTrip(t, s)
		})
	}
}

func mustGenKeyPair(t *testing.T, s cascade.Suite, name string) *cascade.StaticKeyPair {
	t.Helper()
	kp, err := cascade.GenerateStaticKeyPair(s)
	if err != nil {
		t.Fatalf("GenerateStaticKeyPair %s: %v", name, err)
	}
	t.Cleanup(kp.Destroy)
	return kp
}

func mustWriteFlight(t *testing.T, hs *cascade.Handshake, payload []byte, label string) []byte {
	t.Helper()
	f, err := hs.WriteMessage(payload)
	if err != nil {
		t.Fatalf("WriteMessage %s: %v", label, err)
	}
	return f
}

func mustReadFlight(t *testing.T, hs *cascade.Handshake, flight []byte, want string) {
	t.Helper()
	pt, err := hs.ReadMessage(flight)
	if err != nil || string(pt) != want {
		t.Fatalf("ReadMessage = (%q, %v), want %q", pt, err, want)
	}
}

func mustSplitSession(t *testing.T, hs *cascade.Handshake, label string) *cascade.Session {
	t.Helper()
	sess, err := hs.Split()
	if err != nil {
		t.Fatalf("%s.Split: %v", label, err)
	}
	t.Cleanup(sess.Destroy)
	return sess
}

func verifyGPCSRoundTrip(t *testing.T, s cascade.Suite, bob *cascade.StaticKeyPair) (*cascade.StaticKeyPair, *cascade.StaticPublicKey) {
	t.Helper()
	bobBin, err := bob.MarshalBinary()
	if err != nil || len(bobBin) != cascade.StaticPrivateKeySize {
		t.Fatalf("MarshalBinary len=%d err=%v", len(bobBin), err)
	}
	bobParsed, err := cascade.ParseStaticKeyPair(s, bobBin)
	if err != nil || !bob.Equal(bobParsed) || !bob.PublicKey().Equal(bobParsed.PublicKey()) {
		t.Fatalf("ParseStaticKeyPair mismatch: %v", err)
	}
	t.Cleanup(bobParsed.Destroy)

	bobPKBin, err := bob.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("pk MarshalBinary: %v", err)
	}
	bobPKParsed, err := cascade.ParseStaticPublicKey(s, bobPKBin)
	if err != nil || !bobPKParsed.Equal(bob.PublicKey()) {
		t.Fatalf("ParseStaticPublicKey mismatch: %v", err)
	}
	return bobParsed, bobPKParsed
}

func runCIKRoundTrip(t *testing.T, s cascade.Suite) {
	t.Helper()
	alice := mustGenKeyPair(t, s, "alice")
	bob := mustGenKeyPair(t, s, "bob")
	bobParsed, bobPKParsed := verifyGPCSRoundTrip(t, s, bob)

	initHS, err := cascade.NewInitiatorCIK(s, alice, bobPKParsed)
	if err != nil {
		t.Fatalf("NewInitiatorCIK: %v", err)
	}
	defer initHS.Destroy()
	respHS, err := cascade.NewResponderCIK(s, bobParsed)
	if err != nil {
		t.Fatalf("NewResponderCIK: %v", err)
	}
	defer respHS.Destroy()

	f1 := mustWriteFlight(t, initHS, []byte("early-0rtt-hello"), "C-IK F1")
	mustReadFlight(t, respHS, f1, "early-0rtt-hello")
	if !respHS.RemoteStaticPublicKey().Equal(alice.PublicKey()) {
		t.Fatalf("Responder did not learn Alice's static public key")
	}

	f2 := mustWriteFlight(t, respHS, []byte("server-confirm"), "C-IK F2")
	mustReadFlight(t, initHS, f2, "server-confirm")
	if !initHS.Finished() || !respHS.Finished() {
		t.Fatalf("expected both handshakes finished")
	}

	sessI := mustSplitSession(t, initHS, "initHS")
	sessR := mustSplitSession(t, respHS, "respHS")
	verifySessionTransportRekeyAndRatchet(t, s, sessI, sessR)
}

func runCXXRoundTrip(t *testing.T, s cascade.Suite) {
	t.Helper()
	alice := mustGenKeyPair(t, s, "alice")
	bob := mustGenKeyPair(t, s, "bob")

	initHS, err := cascade.NewInitiatorCXX(s, alice)
	if err != nil {
		t.Fatalf("NewInitiatorCXX: %v", err)
	}
	defer initHS.Destroy()
	respHS, err := cascade.NewResponderCXX(s, bob)
	if err != nil {
		t.Fatalf("NewResponderCXX: %v", err)
	}
	defer respHS.Destroy()

	f1 := mustWriteFlight(t, initHS, nil, "C-XX F1")
	mustReadFlight(t, respHS, f1, "")

	f2 := mustWriteFlight(t, respHS, []byte("resp-hello"), "C-XX F2")
	mustReadFlight(t, initHS, f2, "resp-hello")
	if !initHS.RemoteStaticPublicKey().Equal(bob.PublicKey()) {
		t.Fatalf("Initiator did not learn Bob's static key")
	}

	f3 := mustWriteFlight(t, initHS, []byte("init-auth"), "C-XX F3")
	mustReadFlight(t, respHS, f3, "init-auth")
	if !respHS.RemoteStaticPublicKey().Equal(alice.PublicKey()) {
		t.Fatalf("Responder did not learn Alice's static key")
	}

	f4 := mustWriteFlight(t, respHS, []byte("resp-final"), "C-XX F4")
	mustReadFlight(t, initHS, f4, "resp-final")

	sessI := mustSplitSession(t, initHS, "initHS")
	sessR := mustSplitSession(t, respHS, "respHS")
	verifySessionTransportRekeyAndRatchet(t, s, sessI, sessR)
}

const testAAD = "aad"

func mustSealOpen(t *testing.T, sender, receiver *cascade.Session, msg []byte) {
	t.Helper()
	aad := []byte(testAAD)
	frame, err := sender.Seal(msg, aad)
	if err != nil {
		t.Fatalf("Seal %q: %v", msg, err)
	}
	got, err := receiver.Open(frame, aad)
	if err != nil || !bytes.Equal(got, msg) {
		t.Fatalf("Open %q = (%q, %v)", msg, got, err)
	}
}

func verifySessionAppendSealAlias(t *testing.T, sessI *cascade.Session, msg, aad []byte) {
	t.Helper()
	shared := make([]byte, 256)
	copy(shared[:len(msg)], msg)
	if _, err := sessI.AppendSeal(shared[:0], shared[:len(msg)], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping AppendSeal err = %v, want ErrInvalidInput", err)
	}
}

func verifySessionTransport(t *testing.T, s cascade.Suite, sessI, sessR *cascade.Session) {
	t.Helper()
	aad := []byte(testAAD)
	msg := []byte("transport-message")
	f0, err := sessI.Seal(msg, aad)
	if err != nil {
		t.Fatalf("Seal f0: %v", err)
	}
	if len(f0)-len(msg) != s.FrameOverhead() {
		t.Fatalf("FrameOverhead = %d, want %d", len(f0)-len(msg), s.FrameOverhead())
	}
	f1, err := sessI.Seal([]byte("out-of-order"), aad)
	if err != nil {
		t.Fatalf("Seal f1: %v", err)
	}
	// Out-of-order delivery within 128-packet window.
	pt1, err := sessR.Open(f1, aad)
	if err != nil || string(pt1) != "out-of-order" {
		t.Fatalf("Open f1 = (%q, %v)", pt1, err)
	}
	pt0, err := sessR.Open(f0, aad)
	if err != nil || !bytes.Equal(pt0, msg) {
		t.Fatalf("Open f0 = (%q, %v)", pt0, err)
	}
	// Replay rejection.
	if _, err := sessR.Open(f0, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("replay f0 err = %v, want ErrOpenFailed", err)
	}
	verifySessionAppendSealAlias(t, sessI, msg, aad)
}

func verifySessionSymRekey(t *testing.T, sessI, sessR *cascade.Session) {
	t.Helper()
	aad := []byte(testAAD)
	// Unilateral SymRekey I -> R ONLY (sendEpoch != recvEpoch).
	rekeyFrame, err := sessI.SymRekey(aad)
	if err != nil {
		t.Fatalf("SymRekey: %v", err)
	}
	if _, err := sessR.Open(rekeyFrame, aad); err != nil {
		t.Fatalf("Open SymRekey: %v", err)
	}
	if sessI.SendEpoch() != 1 || sessR.RecvEpoch() != 1 || sessI.RecvEpoch() != 0 || sessR.SendEpoch() != 0 {
		t.Fatalf("SymRekey asymmetric epoch mismatch: I=(%d,%d) R=(%d,%d)", sessI.SendEpoch(), sessI.RecvEpoch(), sessR.SendEpoch(), sessR.RecvEpoch())
	}
	mustSealOpen(t, sessI, sessR, []byte("epoch-1-data"))
}

func verifySessionKEMRatchet(t *testing.T, sessI, sessR *cascade.Session) {
	t.Helper()
	aad := []byte(testAAD)
	// Cascaded KEMRatchet while sendEpoch != recvEpoch (verifies bilateral ratchetEpoch).
	rInit, err := sessI.InitiateKEMRatchet(aad)
	if err != nil {
		t.Fatalf("InitiateKEMRatchet: %v", err)
	}
	// Passing FrameKEMRatchetInit to Open must fail WITHOUT poisoning the replay window.
	if _, err := sessR.Open(rInit, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("Open(rInit) = %v, want ErrOpenFailed", err)
	}
	rResp, err := sessR.RespondKEMRatchet(rInit, aad)
	if err != nil {
		t.Fatalf("RespondKEMRatchet: %v", err)
	}
	// Passing FrameKEMRatchetResp to Open must fail WITHOUT poisoning the replay window.
	if _, err := sessI.Open(rResp, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("Open(rResp) = %v, want ErrOpenFailed", err)
	}
	if err := sessI.FinalizeKEMRatchet(rResp, aad); err != nil {
		t.Fatalf("FinalizeKEMRatchet: %v", err)
	}
	if sessI.RatchetEpoch() != 1 || sessR.RatchetEpoch() != 1 {
		t.Fatalf("KEMRatchet ratchetEpoch mismatch: I=%d R=%d", sessI.RatchetEpoch(), sessR.RatchetEpoch())
	}
	mustSealOpen(t, sessR, sessI, []byte("post-pcs-secret"))
	mustSealOpen(t, sessI, sessR, []byte("post-pcs-i2r"))
}

func verifySessionTransportRekeyAndRatchet(t *testing.T, s cascade.Suite, sessI, sessR *cascade.Session) {
	t.Helper()
	verifySessionTransport(t, s, sessI, sessR)
	verifySessionSymRekey(t, sessI, sessR)
	verifySessionKEMRatchet(t, sessI, sessR)
}

func verifyTamperedReadRecovery(t *testing.T, sender, receiver *cascade.Handshake, payload string) {
	t.Helper()
	flight := mustWriteFlight(t, sender, []byte(payload), payload)
	bad := append([]byte(nil), flight...)
	bad[len(bad)-1] ^= 0xFF
	if _, err := receiver.ReadMessage(bad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered %s err = %v, want ErrOpenFailed", payload, err)
	}
	mustReadFlight(t, receiver, flight, payload)
}

func TestHandshakeAtomicReadRecovery(t *testing.T) {
	s := cascade.SuiteX448MLKEM1024AEGIS256()
	alice := mustGenKeyPair(t, s, "alice")
	bob := mustGenKeyPair(t, s, "bob")

	// C-IK tampered F1 & F2 do not corrupt handshake state; valid retries succeed.
	initHS, _ := cascade.NewInitiatorCIK(s, alice, bob.PublicKey())
	defer initHS.Destroy()
	respHS, _ := cascade.NewResponderCIK(s, bob)
	defer respHS.Destroy()
	verifyTamperedReadRecovery(t, initHS, respHS, "cik-f1")
	verifyTamperedReadRecovery(t, respHS, initHS, "cik-f2")

	// C-XX tampered F2/F3/F4 do not corrupt handshake state.
	iXX, _ := cascade.NewInitiatorCXX(s, alice)
	defer iXX.Destroy()
	rXX, _ := cascade.NewResponderCXX(s, bob)
	defer rXX.Destroy()
	xx1 := mustWriteFlight(t, iXX, nil, "xx1")
	mustReadFlight(t, rXX, xx1, "")
	verifyTamperedReadRecovery(t, rXX, iXX, "xx2")
	verifyTamperedReadRecovery(t, iXX, rXX, "xx3")
	verifyTamperedReadRecovery(t, rXX, iXX, "xx4")
}

func runConcurrentFuzzReader(t *testing.T, sessR *cascade.Session, frames <-chan []byte, opened *int) {
	t.Helper()
	n := 0
	for f := range frames {
		pt, err := sessR.Open(f, []byte("aad"))
		if err != nil || string(pt) != "concurrent-msg" {
			t.Errorf("concurrent Open = (%q, %v)", pt, err)
			break
		}
		n++
	}
	for range frames {
	}
	*opened = n
}

func sendConcurrentFuzzBatch(t *testing.T, sessI *cascade.Session, frames chan<- []byte, batch int) {
	t.Helper()
	base, rem := batch/4, batch%4
	counts := [4]int{base, base, base, base}
	for i := range rem {
		counts[i]++
	}
	runWorker := func(count int) func() {
		return func() {
			for range count {
				f, err := sessI.Seal([]byte("concurrent-msg"), []byte("aad"))
				if err != nil {
					t.Errorf("concurrent Seal: %v", err)
					return
				}
				frames <- f
			}
		}
	}
	var wg sync.WaitGroup
	wg.Go(runWorker(counts[0]))
	wg.Go(runWorker(counts[1]))
	wg.Go(runWorker(counts[2]))
	wg.Go(runWorker(counts[3]))
	wg.Wait()
}

func TestConcurrentRaceFuzz(t *testing.T) {
	s := cascade.SuiteX448MLKEM1024AEGIS256()
	alice := mustGenKeyPair(t, s, "alice")
	bob := mustGenKeyPair(t, s, "bob")

	initHS, _ := cascade.NewInitiatorCIK(s, alice, bob.PublicKey())
	respHS, _ := cascade.NewResponderCIK(s, bob)
	f1, _ := initHS.WriteMessage(nil)
	_, _ = respHS.ReadMessage(f1)
	f2, _ := respHS.WriteMessage(nil)
	_, _ = initHS.ReadMessage(f2)
	sessI := mustSplitSession(t, initHS, "initHS")
	sessR := mustSplitSession(t, respHS, "respHS")

	total := 64
	if raw := os.Getenv("PQC_CASCADE_FUZZ_ITERS"); raw != "" {
		if n, err := strconv.Atoi(raw); err == nil && n > 0 {
			total = n
		}
	}
	const batchSize = 64
	frames := make(chan []byte, batchSize)
	var opened int
	var readerWG sync.WaitGroup
	readerWG.Go(func() {
		runConcurrentFuzzReader(t, sessR, frames, &opened)
	})

	for rem := total; rem > 0; {
		batch := min(rem, batchSize)
		rem -= batch
		sendConcurrentFuzzBatch(t, sessI, frames, batch)
	}
	close(frames)
	readerWG.Wait()
	if opened != total {
		t.Fatalf("opened %d frames, want %d", opened, total)
	}
}

func corruptMLKEM1024Key(buf []byte, off int) {
	// 0xFF, 0xFF encodes a 12-bit coefficient 4095 >= q (3329), failing FIPS 203 canonical validation.
	buf[off] = 0xFF
	buf[off+1] = 0xFF
}

func verifyMalformedCXXF1(t *testing.T, s cascade.Suite, classicalPKSize int, corruptClassical bool) {
	t.Helper()
	alice := mustGenKeyPair(t, s, "alice")
	bob := mustGenKeyPair(t, s, "bob")

	initHS, err := cascade.NewInitiatorCXX(s, alice)
	if err != nil {
		t.Fatalf("NewInitiatorCXX: %v", err)
	}
	defer initHS.Destroy()
	respHS, err := cascade.NewResponderCXX(s, bob)
	if err != nil {
		t.Fatalf("NewResponderCXX: %v", err)
	}
	defer respHS.Destroy()

	validF1 := mustWriteFlight(t, initHS, nil, "C-XX F1")

	badPQ := append([]byte(nil), validF1...)
	corruptMLKEM1024Key(badPQ, cascade.HandshakeHeaderSize+classicalPKSize)
	if _, err := respHS.ReadMessage(badPQ); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("%s malformed PQ ephemeral F1 err = %v, want ErrOpenFailed", s.Name(), err)
	}

	if corruptClassical {
		badClass := append([]byte(nil), validF1...)
		badClass[cascade.HandshakeHeaderSize] = 0x00
		if _, err := respHS.ReadMessage(badClass); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("%s malformed classical ephemeral F1 err = %v, want ErrOpenFailed", s.Name(), err)
		}
	}

	// Failed F1 validation must leave responder state clean for a valid retry.
	mustReadFlight(t, respHS, validF1, "")
}

func TestMalformedPublicKeyRejection(t *testing.T) {
	cases := []struct {
		suite            cascade.Suite
		classicalPKSize  int
		corruptClassical bool
	}{
		{cascade.SuiteX448MLKEM1024AEGIS256(), 56, false},
		{cascade.SuiteP384MLKEM1024AES256GCM(), 97, true},
		{customThreeStageSuite(t), 56, false},
	}
	for _, tc := range cases {
		kp := mustGenKeyPair(t, tc.suite, "malformed-pk")
		pkBin, err := kp.PublicKey().MarshalBinary()
		if err != nil {
			t.Fatalf("MarshalBinary: %v", err)
		}
		badStatic := append([]byte(nil), pkBin...)
		corruptMLKEM1024Key(badStatic, cascade.StaticKeyHeaderSize+tc.classicalPKSize)
		if _, err := cascade.ParseStaticPublicKey(tc.suite, badStatic); !errors.Is(err, pqc.ErrInvalidKey) {
			t.Fatalf("%s ParseStaticPublicKey malformed PQ err = %v, want ErrInvalidKey", tc.suite.Name(), err)
		}
		verifyMalformedCXXF1(t, tc.suite, tc.classicalPKSize, tc.corruptClassical)
	}

	// StageKEM without ValidatePublicKey must be rejected by NewThreeStageSuite.
	params := mlkem.MLKEM1024()
	badStage := cascade.StageKEM{
		Name:           "MissingValidator",
		SeedSize:       mlkem.SeedSize,
		PublicKeySize:  params.PublicKeySize(),
		CiphertextSize: params.CiphertextSize(),
		SharedKeySize:  params.SharedKeySize(),
		GenerateKey:    func() ([]byte, any, error) { return nil, nil, nil },
		DeriveKeyPair:  func([]byte) ([]byte, any, error) { return nil, nil, nil },
		DestroyKey:     func(any) {},
		Encapsulate:    func([]byte) ([]byte, []byte, error) { return nil, nil, nil },
		Decapsulate:    func(any, []byte) ([]byte, error) { return nil, nil },
	}
	if _, err := cascade.NewThreeStageSuite(0xE802, cascade.SuiteX448MLKEM1024AEGIS256(), badStage); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("NewThreeStageSuite nil ValidatePublicKey err = %v, want ErrInvalidInput", err)
	}
}

func verifyZeroStaticKeysAndSuite(t *testing.T) {
	t.Helper()
	var zeroKP1, zeroKP2 cascade.StaticKeyPair
	if zeroKP1.Equal(&zeroKP1) || zeroKP1.Equal(&zeroKP2) {
		t.Fatalf("zero-value StaticKeyPair.Equal must return false")
	}
	var zeroSuite cascade.Suite
	if zeroSuite.Name() != "cascade-invalid" || zeroSuite.FrameOverhead() != 0 || zeroSuite.StageCount() != 0 {
		t.Fatalf("zero Suite unexpected: %q %d %d", zeroSuite.Name(), zeroSuite.FrameOverhead(), zeroSuite.StageCount())
	}
	if _, err := cascade.ParseStaticKeyPair(zeroSuite, make([]byte, 40)); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("ParseStaticKeyPair zero suite = %v, want ErrUnsupportedSuite", err)
	}
	s := cascade.SuiteX448MLKEM1024AEGIS256()
	if _, err := cascade.ParseStaticKeyPair(s, []byte("bad")); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("ParseStaticKeyPair short = %v, want ErrInvalidKey", err)
	}
	kpOther := mustGenKeyPair(t, cascade.SuiteP384MLKEM1024AES256GCM(), "other")
	otherBin, _ := kpOther.MarshalBinary()
	if _, err := cascade.ParseStaticKeyPair(s, otherBin); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("ParseStaticKeyPair cross-suite = %v, want ErrSuiteMismatch", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	verifyZeroStaticKeysAndSuite(t)

	var zeroHS cascade.Handshake
	if _, err := zeroHS.WriteMessage(nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Handshake WriteMessage = %v, want ErrInvalidKey", err)
	}
	if _, err := zeroHS.ReadMessage(nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Handshake ReadMessage = %v, want ErrInvalidKey", err)
	}
	if _, err := zeroHS.Split(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Handshake Split = %v, want ErrInvalidKey", err)
	}

	var zeroSess cascade.Session
	zeroSess.Destroy()
	if _, err := zeroSess.Seal([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Session Seal = %v, want ErrInvalidKey", err)
	}
	if _, err := zeroSess.Open([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Session Open = %v, want ErrInvalidKey", err)
	}
}

func TestBYOBAliasChecks(t *testing.T) {
	s := cascade.SuiteX448MLKEM1024AEGIS256()
	alice := mustGenKeyPair(t, s, "alice")
	bob := mustGenKeyPair(t, s, "bob")

	initHS, err := cascade.NewInitiatorCIK(s, alice, bob.PublicKey())
	if err != nil {
		t.Fatalf("NewInitiatorCIK: %v", err)
	}
	defer initHS.Destroy()
	respHS, err := cascade.NewResponderCIK(s, bob)
	if err != nil {
		t.Fatalf("NewResponderCIK: %v", err)
	}
	defer respHS.Destroy()

	mustReadFlight(t, respHS, mustWriteFlight(t, initHS, nil, "F1"), "")
	mustReadFlight(t, initHS, mustWriteFlight(t, respHS, nil, "F2"), "")
	verifyCascadeSessionBYOB(t, mustSplitSession(t, initHS, "init"), mustSplitSession(t, respHS, "resp"))
}

func verifyCascadeSessionBYOB(t *testing.T, iSess, rSess *cascade.Session) {
	t.Helper()
	buf := make([]byte, 256)
	copy(buf, "cascade-byob")
	if _, err := iSess.AppendSeal(buf[:0], buf[:12], nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Session.AppendSeal dst[:0] overlap plaintext err = %v, want ErrInvalidInput", err)
	}
	if _, err := iSess.AppendSeal(buf[:0], []byte("pt"), buf[1:5]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Session.AppendSeal dst[:0] overlap aad err = %v, want ErrInvalidInput", err)
	}
	prefixed, err := iSess.AppendSeal([]byte("PFX:"), []byte("cascade-byob"), []byte("aad"))
	if err != nil {
		t.Fatalf("disjoint Session.AppendSeal: %v", err)
	}
	frame := prefixed[4:]
	copy(buf, frame)
	if _, err := rSess.AppendOpen(buf[:0], buf[:len(frame)], []byte("aad")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Session.AppendOpen dst[:0] overlap frame err = %v, want ErrInvalidInput", err)
	}
	if _, err := rSess.AppendOpen(buf[:0], frame, buf[:3]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Session.AppendOpen dst[:0] overlap aad err = %v, want ErrInvalidInput", err)
	}
	out, err := rSess.AppendOpen([]byte("OUT:"), frame, []byte("aad"))
	if err != nil || string(out) != "OUT:cascade-byob" {
		t.Fatalf("disjoint Session.AppendOpen = (%q, %v)", out, err)
	}
}
