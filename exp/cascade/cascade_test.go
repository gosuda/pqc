package cascade_test

import (
	"bytes"
	"errors"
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

func runCIKRoundTrip(t *testing.T, s cascade.Suite) {
	t.Helper()
	alice, err := cascade.GenerateStaticKeyPair(s)
	if err != nil {
		t.Fatalf("GenerateStaticKeyPair alice: %v", err)
	}
	defer alice.Destroy()
	bob, err := cascade.GenerateStaticKeyPair(s)
	if err != nil {
		t.Fatalf("GenerateStaticKeyPair bob: %v", err)
	}
	defer bob.Destroy()

	// Verify 40-byte GPCS persistence round-trip.
	bobBin, err := bob.MarshalBinary()
	if err != nil || len(bobBin) != cascade.StaticPrivateKeySize {
		t.Fatalf("MarshalBinary len=%d err=%v", len(bobBin), err)
	}
	bobParsed, err := cascade.ParseStaticKeyPair(s, bobBin)
	if err != nil || !bob.Equal(bobParsed) || !bob.PublicKey().Equal(bobParsed.PublicKey()) {
		t.Fatalf("ParseStaticKeyPair mismatch: %v", err)
	}
	defer bobParsed.Destroy()

	bobPKBin, err := bob.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("pk MarshalBinary: %v", err)
	}
	bobPKParsed, err := cascade.ParseStaticPublicKey(s, bobPKBin)
	if err != nil || !bobPKParsed.Equal(bob.PublicKey()) {
		t.Fatalf("ParseStaticPublicKey mismatch: %v", err)
	}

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

	f1, err := initHS.WriteMessage([]byte("early-0rtt-hello"))
	if err != nil {
		t.Fatalf("WriteMessage F1: %v", err)
	}
	pt1, err := respHS.ReadMessage(f1)
	if err != nil || string(pt1) != "early-0rtt-hello" {
		t.Fatalf("ReadMessage F1 = (%q, %v)", pt1, err)
	}
	if !respHS.RemoteStaticPublicKey().Equal(alice.PublicKey()) {
		t.Fatalf("Responder did not learn Alice's static public key")
	}

	f2, err := respHS.WriteMessage([]byte("server-confirm"))
	if err != nil {
		t.Fatalf("WriteMessage F2: %v", err)
	}
	pt2, err := initHS.ReadMessage(f2)
	if err != nil || string(pt2) != "server-confirm" {
		t.Fatalf("ReadMessage F2 = (%q, %v)", pt2, err)
	}
	if !initHS.Finished() || !respHS.Finished() {
		t.Fatalf("expected both handshakes finished")
	}

	sessI, err := initHS.Split()
	if err != nil {
		t.Fatalf("initHS.Split: %v", err)
	}
	defer sessI.Destroy()
	sessR, err := respHS.Split()
	if err != nil {
		t.Fatalf("respHS.Split: %v", err)
	}
	defer sessR.Destroy()

	verifySessionTransportRekeyAndRatchet(t, s, sessI, sessR)
}

func runCXXRoundTrip(t *testing.T, s cascade.Suite) {
	t.Helper()
	alice, _ := cascade.GenerateStaticKeyPair(s)
	defer alice.Destroy()
	bob, _ := cascade.GenerateStaticKeyPair(s)
	defer bob.Destroy()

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

	f1, err := initHS.WriteMessage(nil)
	if err != nil {
		t.Fatalf("C-XX F1 write: %v", err)
	}
	if _, err := respHS.ReadMessage(f1); err != nil {
		t.Fatalf("C-XX F1 read: %v", err)
	}
	f2, err := respHS.WriteMessage([]byte("resp-hello"))
	if err != nil {
		t.Fatalf("C-XX F2 write: %v", err)
	}
	pt2, err := initHS.ReadMessage(f2)
	if err != nil || string(pt2) != "resp-hello" {
		t.Fatalf("C-XX F2 read = (%q, %v)", pt2, err)
	}
	if !initHS.RemoteStaticPublicKey().Equal(bob.PublicKey()) {
		t.Fatalf("Initiator did not learn Bob's static key")
	}
	f3, err := initHS.WriteMessage([]byte("init-auth"))
	if err != nil {
		t.Fatalf("C-XX F3 write: %v", err)
	}
	pt3, err := respHS.ReadMessage(f3)
	if err != nil || string(pt3) != "init-auth" {
		t.Fatalf("C-XX F3 read = (%q, %v)", pt3, err)
	}
	if !respHS.RemoteStaticPublicKey().Equal(alice.PublicKey()) {
		t.Fatalf("Responder did not learn Alice's static key")
	}
	f4, err := respHS.WriteMessage([]byte("resp-final"))
	if err != nil {
		t.Fatalf("C-XX F4 write: %v", err)
	}
	pt4, err := initHS.ReadMessage(f4)
	if err != nil || string(pt4) != "resp-final" {
		t.Fatalf("C-XX F4 read = (%q, %v)", pt4, err)
	}

	sessI, err := initHS.Split()
	if err != nil {
		t.Fatalf("initHS.Split: %v", err)
	}
	defer sessI.Destroy()
	sessR, err := respHS.Split()
	if err != nil {
		t.Fatalf("respHS.Split: %v", err)
	}
	defer sessR.Destroy()

	verifySessionTransportRekeyAndRatchet(t, s, sessI, sessR)
}

func verifySessionTransportRekeyAndRatchet(t *testing.T, s cascade.Suite, sessI, sessR *cascade.Session) {
	t.Helper()
	// Bidirectional transport & overhead check.
	msg := []byte("transport-message")
	aad := []byte("aad")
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

	// Alias rejection on AppendSeal.
	shared := make([]byte, 256)
	copy(shared[:len(msg)], msg)
	if _, err := sessI.AppendSeal(shared[:0], shared[:len(msg)], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping AppendSeal err = %v, want ErrInvalidInput", err)
	}

	// Unilateral SymRekey I -> R.
	rekeyFrame, err := sessI.SymRekey(aad)
	if err != nil {
		t.Fatalf("SymRekey: %v", err)
	}
	if _, err := sessR.Open(rekeyFrame, aad); err != nil {
		t.Fatalf("Open SymRekey: %v", err)
	}
	if sessI.SendEpoch() != 1 || sessR.RecvEpoch() != 1 {
		t.Fatalf("SymRekey epoch mismatch: send=%d recv=%d", sessI.SendEpoch(), sessR.RecvEpoch())
	}
	afterRekey, err := sessI.Seal([]byte("epoch-1-data"), aad)
	if err != nil {
		t.Fatalf("Seal epoch 1: %v", err)
	}
	gotAfter, err := sessR.Open(afterRekey, aad)
	if err != nil || string(gotAfter) != "epoch-1-data" {
		t.Fatalf("Open epoch 1 = (%q, %v)", gotAfter, err)
	}

	// Cascaded KEMRatchet R -> I (after matching epochs via SymRekey R -> I).
	rekeyR, err := sessR.SymRekey(aad)
	if err != nil {
		t.Fatalf("SymRekey R: %v", err)
	}
	if _, err := sessI.Open(rekeyR, aad); err != nil {
		t.Fatalf("Open SymRekey R: %v", err)
	}
	rInit, err := sessI.InitiateKEMRatchet(aad)
	if err != nil {
		t.Fatalf("InitiateKEMRatchet: %v", err)
	}
	rResp, err := sessR.RespondKEMRatchet(rInit, aad)
	if err != nil {
		t.Fatalf("RespondKEMRatchet: %v", err)
	}
	if err := sessI.FinalizeKEMRatchet(rResp, aad); err != nil {
		t.Fatalf("FinalizeKEMRatchet: %v", err)
	}
	if sessI.SendEpoch() != 2 || sessR.SendEpoch() != 2 {
		t.Fatalf("KEMRatchet epoch mismatch: I=%d R=%d", sessI.SendEpoch(), sessR.SendEpoch())
	}
	postRatchet, err := sessR.Seal([]byte("post-pcs-secret"), aad)
	if err != nil {
		t.Fatalf("Seal post-ratchet: %v", err)
	}
	gotPost, err := sessI.Open(postRatchet, aad)
	if err != nil || string(gotPost) != "post-pcs-secret" {
		t.Fatalf("Open post-ratchet = (%q, %v)", gotPost, err)
	}
}

func TestConcurrentRaceFuzz(t *testing.T) {
	s := cascade.SuiteX448MLKEM1024AEGIS256()
	alice, _ := cascade.GenerateStaticKeyPair(s)
	defer alice.Destroy()
	bob, _ := cascade.GenerateStaticKeyPair(s)
	defer bob.Destroy()

	initHS, _ := cascade.NewInitiatorCIK(s, alice, bob.PublicKey())
	respHS, _ := cascade.NewResponderCIK(s, bob)
	f1, _ := initHS.WriteMessage(nil)
	_, _ = respHS.ReadMessage(f1)
	f2, _ := respHS.WriteMessage(nil)
	_, _ = initHS.ReadMessage(f2)
	sessI, _ := initHS.Split()
	defer sessI.Destroy()
	sessR, _ := respHS.Split()
	defer sessR.Destroy()

	const workers = 4
	const msgsPerWorker = 16
	frames := make(chan []byte, workers*msgsPerWorker)
	var wg sync.WaitGroup
	for range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for range msgsPerWorker {
				f, err := sessI.Seal([]byte("concurrent-msg"), []byte("aad"))
				if err != nil {
					t.Errorf("concurrent Seal: %v", err)
					return
				}
				frames <- f
			}
		}()
	}
	wg.Wait()
	close(frames)

	for f := range frames {
		pt, err := sessR.Open(f, []byte("aad"))
		if err != nil || string(pt) != "concurrent-msg" {
			t.Fatalf("concurrent Open = (%q, %v)", pt, err)
		}
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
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
	kpOther, _ := cascade.GenerateStaticKeyPair(cascade.SuiteP384MLKEM1024AES256GCM())
	defer kpOther.Destroy()
	otherBin, _ := kpOther.MarshalBinary()
	if _, err := cascade.ParseStaticKeyPair(s, otherBin); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("ParseStaticKeyPair cross-suite = %v, want ErrSuiteMismatch", err)
	}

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
