package authbox

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"sync/atomic"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
)

func countingSuite(t *testing.T, calls *atomic.Int64, forceFail *atomic.Bool) Suite {
	t.Helper()
	baseSig := mldsa87Ed448Signer()
	sig := baseSig
	sig.verify = func(pk verificationKey, msg, s []byte, context string) error {
		calls.Add(1)
		if forceFail != nil && forceFail.Load() {
			return pqc.ErrInvalidSignature
		}
		return baseSig.verify(pk, msg, s, context)
	}
	spec, _ := pqc.LookupSuiteSpec(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024)
	s, err := newCascadedSuiteWithSigner(cascadedSuiteArgs{
		spec:   spec,
		sd:     sig,
		stages: []pqc.KEM{mlkem.MLKEM1024()},
	})
	if err != nil {
		t.Fatalf("newCascadedSuiteWithSigner: %v", err)
	}
	return s
}

type innerTestReq struct {
	senderVK []byte
	aad      []byte
	payload  []byte
}

func encryptInnerForTest(t *testing.T, recipPK *RecipientPublicKey, req innerTestReq) []byte {
	t.Helper()
	spec := recipPK.suite.prof.Spec
	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion, Mode: pqc.ModeSingle, SuiteID: spec.ID,
	})
	sr, err := cascade.SealHeader(recipPK.raw, cascade.HeaderParams{
		Header2: sh[:], UserAAD: req.aad, SenderVK: req.senderVK,
	})
	if err != nil {
		t.Fatalf("SealHeader: %v", err)
	}
	defer sr.Destroy()
	out := make([]byte, wire.StartHeaderSize+len(sr.Enc))
	copy(out[:wire.StartHeaderSize], sh[:])
	copy(out[wire.StartHeaderSize:], sr.Enc)
	sealed, err := boxaead.SealSingle(boxaead.Op{
		AEADID: spec.AEAD, Key: &sr.DEMKey, Nonce: sr.DEMNonce, AAD: sr.TranscriptHash[:],
	}, out, req.payload)
	if err != nil {
		t.Fatalf("SealSingle: %v", err)
	}
	return sealed
}

func decryptInnerForTest(t *testing.T, recipSK *RecipientPrivateKey, req innerTestReq) []byte {
	t.Helper()
	spec := recipSK.suite.prof.Spec
	headerLen := wire.StartHeaderSize + spec.EncOrSaltSize
	recipSK.mu.RLock()
	or, err := cascade.OpenHeader(recipSK.raw, req.payload[wire.StartHeaderSize:headerLen], cascade.HeaderParams{
		Header2: req.payload[:wire.StartHeaderSize], UserAAD: req.aad, SenderVK: req.senderVK,
	})
	recipSK.mu.RUnlock()
	if err != nil {
		t.Fatalf("OpenHeader: %v", err)
	}
	defer or.Destroy()
	inner, err := boxaead.OpenSingle(boxaead.Op{
		AEADID: spec.AEAD, Key: &or.DEMKey, Nonce: or.DEMNonce, AAD: or.TranscriptHash[:],
	}, nil, req.payload[headerLen:])
	if err != nil {
		t.Fatalf("OpenSingle: %v", err)
	}
	return inner
}

// TestAEADFirstZeroVerifyCallsAndUniformErrors proves that when AEAD fails,
// Verify is called ZERO times, and when Verify fails, OpenFrom returns uniform ErrOpenFailed.
func TestAEADFirstZeroVerifyCallsAndUniformErrors(t *testing.T) {
	var verifyCalls atomic.Int64
	var forceVerifyFail atomic.Bool
	s := countingSuite(t, &verifyCalls, &forceVerifyFail)
	aliceSK, _ := s.GenerateSigningKey()
	defer aliceSK.Destroy()
	bobSK, _ := s.GenerateRecipientKey()
	defer bobSK.Destroy()

	ct, err := aliceSK.SealTo(bobSK.PublicKey(), []byte("sensitive"), []byte("aad"))
	if err != nil {
		t.Fatalf("SealTo: %v", err)
	}
	badCT := append([]byte(nil), ct...)
	badCT[len(badCT)-1] ^= 0x01
	verifyCalls.Store(0)
	if _, err := bobSK.OpenFrom(aliceSK.VerifyKey(), badCT, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered AEAD err = %v, want ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 0 {
		t.Fatalf("AEAD-first violated: Verify called %d times on AEAD failure (want 0)", n)
	}

	forceVerifyFail.Store(true)
	verifyCalls.Store(0)
	if _, err := bobSK.OpenFrom(aliceSK.VerifyKey(), ct, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("sig failure err = %v, want uniform ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 1 {
		t.Fatalf("expected 1 Verify call on valid AEAD, got %d", n)
	}
}

// TestSurreptitiousForwardingReEncryption proves that re-encrypting Alice's inner (sig || pt)
// to Charlie passes Charlie's AEAD, calls Verify once, and fails signature verification.
func TestSurreptitiousForwardingReEncryption(t *testing.T) {
	var verifyCalls atomic.Int64
	s := countingSuite(t, &verifyCalls, nil)
	aliceSK, _ := s.GenerateSigningKey()
	defer aliceSK.Destroy()
	bobSK, _ := s.GenerateRecipientKey()
	defer bobSK.Destroy()
	charlieSK, _ := s.GenerateRecipientKey()
	defer charlieSK.Destroy()

	aad := []byte("contract-terms")
	ctForBob, err := aliceSK.SealTo(bobSK.PublicKey(), []byte("pay bob $100"), aad)
	if err != nil {
		t.Fatalf("SealTo: %v", err)
	}
	innerFromAlice := decryptInnerForTest(t, bobSK, innerTestReq{
		senderVK: aliceSK.VerifyKey().rawBytes, aad: aad, payload: ctForBob,
	})
	forwardedToCharlie := encryptInnerForTest(t, charlieSK.PublicKey(), innerTestReq{
		senderVK: aliceSK.VerifyKey().rawBytes, aad: aad, payload: innerFromAlice,
	})

	verifyCalls.Store(0)
	if _, err := charlieSK.OpenFrom(aliceSK.VerifyKey(), forwardedToCharlie, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("surreptitious forwarding err = %v, want ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 1 {
		t.Fatalf("Verify calls = %d, want 1", n)
	}
}

// TestWhiteBoxKCISingleShot proves that a KCI attacker with forged inner signature passes AEAD
// and fails signature verification with uniform ErrOpenFailed.
func TestWhiteBoxKCISingleShot(t *testing.T) {
	var verifyCalls atomic.Int64
	s := countingSuite(t, &verifyCalls, nil)
	aliceSK, _ := s.GenerateSigningKey()
	defer aliceSK.Destroy()
	bobSK, _ := s.GenerateRecipientKey()
	defer bobSK.Destroy()

	spec := s.Spec()
	inner := make([]byte, spec.SigSize+len("forged by KCI attacker"))
	inner[0] = 0xDE
	copy(inner[spec.SigSize:], "forged by KCI attacker")
	aad := []byte("kci-aad")
	forgedCT := encryptInnerForTest(t, bobSK.PublicKey(), innerTestReq{
		senderVK: aliceSK.VerifyKey().rawBytes, aad: aad, payload: inner,
	})

	verifyCalls.Store(0)
	if _, err := bobSK.OpenFrom(aliceSK.VerifyKey(), forgedCT, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("white-box KCI err = %v, want ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 1 {
		t.Fatalf("white-box KCI Verify calls = %d, want 1", n)
	}
}

type rawStreamSpec struct {
	senderVK  []byte
	recipPK   *RecipientPublicKey
	aad       []byte
	useDeleg  bool
	frameType uint8
	inner     []byte
}

func craftRawAuthStream(t *testing.T, rs rawStreamSpec) []byte {
	t.Helper()
	spec := rs.recipPK.suite.prof.Spec
	mode := pqc.ModeStream
	if rs.useDeleg {
		mode = pqc.ModeStreamDelegate
	}
	sh := wire.EncodeStartHeader(wire.StartHeader{
		Version: pqc.WireVersion, Mode: mode, SuiteID: spec.ID,
	})
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], 65536)
	sr, err := cascade.SealHeader(rs.recipPK.raw, cascade.HeaderParams{
		Header2: sh[:], UserAAD: rs.aad, ChunkSize: csBuf[:], SenderVK: rs.senderVK,
	})
	if err != nil {
		t.Fatalf("SealHeader: %v", err)
	}
	rootKey, noncePrefix := sr.State.DeriveStreamRoot()
	enc := sr.Enc
	sr.Destroy()
	var streamKey [48]byte
	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])

	hdr := make([]byte, wire.StartHeaderSize+len(enc)+4)
	copy(hdr[:wire.StartHeaderSize], sh[:])
	copy(hdr[wire.StartHeaderSize:wire.StartHeaderSize+len(enc)], enc)
	copy(hdr[wire.StartHeaderSize+len(enc):], csBuf[:])

	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID: spec.AEAD, StreamHeader: hdr, StreamKey: streamKey[:],
		UserAAD: rs.aad, MaxFramePayload: maxAuthFramePayload(spec, 65536, true),
	})
	if err != nil {
		t.Fatalf("InitStreamState: %v", err)
	}
	defer st.Destroy()
	var buf bytes.Buffer
	_, _ = buf.Write(hdr)
	if err := st.WriteFrame(&buf, rs.frameType, rs.inner); err != nil {
		t.Fatalf("WriteFrame: %v", err)
	}
	return buf.Bytes()
}

// TestAuthStreamDelegateDowngradeRejected proves that a downgraded pure-ML-DSA Delegate frame
// is rejected on a hybrid ML-DSA-87+Ed448 suite with uniform ErrOpenFailed (0 Verify calls).
func TestAuthStreamDelegateDowngradeRejected(t *testing.T) {
	var verifyCalls atomic.Int64
	s := countingSuite(t, &verifyCalls, nil)
	aliceSK, _ := s.GenerateSigningKey()
	defer aliceSK.Destroy()
	bobSK, _ := s.GenerateRecipientKey()
	defer bobSK.Destroy()

	pureEph, _ := mldsa.GenerateKey(mldsa.MLDSA87())
	defer pureEph.Destroy()
	pureRaw, err := pureEph.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	downgraded, _ := encodeDelegatePayload(pqc.SigIDMLDSA87, pureRaw, make([]byte, s.Spec().SigSize))
	wireDowngraded := craftRawAuthStream(t, rawStreamSpec{
		senderVK: aliceSK.VerifyKey().rawBytes, recipPK: bobSK.PublicKey(),
		aad: []byte("aad"), useDeleg: true, frameType: boxaead.FrameDelegate, inner: downgraded,
	})
	verifyCalls.Store(0)
	sr, err := bobSK.NewReaderFrom(bytes.NewReader(wireDowngraded), aliceSK.VerifyKey(), []byte("aad"))
	if err != nil {
		t.Fatalf("NewReaderFrom: %v", err)
	}
	if _, err := io.ReadAll(sr); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("downgraded Delegate err = %v, want ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 0 {
		t.Fatalf("downgraded Delegate called Verify %d times, want 0", n)
	}

	// Valid hybrid delegate key with forged signature calls Verify once and rejects.
	hybEph, _ := mldsaed448.GenerateKey()
	defer hybEph.Destroy()
	hybridRaw, err := hybEph.PublicKey().ExportRaw()
	if err != nil {
		t.Fatal(err)
	}
	forgedHybrid, _ := encodeDelegatePayload(pqc.SigIDMLDSA87Ed448, hybridRaw, make([]byte, s.Spec().SigSize))
	wireForged := craftRawAuthStream(t, rawStreamSpec{
		senderVK: aliceSK.VerifyKey().rawBytes, recipPK: bobSK.PublicKey(),
		aad: []byte("aad"), useDeleg: true, frameType: boxaead.FrameDelegate, inner: forgedHybrid,
	})
	verifyCalls.Store(0)
	sr2, err := bobSK.NewReaderFrom(bytes.NewReader(wireForged), aliceSK.VerifyKey(), []byte("aad"))
	if err != nil {
		t.Fatalf("NewReaderFrom forgedHybrid: %v", err)
	}
	if _, err := io.ReadAll(sr2); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("forged hybrid Delegate err = %v, want ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 1 {
		t.Fatalf("forged hybrid Delegate called Verify %d times, want 1", n)
	}
}

func TestStateMachineCoreAEADFirstDelegateRejection(t *testing.T) {
	st := initAuthStreamState(true)
	next, callV, ok := stepDelegateFrame(st, false, true)
	if callV || ok || !next.Closed {
		t.Fatalf("AEAD-false Delegate step = (%+v, %v, %v), want closed without verify", next, callV, ok)
	}
	if code := checkStreamEOF(initAuthStreamState(false), false); code != errCodeTruncated {
		t.Fatalf("unfinished stream EOF code = %d, want %d", code, errCodeTruncated)
	}
	done := authStreamState{FinalSeen: true}
	if code := checkStreamEOF(done, true); code != errCodeTrailing {
		t.Fatalf("trailing EOF code = %d, want %d", code, errCodeTrailing)
	}
	if code := checkStreamEOF(done, false); code != errCodeOK {
		t.Fatalf("clean EOF code = %d, want %d", code, errCodeOK)
	}
}
