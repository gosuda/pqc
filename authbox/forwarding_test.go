package authbox

import (
	"bytes"
	"crypto"
	"encoding/binary"
	"errors"
	"io"
	"sync/atomic"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/sign/hybrid/mldsaed448"
	"gosuda.org/pqc/sign/mldsa"
)

func countingSuite(t *testing.T, calls *atomic.Int64, forceFail *atomic.Bool) Suite {
	t.Helper()
	baseSig := mldsa87Ed448Signer()
	sig := baseSig
	sig.verify = func(pk crypto.PublicKey, msg, s []byte, opts *pqc.SignOptions) error {
		calls.Add(1)
		if forceFail != nil && forceFail.Load() {
			return pqc.ErrInvalidSignature
		}
		return baseSig.verify(pk, msg, s, opts)
	}
	spec, _ := pqc.LookupSuiteSpec(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024)
	s, err := newCascadedSuiteWithSigner(cascadedSuiteArgs{
		spec:      spec,
		sd:        sig,
		classical: spec.ClassicalKEM,
		aead:      spec.AEAD,
		stages:    []pqc.StageKEM{mlkem1024Stage()},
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
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion, Kind: pqc.KindAuthBox, SuiteID: spec.ID, Flags: spec.RequiredFlags,
	})
	sr, err := cascade.SealHeader(recipPK.raw, cascade.HeaderParams{
		Header9: fh[:], UserAAD: req.aad, SenderVK: req.senderVK,
	})
	if err != nil {
		t.Fatalf("SealHeader: %v", err)
	}
	defer sr.Destroy()
	out := make([]byte, wire.FixedHeaderSize+len(sr.Enc))
	copy(out[:wire.FixedHeaderSize], fh[:])
	copy(out[wire.FixedHeaderSize:], sr.Enc)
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
	headerLen := wire.FixedHeaderSize + spec.EncOrSaltSize
	recipSK.mu.RLock()
	or, err := cascade.OpenHeader(recipSK.raw, req.payload[wire.FixedHeaderSize:headerLen], cascade.HeaderParams{
		Header9: req.payload[:wire.FixedHeaderSize], UserAAD: req.aad, SenderVK: req.senderVK,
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
// Verify is called ZERO times, and when Verify fails, Open returns uniform ErrOpenFailed.
func TestAEADFirstZeroVerifyCallsAndUniformErrors(t *testing.T) {
	var verifyCalls atomic.Int64
	var forceVerifyFail atomic.Bool
	s := countingSuite(t, &verifyCalls, &forceVerifyFail)
	aliceSK, _ := GenerateSigningKey(s)
	defer aliceSK.Destroy()
	bobSK, _ := GenerateRecipientKey(s)
	defer bobSK.Destroy()

	ct, err := Seal(aliceSK, bobSK.PublicKey(), []byte("sensitive"), []byte("aad"))
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	badCT := append([]byte(nil), ct...)
	badCT[len(badCT)-1] ^= 0x01
	verifyCalls.Store(0)
	if _, err := Open(aliceSK.VerifyKey(), bobSK, badCT, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered AEAD err = %v, want ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 0 {
		t.Fatalf("AEAD-first violated: Verify called %d times on AEAD failure (want 0)", n)
	}

	forceVerifyFail.Store(true)
	verifyCalls.Store(0)
	if _, err := Open(aliceSK.VerifyKey(), bobSK, ct, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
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
	aliceSK, _ := GenerateSigningKey(s)
	defer aliceSK.Destroy()
	bobSK, _ := GenerateRecipientKey(s)
	defer bobSK.Destroy()
	charlieSK, _ := GenerateRecipientKey(s)
	defer charlieSK.Destroy()

	aad := []byte("contract-terms")
	ctForBob, err := Seal(aliceSK, bobSK.PublicKey(), []byte("pay bob $100"), aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	innerFromAlice := decryptInnerForTest(t, bobSK, innerTestReq{
		senderVK: aliceSK.VerifyKey().rawBytes, aad: aad, payload: ctForBob,
	})
	forwardedToCharlie := encryptInnerForTest(t, charlieSK.PublicKey(), innerTestReq{
		senderVK: aliceSK.VerifyKey().rawBytes, aad: aad, payload: innerFromAlice,
	})

	verifyCalls.Store(0)
	if _, err := Open(aliceSK.VerifyKey(), charlieSK, forwardedToCharlie, aad); !errors.Is(err, pqc.ErrOpenFailed) {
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
	aliceSK, _ := GenerateSigningKey(s)
	defer aliceSK.Destroy()
	bobSK, _ := GenerateRecipientKey(s)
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
	if _, err := Open(aliceSK.VerifyKey(), bobSK, forgedCT, aad); !errors.Is(err, pqc.ErrOpenFailed) {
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
	flags := spec.RequiredFlags
	if rs.useDeleg {
		flags |= pqc.FlagEphemeralDelegate
	}
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion, Kind: pqc.KindAuthStream, SuiteID: spec.ID, Flags: flags,
	})
	var csBuf [4]byte
	binary.BigEndian.PutUint32(csBuf[:], 65536)
	sr, err := cascade.SealHeader(rs.recipPK.raw, cascade.HeaderParams{
		Header9: fh[:], UserAAD: rs.aad, ChunkSize: csBuf[:], SenderVK: rs.senderVK,
	})
	if err != nil {
		t.Fatalf("SealHeader: %v", err)
	}
	rootKey, noncePrefix := sr.State.DeriveStreamRoot()
	sr.Destroy()
	var streamKey [48]byte
	copy(streamKey[:32], rootKey[:])
	copy(streamKey[32:], noncePrefix[:])

	hdr := make([]byte, wire.FixedHeaderSize+len(sr.Enc)+4)
	copy(hdr[:wire.FixedHeaderSize], fh[:])
	copy(hdr[wire.FixedHeaderSize:wire.FixedHeaderSize+len(sr.Enc)], sr.Enc)
	copy(hdr[wire.FixedHeaderSize+len(sr.Enc):], csBuf[:])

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
	aliceSK, _ := GenerateSigningKey(s)
	defer aliceSK.Destroy()
	bobSK, _ := GenerateRecipientKey(s)
	defer bobSK.Destroy()

	pureEph, _ := mldsa.GenerateKey(mldsa.MLDSA87())
	defer pureEph.Destroy()
	downgraded, _ := encodeDelegatePayload(pqc.SigIDMLDSA87, pureEph.PublicKey().Bytes(), make([]byte, s.Spec().SigSize))
	wireDowngraded := craftRawAuthStream(t, rawStreamSpec{
		senderVK: aliceSK.VerifyKey().rawBytes, recipPK: bobSK.PublicKey(),
		aad: []byte("aad"), useDeleg: true, frameType: boxaead.FrameDelegate, inner: downgraded,
	})
	verifyCalls.Store(0)
	sr, err := NewStreamReader(bytes.NewReader(wireDowngraded), aliceSK.VerifyKey(), bobSK, []byte("aad"))
	if err != nil {
		t.Fatalf("NewStreamReader: %v", err)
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
	forgedHybrid, _ := encodeDelegatePayload(pqc.SigIDMLDSA87Ed448, hybEph.PublicKey().Bytes(), make([]byte, s.Spec().SigSize))
	wireForged := craftRawAuthStream(t, rawStreamSpec{
		senderVK: aliceSK.VerifyKey().rawBytes, recipPK: bobSK.PublicKey(),
		aad: []byte("aad"), useDeleg: true, frameType: boxaead.FrameDelegate, inner: forgedHybrid,
	})
	verifyCalls.Store(0)
	sr2, err := NewStreamReader(bytes.NewReader(wireForged), aliceSK.VerifyKey(), bobSK, []byte("aad"))
	if err != nil {
		t.Fatalf("NewStreamReader forgedHybrid: %v", err)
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
