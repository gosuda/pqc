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
	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/wire"
	"gosuda.org/pqc/sign/mldsa"
)

func countingSuite(t *testing.T, calls *atomic.Int64) Suite {
	t.Helper()
	baseSig := MLDSA65Ed25519Signer()
	sig := baseSig
	sig.Verify = func(pk crypto.PublicKey, msg, s []byte, opts *pqc.SignOptions) error {
		calls.Add(1)
		return baseSig.Verify(pk, msg, s, opts)
	}
	s, err := NewValidatedSuite(pqc.SuiteAuthBoxMLDSA65Ed25519XWing, hpke.XWing(), sig)
	if err != nil {
		t.Fatalf("NewValidatedSuite: %v", err)
	}
	return s
}

// TestSurreptitiousForwardingReEncryption proves that even if Bob legitimately decrypts
// Alice's message to recover (sig_Alice, plaintext) and re-encrypts that exact inner payload
// inside a valid AEAD packet addressed to Charlie, Charlie's AEAD succeeds, Verify is called
// once, and Verify rejects because recip_id(Bob) != recip_id(Charlie).
func TestSurreptitiousForwardingReEncryption(t *testing.T) {
	var verifyCalls atomic.Int64
	s := countingSuite(t, &verifyCalls)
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
	spec := s.Spec()
	headerLen := wire.FixedHeaderSize + spec.EncOrSaltSize
	var fh [wire.FixedHeaderSize]byte
	copy(fh[:], ctForBob[:wire.FixedHeaderSize])
	env := innerBoxEnv{fh: fh, senderID: aliceSK.VerifyKey().senderID, aad: aad}

	innerFromAlice, err := decryptInnerBox(bobSK, env, ctForBob[:headerLen], ctForBob[headerLen:])
	if err != nil {
		t.Fatalf("Bob decryptInnerBox: %v", err)
	}
	forwardedToCharlie, err := encryptInnerBox(charlieSK.PublicKey(), env, innerFromAlice)
	if err != nil {
		t.Fatalf("Bob re-encrypt to Charlie: %v", err)
	}
	verifyCalls.Store(0)
	if _, err := Open(aliceSK.VerifyKey(), charlieSK, forwardedToCharlie, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("surreptitious forwarding err = %v, want ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 1 {
		t.Fatalf("Verify calls = %d, want 1 (AEAD must pass and signature must reject)", n)
	}
}

// TestWhiteBoxKCISingleShot proves that an attacker who compromises Bob's KEM private key
// and crafts a valid HPKE+AEAD envelope with sender_id = Alice and a forged inner signature
// passes AEAD but fails at signature verification with uniform ErrOpenFailed.
func TestWhiteBoxKCISingleShot(t *testing.T) {
	var verifyCalls atomic.Int64
	s := countingSuite(t, &verifyCalls)
	aliceSK, _ := GenerateSigningKey(s)
	defer aliceSK.Destroy()
	bobSK, _ := GenerateRecipientKey(s)
	defer bobSK.Destroy()

	spec := s.Spec()
	fh := wire.EncodeFixedHeader(wire.FixedHeader{
		Version: pqc.WireVersion, Kind: pqc.KindAuthBox, SuiteID: spec.ID, Flags: spec.RequiredFlags,
	})
	forgedSig := make([]byte, spec.SigSize)
	forgedSig[0] = 0xDE
	inner, err := packSigPayload(forgedSig, []byte("forged by KCI attacker"))
	if err != nil {
		t.Fatalf("packSigPayload: %v", err)
	}
	aad := []byte("kci-aad")
	env := innerBoxEnv{fh: fh, senderID: aliceSK.VerifyKey().senderID, aad: aad}
	forgedCT, err := encryptInnerBox(bobSK.PublicKey(), env, inner)
	if err != nil {
		t.Fatalf("encryptInnerBox: %v", err)
	}
	verifyCalls.Store(0)
	if _, err := Open(aliceSK.VerifyKey(), bobSK, forgedCT, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("white-box KCI err = %v, want ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 1 {
		t.Fatalf("white-box KCI Verify calls = %d, want 1", n)
	}
}

type streamAttackEnv struct {
	verifyCalls *atomic.Int64
	alice       *SigningKey
	bob         *RecipientPrivateKey
	charlie     *RecipientPrivateKey
	aad         []byte
}

type rawStreamSpec struct {
	senderID  [64]byte
	recipPK   *RecipientPublicKey
	aad       []byte
	useDeleg  bool
	frameType uint8
	inner     []byte
}

// TestAuthStreamSurreptitiousForwardingAndKCI tests white-box KCI (forged Delegate & forged Data)
// and white-box Surreptitious Forwarding re-encryption on authstream.
func TestAuthStreamSurreptitiousForwardingAndKCI(t *testing.T) {
	var verifyCalls atomic.Int64
	s := countingSuite(t, &verifyCalls)
	aliceSK, _ := GenerateSigningKey(s)
	defer aliceSK.Destroy()
	bobSK, _ := GenerateRecipientKey(s)
	defer bobSK.Destroy()
	charlieSK, _ := GenerateRecipientKey(s)
	defer charlieSK.Destroy()

	env := streamAttackEnv{
		verifyCalls: &verifyCalls,
		alice:       aliceSK,
		bob:         bobSK,
		charlie:     charlieSK,
		aad:         []byte("stream-attack-aad"),
	}
	verifyStreamSurreptitiousForwarding(t, env)
	verifyStreamKCI(t, env)
	verifyStreamAEADFirstZeroVerify(t, env)
}

func verifyStreamSurreptitiousForwarding(t *testing.T, env streamAttackEnv) {
	t.Helper()
	var bobWire bytes.Buffer
	opts := &StreamOptions{ChunkSize: 65536}
	sw, err := opts.NewWriter(&bobWire, env.alice, env.bob.PublicKey(), env.aad)
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	_, _ = sw.Write([]byte("secret stream for bob"))
	_ = sw.Close()

	// Bob decrypts the raw FrameFinal inner payload (len(sig) || sig || pt) without modifying it.
	rawBob := bobWire.Bytes()
	spec := env.bob.suite.spec
	hdrLen := wire.FixedHeaderSize + spec.EncOrSaltSize + 4
	var fhBob [wire.FixedHeaderSize]byte
	copy(fhBob[:], rawBob[:wire.FixedHeaderSize])
	infoBob := buildAuthHPKEInfo(fhBob, env.alice.VerifyKey().senderID, env.bob.pub.recipID)
	bobKey, err := env.bob.deriveExportKey(rawBob[wire.FixedHeaderSize:hdrLen-4], infoBob, domAuthStreamExpKey)
	if err != nil {
		t.Fatalf("bob deriveExportKey: %v", err)
	}
	bobSt, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID: spec.AEAD, StreamHeader: rawBob[:hdrLen], StreamKey: bobKey,
		UserAAD: env.aad, MaxFramePayload: maxAuthFramePayload(spec, 65536, false),
	})
	if err != nil {
		t.Fatalf("bob InitStreamState: %v", err)
	}
	defer bobSt.Destroy()
	ft, innerFromAlice, err := bobSt.ReadFrame(bytes.NewReader(rawBob[hdrLen:]), false)
	if err != nil || ft != boxaead.FrameFinal {
		t.Fatalf("bob ReadFrame = (%d, %v)", ft, err)
	}

	// Bob re-encrypts Alice's exact inner chunk payload into a valid authstream addressed to Charlie.
	fwdWire := craftRawAuthStream(t, rawStreamSpec{
		senderID: env.alice.VerifyKey().senderID, recipPK: env.charlie.PublicKey(),
		aad: env.aad, frameType: boxaead.FrameFinal, inner: innerFromAlice,
	})
	env.verifyCalls.Store(0)
	sr, err := NewStreamReader(bytes.NewReader(fwdWire), env.alice.VerifyKey(), env.charlie, env.aad)
	if err != nil {
		t.Fatalf("Charlie NewStreamReader: %v", err)
	}
	if _, err := io.ReadAll(sr); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("authstream surreptitious forwarding err = %v, want ErrOpenFailed", err)
	}
	if n := env.verifyCalls.Load(); n != 1 {
		t.Fatalf("authstream forwarding Verify calls = %d, want 1", n)
	}
}

func verifyStreamKCI(t *testing.T, env streamAttackEnv) {
	t.Helper()
	spec := env.bob.suite.spec
	forgedInner, _ := packSigPayload(make([]byte, spec.SigSize), []byte("kci-chunk"))
	kciDirect := craftRawAuthStream(t, rawStreamSpec{
		senderID: env.alice.VerifyKey().senderID, recipPK: env.bob.PublicKey(),
		aad: env.aad, frameType: boxaead.FrameFinal, inner: forgedInner,
	})
	env.verifyCalls.Store(0)
	sr1, err := NewStreamReader(bytes.NewReader(kciDirect), env.alice.VerifyKey(), env.bob, env.aad)
	if err != nil {
		t.Fatalf("KCI direct NewStreamReader: %v", err)
	}
	if _, err := io.ReadAll(sr1); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("KCI direct stream err = %v, want ErrOpenFailed", err)
	}
	if n := env.verifyCalls.Load(); n != 1 {
		t.Fatalf("KCI direct Verify calls = %d, want 1", n)
	}

	ephSK, _ := mldsa.GenerateKey(mldsa.MLDSA65())
	defer ephSK.Destroy()
	forgedDeleg, _ := encodeDelegatePayload(pqc.SigIDMLDSA65, ephSK.PublicKey().Bytes(), make([]byte, spec.SigSize))
	kciDeleg := craftRawAuthStream(t, rawStreamSpec{
		senderID: env.alice.VerifyKey().senderID, recipPK: env.bob.PublicKey(),
		aad: env.aad, useDeleg: true, frameType: boxaead.FrameDelegate, inner: forgedDeleg,
	})
	env.verifyCalls.Store(0)
	sr2, err := NewStreamReader(bytes.NewReader(kciDeleg), env.alice.VerifyKey(), env.bob, env.aad)
	if err != nil {
		t.Fatalf("KCI delegate NewStreamReader: %v", err)
	}
	if _, err := io.ReadAll(sr2); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("KCI delegate stream err = %v, want ErrOpenFailed", err)
	}
	if n := env.verifyCalls.Load(); n != 1 {
		t.Fatalf("KCI delegate Verify calls = %d, want 1", n)
	}
}

func verifyStreamAEADFirstZeroVerify(t *testing.T, env streamAttackEnv) {
	t.Helper()
	var wireBuf bytes.Buffer
	opts := &StreamOptions{ChunkSize: 65536, EphemeralDelegate: true}
	sw, _ := opts.NewWriter(&wireBuf, env.alice, env.bob.PublicKey(), env.aad)
	_, _ = sw.Write([]byte("aead-first-stream"))
	_ = sw.Close()

	badTag := append([]byte(nil), wireBuf.Bytes()...)
	spec := env.bob.suite.spec
	hdrLen := wire.FixedHeaderSize + spec.EncOrSaltSize + 4
	ptLen0 := int(binary.BigEndian.Uint32(badTag[hdrLen : hdrLen+4]))
	badTag[hdrLen+5+ptLen0] ^= 0xFF
	env.verifyCalls.Store(0)
	sr, err := NewStreamReader(bytes.NewReader(badTag), env.alice.VerifyKey(), env.bob, env.aad)
	if err != nil {
		t.Fatalf("NewStreamReader badTag: %v", err)
	}
	if _, err := io.ReadAll(sr); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("bad AEAD tag stream err = %v, want ErrOpenFailed", err)
	}
	if n := env.verifyCalls.Load(); n != 0 {
		t.Fatalf("authstream AEAD-first violated: Verify called %d times (want 0)", n)
	}

	ephSK, _ := mldsa.GenerateKey(mldsa.MLDSA65())
	defer ephSK.Destroy()
	delegPayload, _ := encodeDelegatePayload(pqc.SigIDMLDSA65, ephSK.PublicKey().Bytes(), make([]byte, spec.SigSize))
	unexpectedDeleg := craftRawAuthStream(t, rawStreamSpec{
		senderID: env.alice.VerifyKey().senderID, recipPK: env.bob.PublicKey(),
		aad: env.aad, frameType: boxaead.FrameDelegate, inner: delegPayload,
	})
	env.verifyCalls.Store(0)
	sr2, err := NewStreamReader(bytes.NewReader(unexpectedDeleg), env.alice.VerifyKey(), env.bob, env.aad)
	if err != nil {
		t.Fatalf("NewStreamReader unexpectedDeleg: %v", err)
	}
	if _, err := io.ReadAll(sr2); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("unexpected Delegate err = %v, want ErrOpenFailed", err)
	}
	if n := env.verifyCalls.Load(); n != 0 {
		t.Fatalf("unexpected Delegate called Verify %d times (want 0)", n)
	}
}

func craftRawAuthStream(t *testing.T, rs rawStreamSpec) []byte {
	t.Helper()
	cfg := streamInitOpts{aad: rs.aad, chunkSize: 65536, useDeleg: rs.useDeleg}
	hdr, streamKey, err := buildAuthStreamHeader(rs.senderID, rs.recipPK, cfg)
	if err != nil {
		t.Fatalf("buildAuthStreamHeader: %v", err)
	}
	spec := rs.recipPK.suite.spec
	st, err := boxaead.InitStreamState(boxaead.StreamConfig{
		AEADID: spec.AEAD, StreamHeader: hdr, StreamKey: streamKey,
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

func TestStateMachineCoreAEADFirstDelegateRejection(t *testing.T) {
	st := initAuthStreamState(true)
	next, callV, ok := stepDelegateFrame(st, false, true)
	if callV || ok || !next.Closed {
		t.Fatalf("AEAD-false Delegate step = (%+v, %v, %v), want closed without verify", next, callV, ok)
	}
	if code := checkStreamEOF(initAuthStreamState(false), false); code != errCodeTruncated {
		t.Fatalf("unfinished stream EOF code = %d, want %d", code, errCodeTruncated)
	}
	done := AuthStreamState{FinalSeen: true}
	if code := checkStreamEOF(done, true); code != errCodeTrailing {
		t.Fatalf("trailing EOF code = %d, want %d", code, errCodeTrailing)
	}
	if code := checkStreamEOF(done, false); code != errCodeOK {
		t.Fatalf("clean EOF code = %d, want %d", code, errCodeOK)
	}
}
