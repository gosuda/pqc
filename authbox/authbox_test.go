package authbox_test

import (
	"bytes"
	"crypto"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"sync/atomic"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/hpke"
	"gosuda.org/pqc/sealbox"
)

func ExampleSeal() {
	suite := authbox.SuiteMLDSA65Ed25519XWing()
	aliceSK, err := authbox.GenerateSigningKey(suite)
	if err != nil {
		panic(err)
	}
	defer aliceSK.Destroy()
	bobSK, err := authbox.GenerateRecipientKey(suite)
	if err != nil {
		panic(err)
	}
	defer bobSK.Destroy()

	ct, err := authbox.Seal(aliceSK, bobSK.PublicKey(), []byte("authenticated secret"), []byte("aad"))
	if err != nil {
		panic(err)
	}
	pt, err := authbox.Open(aliceSK.VerifyKey(), bobSK, ct, []byte("aad"))
	if err != nil {
		panic(err)
	}
	fmt.Printf("%s\n", pt)
	// Output:
	// authenticated secret
}

type authActors struct {
	suite   authbox.Suite
	alice   *authbox.SigningKey
	eve     *authbox.SigningKey
	bob     *authbox.RecipientPrivateKey
	charlie *authbox.RecipientPrivateKey
}

func TestTier1SuitesRoundTripKeySeparationAndAttacks(t *testing.T) {
	for _, s := range []authbox.Suite{authbox.SuiteMLDSA65Ed25519XWing(), authbox.SuiteMLDSA87Ed448MLKEM1024()} {
		t.Run(s.Name(), func(t *testing.T) {
			verifyAuthBoxSuite(t, s)
		})
	}
}

func verifyAuthBoxSuite(t *testing.T, s authbox.Suite) {
	t.Helper()
	a := genAuthBoxActors(t, s)
	vk2, sk2 := roundTripAuthSigningKeys(t, s, a.alice)
	defer sk2.Destroy()
	rpk2, rsk2 := roundTripAuthRecipientKeys(t, s, a.bob)
	defer rsk2.Destroy()

	msg := []byte("inside-bound signcrypted payload")
	aad := []byte("header-context")
	ct, err := authbox.Seal(sk2, rpk2, msg, aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	pt, err := authbox.Open(vk2, rsk2, ct, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("Open: %v", err)
	}
	verifyAuthBoxAttacks(t, a, ct, aad)
}

func genAuthBoxActors(t *testing.T, s authbox.Suite) authActors {
	t.Helper()
	var a authActors
	a.suite = s
	var err error
	if a.alice, err = authbox.GenerateSigningKey(s); err != nil {
		t.Fatalf("GenerateSigningKey alice: %v", err)
	}
	t.Cleanup(a.alice.Destroy)
	if a.eve, err = authbox.GenerateSigningKey(s); err != nil {
		t.Fatalf("GenerateSigningKey eve: %v", err)
	}
	t.Cleanup(a.eve.Destroy)
	if a.bob, err = authbox.GenerateRecipientKey(s); err != nil {
		t.Fatalf("GenerateRecipientKey bob: %v", err)
	}
	t.Cleanup(a.bob.Destroy)
	if a.charlie, err = authbox.GenerateRecipientKey(s); err != nil {
		t.Fatalf("GenerateRecipientKey charlie: %v", err)
	}
	t.Cleanup(a.charlie.Destroy)
	return a
}

func roundTripAuthSigningKeys(t *testing.T, s authbox.Suite, alice *authbox.SigningKey) (*authbox.VerifyKey, *authbox.SigningKey) {
	t.Helper()
	vkBin, err := alice.VerifyKey().MarshalBinary()
	if err != nil {
		t.Fatalf("vk MarshalBinary: %v", err)
	}
	skBin, err := alice.MarshalBinary()
	if err != nil {
		t.Fatalf("sk MarshalBinary: %v", err)
	}
	vk2, err := s.UnmarshalVerifyKey(vkBin)
	if err != nil || !vk2.Equal(alice.VerifyKey()) {
		t.Fatalf("UnmarshalVerifyKey: %v", err)
	}
	sk2, err := s.UnmarshalSigningKey(skBin)
	if err != nil || !sk2.Equal(alice) {
		t.Fatalf("UnmarshalSigningKey: %v", err)
	}
	return vk2, sk2
}

func roundTripAuthRecipientKeys(t *testing.T, s authbox.Suite, bob *authbox.RecipientPrivateKey) (*authbox.RecipientPublicKey, *authbox.RecipientPrivateKey) {
	t.Helper()
	rpkBin, err := bob.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("rpk MarshalBinary: %v", err)
	}
	rskBin, err := bob.MarshalBinary()
	if err != nil {
		t.Fatalf("rsk MarshalBinary: %v", err)
	}
	if _, err := s.UnmarshalVerifyKey(rpkBin); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("recip PK accepted as VerifyKey: %v", err)
	}
	if _, err := sealbox.SuiteXWingAEGIS256().UnmarshalPublicKey(rpkBin); err == nil {
		t.Fatalf("authbox RecipientPublicKey accepted by sealbox")
	}
	rpk2, err := s.UnmarshalRecipientPublicKey(rpkBin)
	if err != nil || !rpk2.Equal(bob.PublicKey()) {
		t.Fatalf("UnmarshalRecipientPublicKey: %v", err)
	}
	rsk2, err := s.UnmarshalRecipientPrivateKey(rskBin)
	if err != nil || !rsk2.Equal(bob) {
		t.Fatalf("UnmarshalRecipientPrivateKey: %v", err)
	}
	return rpk2, rsk2
}

func verifyAuthBoxAttacks(t *testing.T, a authActors, ct, aad []byte) {
	t.Helper()
	if _, err := authbox.Open(a.eve.VerifyKey(), a.bob, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("UKS wrong senderVK err = %v, want ErrOpenFailed", err)
	}
	if _, err := authbox.Open(a.alice.VerifyKey(), a.charlie, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong recipient err = %v, want ErrOpenFailed", err)
	}
	forgedCT, err := authbox.Seal(a.eve, a.bob.PublicKey(), []byte("forged"), aad)
	if err != nil {
		t.Fatalf("eve Seal: %v", err)
	}
	if _, err := authbox.Open(a.alice.VerifyKey(), a.bob, forgedCT, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("KCI forgery err = %v, want ErrOpenFailed", err)
	}
	verifyAuthHeaderDowngrades(t, a, ct, aad)
}

func verifyAuthHeaderDowngrades(t *testing.T, a authActors, ct, aad []byte) {
	t.Helper()
	badSuite := append([]byte(nil), ct...)
	badSuite[7] ^= 0x01
	if _, err := authbox.Open(a.alice.VerifyKey(), a.bob, badSuite, aad); err == nil {
		t.Fatalf("tampered SuiteID unexpectedly opened")
	}
	badVer := append([]byte(nil), ct...)
	badVer[4] = 0x02
	if _, err := authbox.Open(a.alice.VerifyKey(), a.bob, badVer, aad); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("tampered Version err = %v, want ErrUnsupportedSuite", err)
	}
	badFlags := append([]byte(nil), ct...)
	badFlags[8] = byte(pqc.FlagEphemeralDelegate)
	if _, err := authbox.Open(a.alice.VerifyKey(), a.bob, badFlags, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("single-shot EphemeralDelegate flag err = %v, want ErrOpenFailed", err)
	}
}

// TestAEADFirstZeroVerifyCallsAndUniformErrors proves that when AEAD fails,
// Verify is called ZERO times, and when Verify fails, Open returns uniform ErrOpenFailed.
func TestAEADFirstZeroVerifyCallsAndUniformErrors(t *testing.T) {
	var verifyCalls atomic.Int64
	var forceVerifyFail atomic.Bool
	baseSig := authbox.MLDSA65Ed25519Signer()
	countingSig := baseSig
	countingSig.Verify = func(pk crypto.PublicKey, msg, sig []byte, opts *pqc.SignOptions) error {
		verifyCalls.Add(1)
		if forceVerifyFail.Load() {
			return pqc.ErrInvalidSignature
		}
		return baseSig.Verify(pk, msg, sig, opts)
	}

	s, err := authbox.NewValidatedSuite(pqc.SuiteAuthBoxMLDSA65Ed25519XWing, hpke.XWing(), countingSig)
	if err != nil {
		t.Fatalf("NewValidatedSuite: %v", err)
	}
	aliceSK, err := authbox.GenerateSigningKey(s)
	if err != nil {
		t.Fatalf("GenerateSigningKey: %v", err)
	}
	defer aliceSK.Destroy()
	bobSK, err := authbox.GenerateRecipientKey(s)
	if err != nil {
		t.Fatalf("GenerateRecipientKey: %v", err)
	}
	defer bobSK.Destroy()

	ct, err := authbox.Seal(aliceSK, bobSK.PublicKey(), []byte("sensitive"), []byte("aad"))
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	badCT := append([]byte(nil), ct...)
	badCT[len(badCT)-1] ^= 0x01
	verifyCalls.Store(0)
	if _, err := authbox.Open(aliceSK.VerifyKey(), bobSK, badCT, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered AEAD err = %v, want ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 0 {
		t.Fatalf("AEAD-first violated: Verify called %d times on AEAD failure (want 0)", n)
	}

	forceVerifyFail.Store(true)
	verifyCalls.Store(0)
	if _, err := authbox.Open(aliceSK.VerifyKey(), bobSK, ct, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("sig failure err = %v, want uniform ErrOpenFailed", err)
	}
	if n := verifyCalls.Load(); n != 1 {
		t.Fatalf("expected 1 Verify call on valid AEAD, got %d", n)
	}
}

func TestAuthStreamModesAndAttacks(t *testing.T) {
	cases := []struct {
		name  string
		suite authbox.Suite
		deleg bool
	}{
		{"L3_direct", authbox.SuiteMLDSA65Ed25519XWing(), false},
		{"L3_ephemeral_delegate", authbox.SuiteMLDSA65Ed25519XWing(), true},
		{"L5_ephemeral_delegate", authbox.SuiteMLDSA87Ed448MLKEM1024(), true},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			verifyAuthStreamMode(t, tc.suite, tc.deleg)
		})
	}
}

type authStreamCase struct {
	suite authbox.Suite
	vk    *authbox.VerifyKey
	bob   *authbox.RecipientPrivateKey
	deleg bool
}

func verifyAuthStreamMode(t *testing.T, s authbox.Suite, deleg bool) {
	t.Helper()
	aliceSK, err := authbox.GenerateSigningKey(s)
	if err != nil {
		t.Fatalf("GenerateSigningKey: %v", err)
	}
	defer aliceSK.Destroy()
	bobSK, err := authbox.GenerateRecipientKey(s)
	if err != nil {
		t.Fatalf("GenerateRecipientKey: %v", err)
	}
	defer bobSK.Destroy()

	verifyEmptyAuthStream(t, aliceSK, bobSK, deleg)
	raw, want := writeMultiChunkAuthStream(t, aliceSK, bobSK.PublicKey(), deleg)

	sr, err := authbox.NewStreamReader(bytes.NewReader(raw), aliceSK.VerifyKey(), bobSK, []byte("stream-aad"))
	if err != nil {
		t.Fatalf("NewStreamReader: %v", err)
	}
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, want) {
		t.Fatalf("authstream ReadAll mismatch: %v", err)
	}
	verifyAuthStreamFrameAttacks(t, authStreamCase{suite: s, vk: aliceSK.VerifyKey(), bob: bobSK, deleg: deleg}, raw)
}

func verifyEmptyAuthStream(t *testing.T, alice *authbox.SigningKey, bob *authbox.RecipientPrivateKey, deleg bool) {
	t.Helper()
	var emptyBuf bytes.Buffer
	opts := &authbox.StreamOptions{ChunkSize: 65536, EphemeralDelegate: deleg}
	ew, err := opts.NewWriter(&emptyBuf, alice, bob.PublicKey(), []byte("empty"))
	if err != nil {
		t.Fatalf("empty NewWriter: %v", err)
	}
	if err := ew.Close(); err != nil {
		t.Fatalf("empty Close: %v", err)
	}
	er, err := authbox.NewStreamReader(bytes.NewReader(emptyBuf.Bytes()), alice.VerifyKey(), bob, []byte("empty"))
	if err != nil {
		t.Fatalf("empty NewStreamReader: %v", err)
	}
	emptyOut, err := io.ReadAll(er)
	if err != nil || len(emptyOut) != 0 {
		t.Fatalf("empty authstream ReadAll = (%d, %v)", len(emptyOut), err)
	}
}

func writeMultiChunkAuthStream(t *testing.T, alice *authbox.SigningKey, bobPK *authbox.RecipientPublicKey, deleg bool) (raw, want []byte) {
	t.Helper()
	var wireBuf bytes.Buffer
	opts := &authbox.StreamOptions{ChunkSize: 65536, EphemeralDelegate: deleg}
	sw, err := opts.NewWriter(&wireBuf, alice, bobPK, []byte("stream-aad"))
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	p1 := bytes.Repeat([]byte("M"), 65536)
	p2 := bytes.Repeat([]byte("N"), 65536)
	p3 := bytes.Repeat([]byte("P"), 1234)
	if _, err := sw.Write(p1); err != nil {
		t.Fatalf("Write p1: %v", err)
	}
	if err := sw.Rekey(); err != nil {
		t.Fatalf("Rekey: %v", err)
	}
	if _, err := sw.Write(p2); err != nil {
		t.Fatalf("Write p2: %v", err)
	}
	if _, err := sw.Write(p3); err != nil {
		t.Fatalf("Write p3: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	return wireBuf.Bytes(), joinBytes(p1, p2, p3)
}

func verifyAuthStreamFrameAttacks(t *testing.T, tc authStreamCase, raw []byte) {
	t.Helper()
	spec := tc.suite.Spec()
	hdrLen := 9 + spec.EncOrSaltSize + 4
	frames := splitAuthFrames(t, raw[hdrLen:], spec.TagSize)

	if err := readAuthStream(joinBytes(raw[:hdrLen], frames[0]), tc.vk, tc.bob, []byte("stream-aad")); !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("truncated authstream err = %v, want ErrTruncatedStream", err)
	}
	if err := readAuthStream(append(append([]byte(nil), raw...), 0xFF), tc.vk, tc.bob, []byte("stream-aad")); !errors.Is(err, pqc.ErrTrailingData) {
		t.Fatalf("trailing authstream err = %v, want ErrTrailingData", err)
	}
	if tc.deleg {
		verifyAuthStreamDelegAttacks(t, tc, raw, frames)
		return
	}
	verifyAuthStreamDirectAttacks(t, tc, raw[:hdrLen], frames)
}

func verifyAuthStreamDelegAttacks(t *testing.T, tc authStreamCase, raw []byte, frames [][]byte) {
	t.Helper()
	hdrLen := 9 + tc.suite.Spec().EncOrSaltSize + 4
	hdr := raw[:hdrLen]
	strippedFlag := append([]byte(nil), raw...)
	strippedFlag[8] &^= byte(pqc.FlagEphemeralDelegate)
	cases := []struct {
		name string
		wire []byte
	}{
		{"replayed Delegate", joinBytes(hdr, frames[0], frames[0], frames[1], frames[2], frames[3], frames[4])},
		{"stripped Delegate flag", strippedFlag},
		{"deleg reordered", joinBytes(hdr, frames[0], frames[3], frames[2], frames[1], frames[4])},
		{"deleg dropped", joinBytes(hdr, frames[0], frames[2], frames[3], frames[4])},
		{"deleg duplicated", joinBytes(hdr, frames[0], frames[1], frames[1], frames[2], frames[3], frames[4])},
	}
	for _, c := range cases {
		if err := readAuthStream(c.wire, tc.vk, tc.bob, []byte("stream-aad")); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("%s err = %v, want ErrOpenFailed", c.name, err)
		}
	}
}

func verifyAuthStreamDirectAttacks(t *testing.T, tc authStreamCase, hdr []byte, frames [][]byte) {
	t.Helper()
	cases := []struct {
		name string
		wire []byte
	}{
		{"reordered", joinBytes(hdr, frames[2], frames[1], frames[0], frames[3])},
		{"dropped", joinBytes(hdr, frames[1], frames[2], frames[3])},
		{"duplicated", joinBytes(hdr, frames[0], frames[0], frames[1], frames[2], frames[3])},
	}
	for _, c := range cases {
		if err := readAuthStream(c.wire, tc.vk, tc.bob, []byte("stream-aad")); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("%s authstream err = %v, want ErrOpenFailed", c.name, err)
		}
	}
}

func splitAuthFrames(t *testing.T, body []byte, tagSize int) [][]byte {
	t.Helper()
	var out [][]byte
	for len(body) > 0 {
		ptLen := int(binary.BigEndian.Uint32(body[0:4]))
		fLen := 5 + ptLen + tagSize
		out = append(out, body[:fLen])
		body = body[fLen:]
	}
	return out
}

func joinBytes(parts ...[]byte) []byte {
	var out []byte
	for _, p := range parts {
		out = append(out, p...)
	}
	return out
}

func readAuthStream(data []byte, vk *authbox.VerifyKey, sk *authbox.RecipientPrivateKey, aad []byte) error {
	sr, err := authbox.NewStreamReader(bytes.NewReader(data), vk, sk, aad)
	if err != nil {
		return err
	}
	_, err = io.ReadAll(sr)
	return err
}

type authFailAfterHeaderWriter struct {
	hdrBytes int
	written  int
	err      error
}

func (w *authFailAfterHeaderWriter) Write(p []byte) (int, error) {
	if w.written < w.hdrBytes {
		w.written += len(p)
		return len(p), nil
	}
	return 0, w.err
}

type authErrAfterHeaderReader struct {
	hdr []byte
	pos int
	err error
}

func (r *authErrAfterHeaderReader) Read(p []byte) (int, error) {
	if r.pos < len(r.hdr) {
		n := copy(p, r.hdr[r.pos:])
		r.pos += n
		return n, nil
	}
	return 0, r.err
}

func TestAuthStreamFailClosedLifecycleAndIOErrors(t *testing.T) {
	sL3 := authbox.SuiteMLDSA65Ed25519XWing()
	sL5 := authbox.SuiteMLDSA87Ed448MLKEM1024()
	alice3, _ := authbox.GenerateSigningKey(sL3)
	defer alice3.Destroy()
	bob3, _ := authbox.GenerateRecipientKey(sL3)
	defer bob3.Destroy()
	alice5, _ := authbox.GenerateSigningKey(sL5)
	defer alice5.Destroy()
	bob5, _ := authbox.GenerateRecipientKey(sL5)
	defer bob5.Destroy()

	verifyAuthStreamWriterPoison(t, sL3, alice3, bob3)
	verifyAuthStreamReaderLifecycle(t, [2]*authbox.SigningKey{alice3, alice5}, [2]*authbox.RecipientPrivateKey{bob3, bob5})
}

func verifyAuthStreamWriterPoison(t *testing.T, sL3 authbox.Suite, alice3 *authbox.SigningKey, bob3 *authbox.RecipientPrivateKey) {
	t.Helper()
	deadAlice, _ := authbox.GenerateSigningKey(sL3)
	deadAlice.Destroy()
	var deadBuf bytes.Buffer
	if _, err := authbox.NewStreamWriter(&deadBuf, deadAlice, bob3.PublicKey(), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed sender NewStreamWriter err = %v, want ErrKeyDestroyed", err)
	}
	if deadBuf.Len() != 0 {
		t.Fatalf("destroyed sender wrote %d header bytes (want 0)", deadBuf.Len())
	}

	ioErr := errors.New("write timeout")
	fw := &authFailAfterHeaderWriter{hdrBytes: 9 + sL3.Spec().EncOrSaltSize + 4, err: ioErr}
	sw, err := (&authbox.StreamOptions{ChunkSize: 65536}).NewWriter(fw, alice3, bob3.PublicKey(), nil)
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	_, _ = sw.Write([]byte("chunk-data"))
	if err := sw.Rekey(); !errors.Is(err, ioErr) {
		t.Fatalf("Rekey err = %v, want %v", err, ioErr)
	}
	if _, err := sw.Write([]byte("retry")); !errors.Is(err, ioErr) {
		t.Fatalf("poisoned Write err = %v, want %v", err, ioErr)
	}
	if err := sw.Close(); !errors.Is(err, ioErr) {
		t.Fatalf("poisoned Close err = %v, want %v", err, ioErr)
	}
}

func verifyAuthStreamReaderLifecycle(t *testing.T, alices [2]*authbox.SigningKey, bobs [2]*authbox.RecipientPrivateKey) {
	t.Helper()
	var validL3 bytes.Buffer
	swGood, _ := authbox.NewStreamWriter(&validL3, alices[0], bobs[0].PublicKey(), nil)
	_ = swGood.Close()
	if _, err := authbox.NewStreamReader(bytes.NewReader(validL3.Bytes()), alices[1].VerifyKey(), bobs[1], nil); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("cross-suite authstream err = %v, want ErrSuiteMismatch", err)
	}

	hdrLen := 9 + authbox.SuiteMLDSA65Ed25519XWing().Spec().EncOrSaltSize + 4
	readErr := errors.New("underlying pipe error")
	srErr, err := authbox.NewStreamReader(&authErrAfterHeaderReader{hdr: validL3.Bytes()[:hdrLen], err: readErr}, alices[0].VerifyKey(), bobs[0], nil)
	if err != nil {
		t.Fatalf("NewStreamReader errReader: %v", err)
	}
	if _, err := srErr.Read(make([]byte, 16)); !errors.Is(err, readErr) {
		t.Fatalf("underlying I/O err = %v, want %v", err, readErr)
	}

	sr, _ := authbox.NewStreamReader(bytes.NewReader(validL3.Bytes()), alices[0].VerifyKey(), bobs[0], nil)
	_ = sr.Close()
	_ = sr.Close()
	if _, err := sr.Read(make([]byte, 8)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Read after Close err = %v, want ErrInvalidInput", err)
	}
	var zeroVK authbox.VerifyKey
	if zeroVK.Equal(&zeroVK) {
		t.Fatalf("zero VerifyKey.Equal(self) = true, want false")
	}
	var zeroSW authbox.StreamWriter
	if _, err := zeroSW.Write([]byte("x")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamWriter err = %v, want ErrInvalidInput", err)
	}
	var zeroSR authbox.StreamReader
	if _, err := zeroSR.Read(make([]byte, 8)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamReader err = %v, want ErrInvalidInput", err)
	}
}
