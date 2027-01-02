package authbox_test

import (
	"bytes"
	"encoding"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"reflect"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/kem/sntrup"
	"gosuda.org/pqc/sealbox"
)

func ExampleSigningKey_SealTo() {
	aliceSK, err := authbox.GenerateSigningKey()
	if err != nil {
		panic(err)
	}
	defer aliceSK.Destroy()
	bobSK, err := authbox.GenerateRecipientKey()
	if err != nil {
		panic(err)
	}
	defer bobSK.Destroy()

	ct, err := aliceSK.SealTo(bobSK.PublicKey(), []byte("authenticated secret"), []byte("aad"))
	if err != nil {
		panic(err)
	}
	pt, err := bobSK.OpenFrom(aliceSK.VerifyKey(), ct, []byte("aad"))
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

func TestBaselineSuitesRoundTripKeySeparationAndAttacks(t *testing.T) {
	suites := []authbox.Suite{
		authbox.Default(),
		authbox.NIST(),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			verifyAuthBoxSuite(t, s)
		})
	}
	for _, s := range suites {
		got, err := authbox.SuiteByID(s.ID())
		if err != nil || got.ID() != s.ID() || got.Security() != s.Security() {
			t.Fatalf("SuiteByID(%#02x) = (%v, %v)", uint16(s.ID()), got, err)
		}
	}
}

func TestOptInMLDSAConstructor(t *testing.T) {
	if _, err := authbox.SuiteByID(pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SuiteByID(non-baseline) = %v, want ErrUnsupportedSuite", err)
	}
	if _, err := authbox.NewCascadedSuite(pqc.SuiteAuthBoxMLDSA87Ed448X448SNTRUP1277, sntrup.SNTRUP1277()); err != nil {
		t.Fatalf("NewCascadedSuite(0x43): %v", err)
	}
	if _, err := authbox.NewCascadedSuite(pqc.SuiteAuthBoxMLDSA87Ed448P521MLKEM1024, mlkem.MLKEM1024()); err != nil {
		t.Fatalf("NewCascadedSuite(0x46): %v", err)
	}
	if _, err := authbox.NewCascadedSuite(pqc.SuiteSealBoxX448MLKEM1024AEGIS256, mlkem.MLKEM1024()); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("NewCascadedSuite(sealbox) = %v, want ErrUnsupportedSuite", err)
	}
}

type authAppendPair struct {
	sk  *authbox.SigningKey
	vk  *authbox.VerifyKey
	rpk *authbox.RecipientPublicKey
	rsk *authbox.RecipientPrivateKey
}

func verifyAuthBoxSuite(t *testing.T, s authbox.Suite) {
	t.Helper()
	a := genAuthBoxActors(t, s)
	if a.alice.Security() != s.Security() || a.alice.VerifyKey().Security() != s.Security() ||
		a.bob.Security() != s.Security() || a.bob.PublicKey().Security() != s.Security() {
		t.Fatalf("Security mismatch across key types")
	}
	vk2, sk2 := roundTripAuthSigningKeys(t, s, a.alice)
	defer sk2.Destroy()
	rpk2, rsk2 := roundTripAuthRecipientKeys(t, s, a.bob)
	defer rsk2.Destroy()

	msg := []byte("inside-bound signcrypted payload")
	aad := []byte("header-context")
	ct, err := sk2.SealTo(rpk2, msg, aad)
	if err != nil {
		t.Fatalf("SealTo: %v", err)
	}
	if len(ct)-len(msg) != s.SealOverhead() {
		t.Fatalf("overhead = %d, want %d", len(ct)-len(msg), s.SealOverhead())
	}
	pt, err := rsk2.OpenFrom(vk2, ct, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("OpenFrom: %v", err)
	}
	verifyAuthBoxAppendAndAlias(t, authAppendPair{sk: sk2, vk: vk2, rpk: rpk2, rsk: rsk2}, msg, aad)
	verifyAuthBoxAttacks(t, a, ct, aad)
}

func verifyAuthBoxAppendAndAlias(t *testing.T, pair authAppendPair, msg, aad []byte) {
	t.Helper()
	ct, err := pair.sk.AppendSealTo([]byte("PRE:"), pair.rpk, msg, aad)
	if err != nil || !bytes.HasPrefix(ct, []byte("PRE:")) {
		t.Fatalf("AppendSealTo: %v", err)
	}
	pt, err := pair.rsk.AppendOpenFrom([]byte("OUT:"), pair.vk, ct[4:], aad)
	if err != nil || string(pt) != "OUT:"+string(msg) {
		t.Fatalf("AppendOpenFrom = (%q, %v)", pt, err)
	}
	buf := make([]byte, len(ct)+128)
	copy(buf, msg)
	if _, err := pair.sk.AppendSealTo(buf[:0], pair.rpk, buf[:len(msg)], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping AppendSealTo = %v, want ErrInvalidInput", err)
	}
	copy(buf, ct[4:])
	if _, err := pair.rsk.AppendOpenFrom(buf[:0], pair.vk, buf[:len(ct)-4], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping AppendOpenFrom = %v, want ErrInvalidInput", err)
	}
}

func genAuthBoxActors(t *testing.T, s authbox.Suite) authActors {
	t.Helper()
	var a authActors
	a.suite = s
	var err error
	if a.alice, err = s.GenerateSigningKey(); err != nil {
		t.Fatalf("GenerateSigningKey alice: %v", err)
	}
	t.Cleanup(a.alice.Destroy)
	if a.eve, err = s.GenerateSigningKey(); err != nil {
		t.Fatalf("GenerateSigningKey eve: %v", err)
	}
	t.Cleanup(a.eve.Destroy)
	if a.bob, err = s.GenerateRecipientKey(); err != nil {
		t.Fatalf("GenerateRecipientKey bob: %v", err)
	}
	t.Cleanup(a.bob.Destroy)
	if a.charlie, err = s.GenerateRecipientKey(); err != nil {
		t.Fatalf("GenerateRecipientKey charlie: %v", err)
	}
	t.Cleanup(a.charlie.Destroy)
	return a
}

func TestAuthPrivateKeysRequireExplicitExport(t *testing.T) {
	marshal := reflect.TypeFor[encoding.BinaryMarshaler]()
	appendBinary := reflect.TypeFor[encoding.BinaryAppender]()
	for _, keyType := range []reflect.Type{reflect.TypeFor[authbox.SigningKey](), reflect.TypeFor[authbox.RecipientPrivateKey]()} {
		for _, typ := range []reflect.Type{keyType, reflect.PointerTo(keyType)} {
			if typ.Implements(marshal) || typ.Implements(appendBinary) {
				t.Fatalf("%v allows implicit binary export of a private key", typ)
			}
		}
	}
}

func roundTripAuthSigningKeys(t *testing.T, s authbox.Suite, alice *authbox.SigningKey) (*authbox.VerifyKey, *authbox.SigningKey) {
	t.Helper()
	vkBin, err := alice.VerifyKey().MarshalBinary()
	if err != nil {
		t.Fatalf("vk MarshalBinary: %v", err)
	}
	skBin, err := alice.ExportBinary()
	if err != nil {
		t.Fatalf("sk ExportBinary: %v", err)
	}
	defer clear(skBin)
	if len(skBin) != 34 {
		t.Fatalf("v3 signing key len = %d, want 34", len(skBin))
	}
	vk2, err := s.ParseVerifyKey(vkBin)
	if err != nil || !vk2.Equal(alice.VerifyKey()) {
		t.Fatalf("ParseVerifyKey: %v", err)
	}
	sk2, err := s.ParseSigningKey(skBin)
	if err != nil || !sk2.Equal(alice) {
		t.Fatalf("ParseSigningKey: %v", err)
	}
	return vk2, sk2
}

func verifyRecipientKeyDomainSeparation(t *testing.T, s authbox.Suite, rpkBin, rskBin []byte) {
	t.Helper()
	if len(rskBin) != 34 {
		t.Fatalf("v3 recipient private key len = %d, want 34", len(rskBin))
	}
	if _, err := s.ParseVerifyKey(rpkBin); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("recip PK accepted as VerifyKey: %v", err)
	}
	if _, err := sealbox.Default().ParsePublicKey(rpkBin); err == nil {
		t.Fatalf("authbox RecipientPublicKey accepted by sealbox")
	}
}

func roundTripAuthRecipientKeys(t *testing.T, s authbox.Suite, bob *authbox.RecipientPrivateKey) (*authbox.RecipientPublicKey, *authbox.RecipientPrivateKey) {
	t.Helper()
	rpkBin, err := bob.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("rpk MarshalBinary: %v", err)
	}
	rskBin, err := bob.ExportBinary()
	if err != nil {
		t.Fatalf("rsk ExportBinary: %v", err)
	}
	defer clear(rskBin)
	verifyRecipientKeyDomainSeparation(t, s, rpkBin, rskBin)
	rpk2, err := s.ParseRecipientPublicKey(rpkBin)
	if err != nil || !rpk2.Equal(bob.PublicKey()) {
		t.Fatalf("ParseRecipientPublicKey: %v", err)
	}
	rsk2, err := s.ParseRecipientPrivateKey(rskBin)
	if err != nil || !rsk2.Equal(bob) {
		t.Fatalf("ParseRecipientPrivateKey: %v", err)
	}
	return rpk2, rsk2
}

func verifyAuthBoxAttacks(t *testing.T, a authActors, ct, aad []byte) {
	t.Helper()
	if _, err := a.bob.OpenFrom(a.eve.VerifyKey(), ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("UKS wrong senderVK err = %v, want ErrOpenFailed", err)
	}
	if _, err := a.charlie.OpenFrom(a.alice.VerifyKey(), ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong recipient err = %v, want ErrOpenFailed", err)
	}
	forgedCT, err := a.eve.SealTo(a.bob.PublicKey(), []byte("forged"), aad)
	if err != nil {
		t.Fatalf("eve SealTo: %v", err)
	}
	if _, err := a.bob.OpenFrom(a.alice.VerifyKey(), forgedCT, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("KCI forgery err = %v, want ErrOpenFailed", err)
	}
	verifyAuthHeaderDowngrades(t, a, ct, aad)
}

func verifyAuthHeaderDowngrades(t *testing.T, a authActors, ct, aad []byte) {
	t.Helper()
	badSuite := append([]byte(nil), ct...)
	badSuite[1] ^= 0x01
	if _, err := a.bob.OpenFrom(a.alice.VerifyKey(), badSuite, aad); err == nil {
		t.Fatalf("tampered SuiteID unexpectedly opened")
	}
	badVer := append([]byte(nil), ct...)
	badVer[0] = 0x20
	if _, err := a.bob.OpenFrom(a.alice.VerifyKey(), badVer, aad); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("tampered Version err = %v, want ErrUnsupportedSuite", err)
	}
	badMode := append([]byte(nil), ct...)
	badMode[0] = (pqc.WireVersion << 4) | byte(pqc.ModeStreamDelegate)
	if _, err := a.bob.OpenFrom(a.alice.VerifyKey(), badMode, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("single-shot ModeStreamDelegate err = %v, want ErrOpenFailed", err)
	}
}

func TestAuthStreamModesAndAttacks(t *testing.T) {
	cases := []struct {
		name  string
		suite authbox.Suite
		deleg bool
	}{
		{"Default_direct", authbox.Default(), false},
		{"Default_ephemeral_delegate", authbox.Default(), true},
		{"NIST_direct", authbox.NIST(), false},
		{"NIST_ephemeral_delegate", authbox.NIST(), true},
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

func checkAuthStreamHeaderMode(t *testing.T, raw []byte, s authbox.Suite, deleg bool) {
	t.Helper()
	info, err := pqc.InspectPacket(raw)
	wantMode := pqc.ModeStream
	if deleg {
		wantMode = pqc.ModeStreamDelegate
	}
	if err != nil || info.Mode != wantMode || info.SuiteID != s.ID() {
		t.Fatalf("InspectPacket = (%+v, %v), want mode %v", info, err, wantMode)
	}
}

func verifyAuthStreamMode(t *testing.T, s authbox.Suite, deleg bool) {
	t.Helper()
	aliceSK, err := s.GenerateSigningKey()
	if err != nil {
		t.Fatalf("GenerateSigningKey: %v", err)
	}
	defer aliceSK.Destroy()
	bobSK, err := s.GenerateRecipientKey()
	if err != nil {
		t.Fatalf("GenerateRecipientKey: %v", err)
	}
	defer bobSK.Destroy()

	verifyEmptyAuthStream(t, aliceSK, bobSK, deleg)
	raw, want := writeMultiChunkAuthStream(t, aliceSK, bobSK.PublicKey(), deleg)
	checkAuthStreamHeaderMode(t, raw, s, deleg)

	sr, err := bobSK.NewReaderFrom(bytes.NewReader(raw), aliceSK.VerifyKey(), []byte("stream-aad"))
	if err != nil {
		t.Fatalf("NewReaderFrom: %v", err)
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
	ew, err := alice.NewWriterToWithConfig(&emptyBuf, bob.PublicKey(), []byte("empty"), authbox.WriterConfig{ChunkSize: 65536, EphemeralDelegate: deleg})
	if err != nil {
		t.Fatalf("empty NewWriterTo: %v", err)
	}
	if err := ew.Close(); err != nil {
		t.Fatalf("empty Close: %v", err)
	}
	er, err := bob.NewReaderFrom(bytes.NewReader(emptyBuf.Bytes()), alice.VerifyKey(), []byte("empty"))
	if err != nil {
		t.Fatalf("empty NewReaderFrom: %v", err)
	}
	emptyOut, err := io.ReadAll(er)
	if err != nil || len(emptyOut) != 0 {
		t.Fatalf("empty authstream ReadAll = (%d, %v)", len(emptyOut), err)
	}
}

func writeMultiChunkAuthStream(t *testing.T, alice *authbox.SigningKey, bobPK *authbox.RecipientPublicKey, deleg bool) (raw, want []byte) {
	t.Helper()
	var wireBuf bytes.Buffer
	sw, err := alice.NewWriterToWithConfig(&wireBuf, bobPK, []byte("stream-aad"), authbox.WriterConfig{ChunkSize: 65536, EphemeralDelegate: deleg})
	if err != nil {
		t.Fatalf("NewWriterTo: %v", err)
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
	hdrLen := 2 + spec.EncOrSaltSize + 4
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
	hdrLen := 2 + tc.suite.Spec().EncOrSaltSize + 4
	hdr := raw[:hdrLen]
	strippedMode := append([]byte(nil), raw...)
	strippedMode[0] = (pqc.WireVersion << 4) | byte(pqc.ModeStream)
	cases := []struct {
		name string
		wire []byte
	}{
		{"replayed Delegate", joinBytes(hdr, frames[0], frames[0], frames[1], frames[2], frames[3], frames[4])},
		{"stripped Delegate mode", strippedMode},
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
	sr, err := sk.NewReaderFrom(bytes.NewReader(data), vk, aad)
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
	s1 := authbox.Default()
	s2 := authbox.NIST()
	alice1, _ := s1.GenerateSigningKey()
	defer alice1.Destroy()
	bob1, _ := s1.GenerateRecipientKey()
	defer bob1.Destroy()
	alice2, _ := s2.GenerateSigningKey()
	defer alice2.Destroy()
	bob2, _ := s2.GenerateRecipientKey()
	defer bob2.Destroy()

	verifyAuthStreamWriterPoison(t, s1, alice1, bob1)
	verifyAuthStreamReaderLifecycle(t, [2]*authbox.SigningKey{alice1, alice2}, [2]*authbox.RecipientPrivateKey{bob1, bob2})
}

func verifyAuthStreamWriterPoison(t *testing.T, s1 authbox.Suite, alice1 *authbox.SigningKey, bob1 *authbox.RecipientPrivateKey) {
	t.Helper()
	deadAlice, _ := s1.GenerateSigningKey()
	deadAlice.Destroy()
	var deadBuf bytes.Buffer
	if _, err := deadAlice.NewWriterTo(&deadBuf, bob1.PublicKey(), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed sender NewWriterTo err = %v, want ErrKeyDestroyed", err)
	}
	if deadBuf.Len() != 0 {
		t.Fatalf("destroyed sender wrote %d header bytes (want 0)", deadBuf.Len())
	}

	ioErr := errors.New("write timeout")
	fw := &authFailAfterHeaderWriter{hdrBytes: 2 + s1.Spec().EncOrSaltSize + 4, err: ioErr}
	sw, err := alice1.NewWriterToWithConfig(fw, bob1.PublicKey(), nil, authbox.WriterConfig{ChunkSize: 65536})
	if err != nil {
		t.Fatalf("NewWriterTo: %v", err)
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
	var valid1 bytes.Buffer
	swGood, _ := alices[0].NewWriterTo(&valid1, bobs[0].PublicKey(), nil)
	_ = swGood.Close()
	if _, err := bobs[1].NewReaderFrom(bytes.NewReader(valid1.Bytes()), alices[1].VerifyKey(), nil); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("cross-suite authstream err = %v, want ErrSuiteMismatch", err)
	}

	hdrLen := 2 + authbox.Default().Spec().EncOrSaltSize + 4
	readErr := errors.New("underlying pipe error")
	srErr, err := bobs[0].NewReaderFrom(&authErrAfterHeaderReader{hdr: valid1.Bytes()[:hdrLen], err: readErr}, alices[0].VerifyKey(), nil)
	if err != nil {
		t.Fatalf("NewReaderFrom errReader: %v", err)
	}
	if _, err := srErr.Read(make([]byte, 16)); !errors.Is(err, readErr) {
		t.Fatalf("underlying I/O err = %v, want %v", err, readErr)
	}

	if err := srErr.Close(); !errors.Is(err, readErr) {
		t.Fatalf("Close after I/O error = %v, want %v", err, readErr)
	}
	sr, _ := bobs[0].NewReaderFrom(bytes.NewReader(valid1.Bytes()), alices[0].VerifyKey(), nil)
	for range 2 {
		if err := sr.Close(); !errors.Is(err, pqc.ErrStreamIncomplete) {
			t.Fatalf("premature Close = %v, want ErrStreamIncomplete", err)
		}
	}
	if _, err := sr.Read(make([]byte, 8)); !errors.Is(err, pqc.ErrClosed) {
		t.Fatalf("Read after Close err = %v, want ErrClosed", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroSuite authbox.Suite
	if zeroSuite.Name() != "authbox-invalid" || zeroSuite.SealOverhead() != 0 || zeroSuite.Security() != (pqc.Security{}) {
		t.Fatalf("zero Suite unexpected: %q %d %+v", zeroSuite.Name(), zeroSuite.SealOverhead(), zeroSuite.Security())
	}
	var zeroVK authbox.VerifyKey
	if zeroVK.Equal(&zeroVK) {
		t.Fatalf("zero VerifyKey.Equal(self) = true, want false")
	}
	var zeroSK authbox.SigningKey
	if _, err := zeroSK.SealTo(nil, []byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero SigningKey SealTo = %v, want ErrInvalidKey", err)
	}
	var zeroSW authbox.StreamWriter
	_ = zeroSW.Abort()
	if _, err := zeroSW.Write([]byte("x")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamWriter err = %v, want ErrInvalidInput", err)
	}
	var zeroSR authbox.StreamReader
	_ = zeroSR.Close()
	if _, err := zeroSR.Read(make([]byte, 8)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamReader err = %v, want ErrInvalidInput", err)
	}
}

func TestAuthStreamConsecutiveRekeyDoesNotPoison(t *testing.T) {
	s := authbox.Default()
	alice, err := s.GenerateSigningKey()
	if err != nil {
		t.Fatalf("GenerateSigningKey: %v", err)
	}
	defer alice.Destroy()
	bob, err := s.GenerateRecipientKey()
	if err != nil {
		t.Fatalf("GenerateRecipientKey: %v", err)
	}
	defer bob.Destroy()

	aad := []byte("rekey-aad")
	raw, want := writeConsecutiveRekeyStream(t, alice, bob.PublicKey(), aad)
	sr, err := bob.NewReaderFrom(bytes.NewReader(raw), alice.VerifyKey(), aad)
	if err != nil {
		t.Fatalf("NewReaderFrom: %v", err)
	}
	defer func() { _ = sr.Close() }()
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, want) {
		t.Fatalf("plaintext mismatch: got (%q, %v), want %q", got, err, want)
	}
}

func writeConsecutiveRekeyStream(t *testing.T, alice *authbox.SigningKey, bobPK *authbox.RecipientPublicKey, aad []byte) (raw, want []byte) {
	t.Helper()
	var buf bytes.Buffer
	sw, err := alice.NewWriterToWithConfig(&buf, bobPK, aad, authbox.WriterConfig{ChunkSize: 65536})
	if err != nil {
		t.Fatalf("NewWriterTo: %v", err)
	}
	p1 := []byte("before-rekey-")
	p2 := []byte("after-consecutive-rekey")
	if _, err := sw.Write(p1); err != nil {
		t.Fatalf("Write p1: %v", err)
	}
	if err := sw.Rekey(); err != nil {
		t.Fatalf("first Rekey: %v", err)
	}
	if err := sw.Rekey(); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("second consecutive Rekey err = %v, want ErrInvalidInput", err)
	}
	if _, err := sw.Write(p2); err != nil {
		t.Fatalf("Write p2 after rejected consecutive Rekey: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close after rejected consecutive Rekey: %v", err)
	}
	return buf.Bytes(), joinBytes(p1, p2)
}

type authReaderConfigFixture struct {
	alice *authbox.SigningKey
	bob   *authbox.RecipientPrivateKey
	aad   []byte
	msg   []byte
}

func writeAuthStreamWithConfig(t *testing.T, fx authReaderConfigFixture, cfg authbox.WriterConfig) []byte {
	t.Helper()
	var buf bytes.Buffer
	sw, err := fx.alice.NewWriterToWithConfig(&buf, fx.bob.PublicKey(), fx.aad, cfg)
	if err != nil {
		t.Fatalf("NewWriterTo: %v", err)
	}
	if _, err := sw.Write(fx.msg); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	return buf.Bytes()
}

func TestStreamReaderConfigEnforced(t *testing.T) {
	alice, err := authbox.GenerateSigningKey()
	if err != nil {
		t.Fatalf("GenerateSigningKey: %v", err)
	}
	defer alice.Destroy()
	bob, err := authbox.GenerateRecipientKey()
	if err != nil {
		t.Fatalf("GenerateRecipientKey: %v", err)
	}
	defer bob.Destroy()

	fx := authReaderConfigFixture{
		alice: alice,
		bob:   bob,
		aad:   []byte("auth-reader-opts-aad"),
		msg:   bytes.Repeat([]byte("A"), 4096),
	}
	rawDirect := writeAuthStreamWithConfig(t, fx, authbox.WriterConfig{ChunkSize: 131072})
	rawDeleg := writeAuthStreamWithConfig(t, fx, authbox.WriterConfig{ChunkSize: 131072, EphemeralDelegate: true})
	for _, raw := range [][]byte{rawDirect, rawDeleg} {
		if _, err := bob.NewReaderFromWithConfig(bytes.NewReader(raw), alice.VerifyKey(), fx.aad, authbox.ReaderConfig{MaxChunkSize: 65536}); !errors.Is(err, pqc.ErrInvalidInput) {
			t.Fatalf("131072-byte stream chunk with 65536-byte reader cap: got %v, want ErrInvalidInput", err)
		}
		verifyAuthStreamReadConfig(t, fx, raw, authbox.ReaderConfig{MaxChunkSize: 131072})
		verifyAuthStreamReadConfig(t, fx, raw, authbox.ReaderConfig{MaxChunkSize: 262144})
	}
	tampered := bytes.Clone(rawDirect)
	tampered[0] = (pqc.WireVersion << 4) | byte(pqc.ModeStreamDelegate)
	if err := readAuthStream(tampered, alice.VerifyKey(), bob, fx.aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("flipping the stream mode: got %v, want ErrOpenFailed", err)
	}
}

func verifyAuthStreamReadConfig(t *testing.T, fx authReaderConfigFixture, raw []byte, cfg authbox.ReaderConfig) {
	t.Helper()
	sr, err := fx.bob.NewReaderFromWithConfig(bytes.NewReader(raw), fx.alice.VerifyKey(), fx.aad, cfg)
	if err != nil {
		t.Fatalf("NewReaderFrom: %v", err)
	}
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, fx.msg) {
		t.Fatalf("ReadAll mismatch: %v", err)
	}
}
