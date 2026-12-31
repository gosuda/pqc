package secretbox_test

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/secretbox"
)

func ExampleKey_Seal() {
	key, err := secretbox.GenerateKey()
	if err != nil {
		panic(err)
	}
	defer key.Destroy()

	ct, err := key.Seal([]byte("secret payload"), []byte("aad"))
	if err != nil {
		panic(err)
	}
	pt, err := key.Open(ct, []byte("aad"))
	if err != nil {
		panic(err)
	}
	fmt.Printf("%s\n", pt)
	// Output:
	// secret payload
}

func TestAllSuitesRoundTripAndCommitment(t *testing.T) {
	suites := []secretbox.Suite{
		secretbox.Default(),
		secretbox.NIST(),
		secretbox.Alternative(),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			verifySecretBoxSuite(t, s)
		})
	}
	if _, err := secretbox.SuiteByID(pqc.SuiteSecretBoxAES256GCMSIVDetCTX); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SuiteByID(0x1A) = %v, want ErrUnsupportedSuite", err)
	}
	if _, err := secretbox.SuiteByID(pqc.SuiteSealBoxX448MLKEM1024AEGIS256); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SuiteByID(sealbox) = %v, want ErrUnsupportedSuite", err)
	}
	for _, s := range suites {
		got, err := secretbox.SuiteByID(s.ID())
		if err != nil || got.ID() != s.ID() || got.Security() != s.Security() {
			t.Fatalf("SuiteByID(%#02x) = (%v, %v)", uint16(s.ID()), got, err)
		}
	}
}

func verifySecretBoxSuiteSecurity(t *testing.T, s secretbox.Suite, k1 *secretbox.Key) {
	t.Helper()
	if k1.Security() != s.Security() || !k1.Security().Has(pqc.AttrCMT4) {
		t.Fatalf("Security mismatch: %+v vs %+v", k1.Security(), s.Security())
	}
	if s.ID() == pqc.SuiteSecretBoxXAES256GCMCTX && !s.Security().IsFIPS() {
		t.Fatalf("FIPS() suite should report IsFIPS() == true")
	}
}

func verifySecretBoxHeader(t *testing.T, s secretbox.Suite, ct []byte, msgLen int) {
	t.Helper()
	if len(ct)-msgLen != s.SealOverhead() {
		t.Fatalf("overhead = %d, want %d", len(ct)-msgLen, s.SealOverhead())
	}
	info, err := pqc.InspectPacket(ct)
	if err != nil || info.SuiteID != s.ID() || info.Mode != pqc.ModeSingle || info.Family != pqc.FamilySecretBox {
		t.Fatalf("InspectPacket = (%+v, %v)", info, err)
	}
}

func verifySecretBoxSuite(t *testing.T, s secretbox.Suite) {
	t.Helper()
	k1, err := s.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer k1.Destroy()
	k2, err := s.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey k2: %v", err)
	}
	defer k2.Destroy()

	verifySecretBoxSuiteSecurity(t, s, k1)
	k1Parsed := roundTripSecretKey(t, s, k1, k2)
	defer k1Parsed.Destroy()

	msg := []byte("confidential post-quantum record")
	aad := []byte("record-metadata")
	ct, err := k1.Seal(msg, aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	verifySecretBoxHeader(t, s, ct, len(msg))

	pt, err := k1Parsed.Open(ct, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("Open failed: %v", err)
	}
	verifySecretBoxTampering(t, [2]*secretbox.Key{k1, k2}, ct, aad)
}

func verifySecretKeyRawBytes(t *testing.T, k *secretbox.Key) {
	t.Helper()
	var rawBuf [secretbox.KeySize]byte
	if err := k.BytesTo(rawBuf[:]); err != nil {
		t.Fatalf("BytesTo: %v", err)
	}
	rawCopy, err := k.Bytes()
	if err != nil || !bytes.Equal(rawCopy, rawBuf[:]) {
		t.Fatalf("Bytes mismatch: %v", err)
	}
}

func roundTripSecretKey(t *testing.T, s secretbox.Suite, k1, k2 *secretbox.Key) *secretbox.Key {
	t.Helper()
	encoded, err := k1.MarshalBinary()
	if err != nil {
		t.Fatalf("MarshalBinary: %v", err)
	}
	if len(encoded) != 2+secretbox.KeySize {
		t.Fatalf("encoded len = %d, want %d", len(encoded), 2+secretbox.KeySize)
	}
	appended, err := k1.AppendBinary([]byte("pre"))
	if err != nil || !bytes.Equal(appended[3:], encoded) {
		t.Fatalf("AppendBinary mismatch: %v", err)
	}
	verifySecretKeyRawBytes(t, k1)
	parsed, err := s.UnmarshalKey(encoded)
	if err != nil {
		t.Fatalf("UnmarshalKey: %v", err)
	}
	if !k1.Equal(parsed) || k1.Equal(k2) {
		t.Fatalf("Equal mismatch")
	}
	return parsed
}

func verifySecretBoxTampering(t *testing.T, keys [2]*secretbox.Key, ct, aad []byte) {
	t.Helper()
	k1, k2 := keys[0], keys[1]
	if _, err := k2.Open(ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong key Open err = %v, want ErrOpenFailed", err)
	}
	if _, err := k1.Open(ct, []byte("wrong-aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong AAD Open err = %v, want ErrOpenFailed", err)
	}
	downgraded := append([]byte(nil), ct...)
	downgraded[1] ^= 0x01
	if _, err := k1.Open(downgraded, aad); err == nil {
		t.Fatalf("downgraded SuiteID unexpectedly succeeded")
	}
	badVer := append([]byte(nil), ct...)
	badVer[0] = (0x01 << 4) | byte(pqc.ModeSingle)
	if _, err := k1.Open(badVer, aad); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("bad version err = %v, want ErrUnsupportedSuite", err)
	}
	badMode := append([]byte(nil), ct...)
	badMode[0] = (pqc.WireVersion << 4) | byte(pqc.ModeStream)
	if _, err := k1.Open(badMode, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("stream mode on single Open err = %v, want ErrOpenFailed", err)
	}
}

func verifyDeterministicStreamModeRejected(t *testing.T, dk *secretbox.DeterministicKey, ct1, aad []byte) {
	t.Helper()
	streamHdr := append([]byte(nil), ct1...)
	streamHdr[0] = (pqc.WireVersion << 4) | byte(pqc.ModeStream)
	if _, err := pqc.InspectPacket(streamHdr); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("InspectPacket(0x1A ModeStream) = %v, want ErrOpenFailed", err)
	}
	if _, err := dk.Open(streamHdr, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("DeterministicKey.Open(ModeStream) = %v, want ErrOpenFailed", err)
	}
}

func verifyDeterministicSealOpenAndAlias(t *testing.T, dk, dk2 *secretbox.DeterministicKey) {
	t.Helper()
	msg := []byte("deterministic key wrap")
	aad := []byte("wrap-aad")
	ct1, err := dk.Seal(msg, aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	ct2, err := dk2.Seal(msg, aad)
	if err != nil || !bytes.Equal(ct1, ct2) {
		t.Fatalf("deterministic seal must repeat identically")
	}
	if len(ct1)-len(msg) != dk.SealOverhead() || dk.SealOverhead() != 50 {
		t.Fatalf("overhead = %d, want %d (50)", len(ct1)-len(msg), dk.SealOverhead())
	}
	pt, err := dk2.Open(ct1, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("Open: %v", err)
	}
	verifyDeterministicStreamModeRejected(t, dk, ct1, aad)

	buf := make([]byte, 256)
	copy(buf[:len(msg)], msg)
	if _, err := dk.AppendSeal(buf[:0], buf[:len(msg)], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping AppendSeal err = %v, want ErrInvalidInput", err)
	}
}

func TestDeterministicKeyRoundTripAndAlias(t *testing.T) {
	dk, err := secretbox.GenerateDeterministicKey()
	if err != nil {
		t.Fatalf("GenerateDeterministicKey: %v", err)
	}
	defer dk.Destroy()
	if !dk.Security().Has(pqc.AttrDAE) || !dk.Security().Has(pqc.AttrMRAE) {
		t.Fatalf("DeterministicKey.Security() = %+v", dk.Security())
	}
	bin, err := dk.MarshalBinary()
	if err != nil {
		t.Fatalf("MarshalBinary: %v", err)
	}
	if len(bin) != 2+secretbox.KeySize {
		t.Fatalf("encoded len = %d, want %d", len(bin), 2+secretbox.KeySize)
	}
	dk2, err := secretbox.UnmarshalDeterministicKey(bin)
	if err != nil || !dk.Equal(dk2) {
		t.Fatalf("UnmarshalDeterministicKey: %v", err)
	}
	defer dk2.Destroy()
	verifyDeterministicSealOpenAndAlias(t, dk, dk2)
}

func TestAppendSealOpenZeroAllocAEGISAndAliasing(t *testing.T) {
	k, err := secretbox.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer k.Destroy()

	pt := bytes.Repeat([]byte{0x42}, 64)
	aad := []byte("short-aad")
	ctBuf := make([]byte, 0, len(pt)+secretbox.Default().SealOverhead())
	ptBuf := make([]byte, 0, len(pt))

	// Alias rejection on framed AppendSeal / AppendOpen.
	shared := make([]byte, 256)
	copy(shared[:64], pt)
	if _, err := k.AppendSeal(shared[:0], shared[:64], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping AppendSeal err = %v, want ErrInvalidInput", err)
	}
	ctValid, err := k.AppendSeal(ctBuf[:0], pt, aad)
	if err != nil {
		t.Fatalf("AppendSeal: %v", err)
	}
	copy(shared[:len(ctValid)], ctValid)
	if _, err := k.AppendOpen(shared[:0], shared[:len(ctValid)], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping AppendOpen err = %v, want ErrInvalidInput", err)
	}

	// Zero-allocation check on AEGIS-256-CMT (skipped under -race instrumentation).
	if raceDetectorEnabled {
		return
	}
	allocsSeal := testing.AllocsPerRun(100, func() {
		out, err := k.AppendSeal(ctBuf[:0], pt, aad)
		if err != nil {
			t.Fatalf("AppendSeal: %v", err)
		}
		ctBuf = out
	})
	if allocsSeal != 0 {
		t.Fatalf("AEGIS-256-CMT AppendSeal allocs = %v, want 0", allocsSeal)
	}
	allocsOpen := testing.AllocsPerRun(100, func() {
		out, err := k.AppendOpen(ptBuf[:0], ctBuf, aad)
		if err != nil {
			t.Fatalf("AppendOpen: %v", err)
		}
		ptBuf = out
	})
	if allocsOpen != 0 {
		t.Fatalf("AEGIS-256-CMT AppendOpen allocs = %v, want 0", allocsOpen)
	}
	if !bytes.Equal(ptBuf, pt) {
		t.Fatalf("AppendOpen plaintext mismatch")
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroSuite secretbox.Suite
	if zeroSuite.Name() != "secretbox-invalid" || zeroSuite.SealOverhead() != 0 || zeroSuite.Security() != (pqc.Security{}) {
		t.Fatalf("zero Suite unexpected: %q %d %+v", zeroSuite.Name(), zeroSuite.SealOverhead(), zeroSuite.Security())
	}
	verifyZeroKeys(t)
	var zeroSW secretbox.StreamWriter
	zeroSW.Destroy()
	if _, err := zeroSW.Write([]byte("x")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamWriter Write = %v, want ErrInvalidInput", err)
	}
	var zeroSR secretbox.StreamReader
	_ = zeroSR.Close()
	if _, err := zeroSR.Read(make([]byte, 4)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamReader Read = %v, want ErrInvalidInput", err)
	}
}

func verifyZeroKeys(t *testing.T) {
	t.Helper()
	var zeroKey secretbox.Key
	if _, err := zeroKey.Seal([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero Key Seal = %v, want ErrInvalidKey", err)
	}
	var nilKey *secretbox.Key
	if _, err := nilKey.Seal([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil Key Seal = %v, want ErrInvalidKey", err)
	}
	var zeroDK secretbox.DeterministicKey
	if _, err := zeroDK.Seal([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero DeterministicKey Seal = %v, want ErrInvalidKey", err)
	}
	var nilDK *secretbox.DeterministicKey
	if _, err := nilDK.Open([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil DeterministicKey Open = %v, want ErrInvalidKey", err)
	}
}

func TestStreamAttacksAndEmptyStream(t *testing.T) {
	suites := []secretbox.Suite{
		secretbox.Default(),
		secretbox.NIST(),
		secretbox.Alternative(),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			verifySecretStreamSuite(t, s)
		})
	}
}

func verifySecretStreamSuite(t *testing.T, s secretbox.Suite) {
	t.Helper()
	key, err := s.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer key.Destroy()

	verifyEmptySecretStream(t, key)
	raw, want := writeMultiChunkSecretStream(t, key)
	sr, err := key.NewReader(bytes.NewReader(raw), []byte("aad"))
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, want) {
		t.Fatalf("stream plaintext mismatch: %v", err)
	}
	verifySecretStreamFrameAttacks(t, s, key, raw)
}

func verifyEmptySecretStream(t *testing.T, key *secretbox.Key) {
	t.Helper()
	var emptyBuf bytes.Buffer
	ew, err := key.NewWriter(&emptyBuf, []byte("empty"), secretbox.WithChunkSize(1024))
	if err != nil {
		t.Fatalf("empty NewWriter: %v", err)
	}
	if err := ew.Close(); err != nil {
		t.Fatalf("empty Close: %v", err)
	}
	er, err := key.NewReader(bytes.NewReader(emptyBuf.Bytes()), []byte("empty"))
	if err != nil {
		t.Fatalf("empty NewReader: %v", err)
	}
	emptyOut, err := io.ReadAll(er)
	if err != nil || len(emptyOut) != 0 {
		t.Fatalf("empty ReadAll = (%d, %v)", len(emptyOut), err)
	}
}

func writeMultiChunkSecretStream(t *testing.T, key *secretbox.Key) (raw, want []byte) {
	t.Helper()
	var wireBuf bytes.Buffer
	sw, err := key.NewWriter(&wireBuf, []byte("aad"), secretbox.WithChunkSize(1024))
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	p1 := bytes.Repeat([]byte("A"), 1024)
	p2 := bytes.Repeat([]byte("B"), 1024)
	p3 := bytes.Repeat([]byte("C"), 500)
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
	return wireBuf.Bytes(), concatBytes(p1, p2, p3)
}

func verifySecretStreamFrameAttacks(t *testing.T, s secretbox.Suite, key *secretbox.Key, raw []byte) {
	t.Helper()
	spec := s.Spec()
	hdrLen := 2 + spec.EncOrSaltSize + 4
	frames := splitFrames(t, raw[hdrLen:], spec.TagSize)
	if len(frames) != 4 {
		t.Fatalf("expected 4 frames (Data, Rekey, Data, Final), got %d", len(frames))
	}
	if err := readAllStream(concatBytes(raw[:hdrLen], frames[0]), key, []byte("aad")); !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("truncated stream err = %v, want ErrTruncatedStream", err)
	}
	if err := readAllStream(append(append([]byte(nil), raw...), 0x42), key, []byte("aad")); !errors.Is(err, pqc.ErrTrailingData) {
		t.Fatalf("trailing data err = %v, want ErrTrailingData", err)
	}
	if err := readAllStream(concatBytes(raw[:hdrLen], frames[2], frames[1], frames[0], frames[3]), key, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("reordered frames err = %v, want ErrOpenFailed", err)
	}
	if err := readAllStream(concatBytes(raw[:hdrLen], frames[1], frames[2], frames[3]), key, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("deleted frame err = %v, want ErrOpenFailed", err)
	}
	if err := readAllStream(concatBytes(raw[:hdrLen], frames[0], frames[0], frames[1], frames[2], frames[3]), key, []byte("aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("duplicated frame err = %v, want ErrOpenFailed", err)
	}
}

func splitFrames(t *testing.T, body []byte, tagSize int) [][]byte {
	t.Helper()
	var frames [][]byte
	for len(body) > 0 {
		ptLen := int(binary.BigEndian.Uint32(body[0:4]))
		fLen := 5 + ptLen + tagSize
		frames = append(frames, body[:fLen])
		body = body[fLen:]
	}
	return frames
}

func concatBytes(parts ...[]byte) []byte {
	var out []byte
	for _, p := range parts {
		out = append(out, p...)
	}
	return out
}

func readAllStream(data []byte, key *secretbox.Key, aad []byte) error {
	sr, err := key.NewReader(bytes.NewReader(data), aad)
	if err != nil {
		return err
	}
	_, err = io.ReadAll(sr)
	return err
}

func TestBYOBAliasChecks(t *testing.T) {
	key, err := secretbox.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer key.Destroy()

	buf := make([]byte, 256)
	copy(buf, "secretbox-byob")
	verifySecretBoxBYOB(t, key, buf)
	verifyDeterministicBYOB(t, buf)
}

func verifySecretBoxBYOB(t *testing.T, key *secretbox.Key, buf []byte) {
	t.Helper()
	if _, err := key.AppendSeal(buf[:0], buf[:14], nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("AppendSeal dst[:0] overlap plaintext err = %v, want ErrInvalidInput", err)
	}
	if _, err := key.AppendSeal(buf[:0], []byte("pt"), buf[2:8]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("AppendSeal dst[:0] overlap aad err = %v, want ErrInvalidInput", err)
	}
	ct, err := key.AppendSeal([]byte("HDR:"), []byte("secretbox-byob"), []byte("aad"))
	if err != nil || !bytes.HasPrefix(ct, []byte("HDR:")) {
		t.Fatalf("disjoint AppendSeal = (%x, %v)", ct, err)
	}
	rawCT := ct[4:]
	copy(buf, rawCT)
	if _, err := key.AppendOpen(buf[:0], buf[:len(rawCT)], []byte("aad")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("AppendOpen dst[:0] overlap ciphertext err = %v, want ErrInvalidInput", err)
	}
	if _, err := key.AppendOpen(buf[:0], rawCT, buf[:3]); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("AppendOpen dst[:0] overlap aad err = %v, want ErrInvalidInput", err)
	}
	pt, err := key.AppendOpen([]byte("OUT:"), rawCT, []byte("aad"))
	if err != nil || string(pt) != "OUT:secretbox-byob" {
		t.Fatalf("disjoint AppendOpen = (%q, %v)", pt, err)
	}
}

func verifyDeterministicBYOB(t *testing.T, buf []byte) {
	t.Helper()
	detKey, err := secretbox.GenerateDeterministicKey()
	if err != nil {
		t.Fatalf("GenerateDeterministicKey: %v", err)
	}
	defer detKey.Destroy()
	if _, err := detKey.AppendSeal(buf[:0], buf[:14], nil); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("DeterministicKey.AppendSeal overlap err = %v, want ErrInvalidInput", err)
	}
	detCT, err := detKey.Seal([]byte("det-pt"), []byte("det-aad"))
	if err != nil {
		t.Fatalf("DeterministicKey.Seal: %v", err)
	}
	copy(buf, detCT)
	if _, err := detKey.AppendOpen(buf[:0], buf[:len(detCT)], []byte("det-aad")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("DeterministicKey.AppendOpen overlap err = %v, want ErrInvalidInput", err)
	}
}

func writeSecretStreamWithChunk(t *testing.T, key *secretbox.Key, aad, msg []byte) []byte {
	t.Helper()
	var wireBuf bytes.Buffer
	sw, err := key.NewWriter(&wireBuf, aad, secretbox.WithChunkSize(4096))
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	if _, err := sw.Write(msg); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	return wireBuf.Bytes()
}

func TestStreamReaderChunkSizeCap(t *testing.T) {
	key, err := secretbox.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer key.Destroy()

	aad := []byte("chunk-cap-aad")
	msg := bytes.Repeat([]byte("S"), 6000)
	raw := writeSecretStreamWithChunk(t, key, aad, msg)

	if _, err := key.NewReader(bytes.NewReader(raw), aad, secretbox.WithChunkSize(2048)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("NewReader(WithChunkSize(2048)) on 4096 stream err = %v, want ErrInvalidInput", err)
	}
	for _, capBytes := range []int{4096, 8192} {
		sr, err := key.NewReader(bytes.NewReader(raw), aad, secretbox.WithChunkSize(capBytes))
		if err != nil {
			t.Fatalf("NewReader(WithChunkSize(%d)): %v", capBytes, err)
		}
		got, err := io.ReadAll(sr)
		if err != nil || !bytes.Equal(got, msg) {
			t.Fatalf("ReadAll(cap=%d) mismatch: %v", capBytes, err)
		}
	}
}
