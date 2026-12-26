package sealbox_test

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sealbox"
)

func ExampleSeal() {
	sk, err := sealbox.GenerateKey(sealbox.SuiteX448MLKEM1024AEGIS256())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	ct, err := sealbox.Seal(sk.PublicKey(), []byte("anonymous sealed message"), []byte("context"))
	if err != nil {
		panic(err)
	}
	pt, err := sealbox.Open(sk, ct, []byte("context"))
	if err != nil {
		panic(err)
	}
	fmt.Printf("%s\n", pt)
	// Output:
	// anonymous sealed message
}

func TestTier1SuitesRoundTripDowngradeAndStreaming(t *testing.T) {
	suites := []sealbox.Suite{
		sealbox.SuiteX448MLKEM1024AEGIS256(),
		sealbox.SuiteP384MLKEM1024AES256GCM(),
		sealbox.SuiteP521MLKEM1024AEGIS256(),
		sealbox.SuiteX448MLKEM1024XChaCha(),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			verifySealBoxSuite(t, s)
		})
	}
}

func verifySealBoxSuite(t *testing.T, s sealbox.Suite) {
	t.Helper()
	sk, err := sealbox.GenerateKey(s)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	otherSK, err := sealbox.GenerateKey(s)
	if err != nil {
		t.Fatalf("GenerateKey other: %v", err)
	}
	defer otherSK.Destroy()

	pkParsed, skParsed := roundTripSealBoxKeys(t, s, sk)
	defer skParsed.Destroy()

	msg := []byte("sealed post-quantum payload")
	aad := []byte("envelope-aad")
	ct, err := sealbox.Seal(pkParsed, msg, aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	if len(ct)-len(msg) != s.SealOverhead() {
		t.Fatalf("overhead = %d, want %d", len(ct)-len(msg), s.SealOverhead())
	}
	pt, err := sealbox.Open(skParsed, ct, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("Open: %v", err)
	}
	verifySealBoxTampering(t, [2]*sealbox.PrivateKey{sk, otherSK}, ct, aad)
	verifySealBoxStreaming(t, pkParsed, skParsed, aad)
}

func verifySealBoxKeyKindIsolation(t *testing.T, s sealbox.Suite, pkBin, skBin []byte) {
	t.Helper()
	if len(skBin) != 40 {
		t.Fatalf("GPQK private key len = %d, want 40", len(skBin))
	}
	if _, err := s.UnmarshalPublicKey(skBin); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("KeyKind confusion sk->pk err = %v, want ErrInvalidKey", err)
	}
	if _, err := s.UnmarshalPrivateKey(pkBin); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("KeyKind confusion pk->sk err = %v, want ErrInvalidKey", err)
	}
}

func roundTripSealBoxKeys(t *testing.T, s sealbox.Suite, sk *sealbox.PrivateKey) (*sealbox.PublicKey, *sealbox.PrivateKey) {
	t.Helper()
	pkBin, err := sk.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("pk MarshalBinary: %v", err)
	}
	pkParsed, err := s.UnmarshalPublicKey(pkBin)
	if err != nil || !pkParsed.Equal(sk.PublicKey()) {
		t.Fatalf("UnmarshalPublicKey: %v", err)
	}
	skBin, err := sk.MarshalBinary()
	if err != nil {
		t.Fatalf("sk MarshalBinary: %v", err)
	}
	verifySealBoxKeyKindIsolation(t, s, pkBin, skBin)
	skParsed, err := s.UnmarshalPrivateKey(skBin)
	if err != nil || !skParsed.Equal(sk) {
		t.Fatalf("UnmarshalPrivateKey: %v", err)
	}
	return pkParsed, skParsed
}

func verifySealBoxTampering(t *testing.T, keys [2]*sealbox.PrivateKey, ct, aad []byte) {
	t.Helper()
	sk, otherSK := keys[0], keys[1]
	if _, err := sealbox.Open(otherSK, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong key Open err = %v, want ErrOpenFailed", err)
	}
	badSuite := append([]byte(nil), ct...)
	badSuite[7] ^= 0x01
	if _, err := sealbox.Open(sk, badSuite, aad); err == nil {
		t.Fatalf("tampered SuiteID unexpectedly opened")
	}
	badKind := append([]byte(nil), ct...)
	badKind[5] = byte(pqc.KindSealStream)
	if _, err := sealbox.Open(sk, badKind, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered Kind err = %v, want ErrOpenFailed", err)
	}
	badFlags := append([]byte(nil), ct...)
	badFlags[8] = byte(pqc.FlagProvisionalSpec)
	if _, err := sealbox.Open(sk, badFlags, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered Flags err = %v, want ErrOpenFailed", err)
	}
}

func verifySealBoxStreaming(t *testing.T, pk *sealbox.PublicKey, sk *sealbox.PrivateKey, aad []byte) {
	t.Helper()
	verifyEmptySealStream(t, pk, sk, aad)
	wireBytes, want := writeSealStreamPayload(t, pk, aad)
	sr, err := sealbox.NewStreamReader(bytes.NewReader(wireBytes), sk, aad)
	if err != nil {
		t.Fatalf("NewStreamReader: %v", err)
	}
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, want) {
		t.Fatalf("stream ReadAll mismatch: %v", err)
	}
	verifySealStreamFrameAttacks(t, sk, aad, wireBytes)
}

func verifyEmptySealStream(t *testing.T, pk *sealbox.PublicKey, sk *sealbox.PrivateKey, aad []byte) {
	t.Helper()
	var emptyBuf bytes.Buffer
	ew, err := sealbox.NewStreamWriter(&emptyBuf, pk, aad, &sealbox.StreamOptions{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("empty NewStreamWriter: %v", err)
	}
	if err := ew.Close(); err != nil {
		t.Fatalf("empty Close: %v", err)
	}
	er, err := sealbox.NewStreamReader(bytes.NewReader(emptyBuf.Bytes()), sk, aad)
	if err != nil {
		t.Fatalf("empty NewStreamReader: %v", err)
	}
	out, err := io.ReadAll(er)
	if err != nil || len(out) != 0 {
		t.Fatalf("empty ReadAll = (%d, %v)", len(out), err)
	}
}

func verifySealStreamFrameAttacks(t *testing.T, sk *sealbox.PrivateKey, aad, raw []byte) {
	t.Helper()
	spec, _ := pqc.LookupSuiteSpec(sk.SuiteID())
	hdrLen := 9 + spec.EncOrSaltSize + 4
	frames := splitSealFrames(t, raw[hdrLen:], spec.TagSize)
	if len(frames) < 4 {
		t.Fatalf("expected >=4 sealstream frames, got %d", len(frames))
	}
	if err := readSealStream(joinSealBytes(raw[:hdrLen], frames[0]), sk, aad); !errors.Is(err, pqc.ErrTruncatedStream) {
		t.Fatalf("truncated sealstream err = %v, want ErrTruncatedStream", err)
	}
	if err := readSealStream(append(append([]byte(nil), raw...), 0x00), sk, aad); !errors.Is(err, pqc.ErrTrailingData) {
		t.Fatalf("trailing sealstream err = %v, want ErrTrailingData", err)
	}
	reordered := joinSealBytes(raw[:hdrLen], frames[2], frames[1], frames[0], frames[3])
	if err := readSealStream(reordered, sk, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("reordered sealstream err = %v, want ErrOpenFailed", err)
	}
	deleted := joinSealBytes(raw[:hdrLen], frames[1], frames[2], frames[3])
	if err := readSealStream(deleted, sk, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("deleted sealstream frame err = %v, want ErrOpenFailed", err)
	}
	duplicated := joinSealBytes(raw[:hdrLen], frames[0], frames[0], frames[1], frames[2], frames[3])
	if err := readSealStream(duplicated, sk, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("duplicated sealstream frame err = %v, want ErrOpenFailed", err)
	}
}

func splitSealFrames(t *testing.T, body []byte, tagSize int) [][]byte {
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

func joinSealBytes(parts ...[]byte) []byte {
	var out []byte
	for _, p := range parts {
		out = append(out, p...)
	}
	return out
}

func readSealStream(data []byte, sk *sealbox.PrivateKey, aad []byte) error {
	sr, err := sealbox.NewStreamReader(bytes.NewReader(data), sk, aad)
	if err != nil {
		return err
	}
	_, err = io.ReadAll(sr)
	return err
}

func writeSealStreamPayload(t *testing.T, pk *sealbox.PublicKey, aad []byte) (wireBytes, want []byte) {
	t.Helper()
	var streamBuf bytes.Buffer
	sw, err := sealbox.NewStreamWriter(&streamBuf, pk, aad, &sealbox.StreamOptions{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewStreamWriter: %v", err)
	}
	p1 := bytes.Repeat([]byte("X"), 1500)
	p2 := bytes.Repeat([]byte("Y"), 700)
	if _, err := sw.Write(p1); err != nil {
		t.Fatalf("Write p1: %v", err)
	}
	if err := sw.Rekey(); err != nil {
		t.Fatalf("Rekey: %v", err)
	}
	if _, err := sw.Write(p2); err != nil {
		t.Fatalf("Write p2: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	return streamBuf.Bytes(), append(append([]byte(nil), p1...), p2...)
}

func TestNewCascadedSuiteRejectsMismatch(t *testing.T) {
	spec, _ := pqc.LookupSuiteSpec(pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
	if _, err := sealbox.NewCascadedSuite(spec, pqc.ClassicalKEMP384, pqc.AEADAEGIS256CMT); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("mismatched classical err = %v, want ErrSuiteMismatch", err)
	}
	authSpec, _ := pqc.LookupSuiteSpec(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024)
	if _, err := sealbox.NewCascadedSuite(authSpec, pqc.ClassicalKEMX448, pqc.AEADAEGIS256CMT); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("non-sealbox suite err = %v, want ErrUnsupportedSuite", err)
	}
}

type sealFailAfterHeaderWriter struct {
	hdrBytes int
	written  int
	err      error
}

func (w *sealFailAfterHeaderWriter) Write(p []byte) (int, error) {
	if w.written < w.hdrBytes {
		w.written += len(p)
		return len(p), nil
	}
	return 0, w.err
}

func TestSealBoxFailClosedLifecycleAndCrossSuiteHeaders(t *testing.T) {
	skSmall, _ := sealbox.GenerateKey(sealbox.SuiteX448MLKEM1024AEGIS256())
	defer skSmall.Destroy()
	skLarge, _ := sealbox.GenerateKey(sealbox.SuiteP521MLKEM1024AEGIS256())
	defer skLarge.Destroy()

	verifySealCrossSuiteAndClose(t, skSmall, skLarge)
	verifySealPoisonAndDestroyedKeys(t, skSmall)
}

func verifySealCrossSuiteAndClose(t *testing.T, skSmall, skLarge *sealbox.PrivateKey) {
	t.Helper()
	var smallStream, largeStream bytes.Buffer
	sw1, _ := sealbox.NewStreamWriter(&smallStream, skSmall.PublicKey(), nil, nil)
	_ = sw1.Close()
	sw2, _ := sealbox.NewStreamWriter(&largeStream, skLarge.PublicKey(), nil, nil)
	_ = sw2.Close()

	if _, err := sealbox.NewStreamReader(bytes.NewReader(largeStream.Bytes()), skSmall, nil); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("small key reading large header err = %v, want ErrSuiteMismatch", err)
	}
	if _, err := sealbox.NewStreamReader(bytes.NewReader(smallStream.Bytes()), skLarge, nil); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("large key reading small header err = %v, want ErrSuiteMismatch", err)
	}
	sr, err := sealbox.NewStreamReader(bytes.NewReader(smallStream.Bytes()), skSmall, nil)
	if err != nil {
		t.Fatalf("NewStreamReader: %v", err)
	}
	_ = sr.Close()
	_ = sr.Close()
	if _, err := sr.Read(make([]byte, 4)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("Read after Close err = %v, want ErrInvalidInput", err)
	}
}

func verifySealPoisonAndDestroyedKeys(t *testing.T, skSmall *sealbox.PrivateKey) {
	t.Helper()
	ioErr := errors.New("broken pipe")
	specSmall, _ := pqc.LookupSuiteSpec(skSmall.SuiteID())
	fw := &sealFailAfterHeaderWriter{hdrBytes: 9 + specSmall.EncOrSaltSize + 4, err: ioErr}
	sw, err := sealbox.NewStreamWriter(fw, skSmall.PublicKey(), nil, &sealbox.StreamOptions{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewStreamWriter: %v", err)
	}
	_, _ = sw.Write([]byte("chunk"))
	if err := sw.Rekey(); !errors.Is(err, ioErr) {
		t.Fatalf("Rekey err = %v, want %v", err, ioErr)
	}
	if _, err := sw.Write([]byte("retry")); !errors.Is(err, ioErr) {
		t.Fatalf("poisoned Write err = %v, want %v", err, ioErr)
	}
	if err := sw.Close(); !errors.Is(err, ioErr) {
		t.Fatalf("poisoned Close err = %v, want %v", err, ioErr)
	}
	verifySealDestroyedAndZeroValues(t)
}

func verifySealDestroyedAndZeroValues(t *testing.T) {
	t.Helper()
	skDead, _ := sealbox.GenerateKey(sealbox.SuiteX448MLKEM1024AEGIS256())
	skDead.Destroy()
	if _, err := sealbox.Open(skDead, []byte("short"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Open err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := sealbox.NewStreamReader(bytes.NewReader([]byte("short")), skDead, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed NewStreamReader err = %v, want ErrKeyDestroyed", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroSuite sealbox.Suite
	if zeroSuite.Name() != "sealbox-invalid" || zeroSuite.SealOverhead() != 0 {
		t.Fatalf("zero Suite unexpected: %q %d", zeroSuite.Name(), zeroSuite.SealOverhead())
	}
	var zeroPK sealbox.PublicKey
	if _, err := sealbox.Seal(&zeroPK, []byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey Seal = %v, want ErrInvalidKey", err)
	}
	var zeroSK sealbox.PrivateKey
	if _, err := sealbox.Open(&zeroSK, []byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey Open = %v, want ErrInvalidKey", err)
	}
	var zeroSW sealbox.StreamWriter
	zeroSW.Destroy()
	if _, err := zeroSW.Write([]byte("x")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamWriter err = %v, want ErrInvalidInput", err)
	}
	var zeroSR sealbox.StreamReader
	_ = zeroSR.Close()
	if _, err := zeroSR.Read(make([]byte, 4)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamReader err = %v, want ErrInvalidInput", err)
	}
}
