package sealbox_test

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/sealbox"
)

func ExamplePublicKey_Seal() {
	sk, err := sealbox.GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	ct, err := sk.PublicKey().Seal([]byte("anonymous sealed message"), []byte("context"))
	if err != nil {
		panic(err)
	}
	pt, err := sk.Open(ct, []byte("context"))
	if err != nil {
		panic(err)
	}
	fmt.Printf("%s\n", pt)
	// Output:
	// anonymous sealed message
}

func TestBaselineSuitesRoundTripPSKAndStreaming(t *testing.T) {
	suites := []sealbox.Suite{
		sealbox.Default(),
		sealbox.NIST(),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			verifySealBoxSuite(t, s)
		})
	}
	for _, s := range suites {
		got, err := sealbox.SuiteByID(s.ID())
		if err != nil || got.ID() != s.ID() || got.Security() != s.Security() {
			t.Fatalf("SuiteByID(%#02x) = (%v, %v)", uint16(s.ID()), got, err)
		}
	}
	if _, err := sealbox.SuiteByID(pqc.SuiteSealBoxX448SNTRUP1277AEGIS256); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SuiteByID(non-baseline) = %v, want ErrUnsupportedSuite", err)
	}
}

func verifySealBoxSuiteSecurity(t *testing.T, s sealbox.Suite, sk *sealbox.PrivateKey) {
	t.Helper()
	if sk.Security() != s.Security() || sk.PublicKey().Security() != s.Security() {
		t.Fatalf("Security mismatch")
	}
	if s.ID() == pqc.SuiteSealBoxP521MLKEM1024XAES256GCM && s.Security().FIPS != pqc.FIPSDelegated {
		t.Fatalf("NIST suite should report delegated primitives")
	}
}

type sealPair struct {
	pk *sealbox.PublicKey
	sk *sealbox.PrivateKey
}

func verifySealBoxSuite(t *testing.T, s sealbox.Suite) {
	t.Helper()
	sk, err := s.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	otherSK, err := s.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey other: %v", err)
	}
	defer otherSK.Destroy()

	verifySealBoxSuiteSecurity(t, s, sk)
	pkParsed, skParsed := roundTripSealBoxKeys(t, s, sk)
	defer skParsed.Destroy()

	msg := []byte("sealed post-quantum payload")
	aad := []byte("envelope-aad")
	ct, err := pkParsed.Seal(msg, aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	if len(ct)-len(msg) != s.SealOverhead() {
		t.Fatalf("overhead = %d, want %d", len(ct)-len(msg), s.SealOverhead())
	}
	pt, err := skParsed.Open(ct, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("Open: %v", err)
	}

	pair := sealPair{pk: pkParsed, sk: skParsed}
	verifySealBoxAppendAndAlias(t, pair, msg, aad)
	verifySealBoxTampering(t, [2]*sealbox.PrivateKey{sk, otherSK}, ct, aad)
	verifySealBoxStreaming(t, pkParsed, skParsed, aad)
	verifySealBoxPSKModes(t, pair, aad)
}

func verifySealBoxAppendAndAlias(t *testing.T, pair sealPair, msg, aad []byte) {
	t.Helper()
	ct, err := pair.pk.AppendSeal([]byte("PRE:"), msg, aad)
	if err != nil || !bytes.HasPrefix(ct, []byte("PRE:")) {
		t.Fatalf("AppendSeal: %v", err)
	}
	pt, err := pair.sk.AppendOpen([]byte("OUT:"), ct[4:], aad)
	if err != nil || string(pt) != "OUT:"+string(msg) {
		t.Fatalf("AppendOpen = (%q, %v)", pt, err)
	}
	buf := make([]byte, len(ct)+128)
	copy(buf, msg)
	if _, err := pair.pk.AppendSeal(buf[:0], buf[:len(msg)], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping AppendSeal = %v, want ErrInvalidInput", err)
	}
	copy(buf, ct[4:])
	if _, err := pair.sk.AppendOpen(buf[:0], buf[:len(ct)-4], aad); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("overlapping AppendOpen = %v, want ErrInvalidInput", err)
	}
}

func genTestPSKs(t *testing.T) (psk1, pskCopy, psk2 *sealbox.PSK) {
	t.Helper()
	var err error
	if psk1, err = sealbox.GeneratePSK(); err != nil {
		t.Fatalf("GeneratePSK: %v", err)
	}
	t.Cleanup(psk1.Destroy)
	if psk2, err = sealbox.GeneratePSK(); err != nil {
		t.Fatalf("GeneratePSK 2: %v", err)
	}
	t.Cleanup(psk2.Destroy)
	rawPSK, err := psk1.ExportRaw()
	if err != nil || len(rawPSK) != sealbox.MinPSKSize {
		t.Fatalf("PSK.ExportRaw = (%d, %v)", len(rawPSK), err)
	}
	defer clear(rawPSK)
	if pskCopy, err = sealbox.ImportPSK(rawPSK); err != nil || !psk1.Equal(pskCopy) || psk1.Equal(psk2) {
		t.Fatalf("ImportPSK / Equal mismatch: %v", err)
	}
	t.Cleanup(pskCopy.Destroy)
	if _, err := sealbox.ImportPSK(rawPSK[:31]); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("short PSK err = %v, want ErrInvalidKey", err)
	}
	return psk1, pskCopy, psk2
}

func verifySealBoxPSKModes(t *testing.T, pair sealPair, aad []byte) {
	t.Helper()
	psk1, pskCopy, psk2 := genTestPSKs(t)

	msg := []byte("deniable psk-authenticated payload")
	pskCT, err := pair.pk.SealWithPSK(psk1, msg, aad)
	if err != nil {
		t.Fatalf("SealWithPSK: %v", err)
	}
	info, err := pqc.InspectPacket(pskCT)
	if err != nil || info.Mode != pqc.ModeSinglePSK || info.SuiteID != pair.pk.SuiteID() {
		t.Fatalf("InspectPacket(PSK) = (%+v, %v)", info, err)
	}
	pt, err := pair.sk.OpenWithPSK(pskCopy, pskCT, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("OpenWithPSK: %v", err)
	}
	verifySealBoxPSKSingleSeparation(t, pair, [2]*sealbox.PSK{psk1, psk2}, [2][]byte{pskCT, aad})
	verifySealBoxPSKStream(t, pair, [2]*sealbox.PSK{psk1, psk2}, aad)
}

func verifySealBoxPSKSingleSeparation(t *testing.T, pair sealPair, psks [2]*sealbox.PSK, ctAndAAD [2][]byte) {
	t.Helper()
	pskCT, aad := ctAndAAD[0], ctAndAAD[1]
	if _, err := pair.sk.OpenWithPSK(psks[1], pskCT, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong PSK OpenWithPSK = %v, want ErrOpenFailed", err)
	}
	if _, err := pair.sk.Open(pskCT, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("PSK ciphertext passed to Open = %v, want ErrOpenFailed", err)
	}
	anonCT, err := pair.pk.Seal([]byte("anon"), aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	if _, err := pair.sk.OpenWithPSK(psks[0], anonCT, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("anon ciphertext passed to OpenWithPSK = %v, want ErrOpenFailed", err)
	}
}

func writePSKStream(t *testing.T, pk *sealbox.PublicKey, psk *sealbox.PSK, aad []byte) (raw, want []byte) {
	t.Helper()
	var buf bytes.Buffer
	sw, err := pk.NewWriterWithPSKWithConfig(&buf, psk, aad, sealbox.WriterConfig{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewWriterWithPSK: %v", err)
	}
	want = bytes.Repeat([]byte("P"), 2500)
	if _, err := sw.Write(want[:1200]); err != nil {
		t.Fatalf("Write 1: %v", err)
	}
	if err := sw.Rekey(); err != nil {
		t.Fatalf("Rekey: %v", err)
	}
	if _, err := sw.Write(want[1200:]); err != nil {
		t.Fatalf("Write 2: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	return buf.Bytes(), want
}

func verifySealBoxPSKStream(t *testing.T, pair sealPair, psks [2]*sealbox.PSK, aad []byte) {
	t.Helper()
	raw, want := writePSKStream(t, pair.pk, psks[0], aad)
	info, err := pqc.InspectPacket(raw)
	if err != nil || info.Mode != pqc.ModeStreamPSK {
		t.Fatalf("InspectPacket(PSK stream) = (%+v, %v)", info, err)
	}
	sr, err := pair.sk.NewReaderWithPSK(bytes.NewReader(raw), psks[0], aad)
	if err != nil {
		t.Fatalf("NewReaderWithPSK: %v", err)
	}
	got, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(got, want) {
		t.Fatalf("PSK stream ReadAll mismatch: %v", err)
	}
	verifySealBoxPSKStreamCrossMode(t, pair, psks, [2][]byte{raw, aad})
}

func verifySealBoxPSKStreamCrossMode(t *testing.T, pair sealPair, psks [2]*sealbox.PSK, rawAndAAD [2][]byte) {
	t.Helper()
	raw, aad := rawAndAAD[0], rawAndAAD[1]
	if _, err := pair.sk.NewReaderWithPSK(bytes.NewReader(raw), psks[1], aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong PSK NewReaderWithPSK = %v, want ErrOpenFailed", err)
	}
	if _, err := pair.sk.NewReader(bytes.NewReader(raw), aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("PSK stream passed to NewReader = %v, want ErrOpenFailed", err)
	}
	var anonBuf bytes.Buffer
	asw, err := pair.pk.NewWriterWithConfig(&anonBuf, aad, sealbox.WriterConfig{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	_ = asw.Close()
	if _, err := pair.sk.NewReaderWithPSK(bytes.NewReader(anonBuf.Bytes()), psks[0], aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("anon stream passed to NewReaderWithPSK = %v, want ErrOpenFailed", err)
	}
}

func verifySealBoxKeyKindIsolation(t *testing.T, s sealbox.Suite, pkBin, skBin []byte) {
	t.Helper()
	if len(skBin) != 34 {
		t.Fatalf("v3 private key len = %d, want 34", len(skBin))
	}
	if _, err := s.ParsePublicKey(skBin); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("KeyKind confusion sk->pk err = %v, want ErrInvalidKey", err)
	}
	if _, err := s.ParsePrivateKey(pkBin); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("KeyKind confusion pk->sk err = %v, want ErrInvalidKey", err)
	}
}

func roundTripSealBoxKeys(t *testing.T, s sealbox.Suite, sk *sealbox.PrivateKey) (*sealbox.PublicKey, *sealbox.PrivateKey) {
	t.Helper()
	pkBin, err := sk.PublicKey().MarshalBinary()
	if err != nil {
		t.Fatalf("pk MarshalBinary: %v", err)
	}
	pkParsed, err := s.ParsePublicKey(pkBin)
	if err != nil || !pkParsed.Equal(sk.PublicKey()) {
		t.Fatalf("ParsePublicKey: %v", err)
	}
	skBin, err := sk.ExportBinary()
	if err != nil {
		t.Fatalf("sk ExportBinary: %v", err)
	}
	defer clear(skBin)
	verifySealBoxKeyKindIsolation(t, s, pkBin, skBin)
	skParsed, err := s.ParsePrivateKey(skBin)
	if err != nil || !skParsed.Equal(sk) {
		t.Fatalf("ParsePrivateKey: %v", err)
	}
	return pkParsed, skParsed
}

func verifySealBoxTampering(t *testing.T, keys [2]*sealbox.PrivateKey, ct, aad []byte) {
	t.Helper()
	sk, otherSK := keys[0], keys[1]
	if _, err := otherSK.Open(ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong key Open err = %v, want ErrOpenFailed", err)
	}
	badSuite := append([]byte(nil), ct...)
	badSuite[1] ^= 0x01
	if _, err := sk.Open(badSuite, aad); err == nil {
		t.Fatalf("tampered SuiteID unexpectedly opened")
	}
	badMode := append([]byte(nil), ct...)
	badMode[0] = (pqc.WireVersion << 4) | byte(pqc.ModeStream)
	if _, err := sk.Open(badMode, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("tampered Mode err = %v, want ErrOpenFailed", err)
	}
	badVer := append([]byte(nil), ct...)
	badVer[0] = (0x01 << 4) | byte(pqc.ModeSingle)
	if _, err := sk.Open(badVer, aad); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("tampered Version err = %v, want ErrUnsupportedSuite", err)
	}
}

func verifySealBoxStreaming(t *testing.T, pk *sealbox.PublicKey, sk *sealbox.PrivateKey, aad []byte) {
	t.Helper()
	verifyEmptySealStream(t, pk, sk, aad)
	wireBytes, want := writeSealStreamPayload(t, pk, aad)
	sr, err := sk.NewReader(bytes.NewReader(wireBytes), aad)
	if err != nil {
		t.Fatalf("NewReader: %v", err)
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
	ew, err := pk.NewWriterWithConfig(&emptyBuf, aad, sealbox.WriterConfig{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("empty NewWriter: %v", err)
	}
	if err := ew.Close(); err != nil {
		t.Fatalf("empty Close: %v", err)
	}
	er, err := sk.NewReader(bytes.NewReader(emptyBuf.Bytes()), aad)
	if err != nil {
		t.Fatalf("empty NewReader: %v", err)
	}
	out, err := io.ReadAll(er)
	if err != nil || len(out) != 0 {
		t.Fatalf("empty ReadAll = (%d, %v)", len(out), err)
	}
}

func verifySealStreamFrameAttacks(t *testing.T, sk *sealbox.PrivateKey, aad, raw []byte) {
	t.Helper()
	spec, _ := pqc.LookupSuiteSpec(sk.SuiteID())
	hdrLen := 2 + spec.EncOrSaltSize + 4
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
	sr, err := sk.NewReader(bytes.NewReader(data), aad)
	if err != nil {
		return err
	}
	_, err = io.ReadAll(sr)
	return err
}

func writeSealStreamPayload(t *testing.T, pk *sealbox.PublicKey, aad []byte) (wireBytes, want []byte) {
	t.Helper()
	var streamBuf bytes.Buffer
	sw, err := pk.NewWriterWithConfig(&streamBuf, aad, sealbox.WriterConfig{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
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

func TestNewCascadedSuiteValidation(t *testing.T) {
	if _, err := sealbox.NewCascadedSuite(pqc.SuiteSealBoxX448MLKEM1024AEGIS256, mlkem.MLKEM1024()); err != nil {
		t.Fatalf("valid NewCascadedSuite: %v", err)
	}
	if _, err := sealbox.NewCascadedSuite(pqc.SuiteSealBoxX448MLKEM1024AEGIS256, mlkem.MLKEM768()); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("mismatched stage err = %v, want ErrSuiteMismatch", err)
	}
	if _, err := sealbox.NewCascadedSuite(pqc.SuiteAuthBoxMLDSA87Ed448X448MLKEM1024, mlkem.MLKEM1024()); !errors.Is(err, pqc.ErrUnsupportedSuite) {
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
	skSmall, _ := sealbox.Default().GenerateKey()
	defer skSmall.Destroy()
	skLarge, _ := sealbox.NIST().GenerateKey()
	defer skLarge.Destroy()

	verifySealCrossSuiteAndClose(t, skSmall, skLarge)
	verifySealPoisonAndDestroyedKeys(t, skSmall)
}

func verifySealCrossSuiteAndClose(t *testing.T, skSmall, skLarge *sealbox.PrivateKey) {
	t.Helper()
	var smallStream, largeStream bytes.Buffer
	sw1, _ := skSmall.PublicKey().NewWriter(&smallStream, nil)
	_ = sw1.Close()
	sw2, _ := skLarge.PublicKey().NewWriter(&largeStream, nil)
	_ = sw2.Close()

	if _, err := skSmall.NewReader(bytes.NewReader(largeStream.Bytes()), nil); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("small key reading large header err = %v, want ErrSuiteMismatch", err)
	}
	if _, err := skLarge.NewReader(bytes.NewReader(smallStream.Bytes()), nil); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("large key reading small header err = %v, want ErrSuiteMismatch", err)
	}
	sr, err := skSmall.NewReader(bytes.NewReader(smallStream.Bytes()), nil)
	if err != nil {
		t.Fatalf("NewReader: %v", err)
	}
	_ = sr.Close()
	_ = sr.Close()
	if _, err := sr.Read(make([]byte, 4)); !errors.Is(err, pqc.ErrClosed) {
		t.Fatalf("Read after Close err = %v, want ErrClosed", err)
	}
}

func verifySealPoisonAndDestroyedKeys(t *testing.T, skSmall *sealbox.PrivateKey) {
	t.Helper()
	ioErr := errors.New("broken pipe")
	specSmall, _ := pqc.LookupSuiteSpec(skSmall.SuiteID())
	fw := &sealFailAfterHeaderWriter{hdrBytes: 2 + specSmall.EncOrSaltSize + 4, err: ioErr}
	sw, err := skSmall.PublicKey().NewWriterWithConfig(fw, nil, sealbox.WriterConfig{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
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
	skDead, _ := sealbox.GenerateKey()
	skDead.Destroy()
	if _, err := skDead.Open([]byte("short"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed Open err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := skDead.NewReader(bytes.NewReader([]byte("short")), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed NewReader err = %v, want ErrKeyDestroyed", err)
	}
	pskDead, _ := sealbox.GeneratePSK()
	pskDead.Destroy()
	if _, err := pskDead.ExportRaw(); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed PSK.ExportRaw err = %v, want ErrKeyDestroyed", err)
	}
	var nilPSK *sealbox.PSK
	if _, err := nilPSK.ExportRaw(); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("nil PSK.ExportRaw err = %v, want ErrInvalidKey", err)
	}
	skLive, _ := sealbox.GenerateKey()
	defer skLive.Destroy()
	if _, err := skLive.PublicKey().SealWithPSK(pskDead, []byte("x"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed PSK SealWithPSK err = %v, want ErrKeyDestroyed", err)
	}
	if _, err := skLive.OpenWithPSK(pskDead, []byte("short"), nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("destroyed PSK OpenWithPSK err = %v, want ErrKeyDestroyed", err)
	}
}

func TestZeroValueAndNilSafety(t *testing.T) {
	var zeroSuite sealbox.Suite
	if zeroSuite.Name() != "sealbox-invalid" || zeroSuite.SealOverhead() != 0 || zeroSuite.Security() != (pqc.Security{}) {
		t.Fatalf("zero Suite unexpected: %q %d %+v", zeroSuite.Name(), zeroSuite.SealOverhead(), zeroSuite.Security())
	}
	var zeroPK sealbox.PublicKey
	if _, err := zeroPK.Seal([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PublicKey Seal = %v, want ErrInvalidKey", err)
	}
	var zeroSK sealbox.PrivateKey
	if _, err := zeroSK.Open([]byte("x"), nil); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("zero PrivateKey Open = %v, want ErrInvalidKey", err)
	}
	var zeroPSK sealbox.PSK
	if zeroPSK.Equal(&zeroPSK) {
		t.Fatalf("zero PSK.Equal(self) = true, want false")
	}
	var zeroSW sealbox.StreamWriter
	_ = zeroSW.Abort()
	if _, err := zeroSW.Write([]byte("x")); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamWriter err = %v, want ErrInvalidInput", err)
	}
	var zeroSR sealbox.StreamReader
	_ = zeroSR.Close()
	if _, err := zeroSR.Read(make([]byte, 4)); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("zero StreamReader err = %v, want ErrInvalidInput", err)
	}
}

type countingSpyKEM struct {
	pqc.KEM
	decaps   atomic.Int64
	onDecaps func()
}

type countingSpyDecapsulator struct {
	pqc.KEMDecapsulator
	spy *countingSpyKEM
}

func (d *countingSpyDecapsulator) Decapsulate(ct []byte) ([]byte, error) {
	d.spy.decaps.Add(1)
	if d.spy.onDecaps != nil {
		d.spy.onDecaps()
	}
	return d.KEMDecapsulator.Decapsulate(ct)
}

func (s *countingSpyKEM) GenerateKey() (pqc.KEMDecapsulator, error) {
	dk, err := s.KEM.GenerateKey()
	if err != nil {
		return nil, err
	}
	return &countingSpyDecapsulator{KEMDecapsulator: dk, spy: s}, nil
}

func (s *countingSpyKEM) ExpandPrivateKey(seed []byte) (pqc.KEMDecapsulator, error) {
	dk, err := s.KEM.ExpandPrivateKey(seed)
	if err != nil {
		return nil, err
	}
	return &countingSpyDecapsulator{KEMDecapsulator: dk, spy: s}, nil
}

func TestInjectedKEMCanDestroyRecipientDuringOpen(t *testing.T) {
	spy := &countingSpyKEM{KEM: mlkem.MLKEM1024()}
	suite, err := sealbox.NewCascadedSuite(pqc.SuiteSealBoxX448MLKEM1024AEGIS256, spy)
	if err != nil {
		t.Fatal(err)
	}
	sk, err := suite.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	msg := []byte("in-flight open")
	ct, err := sk.PublicKey().Seal(msg, nil)
	if err != nil {
		sk.Destroy()
		t.Fatal(err)
	}
	spy.onDecaps = sk.Destroy
	done := make(chan error, 1)
	var wg sync.WaitGroup
	wg.Go(func() {
		pt, err := sk.Open(ct, nil)
		if err == nil && !bytes.Equal(pt, msg) {
			err = errors.New("plaintext mismatch")
		}
		done <- err
	})
	select {
	case err := <-done:
		wg.Wait()
		defer sk.Destroy()
		if err != nil {
			t.Fatal(err)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("injected KEM callback blocked destroying the recipient key")
	}
	if _, err := sk.Open(ct, nil); !errors.Is(err, pqc.ErrKeyDestroyed) {
		t.Fatalf("new Open = %v, want ErrKeyDestroyed", err)
	}
}

type earlyPSKTestEnv struct {
	sk       *sealbox.PrivateKey
	spy      *countingSpyKEM
	goodPSK  *sealbox.PSK
	wrongPSK *sealbox.PSK
	aad      []byte
}

func TestPSKEarlyRejectionSkipsPQDecapsulation(t *testing.T) {
	spy := &countingSpyKEM{KEM: mlkem.MLKEM1024()}
	suite, err := sealbox.NewCascadedSuite(pqc.SuiteSealBoxX448MLKEM1024AEGIS256, spy)
	if err != nil {
		t.Fatalf("NewCascadedSuite: %v", err)
	}
	sk, err := suite.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()

	goodPSK, _, wrongPSK := genTestPSKs(t)
	env := earlyPSKTestEnv{
		sk:       sk,
		spy:      spy,
		goodPSK:  goodPSK,
		wrongPSK: wrongPSK,
		aad:      []byte("early-psk-aad"),
	}
	verifySingleShotEarlyPSKReject(t, env)
	verifyStreamEarlyPSKReject(t, env)
}

func verifySingleShotEarlyPSKReject(t *testing.T, env earlyPSKTestEnv) {
	t.Helper()
	env.spy.decaps.Store(0)
	msg := []byte("early-psk-reject-payload")
	ct, err := env.sk.PublicKey().SealWithPSK(env.goodPSK, msg, env.aad)
	if err != nil {
		t.Fatalf("SealWithPSK: %v", err)
	}
	if _, err := env.sk.OpenWithPSK(env.wrongPSK, ct, env.aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong PSK OpenWithPSK err = %v, want ErrOpenFailed", err)
	}
	if got := env.spy.decaps.Load(); got != 0 {
		t.Fatalf("single-shot wrong PSK triggered %d PQ Decapsulate calls, want 0", got)
	}
	pt, err := env.sk.OpenWithPSK(env.goodPSK, ct, env.aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("valid PSK OpenWithPSK = (%q, %v)", pt, err)
	}
	if got := env.spy.decaps.Load(); got != 1 {
		t.Fatalf("single-shot valid PSK Decapsulate calls = %d, want 1", got)
	}
}

func verifyStreamEarlyPSKReject(t *testing.T, env earlyPSKTestEnv) {
	t.Helper()
	env.spy.decaps.Store(0)
	streamRaw, streamWant := writePSKStream(t, env.sk.PublicKey(), env.goodPSK, env.aad)
	if _, err := env.sk.NewReaderWithPSK(bytes.NewReader(streamRaw), env.wrongPSK, env.aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong PSK NewReaderWithPSK err = %v, want ErrOpenFailed", err)
	}
	if got := env.spy.decaps.Load(); got != 0 {
		t.Fatalf("stream wrong PSK triggered %d PQ Decapsulate calls, want 0", got)
	}
	sr, err := env.sk.NewReaderWithPSK(bytes.NewReader(streamRaw), env.goodPSK, env.aad)
	if err != nil {
		t.Fatalf("valid PSK NewReaderWithPSK: %v", err)
	}
	defer func() { _ = sr.Close() }()
	gotStream, err := io.ReadAll(sr)
	if err != nil || !bytes.Equal(gotStream, streamWant) {
		t.Fatalf("valid PSK stream ReadAll mismatch: %v", err)
	}
	if got := env.spy.decaps.Load(); got != 1 {
		t.Fatalf("stream valid PSK Decapsulate calls = %d, want 1", got)
	}
}

type sealChunkCapFixture struct {
	sk  *sealbox.PrivateKey
	psk *sealbox.PSK
	aad []byte
	msg []byte
}

func TestStreamReaderChunkSizeCap(t *testing.T) {
	sk, err := sealbox.GenerateKey()
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer sk.Destroy()
	psk, err := sealbox.ImportPSK(bytes.Repeat([]byte{0x5A}, 32))
	if err != nil {
		t.Fatalf("ImportPSK: %v", err)
	}
	defer psk.Destroy()

	fx := sealChunkCapFixture{
		sk:  sk,
		psk: psk,
		aad: []byte("seal-chunk-cap-aad"),
		msg: bytes.Repeat([]byte("K"), 5000),
	}
	verifySealAnonChunkCap(t, fx)
	verifySealPSKChunkCap(t, fx)
}

func verifySealAnonChunkCap(t *testing.T, fx sealChunkCapFixture) {
	t.Helper()
	var buf bytes.Buffer
	sw, err := fx.sk.PublicKey().NewWriterWithConfig(&buf, fx.aad, sealbox.WriterConfig{ChunkSize: 4096})
	if err != nil {
		t.Fatalf("NewWriter: %v", err)
	}
	if _, err := sw.Write(fx.msg); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	raw := buf.Bytes()
	if _, err := fx.sk.NewReaderWithConfig(bytes.NewReader(raw), fx.aad, sealbox.ReaderConfig{MaxChunkSize: 2048}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("NewReaderWithConfig(MaxChunkSize: 2048) on 4096 stream err = %v, want ErrInvalidInput", err)
	}
	for _, capBytes := range []int{4096, 8192} {
		sr, err := fx.sk.NewReaderWithConfig(bytes.NewReader(raw), fx.aad, sealbox.ReaderConfig{MaxChunkSize: capBytes})
		if err != nil {
			t.Fatalf("NewReaderWithConfig(MaxChunkSize: %d): %v", capBytes, err)
		}
		got, err := io.ReadAll(sr)
		if err != nil || !bytes.Equal(got, fx.msg) {
			t.Fatalf("ReadAll(cap=%d) mismatch: %v", capBytes, err)
		}
	}
}

func verifySealPSKChunkCap(t *testing.T, fx sealChunkCapFixture) {
	t.Helper()
	var buf bytes.Buffer
	sw, err := fx.sk.PublicKey().NewWriterWithPSKWithConfig(&buf, fx.psk, fx.aad, sealbox.WriterConfig{ChunkSize: 4096})
	if err != nil {
		t.Fatalf("NewWriterWithPSK: %v", err)
	}
	if _, err := sw.Write(fx.msg); err != nil {
		t.Fatalf("Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	raw := buf.Bytes()
	if _, err := fx.sk.NewReaderWithPSKWithConfig(bytes.NewReader(raw), fx.psk, fx.aad, sealbox.ReaderConfig{MaxChunkSize: 2048}); !errors.Is(err, pqc.ErrInvalidInput) {
		t.Fatalf("NewReaderWithPSKWithConfig(MaxChunkSize: 2048) on 4096 stream err = %v, want ErrInvalidInput", err)
	}
	for _, capBytes := range []int{4096, 8192} {
		sr, err := fx.sk.NewReaderWithPSKWithConfig(bytes.NewReader(raw), fx.psk, fx.aad, sealbox.ReaderConfig{MaxChunkSize: capBytes})
		if err != nil {
			t.Fatalf("NewReaderWithPSKWithConfig(MaxChunkSize: %d): %v", capBytes, err)
		}
		got, err := io.ReadAll(sr)
		if err != nil || !bytes.Equal(got, fx.msg) {
			t.Fatalf("PSK ReadAll(cap=%d) mismatch: %v", capBytes, err)
		}
	}
}
