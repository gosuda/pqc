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

func ExampleSeal() {
	key, err := secretbox.GenerateKey(secretbox.SuiteAEGIS256CMT())
	if err != nil {
		panic(err)
	}
	defer key.Destroy()

	ct, err := secretbox.Seal(key, []byte("secret payload"), []byte("aad"))
	if err != nil {
		panic(err)
	}
	pt, err := secretbox.Open(key, ct, []byte("aad"))
	if err != nil {
		panic(err)
	}
	fmt.Printf("%s\n", pt)
	// Output:
	// secret payload
}

func TestAllSuitesRoundTripAndCommitment(t *testing.T) {
	suites := []secretbox.Suite{
		secretbox.SuiteAEGIS256CMT(),
		secretbox.SuiteXChaCha20Poly1305CTX(),
		secretbox.SuiteAES256GCMCTX(),
		secretbox.SuiteAES256GCMSIVCTX(),
		secretbox.SuiteAES256GCMSIVDetCTX(),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			verifySecretBoxSuite(t, s)
		})
	}
}

func verifySecretBoxSuite(t *testing.T, s secretbox.Suite) {
	t.Helper()
	k1, err := secretbox.GenerateKey(s)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer k1.Destroy()
	k2, err := secretbox.GenerateKey(s)
	if err != nil {
		t.Fatalf("GenerateKey k2: %v", err)
	}
	defer k2.Destroy()

	k1Parsed := roundTripSecretKey(t, s, k1, k2)
	defer k1Parsed.Destroy()

	msg := []byte("confidential post-quantum record")
	aad := []byte("record-metadata")
	ct := sealWithModeCheck(t, k1, msg, aad)

	pt, err := secretbox.Open(k1Parsed, ct, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("Open failed: %v", err)
	}
	verifySecretBoxTampering(t, [2]*secretbox.Key{k1, k2}, ct, aad)
}

func roundTripSecretKey(t *testing.T, s secretbox.Suite, k1, k2 *secretbox.Key) *secretbox.Key {
	t.Helper()
	encoded, err := k1.MarshalBinary()
	if err != nil {
		t.Fatalf("MarshalBinary: %v", err)
	}
	parsed, err := s.UnmarshalKey(encoded)
	if err != nil {
		t.Fatalf("UnmarshalKey: %v", err)
	}
	if !k1.Equal(parsed) || k1.Equal(k2) {
		t.Fatalf("Equal mismatch")
	}
	return parsed
}

func sealWithModeCheck(t *testing.T, k *secretbox.Key, msg, aad []byte) []byte {
	t.Helper()
	if k.SuiteID() == pqc.SuiteSecretBoxAES256GCMSIVDetCTX {
		if _, err := secretbox.Seal(k, msg, aad); !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("Seal on det suite err = %v, want ErrUnsupportedSuite", err)
		}
		ct, err := secretbox.SealDeterministic(k, msg, aad)
		if err != nil {
			t.Fatalf("SealDeterministic: %v", err)
		}
		ct2, err := secretbox.SealDeterministic(k, msg, aad)
		if err != nil || !bytes.Equal(ct, ct2) {
			t.Fatalf("deterministic seal must repeat identically")
		}
		return ct
	}
	if _, err := secretbox.SealDeterministic(k, msg, aad); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SealDeterministic on random suite err = %v, want ErrUnsupportedSuite", err)
	}
	ct, err := secretbox.Seal(k, msg, aad)
	if err != nil {
		t.Fatalf("Seal: %v", err)
	}
	return ct
}

func verifySecretBoxTampering(t *testing.T, keys [2]*secretbox.Key, ct, aad []byte) {
	t.Helper()
	k1, k2 := keys[0], keys[1]
	if _, err := secretbox.Open(k2, ct, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong key Open err = %v, want ErrOpenFailed", err)
	}
	if _, err := secretbox.Open(k1, ct, []byte("wrong-aad")); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("wrong AAD Open err = %v, want ErrOpenFailed", err)
	}
	downgraded := append([]byte(nil), ct...)
	downgraded[7] ^= 0x01
	if _, err := secretbox.Open(k1, downgraded, aad); err == nil {
		t.Fatalf("downgraded SuiteID unexpectedly succeeded")
	}
	badVer := append([]byte(nil), ct...)
	badVer[4] = 0x02
	if _, err := secretbox.Open(k1, badVer, aad); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("bad version err = %v, want ErrUnsupportedSuite", err)
	}
	badFlags := append([]byte(nil), ct...)
	badFlags[8] = 0x04
	if _, err := secretbox.Open(k1, badFlags, aad); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("bad flags err = %v, want ErrOpenFailed", err)
	}
}

func TestStreamAttacksAndEmptyStream(t *testing.T) {
	suites := []secretbox.Suite{
		secretbox.SuiteAEGIS256CMT(),
		secretbox.SuiteXChaCha20Poly1305CTX(),
		secretbox.SuiteAES256GCMCTX(),
		secretbox.SuiteAES256GCMSIVCTX(),
	}
	for _, s := range suites {
		t.Run(s.Name(), func(t *testing.T) {
			verifySecretStreamSuite(t, s)
		})
	}
}

func verifySecretStreamSuite(t *testing.T, s secretbox.Suite) {
	t.Helper()
	key, err := secretbox.GenerateKey(s)
	if err != nil {
		t.Fatalf("GenerateKey: %v", err)
	}
	defer key.Destroy()

	verifyEmptySecretStream(t, key)
	raw, want := writeMultiChunkSecretStream(t, key)
	sr, err := secretbox.NewStreamReader(bytes.NewReader(raw), key, []byte("aad"))
	if err != nil {
		t.Fatalf("NewStreamReader: %v", err)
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
	ew, err := secretbox.NewStreamWriter(&emptyBuf, key, []byte("empty"), &secretbox.StreamOptions{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("empty NewStreamWriter: %v", err)
	}
	if err := ew.Close(); err != nil {
		t.Fatalf("empty Close: %v", err)
	}
	er, err := secretbox.NewStreamReader(bytes.NewReader(emptyBuf.Bytes()), key, []byte("empty"))
	if err != nil {
		t.Fatalf("empty NewStreamReader: %v", err)
	}
	emptyOut, err := io.ReadAll(er)
	if err != nil || len(emptyOut) != 0 {
		t.Fatalf("empty ReadAll = (%d, %v)", len(emptyOut), err)
	}
}

func writeMultiChunkSecretStream(t *testing.T, key *secretbox.Key) (raw, want []byte) {
	t.Helper()
	var wireBuf bytes.Buffer
	sw, err := secretbox.NewStreamWriter(&wireBuf, key, []byte("aad"), &secretbox.StreamOptions{ChunkSize: 1024})
	if err != nil {
		t.Fatalf("NewStreamWriter: %v", err)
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
	spec, _ := pqc.LookupSuiteSpec(s.ID())
	hdrLen := 9 + 32 + 4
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
	sr, err := secretbox.NewStreamReader(bytes.NewReader(data), key, aad)
	if err != nil {
		return err
	}
	_, err = io.ReadAll(sr)
	return err
}
