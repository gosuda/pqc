package secretbox_test

import (
	"bytes"
	"encoding/binary"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/secretbox"
)

const maxFuzzInput = 65536

func newDeterministicSecretboxKeys(f *testing.F, suite secretbox.Suite) (*secretbox.Key, *secretbox.DeterministicKey) {
	f.Helper()
	var raw [secretbox.KeySize]byte
	for i := range raw {
		raw[i] = byte(i + 29)
	}
	key, err := suite.ImportKey(raw[:])
	if err != nil {
		f.Fatalf("ImportKey: %v", err)
	}
	detKey, err := secretbox.ImportDeterministicKey(raw[:])
	if err != nil {
		key.Destroy()
		f.Fatalf("ImportDeterministicKey: %v", err)
	}
	return key, detKey
}

func makeValidSecretStream(f *testing.F, key *secretbox.Key, aad []byte) []byte {
	f.Helper()
	var buf bytes.Buffer
	sw, err := key.NewWriterWithConfig(&buf, aad, secretbox.WriterConfig{ChunkSize: 1024})
	if err != nil {
		f.Fatalf("NewWriter: %v", err)
	}
	if _, err := sw.Write([]byte("secretstream-fuzz-payload")); err != nil {
		_ = sw.Abort()
		f.Fatalf("StreamWriter.Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		f.Fatalf("StreamWriter.Close: %v", err)
	}
	return buf.Bytes()
}

func seedSecretboxCorpus(f *testing.F, key *secretbox.Key, detKey *secretbox.DeterministicKey, aad []byte) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated v3 StartHeader.
	f.Add([]byte{0x30})
	// Invalid version and suite.
	f.Add([]byte{0x10, 0xff, 0x00, 0x01})
	// Oversized stream chunkSize header.
	oversized := make([]byte, 2+key.Suite().Spec().EncOrSaltSize+4)
	oversized[0] = (pqc.WireVersion << 4) | byte(pqc.ModeStream)
	oversized[1] = byte(key.SuiteID())
	binary.BigEndian.PutUint32(oversized[len(oversized)-4:], 0xffffffff)
	f.Add(oversized)

	ct, err := key.Seal([]byte("secretbox-seed"), aad)
	if err != nil {
		f.Fatalf("Seal: %v", err)
	}
	f.Add(ct)
	detCT, err := detKey.Seal([]byte("det-seed"), aad)
	if err != nil {
		f.Fatalf("DeterministicKey.Seal: %v", err)
	}
	f.Add(detCT)
	f.Add(makeValidSecretStream(f, key, aad))
}

func FuzzSecretboxOpenAndStream(f *testing.F) {
	suite := secretbox.Default()
	key, detKey := newDeterministicSecretboxKeys(f, suite)
	defer key.Destroy()
	defer detKey.Destroy()
	aad := []byte("secretbox-fuzz-aad")
	seedSecretboxCorpus(f, key, detKey, aad)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = key.Open(data, aad)
		_, _ = detKey.Open(data, aad)
		if k, err := suite.ParseKey(data); err == nil {
			k.Destroy()
		}
		if dk, err := secretbox.ParseDeterministicKey(data); err == nil {
			dk.Destroy()
		}
		if sr, err := key.NewReader(bytes.NewReader(data), aad); err == nil {
			_, _ = io.ReadAll(sr)
			_ = sr.Close()
		}
	})
}
