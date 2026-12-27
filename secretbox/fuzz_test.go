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
	key, err := secretbox.NewKey(suite, raw[:])
	if err != nil {
		f.Fatalf("NewKey: %v", err)
	}
	detKey, err := secretbox.NewDeterministicKey(raw[:])
	if err != nil {
		key.Destroy()
		f.Fatalf("NewDeterministicKey: %v", err)
	}
	return key, detKey
}

func makeValidSecretStream(f *testing.F, key *secretbox.Key, aad []byte) []byte {
	f.Helper()
	var buf bytes.Buffer
	sw, err := secretbox.NewStreamWriter(&buf, key, aad, &secretbox.StreamOptions{ChunkSize: 1024})
	if err != nil {
		f.Fatalf("NewStreamWriter: %v", err)
	}
	if _, err := sw.Write([]byte("secretstream-fuzz-payload")); err != nil {
		sw.Destroy()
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
	// Truncated header.
	f.Add([]byte("GPQC\x01\x01"))
	// Invalid magic and suite.
	f.Add([]byte("XXXX\x01\x01\xff\xff\x00"))
	// Oversized stream chunkSize header.
	oversized := make([]byte, 9+32+4)
	copy(oversized[:4], "GPQC")
	oversized[4] = pqc.WireVersion
	oversized[5] = uint8(pqc.KindSecretStream)
	binary.BigEndian.PutUint16(oversized[6:8], uint16(key.SuiteID()))
	binary.BigEndian.PutUint32(oversized[len(oversized)-4:], 0xffffffff)
	f.Add(oversized)

	ct, err := secretbox.Seal(key, []byte("secretbox-seed"), aad)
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
	suite := secretbox.SuiteAEGIS256CMT()
	key, detKey := newDeterministicSecretboxKeys(f, suite)
	defer key.Destroy()
	defer detKey.Destroy()
	aad := []byte("secretbox-fuzz-aad")
	seedSecretboxCorpus(f, key, detKey, aad)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = secretbox.Open(key, data, aad)
		_, _ = detKey.Open(data, aad)
		if k, err := suite.UnmarshalKey(data); err == nil {
			k.Destroy()
		}
		if dk, err := secretbox.ParseDeterministicKey(data); err == nil {
			dk.Destroy()
		}
		if sr, err := secretbox.NewStreamReader(bytes.NewReader(data), key, aad); err == nil {
			_, _ = io.ReadAll(sr)
			_ = sr.Close()
		}
	})
}
