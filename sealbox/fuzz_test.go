package sealbox_test

import (
	"bytes"
	"encoding/binary"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sealbox"
)

const maxFuzzInput = 65536

func newDeterministicSealboxKey(f *testing.F, suite sealbox.Suite) *sealbox.PrivateKey {
	f.Helper()
	raw := make([]byte, 40)
	copy(raw[:4], "GPQK")
	raw[4] = pqc.WireVersion
	raw[5] = uint8(pqc.KeyKindSealSK)
	binary.BigEndian.PutUint16(raw[6:8], uint16(suite.ID()))
	for i := 8; i < len(raw); i++ {
		raw[i] = byte(i + 1)
	}
	sk, err := suite.UnmarshalPrivateKey(raw)
	if err != nil {
		f.Fatalf("UnmarshalPrivateKey: %v", err)
	}
	return sk
}

func makeValidSealStream(f *testing.F, pk *sealbox.PublicKey, aad []byte) []byte {
	f.Helper()
	var buf bytes.Buffer
	sw, err := sealbox.NewStreamWriter(&buf, pk, aad, &sealbox.StreamOptions{ChunkSize: 1024})
	if err != nil {
		f.Fatalf("NewStreamWriter: %v", err)
	}
	if _, err := sw.Write([]byte("fuzz-stream-payload")); err != nil {
		sw.Destroy()
		f.Fatalf("StreamWriter.Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		f.Fatalf("StreamWriter.Close: %v", err)
	}
	return buf.Bytes()
}

func seedSealboxCorpus(f *testing.F, sk *sealbox.PrivateKey, aad []byte) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated GPQC header.
	f.Add([]byte("GPQC\x01\x03\x01"))
	// Invalid magic and unknown suite ID.
	f.Add([]byte("BAD!\x01\x03\xff\xff\x00\x00\x00\x00"))
	// Oversized stream chunkSize header.
	oversized := make([]byte, 9+sk.Suite().Spec().EncOrSaltSize+4)
	copy(oversized[:4], "GPQC")
	oversized[4] = pqc.WireVersion
	oversized[5] = uint8(pqc.KindSealStream)
	binary.BigEndian.PutUint16(oversized[6:8], uint16(sk.SuiteID()))
	binary.BigEndian.PutUint32(oversized[len(oversized)-4:], 0xffffffff)
	f.Add(oversized)

	ct, err := sealbox.Seal(sk.PublicKey(), []byte("fuzz-seed"), aad)
	if err != nil {
		f.Fatalf("Seal: %v", err)
	}
	f.Add(ct)
	corrupted := append([]byte(nil), ct...)
	corrupted[len(corrupted)-1] ^= 0x01
	f.Add(corrupted)
	f.Add(makeValidSealStream(f, sk.PublicKey(), aad))
}

func FuzzSealboxOpen(f *testing.F) {
	suite := sealbox.SuiteX448MLKEM1024AEGIS256()
	sk := newDeterministicSealboxKey(f, suite)
	defer sk.Destroy()
	aad := []byte("sealbox-fuzz-aad")
	seedSealboxCorpus(f, sk, aad)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = sealbox.Open(sk, data, aad)
		_, _ = suite.UnmarshalPublicKey(data)
		if k, err := suite.UnmarshalPrivateKey(data); err == nil {
			k.Destroy()
		}
		if sr, err := sealbox.NewStreamReader(bytes.NewReader(data), sk, aad); err == nil {
			_, _ = io.ReadAll(sr)
			_ = sr.Close()
		}
	})
}
