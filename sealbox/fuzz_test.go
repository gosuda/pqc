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

func newDeterministicSealboxKey(f *testing.F, suite sealbox.Suite) (*sealbox.PrivateKey, *sealbox.PSK) {
	f.Helper()
	raw := make([]byte, 34)
	raw[0] = (pqc.WireVersion << 4) | byte(pqc.KeyKindSealSK)
	raw[1] = byte(suite.ID())
	for i := 2; i < len(raw); i++ {
		raw[i] = byte(i + 1)
	}
	sk, err := suite.ParsePrivateKey(raw)
	if err != nil {
		f.Fatalf("ParsePrivateKey: %v", err)
	}
	var pskRaw [sealbox.MinPSKSize]byte
	for i := range pskRaw {
		pskRaw[i] = byte(i + 11)
	}
	psk, err := sealbox.ImportPSK(pskRaw[:])
	if err != nil {
		sk.Destroy()
		f.Fatalf("ImportPSK: %v", err)
	}
	return sk, psk
}

func makeValidSealStream(f *testing.F, pk *sealbox.PublicKey, psk *sealbox.PSK, aad []byte) []byte {
	f.Helper()
	var buf bytes.Buffer
	var sw *sealbox.StreamWriter
	var err error
	cfg := sealbox.WriterConfig{ChunkSize: 1024}
	if psk != nil {
		sw, err = pk.NewWriterWithPSKWithConfig(&buf, psk, aad, cfg)
	} else {
		sw, err = pk.NewWriterWithConfig(&buf, aad, cfg)
	}
	if err != nil {
		f.Fatalf("NewWriter: %v", err)
	}
	if _, err := sw.Write([]byte("fuzz-stream-payload")); err != nil {
		_ = sw.Abort()
		f.Fatalf("StreamWriter.Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		f.Fatalf("StreamWriter.Close: %v", err)
	}
	return buf.Bytes()
}

func seedSealboxCorpus(f *testing.F, sk *sealbox.PrivateKey, psk *sealbox.PSK, aad []byte) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated v3 StartHeader.
	f.Add([]byte{0x30})
	// Invalid version and unknown suite ID.
	f.Add([]byte{0x10, 0xff, 0x00, 0x01})
	// Oversized stream chunkSize header.
	oversized := make([]byte, 2+sk.Suite().Spec().EncOrSaltSize+4)
	oversized[0] = (pqc.WireVersion << 4) | byte(pqc.ModeStream)
	oversized[1] = byte(sk.SuiteID())
	binary.BigEndian.PutUint32(oversized[len(oversized)-4:], 0xffffffff)
	f.Add(oversized)

	ct, err := sk.PublicKey().Seal([]byte("fuzz-seed"), aad)
	if err != nil {
		f.Fatalf("Seal: %v", err)
	}
	f.Add(ct)
	corrupted := append([]byte(nil), ct...)
	corrupted[len(corrupted)-1] ^= 0x01
	f.Add(corrupted)
	f.Add(makeValidSealStream(f, sk.PublicKey(), nil, aad))

	pskCT, err := sk.PublicKey().SealWithPSK(psk, []byte("fuzz-psk-seed"), aad)
	if err != nil {
		f.Fatalf("SealWithPSK: %v", err)
	}
	f.Add(pskCT)
	f.Add(makeValidSealStream(f, sk.PublicKey(), psk, aad))
}

func FuzzSealboxOpen(f *testing.F) {
	suite := sealbox.Default()
	sk, psk := newDeterministicSealboxKey(f, suite)
	defer sk.Destroy()
	defer psk.Destroy()
	aad := []byte("sealbox-fuzz-aad")
	seedSealboxCorpus(f, sk, psk, aad)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = sk.Open(data, aad)
		_, _ = sk.OpenWithPSK(psk, data, aad)
		_, _ = suite.ParsePublicKey(data)
		if k, err := suite.ParsePrivateKey(data); err == nil {
			k.Destroy()
		}
		if sr, err := sk.NewReader(bytes.NewReader(data), aad); err == nil {
			_, _ = io.ReadAll(sr)
			_ = sr.Close()
		}
		if sr, err := sk.NewReaderWithPSK(bytes.NewReader(data), psk, aad); err == nil {
			_, _ = io.ReadAll(sr)
			_ = sr.Close()
		}
	})
}
