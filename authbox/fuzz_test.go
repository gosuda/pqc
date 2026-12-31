package authbox_test

import (
	"bytes"
	"encoding/binary"
	"io"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
)

const maxFuzzInput = 65536

func newDeterministicAuthboxKeys(f *testing.F, suite authbox.Suite) (*authbox.SigningKey, *authbox.RecipientPrivateKey) {
	f.Helper()
	spec := suite.Spec()
	sigRaw := make([]byte, 2+spec.SigSKSize)
	sigRaw[0] = (pqc.WireVersion << 4) | byte(pqc.KeyKindAuthSK)
	sigRaw[1] = byte(suite.ID())
	for i := 2; i < len(sigRaw); i++ {
		sigRaw[i] = byte(i + 5)
	}
	senderSK, err := suite.UnmarshalSigningKey(sigRaw)
	if err != nil {
		f.Fatalf("UnmarshalSigningKey: %v", err)
	}

	recipRaw := make([]byte, 34)
	recipRaw[0] = (pqc.WireVersion << 4) | byte(pqc.KeyKindAuthRecipSK)
	recipRaw[1] = byte(suite.ID())
	for i := 2; i < len(recipRaw); i++ {
		recipRaw[i] = byte(i + 9)
	}
	recipSK, err := suite.UnmarshalRecipientPrivateKey(recipRaw)
	if err != nil {
		senderSK.Destroy()
		f.Fatalf("UnmarshalRecipientPrivateKey: %v", err)
	}
	return senderSK, recipSK
}

func makeValidAuthStream(f *testing.F, senderSK *authbox.SigningKey, recipPK *authbox.RecipientPublicKey, aad []byte) []byte {
	f.Helper()
	var buf bytes.Buffer
	sw, err := senderSK.NewWriterTo(&buf, recipPK, aad, authbox.WithChunkSize(65536))
	if err != nil {
		f.Fatalf("NewWriterTo: %v", err)
	}
	if _, err := sw.Write([]byte("authstream-fuzz-payload")); err != nil {
		sw.Destroy()
		f.Fatalf("StreamWriter.Write: %v", err)
	}
	if err := sw.Close(); err != nil {
		f.Fatalf("StreamWriter.Close: %v", err)
	}
	return buf.Bytes()
}

func seedAuthboxCorpus(f *testing.F, senderSK *authbox.SigningKey, recipSK *authbox.RecipientPrivateKey, aad []byte) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated v3 StartHeader.
	f.Add([]byte{0x30})
	// Legacy v2 header and an unassigned v3 suite.
	f.Add([]byte{0x20, 0x81})
	f.Add([]byte{0x30, 0xff})
	// Oversized stream chunkSize header.
	oversized := make([]byte, 2+recipSK.Suite().Spec().EncOrSaltSize+4)
	oversized[0] = (pqc.WireVersion << 4) | byte(pqc.ModeStream)
	oversized[1] = byte(recipSK.SuiteID())
	binary.BigEndian.PutUint32(oversized[len(oversized)-4:], 0xffffffff)
	f.Add(oversized)

	ct, err := senderSK.SealTo(recipSK.PublicKey(), []byte("authbox-seed"), aad)
	if err != nil {
		f.Fatalf("SealTo: %v", err)
	}
	f.Add(ct)
	streamBytes := makeValidAuthStream(f, senderSK, recipSK.PublicKey(), aad)
	f.Add(streamBytes)
	corrupted := append([]byte(nil), streamBytes...)
	corrupted[len(corrupted)-1] ^= 0xff
	f.Add(corrupted)
}

func fuzzAuthboxKeys(suite authbox.Suite, data []byte) {
	_, _ = suite.UnmarshalVerifyKey(data)
	if k, err := suite.UnmarshalSigningKey(data); err == nil {
		k.Destroy()
	}
	_, _ = suite.UnmarshalRecipientPublicKey(data)
	if k, err := suite.UnmarshalRecipientPrivateKey(data); err == nil {
		k.Destroy()
	}
}

func FuzzAuthboxOpenAndStream(f *testing.F) {
	suite := authbox.Default()
	senderSK, recipSK := newDeterministicAuthboxKeys(f, suite)
	defer senderSK.Destroy()
	defer recipSK.Destroy()
	aad := []byte("authbox-fuzz-aad")
	seedAuthboxCorpus(f, senderSK, recipSK, aad)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = recipSK.OpenFrom(senderSK.VerifyKey(), data, aad)
		fuzzAuthboxKeys(suite, data)
		if sr, err := recipSK.NewReaderFrom(bytes.NewReader(data), senderSK.VerifyKey(), aad); err == nil {
			_, _ = io.ReadAll(sr)
			_ = sr.Close()
		}
	})
}
