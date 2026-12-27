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
	sigRaw := make([]byte, 8+spec.SigSKSize)
	copy(sigRaw[:4], "GPQK")
	sigRaw[4] = pqc.WireVersion
	sigRaw[5] = uint8(pqc.KeyKindAuthSK)
	binary.BigEndian.PutUint16(sigRaw[6:8], uint16(suite.ID()))
	for i := 8; i < len(sigRaw); i++ {
		sigRaw[i] = byte(i + 5)
	}
	senderSK, err := suite.UnmarshalSigningKey(sigRaw)
	if err != nil {
		f.Fatalf("UnmarshalSigningKey: %v", err)
	}

	recipRaw := make([]byte, 40)
	copy(recipRaw[:4], "GPQK")
	recipRaw[4] = pqc.WireVersion
	recipRaw[5] = uint8(pqc.KeyKindAuthRecipSK)
	binary.BigEndian.PutUint16(recipRaw[6:8], uint16(suite.ID()))
	for i := 8; i < len(recipRaw); i++ {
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
	opts := &authbox.StreamOptions{ChunkSize: 65536}
	sw, err := authbox.NewStreamWriter(&buf, senderSK, recipPK, aad, opts)
	if err != nil {
		f.Fatalf("NewStreamWriter: %v", err)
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
	// Truncated header.
	f.Add([]byte("GPQC\x01\x05\x02"))
	// Invalid magic and suite.
	f.Add([]byte("NOPE\x01\x05\xff\xff\x00\x00"))
	// Oversized stream chunkSize header.
	oversized := make([]byte, 9+recipSK.Suite().Spec().EncOrSaltSize+4)
	copy(oversized[:4], "GPQC")
	oversized[4] = pqc.WireVersion
	oversized[5] = uint8(pqc.KindAuthStream)
	binary.BigEndian.PutUint16(oversized[6:8], uint16(recipSK.SuiteID()))
	binary.BigEndian.PutUint32(oversized[len(oversized)-4:], 0xffffffff)
	f.Add(oversized)

	ct, err := authbox.Seal(senderSK, recipSK.PublicKey(), []byte("authbox-seed"), aad)
	if err != nil {
		f.Fatalf("Seal: %v", err)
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
	suite := authbox.SuiteMLDSA87Ed448X448MLKEM1024()
	senderSK, recipSK := newDeterministicAuthboxKeys(f, suite)
	defer senderSK.Destroy()
	defer recipSK.Destroy()
	aad := []byte("authbox-fuzz-aad")
	seedAuthboxCorpus(f, senderSK, recipSK, aad)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = authbox.Open(senderSK.VerifyKey(), recipSK, data, aad)
		fuzzAuthboxKeys(suite, data)
		if sr, err := authbox.NewStreamReader(bytes.NewReader(data), senderSK.VerifyKey(), recipSK, aad); err == nil {
			_, _ = io.ReadAll(sr)
			_ = sr.Close()
		}
	})
}
