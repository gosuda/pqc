package cascade

import (
	"bytes"
	"encoding/binary"
	"testing"
)

const maxFuzzInput = 65536

type cascadeSeedArtifacts struct {
	suite      Suite
	respKP     *StaticKeyPair
	cikF1      []byte
	cxxF1      []byte
	validFrame []byte
	i2rKey     [32]byte
	r2iKey     [32]byte
}

func mustOK(f *testing.F, label string, err error) {
	f.Helper()
	if err != nil {
		f.Fatalf("%s: %v", label, err)
	}
}

func newDeterministicStaticKeyPair(f *testing.F, suite Suite, salt byte) *StaticKeyPair {
	f.Helper()
	raw := make([]byte, StaticPrivateKeySize)
	copy(raw[:4], "GPCS")
	raw[4] = WireVersion
	raw[5] = 0x01
	binary.BigEndian.PutUint16(raw[6:8], uint16(suite.ID()))
	for i := 8; i < len(raw); i++ {
		raw[i] = byte(i) ^ salt
	}
	kp, err := ParseStaticKeyPair(suite, raw)
	mustOK(f, "ParseStaticKeyPair", err)
	return kp
}

func fixedFuzzSessionKeys() (i2r, r2i [32]byte) {
	for i := range i2r {
		i2r[i] = byte(0x41 + i)
		r2i[i] = byte(0x81 + i)
	}
	return i2r, r2i
}

func buildCIKSeed(f *testing.F, suite Suite, initKP, respKP *StaticKeyPair) []byte {
	f.Helper()
	hsI, err := NewInitiatorCIK(suite, initKP, respKP.PublicKey())
	mustOK(f, "NewInitiatorCIK", err)
	defer hsI.Destroy()
	hsR, err := NewResponderCIK(suite, respKP)
	mustOK(f, "NewResponderCIK", err)
	defer hsR.Destroy()

	cikF1, err := hsI.WriteMessage([]byte("f1"))
	mustOK(f, "WriteMessage(F1)", err)
	_, err = hsR.ReadMessage(cikF1)
	mustOK(f, "ReadMessage(F1)", err)
	return cikF1
}

func buildCascadeSeeds(f *testing.F, suite Suite, aad []byte) (*StaticKeyPair, cascadeSeedArtifacts) {
	f.Helper()
	initKP := newDeterministicStaticKeyPair(f, suite, 0x11)
	respKP := newDeterministicStaticKeyPair(f, suite, 0x22)
	cikF1 := buildCIKSeed(f, suite, initKP, respKP)

	i2rKey, r2iKey := fixedFuzzSessionKeys()
	initSess := newSession(sessionInit{suite: suite, initiator: true, i2r: i2rKey, r2i: r2iKey})
	defer initSess.Destroy()

	seedPT := []byte("transport-seed")
	validFrame, err := initSess.Seal(seedPT, aad)
	mustOK(f, "initSess.Seal", err)

	checkResp := newSession(sessionInit{suite: suite, initiator: false, i2r: i2rKey, r2i: r2iKey})
	gotPT, err := checkResp.Open(validFrame, aad)
	checkResp.Destroy()
	mustOK(f, "checkResp.Open", err)
	if !bytes.Equal(gotPT, seedPT) {
		f.Fatalf("seed transport frame plaintext mismatch: got %q, want %q", gotPT, seedPT)
	}

	hsCXX, err := NewInitiatorCXX(suite, initKP)
	mustOK(f, "NewInitiatorCXX", err)
	defer hsCXX.Destroy()
	cxxF1, err := hsCXX.WriteMessage(nil)
	mustOK(f, "CXX WriteMessage(F1)", err)

	return initKP, cascadeSeedArtifacts{
		suite:      suite,
		respKP:     respKP,
		cikF1:      cikF1,
		cxxF1:      cxxF1,
		validFrame: validFrame,
		i2rKey:     i2rKey,
		r2iKey:     r2iKey,
	}
}

func seedCascadeCorpus(f *testing.F, art cascadeSeedArtifacts) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated GPCP handshake header.
	f.Add([]byte("GPCP\x01\x01"))
	// Invalid magic and suite ID.
	f.Add([]byte("XXXX\x01\x01\xff\xff\x01\x00"))
	// Oversized GPCT ctLen header.
	oversized := make([]byte, TransportHeaderSize)
	copy(oversized[:4], "GPCT")
	oversized[4] = WireVersion
	binary.BigEndian.PutUint16(oversized[5:7], uint16(art.suite.ID()))
	oversized[7] = FrameData
	binary.BigEndian.PutUint32(oversized[26:30], 0xffffffff)
	f.Add(oversized)

	if pubBytes, err := art.respKP.PublicKey().MarshalBinary(); err == nil {
		f.Add(pubBytes)
	}
	if privBytes, err := art.respKP.MarshalBinary(); err == nil {
		f.Add(privBytes)
	}
	f.Add(art.cikF1)
	f.Add(art.cxxF1)
	f.Add(art.validFrame)
}

func FuzzCascadeParsers(f *testing.F) {
	suite := SuiteX448MLKEM1024AEGIS256()
	aad := []byte("cascade-fuzz-aad")
	initKP, art := buildCascadeSeeds(f, suite, aad)
	defer initKP.Destroy()
	defer art.respKP.Destroy()
	seedCascadeCorpus(f, art)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = ParseStaticPublicKey(suite, data)
		if kp, err := ParseStaticKeyPair(suite, data); err == nil {
			kp.Destroy()
		}
		if hs, err := NewResponderCIK(suite, art.respKP); err == nil {
			_, _ = hs.ReadMessage(data)
			hs.Destroy()
		}
		if hs, err := NewResponderCXX(suite, art.respKP); err == nil {
			_, _ = hs.ReadMessage(data)
			hs.Destroy()
		}
		respSess := newSession(sessionInit{suite: suite, initiator: false, i2r: art.i2rKey, r2i: art.r2iKey})
		_, _ = respSess.Open(data, aad)
		respSess.Destroy()
	})
}
