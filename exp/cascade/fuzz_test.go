package cascade_test

import (
	"encoding/binary"
	"testing"

	"gosuda.org/pqc/exp/cascade"
)

const maxFuzzInput = 65536

type cascadeSeedArtifacts struct {
	suite      cascade.Suite
	respKP     *cascade.StaticKeyPair
	cikF1      []byte
	cxxF1      []byte
	validFrame []byte
	respSess   *cascade.Session
}

func mustOK(f *testing.F, label string, err error) {
	f.Helper()
	if err != nil {
		f.Fatalf("%s: %v", label, err)
	}
}

func newDeterministicStaticKeyPair(f *testing.F, suite cascade.Suite, salt byte) *cascade.StaticKeyPair {
	f.Helper()
	raw := make([]byte, cascade.StaticPrivateKeySize)
	copy(raw[:4], "GPCS")
	raw[4] = cascade.WireVersion
	raw[5] = 0x01
	binary.BigEndian.PutUint16(raw[6:8], uint16(suite.ID()))
	for i := 8; i < len(raw); i++ {
		raw[i] = byte(i) ^ salt
	}
	kp, err := cascade.ParseStaticKeyPair(suite, raw)
	mustOK(f, "ParseStaticKeyPair", err)
	return kp
}

func buildCIKSeeds(f *testing.F, suite cascade.Suite, initKP, respKP *cascade.StaticKeyPair) (cikF1 []byte, initSess, respSess *cascade.Session) {
	f.Helper()
	hsI, err := cascade.NewInitiatorCIK(suite, initKP, respKP.PublicKey())
	mustOK(f, "NewInitiatorCIK", err)
	defer hsI.Destroy()
	hsR, err := cascade.NewResponderCIK(suite, respKP)
	mustOK(f, "NewResponderCIK", err)
	defer hsR.Destroy()

	cikF1, err = hsI.WriteMessage([]byte("f1"))
	mustOK(f, "WriteMessage(F1)", err)
	_, err = hsR.ReadMessage(cikF1)
	mustOK(f, "ReadMessage(F1)", err)
	cikF2, err := hsR.WriteMessage([]byte("f2"))
	mustOK(f, "WriteMessage(F2)", err)
	_, err = hsI.ReadMessage(cikF2)
	mustOK(f, "ReadMessage(F2)", err)

	initSess, err = hsI.Split()
	mustOK(f, "hsI.Split", err)
	respSess, err = hsR.Split()
	mustOK(f, "hsR.Split", err)
	return cikF1, initSess, respSess
}

func buildCascadeSeeds(f *testing.F, suite cascade.Suite, aad []byte) (*cascade.StaticKeyPair, cascadeSeedArtifacts) {
	f.Helper()
	initKP := newDeterministicStaticKeyPair(f, suite, 0x11)
	respKP := newDeterministicStaticKeyPair(f, suite, 0x22)
	cikF1, initSess, respSess := buildCIKSeeds(f, suite, initKP, respKP)
	defer initSess.Destroy()

	validFrame, err := initSess.Seal([]byte("transport-seed"), aad)
	mustOK(f, "initSess.Seal", err)

	hsCXX, err := cascade.NewInitiatorCXX(suite, initKP)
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
		respSess:   respSess,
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
	oversized := make([]byte, cascade.TransportHeaderSize)
	copy(oversized[:4], "GPCT")
	oversized[4] = cascade.WireVersion
	binary.BigEndian.PutUint16(oversized[5:7], uint16(art.suite.ID()))
	oversized[7] = cascade.FrameData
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
	suite := cascade.SuiteX448MLKEM1024AEGIS256()
	aad := []byte("cascade-fuzz-aad")
	initKP, art := buildCascadeSeeds(f, suite, aad)
	defer initKP.Destroy()
	defer art.respKP.Destroy()
	defer art.respSess.Destroy()
	seedCascadeCorpus(f, art)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = cascade.ParseStaticPublicKey(suite, data)
		if kp, err := cascade.ParseStaticKeyPair(suite, data); err == nil {
			kp.Destroy()
		}
		if hs, err := cascade.NewResponderCIK(suite, art.respKP); err == nil {
			_, _ = hs.ReadMessage(data)
			hs.Destroy()
		}
		if hs, err := cascade.NewResponderCXX(suite, art.respKP); err == nil {
			_, _ = hs.ReadMessage(data)
			hs.Destroy()
		}
		_, _ = art.respSess.Open(data, aad)
	})
}
