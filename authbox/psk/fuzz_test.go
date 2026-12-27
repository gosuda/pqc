package psk_test

import (
	"encoding/binary"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox/psk"
)

const maxFuzzInput = 65536

func newDeterministicPSKMaterial(f *testing.F, suite psk.Suite) (*psk.PSK, *psk.RecipientPrivateKey) {
	f.Helper()
	var pskRaw [psk.PSKSize]byte
	for i := range pskRaw {
		pskRaw[i] = byte(i + 11)
	}
	key, err := psk.NewPSK(suite, pskRaw[:])
	if err != nil {
		f.Fatalf("NewPSK: %v", err)
	}
	recipRaw := make([]byte, 40)
	copy(recipRaw[:4], "GPQK")
	recipRaw[4] = pqc.WireVersion
	recipRaw[5] = uint8(pqc.KeyKindAuthPSKRecipSK)
	binary.BigEndian.PutUint16(recipRaw[6:8], uint16(suite.ID()))
	for i := 8; i < len(recipRaw); i++ {
		recipRaw[i] = byte(i + 17)
	}
	recipSK, err := suite.UnmarshalRecipientPrivateKey(recipRaw)
	if err != nil {
		key.Destroy()
		f.Fatalf("UnmarshalRecipientPrivateKey: %v", err)
	}
	return key, recipSK
}

type pskFuzzEnv struct {
	suite   psk.Suite
	key     *psk.PSK
	recipSK *psk.RecipientPrivateKey
	pskID   []byte
	aad     []byte
}

func seedPSKCorpus(f *testing.F, env pskFuzzEnv) {
	f.Helper()
	f.Add([]byte(nil))
	f.Add([]byte{})
	// Truncated header.
	f.Add([]byte("GPQC\x01\x07\x02"))
	// Invalid magic and suite.
	f.Add([]byte("BAD!\x01\x07\xff\xff\x00\x01\x02\x03"))
	// Valid header prefix with oversized/garbage payload.
	garbage := make([]byte, 9+env.recipSK.Suite().Spec().EncOrSaltSize+64)
	copy(garbage[:4], "GPQC")
	garbage[4] = pqc.WireVersion
	garbage[5] = uint8(pqc.KindAuthBoxPSK)
	binary.BigEndian.PutUint16(garbage[6:8], uint16(env.recipSK.SuiteID()))
	for i := 9; i < len(garbage); i++ {
		garbage[i] = 0xff
	}
	f.Add(garbage)

	ct, err := psk.Seal(env.key, env.recipSK.PublicKey(), env.pskID, []byte("psk-fuzz-seed"), env.aad)
	if err != nil {
		f.Fatalf("Seal: %v", err)
	}
	f.Add(ct)
	corrupted := append([]byte(nil), ct...)
	corrupted[len(corrupted)-1] ^= 0x80
	f.Add(corrupted)
}

func FuzzPSKOpen(f *testing.F) {
	suite := psk.SuiteX448MLKEM1024AEGIS256()
	key, recipSK := newDeterministicPSKMaterial(f, suite)
	defer key.Destroy()
	defer recipSK.Destroy()
	env := pskFuzzEnv{
		suite:   suite,
		key:     key,
		recipSK: recipSK,
		pskID:   []byte("fuzz-psk-id"),
		aad:     []byte("fuzz-psk-aad"),
	}
	seedPSKCorpus(f, env)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > maxFuzzInput {
			return
		}
		_, _ = psk.Open(env.key, env.recipSK, env.pskID, data, env.aad)
		if k, err := env.suite.UnmarshalPSK(data); err == nil {
			k.Destroy()
		}
		_, _ = env.suite.UnmarshalRecipientPublicKey(data)
		if k, err := env.suite.UnmarshalRecipientPrivateKey(data); err == nil {
			k.Destroy()
		}
	})
}
