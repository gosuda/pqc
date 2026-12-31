package authbox

import (
	"bytes"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"testing"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/boxaead"
	"gosuda.org/pqc/internal/cascade"
	"gosuda.org/pqc/kem/hqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/kem/sntrup"
	"gosuda.org/pqc/sign/slhdsa"
)

const (
	slhTestPKSize    = 64
	slhTestSeedSize  = 96
	slhTestSigSize   = 29792
	slhTestChunkSize = 65536
)

type slhProfileTest struct {
	id     byte
	alg    uint16
	params slhdsa.Parameters
	first  pqc.KEM
	encLen int
	tagLen int
	pkLen  int
}

func slhTestProfiles() [2]slhProfileTest {
	return [2]slhProfileTest{
		{0x44, 0x002b, slhdsa.SLHDSASHAKE_256s(), mlkem.MLKEM1024(), 16141, 48, 8861},
		{0x45, 0x0025, slhdsa.SLHDSASHA2_256s(), sntrup.SNTRUP1277(), 16388, 32, 9360},
	}
}

func (p slhProfileTest) suite(t testing.TB) Suite {
	t.Helper()
	s, err := NewSLHDSACascadedSuite(pqc.SuiteID(p.id), p.first, hqc.HQC5())
	if err != nil {
		t.Fatal(err)
	}
	return s
}

func TestSLHDSAConstructorIsolation(t *testing.T) {
	if _, err := NewSLHDSACascadedSuite(Default().ID(), mlkem.MLKEM1024()); !errors.Is(err, pqc.ErrUnsupportedSuite) {
		t.Fatalf("SLH constructor accepted baseline: %v", err)
	}
	for _, p := range slhTestProfiles() {
		id := pqc.SuiteID(p.id)
		if _, err := SuiteByID(id); !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("SuiteByID(%#x) accepted opt-in suite: %v", id, err)
		}
		if _, err := NewCascadedSuite(id, p.first, hqc.HQC5()); !errors.Is(err, pqc.ErrUnsupportedSuite) {
			t.Fatalf("ML-DSA constructor accepted %#x: %v", id, err)
		}
		if _, err := NewSLHDSACascadedSuite(id, hqc.HQC5(), p.first); err == nil {
			t.Fatalf("SLH constructor accepted reversed stages for %#x", id)
		}
	}
}

type slhKeyGenVector struct {
	ParameterSet string `json:"parameterSet"`
	Seed         string `json:"seed"`
	SK           string `json:"sk"`
	PK           string `json:"pk"`
}

func slhKeyGenVectors(t *testing.T) []slhKeyGenVector {
	t.Helper()
	data, err := os.ReadFile("../sign/slhdsa/testdata/acvp_slhdsa.json")
	if err != nil {
		t.Fatal(err)
	}
	var vectors struct {
		KeyGen []slhKeyGenVector `json:"keygen"`
	}
	if err := json.Unmarshal(data, &vectors); err != nil {
		t.Fatal(err)
	}
	return vectors.KeyGen
}

func TestSLHDSAACVPAndAuthboxBinding(t *testing.T) {
	t.Parallel()
	vectors := slhKeyGenVectors(t)
	profiles := slhTestProfiles()
	for i, p := range profiles {
		t.Run(p.params.String(), func(t *testing.T) {
			t.Parallel()
			suite, other := p.suite(t), profiles[1-i].suite(t)
			for _, v := range vectors {
				if v.ParameterSet == p.params.String() {
					sender := verifySLHKeyGen(t, slhFixture{profile: p, suite: suite, other: other}, v)
					verifySLHSingle(t, slhFixture{profile: p, suite: suite, other: other}, sender)
					return
				}
			}
			t.Fatal("missing ACVP KeyGen vector")
		})
	}
}

type slhFixture struct {
	profile slhProfileTest
	suite   Suite
	other   Suite
}

type slhKeyEncoding struct {
	seed []byte
	pk   []byte
}

func verifySLHKeyGen(t *testing.T, f slhFixture, v slhKeyGenVector) *SigningKey {
	t.Helper()
	seed := append([]byte{0x35, f.profile.id}, decodeSLHHex(t, v.Seed)...)
	defer clear(seed)
	wantPK := append([]byte{0x34, f.profile.id}, decodeSLHHex(t, v.PK)...)
	if len(seed) != 2+slhTestSeedSize || len(wantPK) != 2+slhTestPKSize {
		t.Fatal("incorrect ACVP key lengths")
	}
	sender, err := f.suite.UnmarshalSigningKey(seed)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(sender.Destroy)
	verifySLHSigningSeed(t, sender, seed)
	gotPK, err := sender.VerifyKey().MarshalBinary()
	if err != nil || !bytes.Equal(gotPK, wantPK) {
		t.Fatalf("Authbox verification key does not match ACVP: %v", err)
	}
	vk, err := f.suite.UnmarshalVerifyKey(wantPK)
	if err != nil || !vk.Equal(sender.VerifyKey()) {
		t.Fatalf("Authbox verification key round trip: %v", err)
	}
	assertSLHKeyRejects(t, f, slhKeyEncoding{seed, wantPK}, v.SK)
	return sender
}

func verifySLHSigningSeed(t *testing.T, sender *SigningKey, seed []byte) {
	t.Helper()
	got, err := sender.MarshalBinary()
	defer clear(got)
	if err != nil || !bytes.Equal(got, seed) {
		t.Fatalf("Authbox signing seed round trip: %v", err)
	}
}

func assertSLHKeyRejects(t *testing.T, f slhFixture, keys slhKeyEncoding, expandedHex string) {
	t.Helper()
	if _, err := f.other.UnmarshalSigningKey(keys.seed); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("cross-suite signing key: %v", err)
	}
	if _, err := f.other.UnmarshalVerifyKey(keys.pk); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("cross-suite verify key: %v", err)
	}
	expanded := append([]byte{0x35, f.profile.id}, decodeSLHHex(t, expandedHex)...)
	defer clear(expanded)
	if _, err := f.suite.UnmarshalSigningKey(expanded); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("expanded signing key: %v", err)
	}
	if _, err := f.suite.UnmarshalSigningKey(keys.seed[:len(keys.seed)-1]); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("truncated signing seed: %v", err)
	}
	legacy := bytes.Clone(keys.pk)
	legacy[0] = 0x24
	if _, err := f.suite.UnmarshalVerifyKey(legacy); !errors.Is(err, pqc.ErrInvalidKey) {
		t.Fatalf("v2 verify key: %v", err)
	}
}

func decodeSLHHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func verifySLHSingle(t *testing.T, f slhFixture, sender *SigningKey) {
	t.Helper()
	recip := newSLHTestRecipient(t, f.suite)
	pk, sk := roundTripSLHRecipient(t, f, recip)
	aad, msg := []byte("SLH Authbox AAD"), []byte("SLH Authbox plaintext")
	ct, err := sender.SealTo(pk, msg, aad)
	if err != nil {
		t.Fatal(err)
	}
	p := f.profile
	if len(ct) != 2+p.encLen+slhTestSigSize+len(msg)+p.tagLen || ct[0] != 0x30 || ct[1] != p.id {
		t.Fatal("unexpected v3 single-shot wire layout")
	}
	pt, err := sk.OpenFrom(sender.VerifyKey(), ct, aad)
	if err != nil || !bytes.Equal(pt, msg) {
		t.Fatalf("OpenFrom: %v", err)
	}
	verifyRawSLHBinding(t, p, sk, innerTestReq{senderVK: sender.VerifyKey().rawBytes, aad: aad, payload: ct})
	verifySLHSingleRejections(t, p, ct, func(packet []byte) error {
		_, err := sk.OpenFrom(sender.VerifyKey(), packet, aad)
		return err
	})
}

func verifySLHSingleRejections(t *testing.T, p slhProfileTest, ct []byte, open func([]byte) error) {
	t.Helper()
	if err := open(ct[:2+p.encLen]); !errors.Is(err, pqc.ErrOpenFailed) {
		t.Fatalf("truncated ciphertext: %v", err)
	}
	for _, offset := range []int{2 + p.encLen - 1, len(ct) - 1} {
		ct[offset] ^= 1
		if err := open(ct); !errors.Is(err, pqc.ErrOpenFailed) {
			t.Fatalf("corrupted tag at byte %d: %v", offset, err)
		}
		ct[offset] ^= 1
	}
	ct[1] ^= 1
	if err := open(ct); !errors.Is(err, pqc.ErrSuiteMismatch) {
		t.Fatalf("cross-suite ciphertext: %v", err)
	}
}

func newSLHTestRecipient(t testing.TB, s Suite) *RecipientPrivateKey {
	t.Helper()
	recip, err := s.GenerateRecipientKey()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(recip.Destroy)
	return recip
}

func roundTripSLHRecipient(t *testing.T, f slhFixture, recip *RecipientPrivateKey) (*RecipientPublicKey, *RecipientPrivateKey) {
	t.Helper()
	pkBin, err := recip.PublicKey().MarshalBinary()
	if err != nil || len(pkBin) != 2+f.profile.pkLen || pkBin[0] != 0x36 || pkBin[1] != f.profile.id {
		t.Fatalf("recipient public key layout: %v", err)
	}
	pk, err := f.suite.UnmarshalRecipientPublicKey(pkBin)
	if err != nil || !pk.Equal(recip.PublicKey()) {
		t.Fatalf("recipient public key round trip: %v", err)
	}
	return pk, roundTripSLHRecipientSeed(t, f, recip)
}

func roundTripSLHRecipientSeed(t *testing.T, f slhFixture, recip *RecipientPrivateKey) *RecipientPrivateKey {
	t.Helper()
	skBin, err := recip.MarshalBinary()
	defer clear(skBin)
	if err != nil || len(skBin) != 34 || skBin[0] != 0x37 || skBin[1] != f.profile.id {
		t.Fatalf("recipient private key layout: %v", err)
	}
	sk, err := f.suite.UnmarshalRecipientPrivateKey(skBin)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(sk.Destroy)
	return sk
}

func verifyRawSLHBinding(t *testing.T, p slhProfileTest, recip *RecipientPrivateKey, req innerTestReq) {
	t.Helper()
	headerEnd := 2 + p.encLen
	recip.mu.RLock()
	or, err := cascade.OpenHeader(recip.raw, req.payload[2:headerEnd], cascade.HeaderParams{
		Header2: req.payload[:2], UserAAD: req.aad, SenderVK: req.senderVK,
	})
	recip.mu.RUnlock()
	if err != nil {
		t.Fatal(err)
	}
	defer or.Destroy()
	inner, err := boxaead.OpenSingle(boxaead.Op{
		AEADID: recip.suite.Spec().AEAD, Key: &or.DEMKey, Nonce: or.DEMNonce, AAD: or.TranscriptHash[:],
	}, nil, req.payload[headerEnd:])
	if err != nil || len(inner) < slhTestSigSize {
		t.Fatalf("open raw signature payload: %v", err)
	}
	defer clear(inner)
	pk, err := slhdsa.NewPublicKey(p.params, req.senderVK)
	if err != nil {
		t.Fatal(err)
	}
	// Rebuild the binding from the real envelope without the Authbox signer or binding helper.
	pt := inner[slhTestSigSize:]
	ptHash := sha3.Sum512(pt)
	bind := append([]byte("gosuda.org/pqc/authbox/sig/v3"), or.TranscriptHash[:]...)
	bind = append(bind, recip.pub.raw.PKHash[:]...)
	bind = binary.BigEndian.AppendUint64(bind, uint64(len(req.senderVK)))
	bind = append(bind, req.senderVK...)
	bind = binary.BigEndian.AppendUint64(bind, uint64(len(pt)))
	digest := sha3.Sum512(append(bind, ptHash[:]...))
	if err := slhdsa.Verify(pk, digest[:], inner[:slhTestSigSize], &pqc.SignOptions{Context: "gosuda.org/pqc/authbox/v3"}); err != nil {
		t.Fatalf("raw pure SLH-DSA verification of Authbox signature: %v", err)
	}
}
