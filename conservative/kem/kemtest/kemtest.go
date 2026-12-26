// Package kemtest provides Tier 2 deterministic encapsulation and META.yml digest
// helpers for known-answer testing. It must only be imported by *_test.go files.
package kemtest

import (
	"bytes"
	"crypto"
	"crypto/sha256"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"os"
	"strings"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/kemdet"
)

// TestVectorIterations is the normative count of deterministic KAT rounds for META.yml testvectors-sha256.
const TestVectorIterations = 100

// EncapsulateDeterministic runs derandomized encapsulation on a supported Tier 2 KEM public key
// for known-answer testing. It must only be used in tests.
func EncapsulateDeterministic(ek crypto.Encapsulator, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if ek == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	k, ok := ek.(kemdet.Encapsulator)
	if !ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	return k.EncapsulateWithSeed(kemdet.Token{}, seed)
}

// KEMVectorSpec configures deterministic KAT transcript hashing.
type KEMVectorSpec struct {
	Scheme        string
	Rounds        int
	KeySeedLen    int
	EncapsSeedLen int
}

// ComputeKEMTestVectorsSHA256 implements the normative META.yml testvectors-sha256 transcript
// over 100 deterministic KeyGen/Encaps/Decaps rounds (or fewer via custom rounds helper for slow schemes).
func ComputeKEMTestVectorsSHA256(
	scheme string,
	keygen func(seed []byte) (crypto.Decapsulator, error),
	keySeedLen, encapsSeedLen int,
) ([32]byte, error) {
	return ComputeKEMTestVectorsSHA256N(KEMVectorSpec{
		Scheme:        scheme,
		Rounds:        TestVectorIterations,
		KeySeedLen:    keySeedLen,
		EncapsSeedLen: encapsSeedLen,
	}, keygen)
}

// ComputeKEMTestVectorsSHA256N runs spec.Rounds deterministic rounds using SHAKE256("gosuda.pqc.tv.v1" || LP16(scheme)).
func ComputeKEMTestVectorsSHA256N(
	spec KEMVectorSpec,
	keygen func(seed []byte) (crypto.Decapsulator, error),
) ([32]byte, error) {
	var zero [32]byte
	if keygen == nil || spec.KeySeedLen <= 0 || spec.EncapsSeedLen <= 0 || spec.Rounds <= 0 {
		return zero, pqc.ErrInvalidInput
	}
	stream := newTVStream(spec.Scheme)
	h := sha256.New()
	keySeed := make([]byte, spec.KeySeedLen)
	encSeed := make([]byte, spec.EncapsSeedLen)

	for range spec.Rounds {
		_, _ = stream.Read(keySeed)
		_, _ = stream.Read(encSeed)
		if err := runKEMTVRound(kemTVRound{scheme: spec.Scheme, keygen: keygen, keySeed: keySeed, encSeed: encSeed, h: h}); err != nil {
			return zero, err
		}
	}
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out, nil
}

type kemTVRound struct {
	scheme  string
	keygen  func(seed []byte) (crypto.Decapsulator, error)
	keySeed []byte
	encSeed []byte
	h       interface{ Write([]byte) (int, error) }
}

func runKEMTVRound(r kemTVRound) error {
	dk, err := r.keygen(r.keySeed)
	if err != nil {
		return err
	}
	if d, ok := dk.(interface{ Destroy() }); ok {
		defer d.Destroy()
	}
	ek := dk.Encapsulator()
	ss1, ct, err := EncapsulateDeterministic(ek, r.encSeed)
	if err != nil {
		return err
	}
	ss2, err := dk.Decapsulate(ct)
	if err != nil {
		return err
	}
	if !bytes.Equal(ss1, ss2) {
		return fmt.Errorf("kemtest %s: encaps/decaps mismatch", r.scheme)
	}
	writeLP64(r.h, ek.Bytes())
	writeLP64(r.h, ct)
	writeLP64(r.h, ss1)
	return nil
}

// ComputeSigTestVectorsSHA256 implements the normative META.yml testvectors-sha256 transcript
// over 100 deterministic signature rounds.
func ComputeSigTestVectorsSHA256(
	scheme string,
	keySeedLen, msgLen int,
	round func(keySeed, msg []byte) (pk, sig []byte, err error),
) ([32]byte, error) {
	var zero [32]byte
	if round == nil || keySeedLen <= 0 || msgLen < 0 {
		return zero, pqc.ErrInvalidInput
	}
	stream := newTVStream(scheme)
	h := sha256.New()
	keySeed := make([]byte, keySeedLen)
	msg := make([]byte, msgLen)

	for range TestVectorIterations {
		_, _ = stream.Read(keySeed)
		_, _ = stream.Read(msg)
		pk, sig, err := round(keySeed, msg)
		if err != nil {
			return zero, err
		}
		writeLP64(h, pk)
		writeLP64(h, sig)
	}
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out, nil
}

// VerifyMetaDigest parses testvectors-sha256 from metaPath and verifies it equals got.
func VerifyMetaDigest(metaPath string, got [32]byte) error {
	raw, err := os.ReadFile(metaPath) //nolint:gosec // test helper reads package META.yml
	if err != nil {
		return err
	}
	gotHex := hex.EncodeToString(got[:])
	for line := range strings.SplitSeq(string(raw), "\n") {
		key, val, ok := strings.Cut(strings.TrimSpace(line), ":")
		if !ok || strings.TrimSpace(key) != "testvectors-sha256" {
			continue
		}
		wantHex := strings.TrimSpace(val)
		if wantHex != gotHex {
			return fmt.Errorf("%s: testvectors-sha256 = %s, want %s", metaPath, gotHex, wantHex)
		}
		return nil
	}
	return fmt.Errorf("%s: missing testvectors-sha256 field", metaPath)
}

func newTVStream(scheme string) *sha3.SHAKE {
	xof := sha3.NewSHAKE256()
	_, _ = xof.Write([]byte("gosuda.pqc.tv.v1"))
	var lp [2]byte
	binary.BigEndian.PutUint16(lp[:], uint16(len(scheme)&0xFFFF))
	_, _ = xof.Write(lp[:])
	_, _ = xof.Write([]byte(scheme))
	return xof
}

func writeLP64(w interface{ Write([]byte) (int, error) }, data []byte) {
	var lp [8]byte
	binary.BigEndian.PutUint64(lp[:], uint64(len(data)))
	_, _ = w.Write(lp[:])
	_, _ = w.Write(data)
}
