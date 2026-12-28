//go:build pqckat

package kemtest

import (
	"bytes"
	"crypto"
	stdmlkem "crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"crypto/sha256"
	"fmt"

	"gosuda.org/pqc"
)

// KATEncapsulator is implemented by Tier 1 KEM public keys under -tags=pqckat.
type KATEncapsulator interface {
	EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error)
}

// EncapsulateDeterministic runs derandomized encapsulation on a supported Tier 1 KEM public key
// for known-answer testing under -tags=pqckat.
func EncapsulateDeterministic(ek crypto.Encapsulator, seed []byte) (sharedKey, ciphertext []byte, err error) {
	if ek == nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	switch k := ek.(type) {
	case KATEncapsulator:
		return k.EncapsulateWithSeedForKAT(seed)
	case *stdmlkem.EncapsulationKey768:
		return mlkemtest.Encapsulate768(k, seed)
	case *stdmlkem.EncapsulationKey1024:
		return mlkemtest.Encapsulate1024(k, seed)
	default:
		return nil, nil, pqc.ErrInvalidKey
	}
}

// KEMVectorSpec configures deterministic KAT transcript hashing.
type KEMVectorSpec struct {
	Scheme        string
	Rounds        int
	KeySeedLen    int
	EncapsSeedLen int
}

// ComputeKEMTestVectorsSHA256 implements the normative META.yml testvectors-sha256 transcript
// over 100 deterministic KeyGen/Encaps/Decaps rounds.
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

// ComputeKEMTestVectorsSHA256N runs spec.Rounds deterministic KeyGen/Encaps/Decaps rounds.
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
