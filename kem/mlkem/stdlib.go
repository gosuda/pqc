package mlkem

import (
	"crypto"
	stdmlkem "crypto/mlkem"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

func initPublicKeyStdlib(params Parameters, spec paramSpec, b []byte) (*stdmlkem.EncapsulationKey768, *stdmlkem.EncapsulationKey1024, error) {
	if params.backend() == pqc.BackendLocal {
		if !validateEKCanonical(spec.k, b) {
			return nil, nil, pqc.ErrInvalidKey
		}
		return nil, nil, nil
	}
	if params.id == param768 {
		ek, err := stdmlkem.NewEncapsulationKey768(b)
		if err != nil {
			return nil, nil, pqc.ErrInvalidKey
		}
		return ek, nil, nil
	}
	ek, err := stdmlkem.NewEncapsulationKey1024(b)
	if err != nil {
		return nil, nil, pqc.ErrInvalidKey
	}
	return nil, ek, nil
}

func (pk *PublicKey) stdEncapsulator() crypto.Encapsulator {
	if pk == nil {
		return nil
	}
	if pk.std768 != nil {
		return pk.std768
	}
	if pk.std1k != nil {
		return pk.std1k
	}
	return nil
}

func (pk *PublicKey) usesStdlib() bool {
	return pk != nil && (pk.std768 != nil || pk.std1k != nil)
}

// FromStdlib768 wraps a Go stdlib ML-KEM-768 encapsulation key.
func FromStdlib768(ek *stdmlkem.EncapsulationKey768) (*PublicKey, error) {
	if ek == nil {
		return nil, pqc.ErrInvalidKey
	}
	return MLKEM768().ImportPublicKey(ek.Bytes())
}

// FromStdlib1024 wraps a Go stdlib ML-KEM-1024 encapsulation key.
func FromStdlib1024(ek *stdmlkem.EncapsulationKey1024) (*PublicKey, error) {
	if ek == nil {
		return nil, pqc.ErrInvalidKey
	}
	return MLKEM1024().ImportPublicKey(ek.Bytes())
}

// ToStdlib768 returns a Go stdlib *crypto/mlkem.EncapsulationKey768 for ML-KEM-768 keys.
func (pk *PublicKey) ToStdlib768() (*stdmlkem.EncapsulationKey768, error) {
	if pk == nil || pk.params.id != param768 {
		return nil, pqc.ErrInvalidKey
	}
	if pk.std768 != nil {
		return pk.std768, nil
	}
	raw := pk.rawBytes()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	ek, err := stdmlkem.NewEncapsulationKey768(raw)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return ek, nil
}

// ToStdlib1024 returns a Go stdlib *crypto/mlkem.EncapsulationKey1024 for ML-KEM-1024 keys.
func (pk *PublicKey) ToStdlib1024() (*stdmlkem.EncapsulationKey1024, error) {
	if pk == nil || pk.params.id != param1024 {
		return nil, pqc.ErrInvalidKey
	}
	if pk.std1k != nil {
		return pk.std1k, nil
	}
	raw := pk.rawBytes()
	if raw == nil {
		return nil, pqc.ErrInvalidKey
	}
	ek, err := stdmlkem.NewEncapsulationKey1024(raw)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return ek, nil
}

func wrapStdlib768(dk *stdmlkem.DecapsulationKey768) *PrivateKey {
	ek := dk.EncapsulationKey()
	pub := &PublicKey{params: MLKEM768(), rawLen: MLKEM768PublicKeySize, std768: ek}
	copy(pub.raw[:], ek.Bytes())
	seed := dk.Bytes()
	sk := &PrivateKey{params: pub.params, hasSeed: true, pub: pub, std768: dk}
	copy(sk.seed[:], seed)
	subtleext.ClearBytes(seed)
	return sk
}

func wrapStdlib1024(dk *stdmlkem.DecapsulationKey1024) *PrivateKey {
	ek := dk.EncapsulationKey()
	pub := &PublicKey{params: MLKEM1024(), rawLen: MLKEM1024PublicKeySize, std1k: ek}
	copy(pub.raw[:], ek.Bytes())
	seed := dk.Bytes()
	sk := &PrivateKey{params: pub.params, hasSeed: true, pub: pub, std1k: dk}
	copy(sk.seed[:], seed)
	subtleext.ClearBytes(seed)
	return sk
}

func generateKeyStdlib768() (*PrivateKey, error) {
	dk, err := stdmlkem.GenerateKey768()
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return wrapStdlib768(dk), nil
}

func generateKeyStdlib1024() (*PrivateKey, error) {
	dk, err := stdmlkem.GenerateKey1024()
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return wrapStdlib1024(dk), nil
}

func newPrivateKeyStdlib768(seed []byte) (*PrivateKey, error) {
	dk, err := stdmlkem.NewDecapsulationKey768(seed)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return wrapStdlib768(dk), nil
}

func newPrivateKeyStdlib1024(seed []byte) (*PrivateKey, error) {
	dk, err := stdmlkem.NewDecapsulationKey1024(seed)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return wrapStdlib1024(dk), nil
}

// FromStdlibPrivate768 wraps a Go stdlib ML-KEM-768 decapsulation key.
func FromStdlibPrivate768(dk *stdmlkem.DecapsulationKey768) (*PrivateKey, error) {
	if dk == nil {
		return nil, pqc.ErrInvalidKey
	}
	seed := dk.Bytes()
	defer subtleext.ClearBytes(seed)
	return MLKEM768().ImportSeed(seed)
}

// FromStdlibPrivate1024 wraps a Go stdlib ML-KEM-1024 decapsulation key.
func FromStdlibPrivate1024(dk *stdmlkem.DecapsulationKey1024) (*PrivateKey, error) {
	if dk == nil {
		return nil, pqc.ErrInvalidKey
	}
	seed := dk.Bytes()
	defer subtleext.ClearBytes(seed)
	return MLKEM1024().ImportSeed(seed)
}

func (sk *PrivateKey) snapshotSeedForStdlib(wantID paramID) (seedBuf [SeedSize]byte, std768 *stdmlkem.DecapsulationKey768, std1k *stdmlkem.DecapsulationKey1024, err error) {
	if sk == nil || sk.params.id != wantID {
		return seedBuf, nil, nil, pqc.ErrInvalidKey
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	if sk.destroyed {
		return seedBuf, nil, nil, pqc.ErrKeyDestroyed
	}
	if sk.pub == nil {
		return seedBuf, nil, nil, pqc.ErrInvalidKey
	}
	if sk.std768 != nil || sk.std1k != nil {
		return seedBuf, sk.std768, sk.std1k, nil
	}
	if !sk.hasSeed {
		return seedBuf, nil, nil, pqc.ErrNoSeed
	}
	return sk.seed, nil, nil, nil
}

// ToStdlib768 returns a Go stdlib *crypto/mlkem.DecapsulationKey768 for seed-backed ML-KEM-768 keys.
func (sk *PrivateKey) ToStdlib768() (*stdmlkem.DecapsulationKey768, error) {
	seedBuf, cached, _, err := sk.snapshotSeedForStdlib(param768)
	if err != nil || cached != nil {
		return cached, err
	}
	defer subtleext.ClearBytes(seedBuf[:])
	dk, err := stdmlkem.NewDecapsulationKey768(seedBuf[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return dk, nil
}

// ToStdlib1024 returns a Go stdlib *crypto/mlkem.DecapsulationKey1024 for seed-backed ML-KEM-1024 keys.
func (sk *PrivateKey) ToStdlib1024() (*stdmlkem.DecapsulationKey1024, error) {
	seedBuf, _, cached, err := sk.snapshotSeedForStdlib(param1024)
	if err != nil || cached != nil {
		return cached, err
	}
	defer subtleext.ClearBytes(seedBuf[:])
	dk, err := stdmlkem.NewDecapsulationKey1024(seedBuf[:])
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return dk, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) decapsStdlibLocked(ciphertext []byte) ([]byte, error) {
	var ss []byte
	var err error
	if sk.std768 != nil {
		ss, err = sk.std768.Decapsulate(ciphertext)
	} else {
		ss, err = sk.std1k.Decapsulate(ciphertext)
	}
	if err != nil {
		return nil, pqc.ErrInvalidCiphertext
	}
	return ss, nil
}

// +checklocksread:sk.mu
func (sk *PrivateKey) decapsStdlibToLocked(sharedKey, ciphertext []byte) error {
	ss, err := sk.decapsStdlibLocked(ciphertext)
	if err != nil {
		return err
	}
	copy(sharedKey, ss)
	subtleext.ClearBytes(ss)
	return nil
}
