package mlkem

import (
	"crypto/fips140"
	stdmlkem "crypto/mlkem"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

func initPublicKeyStdlib(params Parameters, spec paramSpec, b []byte) (*stdmlkem.EncapsulationKey768, *stdmlkem.EncapsulationKey1024, error) {
	if !fips140.Enabled() {
		if !validateEKCanonical(spec.k, b) {
			return nil, nil, pqc.ErrInvalidKey
		}
		return nil, nil, nil
	}
	switch params.id {
	case param768:
		ek, err := stdmlkem.NewEncapsulationKey768(b)
		if err != nil {
			return nil, nil, pqc.ErrInvalidKey
		}
		return ek, nil, nil
	case param1024:
		ek, err := stdmlkem.NewEncapsulationKey1024(b)
		if err != nil {
			return nil, nil, pqc.ErrInvalidKey
		}
		return nil, ek, nil
	case param512:
		if !validateEKCanonical(spec.k, b) {
			return nil, nil, pqc.ErrInvalidKey
		}
		return nil, nil, nil
	default:
		return nil, nil, pqc.ErrInvalidKey
	}
}

func (pk *PublicKey) usesStdlib() bool {
	return pk != nil && (pk.std768 != nil || pk.std1k != nil)
}

// FromStdlib768 wraps a Go stdlib ML-KEM-768 encapsulation key.
func FromStdlib768(ek *stdmlkem.EncapsulationKey768) (*PublicKey, error) {
	if ek == nil {
		return nil, pqc.ErrInvalidKey
	}
	return NewPublicKey(MLKEM768(), ek.Bytes())
}

// FromStdlib1024 wraps a Go stdlib ML-KEM-1024 encapsulation key.
func FromStdlib1024(ek *stdmlkem.EncapsulationKey1024) (*PublicKey, error) {
	if ek == nil {
		return nil, pqc.ErrInvalidKey
	}
	return NewPublicKey(MLKEM1024(), ek.Bytes())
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

func wrapStdlib768(dk *stdmlkem.DecapsulationKey768) (*PrivateKey, error) {
	pub, err := FromStdlib768(dk.EncapsulationKey())
	if err != nil {
		return nil, err
	}
	seedBytes := dk.Bytes()
	if len(seedBytes) != SeedSize {
		subtleext.ClearBytes(seedBytes)
		return nil, pqc.ErrInvalidKey
	}
	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seedBytes)
	subtleext.ClearBytes(seedBytes)
	sk := &PrivateKey{
		params:  MLKEM768(),
		hasSeed: true,
		seed:    seedBuf,
		pub:     pub,
		std768:  dk,
	}
	subtleext.ClearBytes(seedBuf[:])
	return sk, nil
}

func wrapStdlib1024(dk *stdmlkem.DecapsulationKey1024) (*PrivateKey, error) {
	pub, err := FromStdlib1024(dk.EncapsulationKey())
	if err != nil {
		return nil, err
	}
	seedBytes := dk.Bytes()
	if len(seedBytes) != SeedSize {
		subtleext.ClearBytes(seedBytes)
		return nil, pqc.ErrInvalidKey
	}
	var seedBuf [SeedSize]byte
	copy(seedBuf[:], seedBytes)
	subtleext.ClearBytes(seedBytes)
	sk := &PrivateKey{
		params:  MLKEM1024(),
		hasSeed: true,
		seed:    seedBuf,
		pub:     pub,
		std1k:   dk,
	}
	subtleext.ClearBytes(seedBuf[:])
	return sk, nil
}

func generateKeyStdlib768() (*PrivateKey, error) {
	dk, err := stdmlkem.GenerateKey768()
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return wrapStdlib768(dk)
}

func generateKeyStdlib1024() (*PrivateKey, error) {
	dk, err := stdmlkem.GenerateKey1024()
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return wrapStdlib1024(dk)
}

func newPrivateKeyStdlib768(seed []byte) (*PrivateKey, error) {
	dk, err := stdmlkem.NewDecapsulationKey768(seed)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return wrapStdlib768(dk)
}

func newPrivateKeyStdlib1024(seed []byte) (*PrivateKey, error) {
	dk, err := stdmlkem.NewDecapsulationKey1024(seed)
	if err != nil {
		return nil, pqc.ErrInvalidKey
	}
	return wrapStdlib1024(dk)
}

func newPrivateKeyStdlib(params Parameters, seed []byte) (*PrivateKey, bool, error) {
	if !fips140.Enabled() {
		return nil, false, nil
	}
	switch params.id {
	case param768:
		sk, err := newPrivateKeyStdlib768(seed)
		return sk, true, err
	case param1024:
		sk, err := newPrivateKeyStdlib1024(seed)
		return sk, true, err
	default:
		return nil, false, nil
	}
}

func (sk *PrivateKey) usesStdlib() bool {
	if sk == nil {
		return false
	}
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	return sk.std768 != nil || sk.std1k != nil
}

// FromStdlibPrivate768 wraps a Go stdlib ML-KEM-768 decapsulation key.
func FromStdlibPrivate768(dk *stdmlkem.DecapsulationKey768) (*PrivateKey, error) {
	if dk == nil {
		return nil, pqc.ErrInvalidKey
	}
	seed := dk.Bytes()
	defer subtleext.ClearBytes(seed)
	return NewPrivateKey(MLKEM768(), seed)
}

// FromStdlibPrivate1024 wraps a Go stdlib ML-KEM-1024 decapsulation key.
func FromStdlibPrivate1024(dk *stdmlkem.DecapsulationKey1024) (*PrivateKey, error) {
	if dk == nil {
		return nil, pqc.ErrInvalidKey
	}
	seed := dk.Bytes()
	defer subtleext.ClearBytes(seed)
	return NewPrivateKey(MLKEM1024(), seed)
}

// +checklocksread:sk.mu
func (sk *PrivateKey) cachedStdlibLocked(wantID paramID) (*stdmlkem.DecapsulationKey768, *stdmlkem.DecapsulationKey1024, bool) {
	if wantID == param768 && sk.std768 != nil {
		return sk.std768, nil, true
	}
	if wantID == param1024 && sk.std1k != nil {
		return nil, sk.std1k, true
	}
	return nil, nil, false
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
	if !sk.isInitializedLocked() {
		return seedBuf, nil, nil, pqc.ErrInvalidKey
	}
	if s768, s1k, ok := sk.cachedStdlibLocked(wantID); ok {
		return seedBuf, s768, s1k, nil
	}
	if !sk.hasSeed {
		return seedBuf, nil, nil, pqc.ErrInvalidKey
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
