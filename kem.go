package pqc

import "crypto/cipher"

// KEMDecapsulator holds a post-quantum or hybrid KEM decapsulation key.
type KEMDecapsulator interface {
	PublicKey() []byte
	Decapsulate(ciphertext []byte) (sharedKey []byte, err error)
	Destroy()
}

// KEM describes a post-quantum or hybrid key encapsulation mechanism parameter set.
type KEM interface { //nolint:complexity // unified KEM metadata and operation contract
	Name() string
	Security() Security
	SeedSize() int
	PublicKeySize() int
	CiphertextSize() int
	SharedKeySize() int
	ValidatePublicKey(pk []byte) error
	GenerateKey() (KEMDecapsulator, error)
	ExpandPrivateKey(seed []byte) (KEMDecapsulator, error)
	Encapsulate(pk []byte) (sharedKey, ciphertext []byte, err error)
}

// AEAD extends cipher.AEAD with security introspection and explicit key zeroization.
type AEAD interface {
	cipher.AEAD
	Support(Operation) OperationSupport
	Security() Security
	Destroy()
}
