package mlkem

import (
	"bytes"
	"crypto"
	"crypto/fips140"

	"gosuda.org/pqc"
)

var (
	_ crypto.Encapsulator = encapAdapter{}
	_ crypto.Decapsulator = decapAdapter{}
)

// AsEncapsulator returns a standard adapter using the same key and backend.
// In FIPS mode a local backend cannot supply the error-free standard interface.
func (pk *PublicKey) AsEncapsulator() (crypto.Encapsulator, error) {
	if pk == nil {
		return nil, pqc.ErrInvalidKey
	}
	support := pk.Support(pqc.OpEncapsulate)
	if !support.Allowed {
		return nil, support.Reason
	}
	// A local call might be denied in the receiving goroutine even if it can
	// run in this one. The standard interface cannot return that error.
	if support.Backend == pqc.BackendLocal && fips140.Enabled() {
		return nil, pqc.ErrUnsupportedSuite
	}
	if std := pk.stdEncapsulator(); std != nil {
		return std, nil
	}
	return encapAdapter{pk}, nil
}

type encapAdapter struct{ pk *PublicKey }

func (a encapAdapter) Encapsulate() (sharedKey, ciphertext []byte) {
	return encapsulateRandomLocal(a.pk.Parameters(), a.pk.rawBytes())
}

func (a encapAdapter) Bytes() []byte {
	return bytes.Clone(a.pk.rawBytes())
}

// AsDecapsulator borrows sk through the standard interface. It returns nil if
// no corresponding standard encapsulator is available. Destroying sk also
// disables decapsulation through pre-existing adapters.
func (sk *PrivateKey) AsDecapsulator() crypto.Decapsulator {
	if _, err := sk.PublicKey().AsEncapsulator(); err != nil {
		return nil
	}
	return decapAdapter{sk}
}

type decapAdapter struct{ sk *PrivateKey }

func (a decapAdapter) Encapsulator() crypto.Encapsulator {
	pk := a.sk.PublicKey()
	if std := pk.stdEncapsulator(); std != nil {
		return std
	}
	return encapAdapter{pk}
}

func (a decapAdapter) Decapsulate(ciphertext []byte) ([]byte, error) {
	return a.sk.Decapsulate(ciphertext)
}
