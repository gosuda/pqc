//go:build go1.27

package stdinterop

import (
	stdmldsa "crypto/mldsa"
	"runtime"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
)

//go:noinline
func clearSeedSlice(b []byte) {
	clear(b)
	runtime.KeepAlive(b)
}

func toStdParams(p mldsa.Parameters) (stdmldsa.Parameters, error) {
	switch p {
	case mldsa.MLDSA44():
		return stdmldsa.MLDSA44(), nil
	case mldsa.MLDSA65():
		return stdmldsa.MLDSA65(), nil
	case mldsa.MLDSA87():
		return stdmldsa.MLDSA87(), nil
	default:
		return stdmldsa.Parameters{}, pqc.ErrInvalidKey
	}
}

func fromStdParams(p stdmldsa.Parameters) (mldsa.Parameters, error) {
	switch p {
	case stdmldsa.MLDSA44():
		return mldsa.MLDSA44(), nil
	case stdmldsa.MLDSA65():
		return mldsa.MLDSA65(), nil
	case stdmldsa.MLDSA87():
		return mldsa.MLDSA87(), nil
	default:
		return mldsa.Parameters{}, pqc.ErrInvalidKey
	}
}

// ToStdlibPublicKey converts a gosuda.org/pqc ML-DSA public key to a Go 1.27 crypto/mldsa.PublicKey.
func ToStdlibPublicKey(pk *mldsa.PublicKey) (*stdmldsa.PublicKey, error) {
	if pk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sp, err := toStdParams(pk.Parameters())
	if err != nil {
		return nil, err
	}
	return stdmldsa.NewPublicKey(sp, pk.Bytes())
}

//go:noinline
func stdPubBytes(pk *stdmldsa.PublicKey) []byte {
	return pk.Bytes() // bce:allow-entry-guard(stdlib crypto/mldsa.PublicKey.Bytes inlined slice)
}

// FromStdlibPublicKey converts a Go 1.27 crypto/mldsa.PublicKey to a gosuda.org/pqc ML-DSA public key.
func FromStdlibPublicKey(pk *stdmldsa.PublicKey) (*mldsa.PublicKey, error) {
	if pk == nil {
		return nil, pqc.ErrInvalidKey
	}
	p, err := fromStdParams(pk.Parameters())
	if err != nil {
		return nil, err
	}
	return mldsa.NewPublicKey(p, stdPubBytes(pk))
}

// ToStdlibPrivateKey converts a seed-backed gosuda.org/pqc ML-DSA private key to a Go 1.27 crypto/mldsa.PrivateKey.
func ToStdlibPrivateKey(sk *mldsa.PrivateKey) (*stdmldsa.PrivateKey, error) {
	if sk == nil {
		return nil, pqc.ErrInvalidKey
	}
	sp, err := toStdParams(sk.Parameters())
	if err != nil {
		return nil, err
	}
	seed := sk.Bytes()
	if seed == nil {
		if exp := sk.ExpandedBytes(); exp != nil {
			clearSeedSlice(exp)
			return nil, pqc.ErrInvalidKey
		}
		return nil, pqc.ErrKeyDestroyed
	}
	defer clearSeedSlice(seed)
	return stdmldsa.NewPrivateKey(sp, seed)
}

// FromStdlibPrivateKey converts a Go 1.27 crypto/mldsa.PrivateKey to a gosuda.org/pqc ML-DSA private key.
func FromStdlibPrivateKey(sk *stdmldsa.PrivateKey) (*mldsa.PrivateKey, error) {
	if sk == nil || sk.PublicKey() == nil {
		return nil, pqc.ErrInvalidKey
	}
	p, err := fromStdParams(sk.PublicKey().Parameters())
	if err != nil {
		return nil, err
	}
	seed := sk.Bytes()
	defer clearSeedSlice(seed)
	return mldsa.NewPrivateKey(p, seed)
}
