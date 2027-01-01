//go:build go1.27

// Package stdinterop converts ML-DSA keys between gosuda.org/pqc/sign/mldsa and crypto/mldsa.
package stdinterop

import (
	stdmldsa "crypto/mldsa"
	"reflect"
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
	raw, err := pk.ExportRaw()
	if err != nil {
		return nil, err
	}
	return stdmldsa.NewPublicKey(sp, raw)
}

//go:noinline
func stdPubBytes(pk *stdmldsa.PublicKey) []byte {
	return pk.Bytes() // bce:allow-entry-guard(stdlib crypto/mldsa.PublicKey.Bytes inlined slice)
}

// FromStdlibPublicKey converts a Go 1.27 crypto/mldsa.PublicKey to a gosuda.org/pqc ML-DSA public key.
func FromStdlibPublicKey(pk *stdmldsa.PublicKey) (*mldsa.PublicKey, error) {
	if pk == nil || reflect.ValueOf(pk).Elem().IsZero() {
		return nil, pqc.ErrInvalidKey
	}
	p, err := fromStdParams(pk.Parameters())
	if err != nil {
		return nil, err
	}
	return p.ImportPublicKey(stdPubBytes(pk))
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
	seed, err := sk.ExportSeed()
	if err != nil {
		return nil, err
	}
	defer clearSeedSlice(seed)
	return stdmldsa.NewPrivateKey(sp, seed)
}

// FromStdlibPrivateKey converts a Go 1.27 crypto/mldsa.PrivateKey to a gosuda.org/pqc ML-DSA private key.
func FromStdlibPrivateKey(sk *stdmldsa.PrivateKey) (*mldsa.PrivateKey, error) {
	// The frozen v1.0 standard module supplies only a zero-size stub whose
	// methods panic; it cannot produce a usable input key.
	if sk == nil || reflect.ValueOf(sk).Elem().NumField() == 0 || sk.Equal(&stdmldsa.PrivateKey{}) {
		return nil, pqc.ErrInvalidKey
	}
	p, err := fromStdParams(sk.PublicKey().Parameters())
	if err != nil {
		return nil, err
	}
	seed := sk.Bytes()
	defer clearSeedSlice(seed)
	return p.ImportSeed(seed)
}
