//go:build !go1.27

package mldsa

import (
	"crypto"

	"gosuda.org/pqc"
)

const stdMLDSAAvailable = false

func mldsaFIPSMode() pqc.FIPSMode {
	return pqc.FIPSNone
}

type stdPublicBackend struct{}
type stdPrivateBackend struct{}

func (b *stdPublicBackend) usesStdlib() bool  { return false }
func (b *stdPrivateBackend) usesStdlib() bool { return false }

func initStdPublic(_ Parameters, _ []byte) (stdPublicBackend, error) {
	return stdPublicBackend{}, nil
}

func generateKeyStdlib(_ Parameters) (*PrivateKey, bool, error) {
	return nil, false, nil
}

func newPrivateKeyStdlib(_ Parameters, _ []byte) (*PrivateKey, bool, error) {
	return nil, false, nil
}

func (b *stdPrivateBackend) release() {}

func (b *stdPrivateBackend) signPure(_ []byte, _ string, _ bool) ([]byte, bool, error) {
	return nil, false, nil
}

func (b *stdPrivateBackend) signExternalMu(_ []byte, _ bool) ([]byte, bool, error) {
	return nil, false, nil
}

func (b *stdPublicBackend) verifyPure(_, _ []byte, _ string) (bool, error) {
	return false, nil
}

func (b *stdPublicBackend) verifyExternalMu(_, _ []byte) (bool, error) {
	return false, nil
}

func isStdExternalMuHash(_ crypto.Hash) bool {
	return false
}

func resolveStdSignerOpts(_ crypto.SignerOpts) (resolvedSignOpts, error) {
	return resolvedSignOpts{}, pqc.ErrInvalidInput
}
