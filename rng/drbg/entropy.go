//go:build !pqckat

package drbg

type entropySource struct{}

func (entropySource) fill(dst []byte) error {
	return systemEntropy(dst)
}
