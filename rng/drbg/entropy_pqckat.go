//go:build pqckat

package drbg

type entropySource struct {
	read func([]byte) error
}

func (s entropySource) fill(dst []byte) error {
	if s.read != nil {
		return s.read(dst)
	}
	return systemEntropy(dst)
}
