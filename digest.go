package pqc

// Digest binds the complete pre-hash identifier to a copy of the digest bytes.
// The zero value is invalid. A Digest is not an external ML-DSA representative.
type Digest struct {
	algorithm PreHash
	sum       [64]byte
}

// NewDigest checks the pre-hash output length and copies sum.
func NewDigest(algorithm PreHash, sum []byte) (Digest, error) {
	n := algorithm.DigestSize()
	if n == 0 {
		return Digest{}, ErrUnsupportedHash
	}
	if len(sum) != n {
		return Digest{}, ErrInvalidInput
	}
	d := Digest{algorithm: algorithm}
	copy(d.sum[:], sum)
	return d, nil
}

// Algorithm returns the pre-hash identifier, or PreHashNone for a zero Digest.
func (d Digest) Algorithm() PreHash { return d.algorithm }

// Bytes returns a private copy of the digest or nil for a zero Digest.
func (d Digest) Bytes() []byte {
	n := d.algorithm.DigestSize()
	if n == 0 {
		return nil
	}
	return d.sum[:n:n]
}
