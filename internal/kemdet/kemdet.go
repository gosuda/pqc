package kemdet

// Token is an internal capability token preventing external packages outside gosuda.org/pqc
// from invoking deterministic encapsulation methods directly on production public keys.
type Token struct{}

// Encapsulator is implemented by Tier 1 KEM public keys to support derandomized KAT testing
// through gosuda.org/pqc/kem/kemtest without exposing deterministic encapsulation in production APIs.
type Encapsulator interface {
	EncapsulateWithSeed(Token, []byte) (sharedKey, ciphertext []byte, err error)
}
