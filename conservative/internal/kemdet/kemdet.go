package kemdet

// Token is an internal capability token preventing external packages outside
// gosuda.org/pqc/conservative from invoking deterministic encapsulation directly.
type Token struct{}

// Encapsulator is implemented by Tier 2 KEM public keys to support derandomized KAT testing
// through gosuda.org/pqc/conservative/kem/kemtest without exposing deterministic encapsulation publicly.
type Encapsulator interface {
	EncapsulateWithSeed(Token, []byte) (sharedKey, ciphertext []byte, err error)
}
