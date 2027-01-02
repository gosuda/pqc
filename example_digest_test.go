package pqc_test

import (
	"crypto/sha256"
	"fmt"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
)

func ExampleDigest() {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()
	message := []byte("version=3\n")
	sig, err := sk.Sign(message)
	if err != nil {
		panic(err)
	}
	if err := pk.Verify(message, sig); err != nil {
		panic(err)
	}
	fmt.Println("message verified")
	if !pk.Support(pqc.OpVerifyDigest).Allowed {
		return
	}

	// For a peer that expects HashML-DSA with SHA-256, sign the digest.
	sum := sha256.Sum256(message)
	digest, err := pqc.NewDigest(pqc.PreHashSHA256, sum[:])
	if err != nil {
		panic(err)
	}
	hashed, err := sk.SignDigest(digest)
	if err != nil {
		panic(err)
	}
	if err := pk.VerifyDigest(digest, hashed); err != nil {
		panic(err)
	}
	if pk.Verify(sum[:], hashed) == nil {
		panic("digest accepted as a plain message")
	}
	// Output: message verified
}
