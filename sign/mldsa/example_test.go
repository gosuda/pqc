package mldsa_test

import (
	"crypto/rand"
	"fmt"

	"gosuda.org/pqc"
	"gosuda.org/pqc/sign/mldsa"
)

func ExampleGenerateKey() {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	opts := &pqc.SignOptions{Context: "example"}
	sig, err := sk.SignMessage(rand.Reader, []byte("post-quantum signature"), opts)
	if err != nil {
		panic(err)
	}
	fmt.Println(mldsa.Verify(sk.PublicKey(), []byte("post-quantum signature"), sig, opts) == nil)
	// Output:
	// true
}
