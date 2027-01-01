package mldsa_test

import (
	"fmt"

	"gosuda.org/pqc/sign/mldsa"
)

func ExampleGenerateKey() {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	msg := []byte("post-quantum signature")
	opts := mldsa.Options{Context: "example"}
	sig, err := sk.SignWithOptions(msg, opts)
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().VerifyContext(msg, sig, opts.Context) == nil)
	// Output:
	// true
}
