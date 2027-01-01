package ed448_test

import (
	"crypto/rand"
	"fmt"

	"gosuda.org/pqc/curve/ed448"
)

func ExampleGenerateKey() {
	sk, err := ed448.GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	msg := []byte("RFC 8032 Ed448 signature")
	opts := &ed448.SignerOptions{Context: "example"}
	sig, err := sk.AsSigner().SignMessage(rand.Reader, msg, opts)
	if err != nil {
		panic(err)
	}
	ctxSig, err := sk.SignWithOptions(msg, ed448.Options{Context: "example"})
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().VerifyContext(msg, sig, opts.Context) == nil &&
		sk.PublicKey().VerifyContext(msg, ctxSig, opts.Context) == nil)
	// Output:
	// true
}
