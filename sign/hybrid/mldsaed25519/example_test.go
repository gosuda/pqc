package mldsaed25519_test

import (
	"fmt"

	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
)

func ExampleGenerateKey() {
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	msg := []byte("composite signature")
	sig, err := sk.Sign(msg)
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().Verify(msg, sig) == nil)
	// Output:
	// true
}
