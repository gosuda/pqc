package mldsaed25519_test

import (
	"crypto/rand"
	"fmt"

	"gosuda.org/pqc/sign/hybrid/mldsaed25519"
)

func ExampleGenerateKey() {
	sk, err := mldsaed25519.GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignMessage(rand.Reader, []byte("composite signature"), nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(mldsaed25519.Verify(sk.PublicKey(), []byte("composite signature"), sig, nil) == nil)
	// Output:
	// true
}
