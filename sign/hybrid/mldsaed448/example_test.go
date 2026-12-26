package mldsaed448_test

import (
	"crypto/rand"
	"fmt"

	"gosuda.org/pqc/sign/hybrid/mldsaed448"
)

func ExampleGenerateKey() {
	sk, err := mldsaed448.GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignMessage(rand.Reader, []byte("composite level-5 signature"), nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(mldsaed448.Verify(sk.PublicKey(), []byte("composite level-5 signature"), sig, nil) == nil)
	// Output:
	// true
}
