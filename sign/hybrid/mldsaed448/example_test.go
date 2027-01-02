package mldsaed448_test

import (
	"fmt"

	"gosuda.org/pqc/sign/hybrid/mldsaed448"
)

func ExampleGenerateKey() {
	sk, err := mldsaed448.GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	msg := []byte("composite level-5 signature")
	sig, err := sk.Sign(msg)
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().Verify(msg, sig) == nil)
	// Output:
	// true
}
