package slhdsa_test

import (
	"fmt"

	"gosuda.org/pqc/sign/slhdsa"
)

func ExampleGenerateKey() {
	sk, err := slhdsa.GenerateKey(slhdsa.SLHDSASHAKE_128f())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.Sign([]byte("hash-based signature"))
	if err != nil {
		panic(err)
	}
	fmt.Println(sk.PublicKey().Verify([]byte("hash-based signature"), sig) == nil)
	// Output:
	// true
}
