package slhdsa_test

import (
	"crypto/rand"
	"fmt"

	"gosuda.org/pqc/sign/slhdsa"
)

func ExampleGenerateKey() {
	sk, err := slhdsa.GenerateKey(slhdsa.SLHDSASHAKE_128f())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignMessage(rand.Reader, []byte("hash-based signature"), nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(slhdsa.Verify(sk.PublicKey(), []byte("hash-based signature"), sig, nil) == nil)
	// Output:
	// true
}
