package mlkemecdh_test

import (
	"bytes"
	"fmt"

	"gosuda.org/pqc/kem/hybrid/mlkemecdh"
)

func ExampleGenerateKey() {
	sk, err := mlkemecdh.GenerateKey(mlkemecdh.MLKEM768P256())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	ss1, ct, err := sk.PublicKey().Encapsulate()
	if err != nil {
		panic(err)
	}
	ss2, err := sk.Decapsulate(ct)
	if err != nil {
		panic(err)
	}
	fmt.Println(bytes.Equal(ss1, ss2), len(ss1))
	// Output:
	// true 32
}
