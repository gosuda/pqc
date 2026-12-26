package mceliece_test

import (
	"bytes"
	"fmt"

	"gosuda.org/pqc/conservative/kem/mceliece"
)

func ExampleGenerateKey() {
	sk, err := mceliece.GenerateKey(mceliece.McEliece348864f())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	ss1, ct := sk.PublicKey().Encapsulate()
	ss2, err := sk.Decapsulate(ct)
	if err != nil {
		panic(err)
	}
	fmt.Println(bytes.Equal(ss1, ss2), len(ss1))
	// Output:
	// true 32
}
