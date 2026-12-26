package hpke_test

import (
	"fmt"

	"gosuda.org/pqc/hpke"
)

func ExampleSuite_Seal() {
	sk, err := hpke.XWing().GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	suite := hpke.Suite{KDF: hpke.SHAKE256(), AEAD: hpke.AES256GCM()}
	ct, err := suite.Seal(sk.PublicKey(), []byte("example-info"), []byte("hello hpke"))
	if err != nil {
		panic(err)
	}
	pt, err := suite.Open(sk, []byte("example-info"), ct)
	if err != nil {
		panic(err)
	}
	fmt.Printf("%s\n", pt)
	// Output:
	// hello hpke
}
