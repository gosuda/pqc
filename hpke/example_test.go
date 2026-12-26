package hpke_test

import (
	"fmt"

	"gosuda.org/pqc/hpke"
)

func ExampleSeal() {
	sk, err := hpke.MLKEM1024P384().GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	ct, err := hpke.Seal(sk.PublicKey(), hpke.HKDFSHA384(), hpke.AES256GCM(), []byte("example-info"), []byte("hello hpke"))
	if err != nil {
		panic(err)
	}
	pt, err := hpke.Open(sk, hpke.HKDFSHA384(), hpke.AES256GCM(), []byte("example-info"), ct)
	if err != nil {
		panic(err)
	}
	fmt.Printf("%s\n", pt)
	// Output:
	// hello hpke
}
