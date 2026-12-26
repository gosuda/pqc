//go:build go1.27

package stdinterop_test

import (
	"fmt"

	"gosuda.org/pqc/sign/mldsa"
	"gosuda.org/pqc/sign/mldsa/stdinterop"
)

func ExampleToStdlibPublicKey() {
	sk, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	stdPK, err := stdinterop.ToStdlibPublicKey(sk.PublicKey())
	if err != nil {
		panic(err)
	}
	back, err := stdinterop.FromStdlibPublicKey(stdPK)
	if err != nil {
		panic(err)
	}
	fmt.Println(back.Equal(sk.PublicKey()))
	// Output:
	// true
}
