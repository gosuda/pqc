package xmss_test

import (
	"context"
	"fmt"
	"os"

	"gosuda.org/pqc/conservative/sign/stateful"
	"gosuda.org/pqc/conservative/sign/stateful/xmss"
)

func ExampleGenerateKey() {
	dir, err := os.MkdirTemp("", "pqc-xmss-example-*")
	if err != nil {
		panic(err)
	}
	defer func() { _ = os.RemoveAll(dir) }()

	store, err := stateful.NewFileStateStore(dir)
	if err != nil {
		panic(err)
	}
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0x24
	ctx := context.Background()
	_, sk, err := xmss.GenerateKey(ctx, xmss.XMSSSHA2_10_256(), store, wrapKey)
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignContext(ctx, []byte("release manifest"))
	if err != nil {
		panic(err)
	}
	fmt.Println(xmss.Verify(sk.PublicKey(), []byte("release manifest"), sig) == nil)
	// Output:
	// true
}
