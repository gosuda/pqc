package lms_test

import (
	"context"
	"fmt"
	"os"

	"gosuda.org/pqc/conservative/sign/stateful"
	"gosuda.org/pqc/conservative/sign/stateful/lms"
)

func ExampleGenerateKey() {
	dir, err := os.MkdirTemp("", "pqc-lms-example-*")
	if err != nil {
		panic(err)
	}
	defer func() { _ = os.RemoveAll(dir) }()

	store, err := stateful.NewFileStateStore(dir)
	if err != nil {
		panic(err)
	}
	wrapKey := make([]byte, stateful.WrapKeySize)
	wrapKey[0] = 0x42
	ctx := context.Background()
	_, sk, err := lms.GenerateKey(ctx, lms.LMSSHA256M32H5W8(), store, wrapKey)
	if err != nil {
		panic(err)
	}
	defer sk.Destroy()

	sig, err := sk.SignContext(ctx, []byte("firmware image"))
	if err != nil {
		panic(err)
	}
	fmt.Println(lms.Verify(sk.PublicKey(), []byte("firmware image"), sig) == nil)
	// Output:
	// true
}
