package lms_test

import (
	"context"
	"crypto/rand"
	"fmt"
	"os"

	"gosuda.org/pqc/rng/drbg"
	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/lms"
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
	fmt.Println(sk.PublicKey().Verify([]byte("firmware image"), sig) == nil)
	// Output:
	// true
}

func ExampleParameters_GenerateKeyWithRNG() {
	provider, err := drbg.New(drbg.HMACSHA256)
	if err != nil {
		panic(err)
	}
	defer provider.Destroy()

	dir, err := os.MkdirTemp("", "pqc-lms-example-*")
	if err != nil {
		panic(err)
	}
	defer func() { _ = os.RemoveAll(dir) }()
	store, err := stateful.NewFileStateStore(dir)
	if err != nil {
		panic(err)
	}
	var wrapKey [stateful.WrapKeySize]byte
	_, _ = rand.Read(wrapKey[:])

	ctx := context.Background()
	params := lms.LMSSHA256M32H5W8()
	blob, sk, err := params.GenerateKeyWithRNG(ctx, store, wrapKey[:], provider)
	if err != nil {
		panic(err)
	}
	sk.Destroy()

	// Reopen the blob with the same store; the blob does not carry the index.
	reopened, err := lms.OpenPrivateKey(ctx, blob, store, wrapKey[:])
	if err != nil {
		panic(err)
	}
	defer reopened.Destroy()
	message := []byte("firmware manifest")
	sig, err := reopened.Sign(message)
	if err != nil {
		panic(err)
	}
	fmt.Println(reopened.PublicKey().Verify(message, sig) == nil)
	// Output:
	// true
}
