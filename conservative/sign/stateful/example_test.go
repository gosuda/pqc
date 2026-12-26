package stateful_test

import (
	"context"
	"fmt"
	"os"
	"time"

	"gosuda.org/pqc/conservative/sign/stateful"
)

func ExampleNewFileStateStore() {
	dir, err := os.MkdirTemp("", "pqc-stateful-example-*")
	if err != nil {
		panic(err)
	}
	defer func() { _ = os.RemoveAll(dir) }()

	store, err := stateful.NewFileStateStore(dir)
	if err != nil {
		panic(err)
	}
	var keyID [32]byte
	keyID[0] = 1
	ctx := context.Background()
	if err := store.Init(ctx, keyID, 0, 32); err != nil {
		panic(err)
	}
	lease, _, err := store.AcquireLease(ctx, keyID, time.Minute)
	if err != nil {
		panic(err)
	}
	res, err := store.Reserve(ctx, keyID, lease, 1)
	if err != nil {
		panic(err)
	}
	fmt.Println(res.Start, res.Count)
	// Output:
	// 0 1
}
