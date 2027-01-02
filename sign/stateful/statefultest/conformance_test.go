package statefultest_test

import (
	"errors"
	"testing"

	"gosuda.org/pqc/sign/stateful"
	"gosuda.org/pqc/sign/stateful/statefultest"
)

func TestMemStateStoreConformance(t *testing.T) {
	statefultest.RunStoreConformance(t, func(*testing.T) func() stateful.StateStore {
		store := statefultest.NewMemStateStore()
		return func() stateful.StateStore { return store }
	})
}

func TestFileStateStoreConformance(t *testing.T) {
	probe := openFileStore(t, t.TempDir())
	if err := probe.Init(t.Context(), [32]byte{1}, 0, 1); errors.Is(err, stateful.ErrUnsupportedStateStore) {
		t.Skip(err)
	} else if err != nil {
		t.Fatal(err)
	}
	statefultest.RunStoreConformance(t, func(t *testing.T) func() stateful.StateStore {
		dir := t.TempDir()
		return func() stateful.StateStore { return openFileStore(t, dir) }
	})
}

func openFileStore(t *testing.T, dir string) *stateful.FileStateStore {
	t.Helper()
	store, err := stateful.NewFileStateStore(dir)
	if err != nil {
		t.Fatal(err)
	}
	return store
}
