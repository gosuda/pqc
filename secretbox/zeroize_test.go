package secretbox

import (
	"bytes"
	"errors"
	"sync"
	"sync/atomic"
	"testing"

	"gosuda.org/pqc"
)

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	raw := bytes.Repeat([]byte{0xff}, KeySize)
	k, err := Default().ImportKey(raw)
	if err != nil {
		t.Fatal(err)
	}
	t.Run("randomized", func(t *testing.T) {
		checkConcurrentDestroy(t, k, &k.words, raw)
	})
	dk, err := ImportDeterministicKey(raw)
	if err != nil {
		t.Fatal(err)
	}
	t.Run("deterministic", func(t *testing.T) {
		checkConcurrentDestroy(t, dk, &dk.words, raw)
	})
}

type exportKey interface {
	Destroy()
	ExportRaw() ([]byte, error)
	ExportBinary() ([]byte, error)
	Support(pqc.Operation) pqc.OperationSupport
}

func checkConcurrentDestroy(t *testing.T, key exportKey, words *[4]atomic.Uint64, raw []byte) {
	t.Helper()
	start := make(chan struct{})
	var group sync.WaitGroup
	destroy := func() {
		<-start
		key.Destroy()
		for i := range words {
			if word := words[i].Load(); word != 0 {
				t.Errorf("word %d remains nonzero after Destroy", i)
			}
		}
	}
	group.Go(destroy)
	group.Go(destroy)
	group.Go(func() {
		<-start
		got, err := key.ExportRaw()
		defer clear(got)
		if err == nil && !bytes.Equal(got, raw) {
			t.Error("ExportRaw returned a partial snapshot")
		}
		if err != nil && (got != nil || !errors.Is(err, pqc.ErrKeyDestroyed)) {
			t.Errorf("racing ExportRaw: %v", err)
		}
	})
	close(start)
	group.Wait()
	for _, export := range []func() ([]byte, error){key.ExportRaw, key.ExportBinary} {
		got, err := export()
		if got != nil || !errors.Is(err, pqc.ErrKeyDestroyed) {
			t.Errorf("export after Destroy: %v, want ErrKeyDestroyed and no data", err)
		}
	}
	if support := key.Support(pqc.OpExportRaw); support.Allowed || !errors.Is(support.Reason, pqc.ErrKeyDestroyed) {
		t.Errorf("Support after Destroy: %+v, want ErrKeyDestroyed", support)
	}
}
