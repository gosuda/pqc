package secretbox_test

import (
	"sync"
	"testing"

	"gosuda.org/pqc/secretbox"
)

func BenchmarkShortSecretBoxSnapshot(b *testing.B) {
	key, err := secretbox.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	defer key.Destroy()
	pt, aad := []byte("short message"), []byte("aad")
	sealed, err := key.Seal(pt, aad)
	if err != nil {
		b.Fatal(err)
	}
	b.Run("serial", func(b *testing.B) {
		b.ReportAllocs()
		b.SetBytes(int64(len(pt)))
		dst := make([]byte, 0, len(pt))
		for b.Loop() {
			if _, err := key.AppendOpen(dst, sealed, aad); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("shared", func(b *testing.B) {
		parallelOpen(b, shortOpenWork{key, sealed, aad, pt})
	})
	b.Run("per-worker", func(b *testing.B) {
		parallelOpen(b, shortOpenWork{nil, nil, aad, pt})
	})
}

func BenchmarkConcurrentSecretBoxDestroy(b *testing.B) {
	jobs := make(chan *secretbox.Key, 1)
	done := make(chan struct{})
	var group sync.WaitGroup
	group.Go(func() {
		for k := range jobs {
			k.Destroy()
			done <- struct{}{}
		}
	})
	defer func() {
		close(jobs)
		group.Wait()
	}()

	b.ReportAllocs()
	for b.Loop() {
		b.StopTimer()
		key, err := secretbox.GenerateKey()
		if err != nil {
			b.Fatal(err)
		}
		b.StartTimer()
		jobs <- key
		key.Destroy()
		<-done
	}
}

type shortOpenWork struct {
	key             *secretbox.Key
	sealed, aad, pt []byte
}

func parallelOpen(b *testing.B, op shortOpenWork) {
	b.Helper()
	b.ReportAllocs()
	b.SetBytes(int64(len(op.pt)))
	b.RunParallel(func(work *testing.PB) {
		key, sealed := op.key, op.sealed
		if key == nil {
			var err error
			key, err = secretbox.GenerateKey()
			if err != nil {
				b.Error(err)
				return
			}
			defer key.Destroy()
			sealed, err = key.Seal(op.pt, op.aad)
			if err != nil {
				b.Error(err)
				return
			}
		}
		dst := make([]byte, 0, len(op.pt))
		for work.Next() {
			if _, err := key.AppendOpen(dst, sealed, op.aad); err != nil {
				b.Error(err)
				return
			}
		}
	})
}
