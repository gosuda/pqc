package boxcost_test

import (
	"fmt"
	"io"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc/secretbox"
)

func newKey(b *testing.B) *secretbox.Key {
	b.Helper()
	k, err := secretbox.GenerateKey()
	if err != nil {
		b.Fatal(err)
	}
	return k
}

func BenchmarkBoxBoundaries(b *testing.B) {
	k := newKey(b)
	defer k.Destroy()
	for _, size := range []int{214, 215} {
		aad := make([]byte, size)
		pt := make([]byte, 32)
		ct, err := k.Seal(pt, aad)
		if err != nil {
			b.Fatal(err)
		}
		b.Run(fmt.Sprintf("Seal%d", size), func(b *testing.B) {
			for b.Loop() {
				if _, err := k.AppendSeal(ct[:0], pt, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(fmt.Sprintf("Open%d", size), func(b *testing.B) {
			for b.Loop() {
				if _, err := k.AppendOpen(pt[:0], ct, aad); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}

func BenchmarkBoxWorkers(b *testing.B) {
	common := newKey(b)
	defer common.Destroy()
	msg := make([]byte, 32)
	for _, scope := range []string{"shared", "private"} {
		b.Run(scope, func(b *testing.B) {
			b.RunParallel(func(pb *testing.PB) {
				k := common
				if scope == "private" {
					var err error
					k, err = secretbox.GenerateKey()
					if err != nil {
						b.Error(err)
						return
					}
					defer k.Destroy()
				}
				var buf [160]byte
				for pb.Next() {
					if _, err := k.AppendSeal(buf[:0], msg, nil); err != nil {
						b.Error(err)
						return
					}
				}
			})
		})
	}
}

func BenchmarkBoxStream(b *testing.B) {
	k := newKey(b)
	defer k.Destroy()
	newWriter := func(b *testing.B) *secretbox.StreamWriter {
		w, err := k.NewWriter(io.Discard, nil)
		if err != nil {
			b.Fatal(err)
		}
		return w
	}
	b.Run("OpenClose", func(b *testing.B) {
		for b.Loop() {
			if err := newWriter(b).Close(); err != nil {
				b.Fatal(err)
			}
		}
	})
	for _, rotate := range []bool{false, true} {
		b.Run(fmt.Sprintf("Frame/Rekey=%t", rotate), func(b *testing.B) {
			w := newWriter(b)
			defer w.Close()
			msg := make([]byte, 64<<10)
			b.SetBytes(int64(len(msg)))
			for b.Loop() {
				if _, err := w.Write(msg); err != nil {
					b.Fatal(err)
				}
				if rotate {
					if err := w.Rekey(); err != nil {
						b.Fatal(err)
					}
				}
			}
		})
	}
}

func BenchmarkBoxConcurrentDestroy(b *testing.B) {
	var latency time.Duration
	for range b.N {
		k := newKey(b)
		started := make(chan struct{})
		var wg sync.WaitGroup
		wg.Go(func() {
			var dst [160]byte
			var message [32]byte
			if _, err := k.AppendSeal(dst[:0], message[:], nil); err != nil {
				b.Error(err)
			}
			close(started)
			for {
				if _, err := k.AppendSeal(dst[:0], message[:], nil); err != nil {
					return
				}
			}
		})
		<-started
		now := time.Now()
		k.Destroy()
		latency += time.Since(now)
		wg.Wait()
	}
	b.ReportMetric(float64(latency.Nanoseconds())/float64(b.N), "destroy-ns/op")
}
