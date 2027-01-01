package subtleext

import (
	"runtime"
	"sync/atomic"
)

// ClearAtomicU64 erases secret words while concurrent snapshots can still load them.
// The owner must revoke new snapshots before calling it.
//
//go:noinline
func ClearAtomicU64(words []atomic.Uint64) {
	for i := range words {
		words[i].Store(0)
	}
	runtime.KeepAlive(words)
}
