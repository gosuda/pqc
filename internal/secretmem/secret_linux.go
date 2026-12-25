//go:build goexperiment.runtimesecret && linux && (amd64 || arm64)

package secretmem

import (
	"crypto/subtle"
	"runtime/secret"
)

// Do executes fn with hardware data-independent timing and runtime/secret erasure.
func Do(fn func()) {
	secret.Do(func() {
		subtle.WithDataIndependentTiming(fn)
	})
}

// RuntimeSecretActive reports whether runtime/secret register and stack wiping is enabled.
func RuntimeSecretActive() bool {
	return true
}
