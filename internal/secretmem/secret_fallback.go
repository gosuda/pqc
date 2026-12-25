//go:build !(goexperiment.runtimesecret && linux && (amd64 || arm64))

package secretmem

import "crypto/subtle"

// Do executes fn with hardware data-independent timing where supported.
func Do(fn func()) {
	subtle.WithDataIndependentTiming(fn)
}

// RuntimeSecretActive reports whether runtime/secret register and stack wiping is enabled.
func RuntimeSecretActive() bool {
	return false
}
