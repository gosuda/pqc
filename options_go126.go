//go:build !go1.27

package pqc

import "crypto"

func isStdExternalMuHash(crypto.Hash) bool {
	return false
}
