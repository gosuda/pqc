//go:build go1.27

package pqc

import "crypto"

func isStdExternalMuHash(h crypto.Hash) bool {
	return h == crypto.MLDSAMu
}
