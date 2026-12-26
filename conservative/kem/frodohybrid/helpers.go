package frodohybrid

import (
	"crypto/ecdh"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/subtleext"
)

func sliceExact(s []byte, n int) ([]byte, bool) {
	if n <= 0 || len(s) < n {
		return nil, false
	}
	return s[:n], true
}

func validateX25519PublicKey(pub *ecdh.PublicKey) error {
	var probe [32]byte
	probe[0] = 8
	sk, err := ecdh.X25519().NewPrivateKey(probe[:])
	if err != nil {
		return pqc.ErrInvalidKey
	}
	ss, err := sk.ECDH(pub)
	if err != nil {
		return pqc.ErrInvalidKey
	}
	subtleext.ClearBytes(ss)
	return nil
}

func splitEncapCTBuf(p Parameters, ctBuf []byte) (ctSnt, ctFrodo, ctEC []byte, ok bool) {
	rem := ctBuf
	if p.hasSNTRUP {
		sLen := p.sntrupP.CiphertextSize()
		if sLen <= 0 || len(rem) < sLen {
			return nil, nil, nil, false
		}
		ctSnt, rem = rem[:sLen], rem[sLen:]
	}
	fLen := p.frodoP.CiphertextSize()
	if fLen <= 0 || len(rem) < fLen {
		return nil, nil, nil, false
	}
	ctFrodo, rem = rem[:fLen], rem[fLen:]
	if p.ecSize <= 0 || len(rem) != p.ecSize {
		return nil, nil, nil, false
	}
	return ctSnt, ctFrodo, rem, true
}
