//go:build pqckat

package sntrup

import (
	"encoding/binary"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

// EncapsulateWithSeedForKAT performs derandomized sntrup encapsulation for known-answer testing.
func (pk *PublicKey) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	if pk == nil || !pk.ok {
		return nil, nil, pqc.ErrInvalidKey
	}
	n := pk.params.p
	if len(seed) != EncapsSeedSize || n <= 0 || n > maxP {
		return nil, nil, pqc.ErrInvalidInput
	}
	var raw [maxP * 4]byte
	xof := keccak.NewSHAKE256()
	xof.Write([]byte(sntrupEncapsDomain))
	var lp [2]byte
	binary.BigEndian.PutUint16(lp[:], uint16(len(pk.params.name)&0xFFFF))
	xof.Write(lp[:])
	xof.Write([]byte(pk.params.name))
	xof.Write(seed)
	xof.Read(raw[:n*4])
	xof.Zeroize()

	ss := make([]byte, SharedKeySize)
	ct := make([]byte, pk.params.ctBytes)
	ok := pk.encapsFromRandomBytes(ss, ct, raw[:n*4])
	subtleext.ClearBytes(raw[:])
	if !ok {
		subtleext.ClearBytes(ss)
		subtleext.ClearBytes(ct)
		return nil, nil, pqc.ErrInvalidKey
	}
	return ss, ct, nil
}

func (a encapAdapter) EncapsulateWithSeedForKAT(seed []byte) (sharedKey, ciphertext []byte, err error) {
	return a.pk.EncapsulateWithSeedForKAT(seed)
}

// Destroy lets the tagged KAT driver clean up a key it generated.
func (a decapAdapter) Destroy() { a.sk.Destroy() }
