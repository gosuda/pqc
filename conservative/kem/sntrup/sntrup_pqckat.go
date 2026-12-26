//go:build pqckat

package sntrup

import (
	"encoding/binary"

	"gosuda.org/pqc"
	"gosuda.org/pqc/conservative/internal/keccak"
	"gosuda.org/pqc/conservative/internal/subtleext"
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

	var list [maxP]uint32
	for i := range n {
		list[i] = binary.LittleEndian.Uint32(raw[i*4 : i*4+4])
	}
	subtleext.ClearBytes(raw[:])
	ss := make([]byte, SharedKeySize)
	ct := make([]byte, pk.params.ctBytes)
	pk.encapsulateFromList(ss, ct, &list)
	clear(list[:])
	return ss, ct, nil
}
