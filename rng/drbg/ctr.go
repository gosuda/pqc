package drbg

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/subtle"
	"encoding/binary"

	"gosuda.org/pqc"
)

// SP 800-90A Rev. 1 §10.2.1.2. The counter field is the full AES block.
// With no provided_data, the XOR incorporates the all-zero string.
func ctrUpdate(block cipher.Block, key, v, provided []byte) {
	var temp [maxEntropySize]byte
	seedLen := len(key) + aes.BlockSize
	for i := 0; i < seedLen; i += aes.BlockSize {
		increment(v)
		block.Encrypt(temp[i:i+aes.BlockSize], v)
	}
	if len(provided) != 0 {
		subtle.XORBytes(temp[:seedLen], temp[:seedLen], provided)
	}
	copy(key, temp[:len(key)])
	copy(v, temp[len(key):seedLen])
	pqc.ClearBytes(temp[:])
}

func (s *generatorState) ctrReseed(material []byte) {
	p := s.profile
	keyLen := p.SecurityStrength() / 8
	key, v := s.c[:keyLen], s.v[:aes.BlockSize]
	block, _ := aes.NewCipher(key) // supported profiles always have a valid AES key size
	if p.noDF() {
		ctrUpdate(block, key, v, material)
		return
	}
	var seed [maxEntropySize]byte
	provided := seed[:keyLen+aes.BlockSize]
	blockCipherDF(provided, keyLen, material)
	ctrUpdate(block, key, v, provided)
	pqc.ClearBytes(provided)
}

// SP 800-90A Rev. 1 §10.2.1.5, without additional input.
func (s *generatorState) ctrGenerate(dst []byte) {
	keyLen := s.profile.SecurityStrength() / 8
	key, v := s.c[:keyLen], s.v[:aes.BlockSize]
	block, _ := aes.NewCipher(key)
	for len(dst) >= aes.BlockSize {
		increment(v)
		block.Encrypt(dst[:aes.BlockSize], v)
		dst = dst[aes.BlockSize:]
	}
	if len(dst) != 0 {
		increment(v)
		var last [aes.BlockSize]byte
		block.Encrypt(last[:], v)
		copy(dst, last[:])
		pqc.ClearBytes(last[:])
	}
	ctrUpdate(block, key, v, nil)
}

// blockCipherDF implements SP 800-90A Rev. 1 §10.3.2 with AES.
func blockCipherDF(dst []byte, keyLen int, material []byte) {
	// S = L || N || input || 0x80 || zero padding. Length fields, unlike
	// those in Hash_df, are measured in bytes.
	var buf [4 * aes.BlockSize]byte
	binary.BigEndian.PutUint32(buf[:4], uint32(len(material)))
	binary.BigEndian.PutUint32(buf[4:8], uint32(len(dst)))
	copy(buf[8:], material)
	buf[8+len(material)] = 0x80
	n := (8 + len(material) + 1 + aes.BlockSize - 1) &^ (aes.BlockSize - 1)

	// The BCC key is the leftmost keyLen bytes of 0x000102...1f.
	var initialKey [32]byte
	for i := range initialKey[:keyLen] {
		initialKey[i] = byte(i)
	}
	block, _ := aes.NewCipher(initialKey[:keyLen])
	var temp [maxEntropySize]byte
	for i, pos := uint32(0), 0; pos < len(dst); i, pos = i+1, pos+aes.BlockSize {
		chain := temp[pos : pos+aes.BlockSize]
		binary.BigEndian.PutUint32(chain[:4], i) // first BCC block is the IV
		block.Encrypt(chain, chain)
		for j := 0; j < n; j += aes.BlockSize {
			subtle.XORBytes(chain, chain, buf[j:j+aes.BlockSize])
			block.Encrypt(chain, chain)
		}
	}
	pqc.ClearBytes(buf[:])

	block, _ = aes.NewCipher(temp[:keyLen])
	v := temp[keyLen : keyLen+aes.BlockSize]
	for len(dst) != 0 {
		block.Encrypt(v, v)
		dst = dst[copy(dst, v):]
	}
	pqc.ClearBytes(temp[:])
}
