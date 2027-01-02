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
	for rest := temp[:]; len(rest) >= aes.BlockSize && len(rest) > len(temp)-seedLen; rest = rest[aes.BlockSize:] {
		increment(v)
		block.Encrypt(rest[:aes.BlockSize], v)
	}
	if len(provided) != 0 {
		subtle.XORBytes(temp[:seedLen], temp[:seedLen], provided)
	}
	copy(key, temp[:len(key)])
	copy(v, temp[len(key):seedLen])
	pqc.ClearBytes(temp[:])
}

func (s *generatorState) ctrReseed(material []byte) error {
	p := s.profile
	keyLen := p.SecurityStrength() / 8
	key, v := s.c[:keyLen], s.v[:aes.BlockSize]
	block, err := aes.NewCipher(key)
	if err != nil {
		return err
	}
	if p.noDF() {
		ctrUpdate(block, key, v, material)
		return nil
	}
	var seed [maxEntropySize]byte
	provided := seed[:keyLen+aes.BlockSize]
	defer pqc.ClearBytes(provided)
	if err := blockCipherDF(provided, keyLen, material); err != nil {
		return err
	}
	ctrUpdate(block, key, v, provided)
	return nil
}

// SP 800-90A Rev. 1 §10.2.1.5, without additional input.
func (s *generatorState) ctrGenerate(dst []byte) error {
	keyLen := s.profile.SecurityStrength() / 8
	key, v := s.c[:keyLen], s.v[:aes.BlockSize]
	block, err := aes.NewCipher(key)
	if err != nil {
		return err
	}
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
	return nil
}

// blockCipherDF implements SP 800-90A Rev. 1 §10.3.2 with AES.
func blockCipherDF(dst []byte, keyLen int, material []byte) error {
	// S = L || N || input || 0x80 || zero padding. Length fields, unlike
	// those in Hash_df, are measured in bytes. Both lengths are at most
	// maxEntropySize, so only the low byte of each field can be nonzero.
	var buf [4 * aes.BlockSize]byte
	defer pqc.ClearBytes(buf[:])
	buf[3] = byte(len(material) & 0xff)
	buf[7] = byte(len(dst) & 0xff)
	padded := buf[8:]
	size := copy(padded[:len(padded)-1], material)
	padded[size] = 0x80
	n := 8 + size + 1

	// The BCC key is the leftmost keyLen bytes of 0x000102...1f.
	var initialKey [32]byte
	for i := range initialKey[:keyLen] {
		initialKey[i] = byte(i)
	}
	block, err := aes.NewCipher(initialKey[:keyLen])
	if err != nil {
		return err
	}
	var temp [maxEntropySize]byte
	defer pqc.ClearBytes(temp[:])
	for i, rest := uint32(0), temp[:]; len(rest) >= aes.BlockSize && len(rest) > len(temp)-len(dst); i, rest = i+1, rest[aes.BlockSize:] {
		chain := rest[:aes.BlockSize]
		binary.BigEndian.PutUint32(chain[:4], i) // first BCC block is the IV
		block.Encrypt(chain, chain)
		for input := buf[:]; len(input) >= aes.BlockSize && len(input) > len(buf)-n; input = input[aes.BlockSize:] {
			subtle.XORBytes(chain, chain, input[:aes.BlockSize])
			block.Encrypt(chain, chain)
		}
	}

	block, err = aes.NewCipher(temp[:keyLen])
	if err != nil {
		return err
	}
	v := temp[keyLen : keyLen+aes.BlockSize]
	for len(dst) != 0 {
		block.Encrypt(v, v)
		dst = dst[copy(dst, v):]
	}
	return nil
}
