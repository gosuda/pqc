package drbg

import (
	"crypto/hmac"
	"hash"
)

// SP 800-90A Rev. 1 §10.1.2.2. Update does a second round only when
// provided_data is nonempty (instantiate/reseed in this implementation).
func hmacUpdate(newHash func() hash.Hash, mac hash.Hash, k, v, material []byte) {
	var separator [1]byte
	for {
		mac.Write(v)
		mac.Write(separator[:])
		mac.Write(material)
		mac.Sum(k[:0])
		mac = hmac.New(newHash, k)
		mac.Write(v)
		mac.Sum(v[:0])
		if len(material) == 0 || separator[0] == 1 {
			return
		}
		separator[0] = 1
		mac.Reset()
	}
}

func (s *generatorState) hmacReseed(material []byte) {
	h := s.profile.hash()
	k, v := s.c[:h.Size()], s.v[:h.Size()]
	hmacUpdate(h.New, hmac.New(h.New, k), k, v, material)
}

// SP 800-90A Rev. 1 §10.1.2.5, without additional input.
func (s *generatorState) hmacGenerate(dst []byte) {
	h := s.profile.hash()
	k, v := s.c[:h.Size()], s.v[:h.Size()]
	mac := hmac.New(h.New, k)
	for len(dst) != 0 {
		mac.Write(v)
		mac.Sum(v[:0])
		dst = dst[copy(dst, v):]
		mac.Reset()
	}
	hmacUpdate(h.New, mac, k, v, nil)
}
