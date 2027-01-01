package drbg

import (
	"crypto"
	"crypto/hmac"
	"hash"
)

// SP 800-90A Rev. 1 §10.1.2.2. Update does a second round only when
// provided_data is nonempty (instantiate/reseed in this implementation).
func (s *generatorState) hmacUpdate(mac hash.Hash, material []byte) {
	algorithm := s.profile.hash()
	h := crypto.Hash(algorithm)
	size := algorithm.size()
	k, v := s.c[:size], s.v[:size]
	var separator [1]byte
	for {
		mac.Write(v)
		mac.Write(separator[:])
		mac.Write(material)
		mac.Sum(k[:0])
		mac = hmac.New(h.New, k)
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
	algorithm := s.profile.hash()
	s.hmacUpdate(hmac.New(crypto.Hash(algorithm).New, s.c[:algorithm.size()]), material)
}

// SP 800-90A Rev. 1 §10.1.2.5, without additional input.
func (s *generatorState) hmacGenerate(dst []byte) {
	algorithm := s.profile.hash()
	h := crypto.Hash(algorithm)
	size := algorithm.size()
	k, v := s.c[:size], s.v[:size]
	mac := hmac.New(h.New, k)
	for len(dst) != 0 {
		mac.Write(v)
		mac.Sum(v[:0])
		dst = dst[copy(dst, v):]
		mac.Reset()
	}
	s.hmacUpdate(mac, nil)
}
