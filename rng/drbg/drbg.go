// Package drbg implements the Hash, HMAC and AES CTR mechanisms in NIST
// [SP 800-90A Rev. 1]. It uses crypto/rand for initialization and reseeding.
// NewCTR selects the derivation function (DF). The explicit NoDF profiles
// rely on crypto/rand to provide full-entropy seed input.
//
// The package does not claim validation of the mechanisms, the entropy
// source, or the complete random bit generator. Strict FIPS mode rejects
// these generators. Prediction resistance, personalization strings and
// additional input are not exposed.
//
// [SP 800-90A Rev. 1]: https://doi.org/10.6028/NIST.SP.800-90Ar1
package drbg

import (
	"crypto/fips140"
	"crypto/rand"
	"errors"
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/policy"
	"gosuda.org/pqc/internal/secretmem"
	"gosuda.org/pqc/rng"
)

// Generator is a concurrency-safe random source. Its zero value cannot be
// used to generate random bytes. Copies of the handle share the same state
// and lifetime; Destroy invalidates all of them.
type Generator struct {
	state *generatorState
}

// Keep the returned handle and its state in one allocation. All secret state
// stays behind the pointer, so copying a handle cannot fork the sequence.
type ownedGenerator struct {
	handle Generator
	state  generatorState
}

type generatorState struct {
	mu      sync.Mutex
	profile Profile
	source  entropySource

	// A counter of zero marks destroyed state. Otherwise it is the next
	// Generate request number since initialization or reseed (starting at 1).
	counter uint64
	v       [maxHashSeed]byte
	c       [maxHashSeed]byte // Hash constant, HMAC key, or CTR key
}

var _ rng.Provider = (*Generator)(nil)

// New initializes a generator with the selected profile.
func New(profile Profile) (*Generator, error) {
	return newGenerator(profile, nil)
}

// NewCTR initializes an AES CTR_DRBG with the derivation function. keyBits
// must be 128, 192 or 256. To select NoDF, pass a NoDF profile to New instead.
func NewCTR(keyBits int) (*Generator, error) {
	return newCTR(keyBits, nil)
}

func newCTR(keyBits int, source entropySource) (*Generator, error) {
	switch keyBits {
	case 128:
		return newGenerator(CTRAES128, source)
	case 192:
		return newGenerator(CTRAES192, source)
	case 256:
		return newGenerator(CTRAES256, source)
	default:
		return nil, pqc.ErrInvalidInput
	}
}

func newGenerator(profile Profile, source entropySource) (*Generator, error) {
	if profile.SecurityStrength() == 0 {
		return nil, pqc.ErrInvalidInput
	}
	if fips140.Enforced() {
		return nil, pqc.ErrPolicyViolation
	}

	seedSize, _ := profile.seedInputSize()
	var seed [maxEntropySize]byte
	material := seed[:seedSize]
	defer pqc.ClearBytes(material)
	if err := fillEntropy(source, material); err != nil {
		return nil, errors.Join(pqc.ErrEntropyUnavailable, err)
	}

	owner := new(ownedGenerator)
	s := &owner.state
	s.profile, s.source = profile, source
	var initErr error
	secretmem.Do(func() {
		initErr = s.instantiate(profile, material)
	})
	if initErr != nil {
		return nil, initErr
	}
	s.counter = 1
	owner.handle.state = s
	return &owner.handle, nil
}

func (s *generatorState) instantiate(profile Profile, material []byte) error {
	switch {
	case profile <= HashSHA512:
		s.hashInstantiate(material)
		return nil
	case profile <= HMACSHA512:
		size := profile.hash().size()
		for i := range s.v {
			if i == size {
				break
			}
			s.v[i] = 1
		}
		s.hmacReseed(material)
		return nil
	default:
		return s.ctrReseed(material)
	}
}

// Support reports whether op is currently available. The supported
// operations are pqc.OpGenerateRandom and pqc.OpReseed.
func (g *Generator) Support(op pqc.Operation) pqc.OperationSupport {
	if op != pqc.OpGenerateRandom && op != pqc.OpReseed {
		return policy.Deny(pqc.ErrUnsupportedSuite)
	}
	if g == nil || g.state == nil {
		return policy.Deny(pqc.ErrKeyDestroyed)
	}
	s := g.state
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.checkLive(); err != nil {
		return policy.Deny(err)
	}
	return policy.Allow(pqc.BackendMixed)
}

// GenerateRandom fills dst in one request. A zero-length request counts
// toward the reseed interval. If the request is too large or a required
// reseed fails, dst is not modified.
func (g *Generator) GenerateRandom(dst []byte) error {
	if g == nil || g.state == nil {
		return pqc.ErrKeyDestroyed
	}
	s := g.state
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.checkLive(); err != nil {
		return err
	}
	if len(dst) > maxRequestSize {
		return pqc.ErrMessageTooLarge
	}
	var err error
	secretmem.Do(func() {
		err = s.generate(dst)
	})
	return err
}

func (s *generatorState) generate(dst []byte) error {
	if s.counter > reseedInterval {
		if err := s.reseed(); err != nil {
			return err
		}
	}
	switch p := s.profile; {
	case p <= HashSHA512:
		s.hashGenerate(dst)
	case p <= HMACSHA512:
		s.hmacGenerate(dst)
	default:
		if err := s.ctrGenerate(dst); err != nil {
			return err
		}
	}
	s.counter++
	return nil
}

// Reseed refreshes the existing profile with fresh entropy. A failed reseed
// leaves the state unchanged. If an automatic reseed was already due, no
// output can be generated until a reseed succeeds.
func (g *Generator) Reseed() error {
	if g == nil || g.state == nil {
		return pqc.ErrKeyDestroyed
	}
	s := g.state
	s.mu.Lock()
	defer s.mu.Unlock()
	if err := s.checkLive(); err != nil {
		return err
	}
	var err error
	secretmem.Do(func() {
		err = s.reseed()
	})
	return err
}

func (s *generatorState) checkLive() error {
	if s.counter == 0 {
		return pqc.ErrKeyDestroyed
	}
	if fips140.Enforced() {
		return pqc.ErrPolicyViolation
	}
	return nil
}

func (s *generatorState) reseed() error {
	var seed [maxEntropySize]byte
	_, entropyLen := s.profile.seedInputSize()
	entropy := seed[:entropyLen]
	defer pqc.ClearBytes(entropy)
	if err := fillEntropy(s.source, entropy); err != nil {
		return errors.Join(pqc.ErrEntropyUnavailable, err)
	}
	switch p := s.profile; {
	case p <= HashSHA512:
		s.hashReseed(entropy)
	case p <= HMACSHA512:
		s.hmacReseed(entropy)
	default:
		if err := s.ctrReseed(entropy); err != nil {
			return err
		}
	}
	s.counter = 1
	return nil
}

// Destroy waits for any operation in progress and erases the generator's
// secret state. Repeated calls are safe.
func (g *Generator) Destroy() {
	if g == nil || g.state == nil {
		return
	}
	s := g.state
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.counter != 0 {
		pqc.ClearBytes(s.v[:])
		pqc.ClearBytes(s.c[:])
		s.source = nil
		s.counter = 0
	}
}

// Only package tests implement entropySource. Production constructors always
// use crypto/rand and offer no option for caller-supplied entropy.
type entropySource interface{ fill([]byte) error }

func fillEntropy(source entropySource, dst []byte) error {
	if source != nil {
		return source.fill(dst)
	}
	_, err := io.ReadFull(rand.Reader, dst)
	return err
}
