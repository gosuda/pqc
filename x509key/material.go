package x509key

import (
	"crypto/subtle"
	"encoding/asn1"
	"errors"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
	"gosuda.org/pqc/sign/mldsa"
)

// PrivateMaterial selects the private key representation within PKCS#8.
type PrivateMaterial uint8

const (
	// Canonical uses the seed if available for ML-KEM and ML-DSA, and the
	// algorithm's fixed standard representation for other algorithms.
	Canonical PrivateMaterial = iota
	// SeedOnly requires an original seed and encodes only that seed.
	SeedOnly
	// ExpandedOnly encodes only the expanded private key.
	ExpandedOnly
	// Both encodes the original seed and the full expanded private key.
	Both
)

// PrivateOptions configures the representation of an encoded private key.
// Only ML-KEM and ML-DSA support values other than Canonical.
type PrivateOptions struct {
	Material PrivateMaterial
}

type privateMaterial struct {
	kind          PrivateMaterial
	seed          []byte
	expanded      []byte
	componentSeed []byte
}

func (f keyFormat) parsePrivateMaterial(inner []byte) (privateMaterial, error) {
	if f.layout == layoutChoice {
		return f.parseChoice(inner)
	}
	if f.layout == layoutComponentSeeds {
		return parseComponentSeeds(inner, f.privateSize)
	}
	if f.layout == layoutSeedOctetString {
		var err error
		inner, err = readExactTLV(inner, derTagOctetString)
		if err != nil {
			return privateMaterial{}, err
		}
	}
	if len(inner) != f.privateSize {
		return privateMaterial{}, pqc.ErrInvalidKey
	}
	if f.layout == layoutExpandedRaw {
		return privateMaterial{expanded: inner}, nil
	}
	return privateMaterial{seed: inner}, nil
}

func parseComponentSeeds(inner []byte, classicalSize int) (privateMaterial, error) {
	if len(inner) < mldsa.SeedSize {
		return privateMaterial{}, pqc.ErrInvalidKey
	}
	classical := inner[mldsa.SeedSize:]
	if len(classical) != classicalSize {
		return privateMaterial{}, pqc.ErrInvalidKey
	}
	return privateMaterial{seed: inner[:mldsa.SeedSize], componentSeed: classical}, nil
}

func (f keyFormat) parseChoice(inner []byte) (privateMaterial, error) {
	tag, raw, rest, err := readTLV(inner)
	if err != nil || len(rest) != 0 {
		return privateMaterial{}, pqc.ErrInvalidKey
	}
	switch tag {
	case derTagImplicit0:
		if len(raw) == f.seedSize {
			return privateMaterial{kind: SeedOnly, seed: raw}, nil
		}
	case derTagOctetString:
		if len(raw) == f.privateSize {
			return privateMaterial{kind: ExpandedOnly, expanded: raw}, nil
		}
	case derTagSequence:
		return f.parseBoth(raw)
	}
	return privateMaterial{}, pqc.ErrInvalidKey
}

func (f keyFormat) parseBoth(raw []byte) (privateMaterial, error) {
	s0, s1, e0, e1, ok := parseDERBothChoiceSpansCore(raw)
	if !ok || s1-s0 != f.seedSize || e1-e0 != f.privateSize {
		return privateMaterial{}, pqc.ErrInvalidKey
	}
	return privateMaterial{kind: Both, seed: raw[s0:s1], expanded: raw[e0:e1]}, nil
}

func (c Codec[P, S]) importPrivateMaterial(m privateMaterial) (S, error) {
	if m.componentSeed != nil {
		return c.importComponents(m.seed, m.componentSeed)
	}
	if m.seed == nil {
		// For expanded-only ML-KEM, ImportExpandedKey also checks the key pair.
		return c.importExpanded(m.expanded)
	}
	sk, err := c.importSeed(m.seed)
	if err != nil || m.kind != Both {
		return sk, err
	}
	if err := c.checkExpanded(sk, m.expanded); err != nil {
		sk.Destroy()
		var zero S
		return zero, err
	}
	return sk, nil
}

func (c Codec[P, S]) checkExpanded(sk S, want []byte) error {
	got, err := c.exportExpanded(sk)
	if err != nil {
		// A backend that cannot export expanded material cannot validate Both.
		return err
	}
	return compareExpanded(got, want)
}

//go:noinline
func compareExpanded(got, want []byte) error {
	defer subtleext.ClearBytes(got)
	if subtle.ConstantTimeCompare(got, want) != 1 {
		return pqc.ErrInvalidKey
	}
	return nil
}

func (c Codec[P, S]) marshalPrivateMaterial(sk S, material PrivateMaterial) ([]byte, error) {
	if c.format.layout == layoutChoice {
		return c.marshalChoice(sk, material)
	}
	if material != Canonical {
		return nil, pqc.ErrUnsupportedKeyFormat
	}
	switch c.format.layout {
	case layoutExpandedRaw:
		return c.exportExpanded(sk)
	case layoutComponentSeeds:
		return c.exportSeed(sk)
	default:
		return privateTag(derTagOctetString).marshal(c.exportSeed(sk))
	}
}

type privateTag byte

//go:noinline
func (tag privateTag) marshal(raw []byte, err error) ([]byte, error) {
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(raw)
	return marshalTLV(byte(tag), raw), nil
}

func (c Codec[P, S]) marshalChoice(sk S, kind PrivateMaterial) ([]byte, error) {
	switch kind {
	case Canonical, SeedOnly:
		out, err := privateTag(derTagImplicit0).marshal(c.exportSeed(sk))
		if kind == Canonical && errors.Is(err, pqc.ErrNoSeed) {
			return privateTag(derTagOctetString).marshal(c.exportExpanded(sk))
		}
		return out, err
	case ExpandedOnly:
		return privateTag(derTagOctetString).marshal(c.exportExpanded(sk))
	case Both:
		return c.marshalBoth(sk)
	default:
		return nil, pqc.ErrUnsupportedKeyFormat
	}
}

func (c Codec[P, S]) marshalBoth(sk S) ([]byte, error) {
	seed, err := c.exportSeed(sk)
	if err != nil {
		return nil, err
	}
	expanded, err := c.exportExpanded(sk)
	return marshalBothMaterial(seed, expanded, err)
}

//go:noinline
func marshalBothMaterial(seed, expanded []byte, err error) ([]byte, error) {
	defer subtleext.ClearBytes(seed)
	if err != nil {
		return nil, err
	}
	defer subtleext.ClearBytes(expanded)
	return asn1.Marshal(struct{ Seed, Expanded []byte }{seed, expanded})
}
