// Package registry provides an explicit, non-global Registry for dynamic SuiteID
// lookup without mutable package-level state.
package registry

import (
	"cmp"
	"slices"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/authbox/psk"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
)

// Entry represents a registered box suite binding in a Registry.
type Entry struct {
	SuiteID    pqc.SuiteID
	Name       string
	Kind       pqc.Kind
	SecretBox  secretbox.Suite
	SealBox    sealbox.Suite
	AuthBox    authbox.Suite
	AuthBoxPSK psk.Suite
}

// FromSecretBox creates a Registry Entry for a secretbox Suite.
func FromSecretBox(s secretbox.Suite) Entry {
	return Entry{
		SuiteID:   s.ID(),
		Name:      s.Name(),
		Kind:      pqc.KindSecretBox,
		SecretBox: s,
	}
}

// FromSealBox creates a Registry Entry for a sealbox Suite.
func FromSealBox(s sealbox.Suite) Entry {
	return Entry{
		SuiteID: s.ID(),
		Name:    s.Name(),
		Kind:    pqc.KindSealBox,
		SealBox: s,
	}
}

// FromAuthBox creates a Registry Entry for an authbox Suite.
func FromAuthBox(s authbox.Suite) Entry {
	return Entry{
		SuiteID: s.ID(),
		Name:    s.Name(),
		Kind:    pqc.KindAuthBox,
		AuthBox: s,
	}
}

// FromAuthBoxPSK creates a Registry Entry for an authbox/psk Suite.
func FromAuthBoxPSK(s psk.Suite) Entry {
	return Entry{
		SuiteID:    s.ID(),
		Name:       s.Name(),
		Kind:       pqc.KindAuthBoxPSK,
		AuthBoxPSK: s,
	}
}

// Registry is an explicit, concurrency-safe dynamic suite directory.
// Callers opt into conservative suites by calling reg.Add(suites.Suites()...).
type Registry struct {
	mu sync.RWMutex
	// +checklocks:mu
	bySuite map[pqc.SuiteID]Entry
}

// New returns an empty Registry.
func New() *Registry {
	return &Registry{
		bySuite: make(map[pqc.SuiteID]Entry),
	}
}

// NewTier1 returns a Registry pre-populated with all Tier 1 box suites.
func NewTier1() *Registry {
	r := New()
	entries := []Entry{
		FromSecretBox(secretbox.SuiteAEGIS256CMT()),
		FromSecretBox(secretbox.SuiteXChaCha20Poly1305CTX()),
		FromSecretBox(secretbox.SuiteAES256GCMCTX()),
		FromSecretBox(secretbox.SuiteAES256GCMSIVCTX()),
		FromSealBox(sealbox.SuiteX448MLKEM1024AEGIS256()),
		FromSealBox(sealbox.SuiteP384MLKEM1024AES256GCM()),
		FromSealBox(sealbox.SuiteP521MLKEM1024AEGIS256()),
		FromSealBox(sealbox.SuiteX448MLKEM1024XChaCha()),
		FromAuthBox(authbox.SuiteMLDSA87Ed448X448MLKEM1024()),
		FromAuthBox(authbox.SuiteMLDSA87Ed448P384MLKEM1024()),
		FromAuthBox(authbox.SuiteMLDSA87Ed448P521MLKEM1024()),
		FromAuthBoxPSK(psk.SuiteX448MLKEM1024AEGIS256()),
		FromAuthBoxPSK(psk.SuiteP384MLKEM1024AES256GCM()),
	}
	_ = r.Add(entries...)
	return r
}

// Add registers one or more entries atomically, rejecting invalid or duplicate entries.
func (r *Registry) Add(entries ...Entry) error {
	if r == nil {
		return pqc.ErrInvalidInput
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.bySuite == nil {
		r.bySuite = make(map[pqc.SuiteID]Entry)
	}
	if err := r.validateBatchLocked(entries); err != nil {
		return err
	}
	for i := range entries {
		e := entries[i]
		r.bySuite[e.SuiteID] = e
	}
	return nil
}

// +checklocks:r.mu
func (r *Registry) validateBatchLocked(entries []Entry) error {
	seen := make(map[pqc.SuiteID]struct{}, len(entries))
	for i := range entries {
		e := entries[i]
		if e.SuiteID == 0 {
			return pqc.ErrInvalidInput
		}
		if err := validateBoundSuite(e); err != nil {
			return err
		}
		if _, ok := r.bySuite[e.SuiteID]; ok {
			return pqc.ErrInvalidInput
		}
		if _, ok := seen[e.SuiteID]; ok {
			return pqc.ErrInvalidInput
		}
		seen[e.SuiteID] = struct{}{}
	}
	return nil
}

func validateBoundSuite(e Entry) error {
	spec, ok := pqc.LookupSuiteSpec(e.SuiteID)
	if !ok {
		return pqc.ErrUnsupportedSuite
	}
	boundID, boundKind, count := extractBoundSuite(e)
	if count != 1 || boundID != e.SuiteID || boundKind != spec.SingleKind || e.Kind != spec.SingleKind {
		return pqc.ErrSuiteMismatch
	}
	return nil
}

func extractBoundSuite(e Entry) (id pqc.SuiteID, kind pqc.Kind, count int) {
	if e.SecretBox.ID() != 0 {
		id, kind = e.SecretBox.ID(), pqc.KindSecretBox
		count++
	}
	if e.SealBox.ID() != 0 {
		id, kind = e.SealBox.ID(), pqc.KindSealBox
		count++
	}
	if e.AuthBox.ID() != 0 {
		id, kind = e.AuthBox.ID(), pqc.KindAuthBox
		count++
	}
	if e.AuthBoxPSK.ID() != 0 {
		id, kind = e.AuthBoxPSK.ID(), pqc.KindAuthBoxPSK
		count++
	}
	return id, kind, count
}

// Lookup returns the registered Entry for SuiteID id.
func (r *Registry) Lookup(id pqc.SuiteID) (Entry, bool) {
	if r == nil {
		return Entry{}, false
	}
	r.mu.RLock()
	defer r.mu.RUnlock()
	e, ok := r.bySuite[id]
	if !ok {
		return Entry{}, false
	}
	return e, true
}

// LookupSecretBox returns the registered secretbox.Suite for id.
func (r *Registry) LookupSecretBox(id pqc.SuiteID) (secretbox.Suite, bool) {
	e, ok := r.Lookup(id)
	if !ok || e.SecretBox.ID() == 0 {
		return secretbox.Suite{}, false
	}
	return e.SecretBox, true
}

// LookupSealBox returns the registered sealbox.Suite for id.
func (r *Registry) LookupSealBox(id pqc.SuiteID) (sealbox.Suite, bool) {
	e, ok := r.Lookup(id)
	if !ok || e.SealBox.ID() == 0 {
		return sealbox.Suite{}, false
	}
	return e.SealBox, true
}

// LookupAuthBox returns the registered authbox.Suite for id.
func (r *Registry) LookupAuthBox(id pqc.SuiteID) (authbox.Suite, bool) {
	e, ok := r.Lookup(id)
	if !ok || e.AuthBox.ID() == 0 {
		return authbox.Suite{}, false
	}
	return e.AuthBox, true
}

// LookupAuthBoxPSK returns the registered authbox/psk.Suite for id.
func (r *Registry) LookupAuthBoxPSK(id pqc.SuiteID) (psk.Suite, bool) {
	e, ok := r.Lookup(id)
	if !ok || e.AuthBoxPSK.ID() == 0 {
		return psk.Suite{}, false
	}
	return e.AuthBoxPSK, true
}

// List returns a deterministic snapshot of all registered suite entries sorted by SuiteID.
func (r *Registry) List() []Entry {
	if r == nil {
		return nil
	}
	r.mu.RLock()
	defer r.mu.RUnlock()
	out := make([]Entry, 0, len(r.bySuite))
	for _, e := range r.bySuite {
		out = append(out, e)
	}
	slices.SortFunc(out, func(a, b Entry) int {
		if c := cmp.Compare(a.SuiteID, b.SuiteID); c != 0 {
			return c
		}
		return cmp.Compare(a.Name, b.Name)
	})
	return out
}
