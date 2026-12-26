// Package registry provides an explicit, non-global Registry for dynamic SuiteID
// and ASN.1 OID lookup without mutable package-level state.
package registry

import (
	"cmp"
	"encoding/asn1"
	"slices"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/authbox/psk"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
	"gosuda.org/pqc/x509key"
)

// Entry represents a registered suite or OID binding in a Registry.
type Entry struct {
	SuiteID    pqc.SuiteID
	Name       string
	Kind       pqc.Kind
	OID        asn1.ObjectIdentifier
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

// FromOID creates an OID-only Registry Entry (for PKIX/PKCS#8 algorithm metadata lookup).
func FromOID(name string, oid asn1.ObjectIdentifier) Entry {
	return Entry{
		Name: name,
		OID:  cloneOID(oid),
	}
}

func cloneOID(oid asn1.ObjectIdentifier) asn1.ObjectIdentifier {
	if len(oid) == 0 {
		return nil
	}
	cp := make(asn1.ObjectIdentifier, len(oid))
	copy(cp, oid)
	return cp
}

func cloneEntry(e Entry) Entry {
	e.OID = cloneOID(e.OID)
	return e
}

// Registry is an explicit, concurrency-safe dynamic suite and OID directory.
// Callers opt into conservative suites by calling reg.Add(suite.Suites()...).
type Registry struct {
	mu sync.RWMutex
	// +checklocks:mu
	bySuite map[pqc.SuiteID]Entry
	// +checklocks:mu
	byOID map[string]Entry
}

// New returns an empty Registry.
func New() *Registry {
	return &Registry{
		bySuite: make(map[pqc.SuiteID]Entry),
		byOID:   make(map[string]Entry),
	}
}

// NewTier1 returns a Registry pre-populated with all Tier 1 box suites and Tier 1 X.509 OIDs.
func NewTier1() *Registry {
	r := New()
	entries := []Entry{
		FromSecretBox(secretbox.SuiteAEGIS256CMT()),
		FromSecretBox(secretbox.SuiteXChaCha20Poly1305CTX()),
		FromSecretBox(secretbox.SuiteAES256GCMCTX()),
		FromSecretBox(secretbox.SuiteAES256GCMSIVCTX()),
		FromSecretBox(secretbox.SuiteAES256GCMSIVDetCTX()),
		FromSealBox(sealbox.SuiteXWingAEGIS256()),
		FromSealBox(sealbox.SuiteXWingXChaCha()),
		FromSealBox(sealbox.SuiteXWingAES256GCM()),
		FromSealBox(sealbox.SuiteMLKEM768P256AESGCM()),
		FromSealBox(sealbox.SuiteMLKEM1024P384AESGCM()),
		FromAuthBox(authbox.SuiteMLDSA65Ed25519XWing()),
		FromAuthBox(authbox.SuiteMLDSA87Ed448MLKEM1024()),
		FromAuthBoxPSK(psk.SuiteXWingAEGIS256()),
		FromOID("ML-KEM-512", x509key.OIDMLKEM512()),
		FromOID("ML-KEM-768", x509key.OIDMLKEM768()),
		FromOID("ML-KEM-1024", x509key.OIDMLKEM1024()),
		FromOID("ML-DSA-44", x509key.OIDMLDSA44()),
		FromOID("ML-DSA-65", x509key.OIDMLDSA65()),
		FromOID("ML-DSA-87", x509key.OIDMLDSA87()),
		FromOID("ML-DSA-65+Ed25519", x509key.OIDMLDSA65Ed25519()),
		FromOID("ML-DSA-87+Ed448", x509key.OIDMLDSA87Ed448()),
		FromOID("SLH-DSA-SHA2-128s", x509key.OIDSLHDSASHA2128s()),
		FromOID("SLH-DSA-SHA2-128f", x509key.OIDSLHDSASHA2128f()),
		FromOID("SLH-DSA-SHA2-192s", x509key.OIDSLHDSASHA2192s()),
		FromOID("SLH-DSA-SHA2-192f", x509key.OIDSLHDSASHA2192f()),
		FromOID("SLH-DSA-SHA2-256s", x509key.OIDSLHDSASHA2256s()),
		FromOID("SLH-DSA-SHA2-256f", x509key.OIDSLHDSASHA2256f()),
		FromOID("SLH-DSA-SHAKE-128s", x509key.OIDSLHDSASHAKE128s()),
		FromOID("SLH-DSA-SHAKE-128f", x509key.OIDSLHDSASHAKE128f()),
		FromOID("SLH-DSA-SHAKE-192s", x509key.OIDSLHDSASHAKE192s()),
		FromOID("SLH-DSA-SHAKE-192f", x509key.OIDSLHDSASHAKE192f()),
		FromOID("SLH-DSA-SHAKE-256s", x509key.OIDSLHDSASHAKE256s()),
		FromOID("SLH-DSA-SHAKE-256f", x509key.OIDSLHDSASHAKE256f()),
	}
	_ = r.Add(entries...)
	return r
}

// Add registers one or more entries atomically, rejecting invalid or conflicting duplicate entries.
func (r *Registry) Add(entries ...Entry) error {
	if r == nil {
		return pqc.ErrInvalidInput
	}
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.bySuite == nil {
		r.bySuite = make(map[pqc.SuiteID]Entry)
	}
	if r.byOID == nil {
		r.byOID = make(map[string]Entry)
	}
	if err := r.validateBatchLocked(entries); err != nil {
		return err
	}
	for i := range entries {
		e := cloneEntry(entries[i])
		if e.SuiteID != 0 {
			r.bySuite[e.SuiteID] = e
		}
		if len(e.OID) > 0 {
			r.byOID[e.OID.String()] = e
		}
	}
	return nil
}

// +checklocks:r.mu
func (r *Registry) validateBatchLocked(entries []Entry) error {
	seenSuite := make(map[pqc.SuiteID]struct{}, len(entries))
	seenOID := make(map[string]struct{}, len(entries))
	for i := range entries {
		if err := r.validateEntryLocked(entries[i], seenSuite, seenOID); err != nil {
			return err
		}
	}
	return nil
}

// +checklocks:r.mu
func (r *Registry) validateEntryLocked(e Entry, seenSuite map[pqc.SuiteID]struct{}, seenOID map[string]struct{}) error {
	if e.SuiteID == 0 && len(e.OID) == 0 {
		return pqc.ErrInvalidInput
	}
	if err := r.validateSuitePartLocked(e, seenSuite); err != nil {
		return err
	}
	if len(e.OID) > 0 {
		return checkUniqueOID(r.byOID, seenOID, e.OID.String())
	}
	return nil
}

// +checklocks:r.mu
func (r *Registry) validateSuitePartLocked(e Entry, seenSuite map[pqc.SuiteID]struct{}) error {
	if e.SuiteID == 0 {
		if _, _, count := extractBoundSuite(e); count != 0 || e.Kind != 0 {
			return pqc.ErrInvalidInput
		}
		return nil
	}
	if err := validateBoundSuite(e); err != nil {
		return err
	}
	return checkUniqueSuite(r.bySuite, seenSuite, e.SuiteID)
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

func checkUniqueSuite(existing map[pqc.SuiteID]Entry, seen map[pqc.SuiteID]struct{}, id pqc.SuiteID) error {
	if _, ok := existing[id]; ok {
		return pqc.ErrInvalidInput
	}
	if _, ok := seen[id]; ok {
		return pqc.ErrInvalidInput
	}
	seen[id] = struct{}{}
	return nil
}

func checkUniqueOID(existing map[string]Entry, seen map[string]struct{}, k string) error {
	if _, ok := existing[k]; ok {
		return pqc.ErrInvalidInput
	}
	if _, ok := seen[k]; ok {
		return pqc.ErrInvalidInput
	}
	seen[k] = struct{}{}
	return nil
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
	return cloneEntry(e), true
}

// LookupOID returns the registered Entry for ASN.1 ObjectIdentifier oid.
func (r *Registry) LookupOID(oid asn1.ObjectIdentifier) (Entry, bool) {
	if r == nil || len(oid) == 0 {
		return Entry{}, false
	}
	r.mu.RLock()
	defer r.mu.RUnlock()
	e, ok := r.byOID[oid.String()]
	if !ok {
		return Entry{}, false
	}
	return cloneEntry(e), true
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

// List returns a deterministic snapshot of all registered suite and OID entries.
func (r *Registry) List() []Entry {
	if r == nil {
		return nil
	}
	r.mu.RLock()
	defer r.mu.RUnlock()
	out := make([]Entry, 0, len(r.bySuite)+len(r.byOID))
	for _, e := range r.bySuite {
		out = append(out, cloneEntry(e))
	}
	for _, e := range r.byOID {
		if e.SuiteID == 0 {
			out = append(out, cloneEntry(e))
		}
	}
	slices.SortFunc(out, func(a, b Entry) int {
		if c := cmp.Compare(a.SuiteID, b.SuiteID); c != 0 {
			return c
		}
		if c := cmp.Compare(a.OID.String(), b.OID.String()); c != 0 {
			return c
		}
		return cmp.Compare(a.Name, b.Name)
	})
	return out
}
