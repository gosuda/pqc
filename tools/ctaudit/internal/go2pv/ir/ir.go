// Package ir defines the typed Protocol SSA Intermediate Representation,
// declarative scenario harness contracts, and deterministic schedule schema
// emitted by go2pv from production Go SSA.
package ir

import (
	"fmt"
	"strings"
)

// SchemaVersion is the wire schema version of verify/proverif/generated/ssa-schedule.json.
const SchemaVersion = 1

// StepOp classifies a lifted Go SSA protocol operation.
type StepOp string

// Supported Protocol SSA IR operations.
const (
	OpHash            StepOp = "hash"
	OpHKDFExtract     StepOp = "hkdf_extract"
	OpHKDFExpand      StepOp = "hkdf_expand"
	OpLabeledDerive   StepOp = "labeled_derive"
	OpLabeledExtract  StepOp = "labeled_extract"
	OpLabeledExpand   StepOp = "labeled_expand"
	OpMixHash         StepOp = "mix_hash"
	OpMixKey          StepOp = "mix_key"
	OpMixDH           StepOp = "mix_dh"
	OpDeriveKeyIV     StepOp = "derive_key_iv"
	OpConfirmTag      StepOp = "confirm_tag"
	OpSplitTransport  StepOp = "split_transport"
	OpAEADSeal        StepOp = "aead_seal"
	OpAEADOpen        StepOp = "aead_open"
	OpCTXNew          StepOp = "ctx_new"
	OpCTXTag          StepOp = "ctx_tag"
	OpKEMEncaps       StepOp = "kem_encaps"
	OpKEMDecaps       StepOp = "kem_decaps"
	OpDH              StepOp = "dh"
	OpSign            StepOp = "sign"
	OpVerify          StepOp = "verify"
	OpRand            StepOp = "rand"
	OpGuard           StepOp = "guard"
	OpBranch          StepOp = "branch"
	OpAssign          StepOp = "assign"
	OpStreamInit      StepOp = "stream_init"
	OpStreamRekey     StepOp = "stream_rekey"
	OpStreamSeal      StepOp = "stream_seal"
	OpStreamOpen      StepOp = "stream_open"
	OpRatchetKeys     StepOp = "ratchet_keys"
	OpSegmentMaterial StepOp = "segment_material"
	OpCombinerInput   StepOp = "combiner_input"
	OpCompositeMsg    StepOp = "composite_msg"
)

// GoFileDigest binds one repo-relative extracted Go source file to its SHA-256 hex digest.
type GoFileDigest struct {
	Path   string `json:"path"`
	SHA256 string `json:"sha256"`
}

// Step represents a single lifted cryptographic operation, guard, branch, or
// value-copy snapshot node in a RoleIR DAG.
type Step struct {
	Op          StepOp   `json:"op"`
	Callee      string   `json:"callee"`
	DomainConst string   `json:"domain_const,omitempty"`
	Label       string   `json:"label,omitempty"`
	Inputs      []string `json:"inputs,omitempty"`
	Outputs     []string `json:"outputs,omitempty"`
	Guard       string   `json:"guard,omitempty"`
	SourcePos   string   `json:"source_pos,omitempty"`
}

// RoleIR holds the lifted SSA DAG for one internal protocol helper function.
type RoleIR struct {
	Name       string   `json:"name"`
	HelperFunc string   `json:"helper_func"`
	Params     []string `json:"params,omitempty"`
	Steps      []Step   `json:"steps"`
}

// PrimitiveBindingIR records an SSA-extracted domain string or reconstructed
// byte-array label together with its ordered symbolic input tuple.
type PrimitiveBindingIR struct {
	Name        string   `json:"name"`
	HelperFunc  string   `json:"helper_func"`
	DomainKey   string   `json:"domain_key,omitempty"`
	DomainValue string   `json:"domain_value"`
	Inputs      []string `json:"inputs,omitempty"`
	SourcePos   string   `json:"source_pos,omitempty"`
}

// FamilyIR aggregates all SSA-extracted files, VTA roots, target helpers,
// lifted roles, primitive bindings, and domain constants for one protocol family.
type FamilyIR struct {
	Family      string               `json:"family"`
	GoFiles     []GoFileDigest       `json:"go_files"`
	PublicRoots []string             `json:"public_roots"`
	Helpers     []string             `json:"helpers"`
	Domains     map[string]string    `json:"domains"`
	Roles       []RoleIR             `json:"roles,omitempty"`
	Primitives  []PrimitiveBindingIR `json:"primitives,omitempty"`
}

// ProgramIR is the complete SSA extraction result across all 11 protocol families.
type ProgramIR struct {
	SchemaVersion int                  `json:"schema_version"`
	Families      map[string]*FamilyIR `json:"families"`
	AllGoFiles    []GoFileDigest       `json:"go_files"`
}

// ProVerifDomainConst deterministically and injectively encodes a domain string
// into a valid ProVerif bitstring constant identifier matching ^DOM_[A-Za-z0-9_]+$.
func ProVerifDomainConst(val string) string {
	if val == "" {
		return "DOM__"
	}
	var b strings.Builder
	b.Grow(4 + len(val)*3)
	b.WriteString("DOM_")
	for i := range len(val) {
		c := val[i]
		if isASCIIAlphaNum(c) {
			b.WriteByte(c)
		} else {
			fmt.Fprintf(&b, "_%02x", c)
		}
	}
	return b.String()
}

func isASCIIAlphaNum(c byte) bool {
	return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z')
}

// ConstDecl emits a deduplicated ProVerif bitstring constant declaration line.
func ConstDecl(names ...string) string {
	seen := make(map[string]bool, len(names))
	uniq := make([]string, 0, len(names))
	for _, n := range names {
		if n == "" || seen[n] {
			continue
		}
		seen[n] = true
		uniq = append(uniq, n)
	}
	return "const " + strings.Join(uniq, ", ") + " : bitstring."
}

// HasGuard reports whether any RoleIR step in fam records a guard matching name.
func (f *FamilyIR) HasGuard(guard string) bool {
	for _, r := range f.Roles {
		for _, s := range r.Steps {
			if s.Op == OpGuard && (s.Guard == guard || strings.Contains(s.Callee, guard)) {
				return true
			}
		}
	}
	return false
}

// RequireDomain looks up key in f.Domains and returns its ProVerif constant name.
func (f *FamilyIR) RequireDomain(key string) (string, error) {
	v := f.Domains[key]
	if v == "" {
		return "", fmt.Errorf("family %s: missing SSA-extracted domain %q", f.Family, key)
	}
	return ProVerifDomainConst(v), nil
}
