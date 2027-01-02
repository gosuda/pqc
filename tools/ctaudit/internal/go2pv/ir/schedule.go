package ir

import (
	"encoding/json"
	"maps"
	"slices"
	"strings"
)

// ScheduleJSON is the deterministic summary emitted to verify/proverif/generated/ssa-schedule.json
// for downstream consumers (scripts/check_protocol_traces.py, scripts/check_cryptoverif_traces.py,
// and scripts/check_release.py).
type ScheduleJSON struct {
	SchemaVersion int                       `json:"schema_version"`
	GoFiles       []GoFileDigest            `json:"go_files"`
	Families      map[string]FamilySchedule `json:"families"`
	Models        map[string]ModelSchedule  `json:"models"`
	CascadeCVMap  CascadeScheduleProjection `json:"cascade_cv_schedule"`
}

// FamilySchedule summarizes one SSA-extracted protocol family for machine inspection.
type FamilySchedule struct {
	Family      string               `json:"family"`
	GoFiles     []GoFileDigest       `json:"go_files"`
	PublicRoots []string             `json:"public_roots"`
	Helpers     []string             `json:"helpers"`
	Domains     map[string]string    `json:"domains"`
	Roles       []RoleIR             `json:"roles,omitempty"`
	Primitives  []PrimitiveBindingIR `json:"primitives,omitempty"`
}

// ModelSchedule records the declarative contract and source binding of one generated .pv model.
type ModelSchedule struct {
	Filename         string   `json:"filename"`
	Family           string   `json:"family"`
	Topology         string   `json:"topology"`
	DHEncoding       string   `json:"dh_encoding"`
	TranscriptDigest string   `json:"transcript_digest,omitempty"`
	Phase1Leak       string   `json:"phase1_leak,omitempty"`
	ExpectedTrues    int      `json:"expected_trues"`
	AcceptanceEvents []string `json:"acceptance_events"`
	NegativeEvents   []string `json:"negative_events,omitempty"`
	GoFiles          []string `json:"go_files"`
}

// CascadeScheduleProjection exposes the SSA-extracted Cascade XX, IK, Ratchet,
// Header-Mask, and Datagram-Segment domains and ordered crypto steps for
// CryptoVerif projection checks.
type CascadeScheduleProjection struct {
	Domains       map[string]string `json:"domains"`
	XXSteps       []string          `json:"xx_steps"`
	IKSteps       []string          `json:"ik_steps"`
	RatchetSteps  []string          `json:"ratchet_steps"`
	HeaderSteps   []string          `json:"header_steps"`
	DatagramSteps []string          `json:"datagram_steps"`
}

// MarshalScheduleJSON builds and canonically serializes ssa-schedule.json.
func MarshalScheduleJSON(prog *ProgramIR, specs []ScenarioSpec) ([]byte, error) {
	out := ScheduleJSON{
		SchemaVersion: SchemaVersion,
		GoFiles:       sortFileDigests(prog.AllGoFiles),
		Families:      make(map[string]FamilySchedule, len(prog.Families)),
		Models:        make(map[string]ModelSchedule, len(specs)),
	}
	for _, k := range slices.Sorted(maps.Keys(prog.Families)) {
		f := prog.Families[k]
		out.Families[k] = FamilySchedule{
			Family:      f.Family,
			GoFiles:     sortFileDigests(f.GoFiles),
			PublicRoots: slices.Clone(f.PublicRoots),
			Helpers:     slices.Clone(f.Helpers),
			Domains:     maps.Clone(f.Domains),
			Roles:       f.Roles,
			Primitives:  f.Primitives,
		}
	}
	for _, sp := range specs {
		fileSet := make(map[string]bool)
		addFamFiles := func(famName string) {
			if fam, ok := prog.Families[famName]; ok {
				for _, gf := range fam.GoFiles {
					fileSet[gf.Path] = true
				}
			}
		}
		addFamFiles(sp.Family)
		for _, ef := range sp.ExtraFamilies {
			addFamFiles(ef)
		}
		files := slices.Sorted(maps.Keys(fileSet))
		acceptEvs := append(slices.Clone(sp.AcceptanceEvents), sp.FallbackWitnessEvents...)
		out.Models[sp.Name+".pv"] = ModelSchedule{
			Filename:         sp.Name + ".pv",
			Family:           sp.Family,
			Topology:         sp.Topology,
			DHEncoding:       string(sp.DHEncoding),
			TranscriptDigest: sp.TranscriptDigest,
			Phase1Leak:       sp.Phase1Leak,
			ExpectedTrues:    sp.ExpectedTrues,
			AcceptanceEvents: acceptEvs,
			NegativeEvents:   slices.Clone(sp.NegativeEvents),
			GoFiles:          files,
		}
	}
	out.CascadeCVMap = buildCascadeCVProjection(prog)
	data, err := json.MarshalIndent(out, "", "  ")
	if err != nil {
		return nil, err
	}
	return append(data, '\n'), nil
}

func buildCascadeCVProjection(prog *ProgramIR) CascadeScheduleProjection {
	proj := CascadeScheduleProjection{Domains: make(map[string]string)}
	if f, ok := prog.Families["cascade_pqs"]; ok {
		maps.Copy(proj.Domains, f.Domains)
		proj.XXSteps = collectRoleStepKeys(f, "xx_")
		proj.IKSteps = collectRoleStepKeys(f, "ik_")
		proj.RatchetSteps = collectRoleStepKeys(f, "ratchet_")
		proj.HeaderSteps = collectRoleStepKeys(f, "header_")
		proj.DatagramSteps = collectRoleStepKeys(f, "datagram_")
	}
	return proj
}

func collectRoleStepKeys(f *FamilyIR, prefix string) []string {
	var out []string
	seen := make(map[string]bool)
	for _, r := range f.Roles {
		if !strings.HasPrefix(r.Name, prefix) {
			continue
		}
		for _, st := range r.Steps {
			key := stepKey(st)
			if key != "" && !seen[key] {
				seen[key] = true
				out = append(out, key)
			}
		}
	}
	return out
}

func stepKey(st Step) string {
	switch {
	case st.Label != "":
		return string(st.Op) + ":" + st.Label
	case st.DomainConst != "":
		return string(st.Op) + ":" + st.DomainConst
	case st.Guard != "":
		return string(st.Op) + ":" + st.Guard
	default:
		return string(st.Op)
	}
}

func sortFileDigests(in []GoFileDigest) []GoFileDigest {
	out := slices.Clone(in)
	slices.SortFunc(out, func(a, b GoFileDigest) int {
		if a.Path < b.Path {
			return -1
		}
		if a.Path > b.Path {
			return 1
		}
		return 0
	})
	return out
}
