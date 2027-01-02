package ir

import (
	"fmt"
	"regexp"
	"strings"
)

// DHEncoding declares how classical Diffie-Hellman is modeled in a scenario harness.
type DHEncoding string

const (
	// DHEquational uses the standard ProVerif DH equation dh(a, pk_dh(b)) = dh(b, pk_dh(a)).
	DHEquational DHEncoding = "equational"
	// DHPub models a CRQC adversary computing classical DH from public keys alone.
	DHPub DHEncoding = "dh_pub"
	// DHPair models role-oriented DH pairs (restricted to models justified in verify/deviations.json).
	DHPair DHEncoding = "dh_pair"
	// DHNone marks scenarios without classical Diffie-Hellman (e.g., HPKE KEM-only, AEAD, signatures).
	DHNone DHEncoding = "none"
)

// ScenarioSpec defines the declarative threat-model harness contract for one shipped ProVerif model.
type ScenarioSpec struct {
	Name                  string
	Family                string
	ExtraFamilies         []string
	Topology              string
	DHEncoding            DHEncoding
	TranscriptDigest      string
	PQ1Broken             bool
	Phase1Leak            string
	AcceptanceEvents      []string
	FallbackWitnessEvents []string
	NegativeEvents        []string
	RequiredGuards        []string
	ExpectedTrues         int
	AllowPhase            bool
}

var (
	acceptanceNameRe = regexp.MustCompile(`^[A-Za-z0-9_]*(?:Accepted|Verified|Opened|Confirmed|Done|Recv)[A-Za-z0-9_]*$`)
	eventEmitRe      = regexp.MustCompile(`\bevent\s+([A-Za-z0-9_]+)\s*\(`)
	topLetStartRe    = regexp.MustCompile(`^let\s+[A-Za-z0-9_]+`)
	cryptoGuardRe    = regexp.MustCompile(`\b(?:aead_dec\w*\(|aead_verify_cf\(|hs_open\(|tr_open\(|seg_open\(|verify\(|raw_aead_dec\()`)
	condGuardRe      = regexp.MustCompile(`\bif\s+[^;]+\bthen\b`)
	nonCryptoCondRe  = regexp.MustCompile(`\bif\s+(?:peer_kind|mode|hint)\s*=`)
	elseBranchRe     = regexp.MustCompile(`^\s*else\b`)
	placeholderRe    = regexp.MustCompile(`__[A-Z0-9_]+__`)
	commentBlockRe   = regexp.MustCompile(`(?s)\(\*.*?\*\)`)
	phaseWordRe      = regexp.MustCompile(`\bphase\b`)
)

// allowedDHPairModels lists the sole models permitted to use DHPair encoding
// (each justified in verify/deviations.json and cross-checked by scripts/check_deviations.py).
var allowedDHPairModels = map[string]bool{
	"cascade_v3_ik_3stage":       true,
	"cascade_v3_ik_psk_resolver": true,
}

// ValidateScenarioSpec checks declarative harness invariants before emission.
func ValidateScenarioSpec(spec ScenarioSpec, fam *FamilyIR) error {
	if spec.Name == "" || spec.Family == "" || fam == nil {
		return fmt.Errorf("scenario %q: missing family IR", spec.Name)
	}
	if err := validateScenarioEncoding(spec); err != nil {
		return err
	}
	if len(spec.AcceptanceEvents) == 0 {
		return fmt.Errorf("scenario %q: must declare at least one acceptance event", spec.Name)
	}
	if err := validateEventNames(spec); err != nil {
		return err
	}
	return validateRequiredGuards(spec, fam)
}

func validateScenarioEncoding(spec ScenarioSpec) error {
	if spec.DHEncoding == DHPair && !allowedDHPairModels[spec.Name] {
		return fmt.Errorf("scenario %q: dh_pair encoding forbidden outside justified deviations", spec.Name)
	}
	if spec.TranscriptDigest != "" && spec.TranscriptDigest != "cmt4_plaintext" {
		return fmt.Errorf("scenario %q: unsupported transcript digest %q", spec.Name, spec.TranscriptDigest)
	}
	return nil
}

func validateRequiredGuards(spec ScenarioSpec, fam *FamilyIR) error {
	for _, g := range spec.RequiredGuards {
		if !fam.HasGuard(g) {
			return fmt.Errorf("scenario %q: required SSA guard %q missing from family %s", spec.Name, g, fam.Family)
		}
	}
	return nil
}

func validateEventNames(spec ScenarioSpec) error {
	for _, ev := range spec.AcceptanceEvents {
		if !acceptanceNameRe.MatchString(ev) {
			return fmt.Errorf("scenario %q: acceptance event %q does not match ACCEPTANCE regex", spec.Name, ev)
		}
	}
	for _, ev := range spec.FallbackWitnessEvents {
		if !acceptanceNameRe.MatchString(ev) {
			return fmt.Errorf("scenario %q: fallback witness event %q does not match ACCEPTANCE regex", spec.Name, ev)
		}
	}
	if len(spec.FallbackWitnessEvents) > 0 && len(spec.RequiredGuards) == 0 {
		return fmt.Errorf("scenario %q: fallback witness events require non-empty RequiredGuards", spec.Name)
	}
	for _, ev := range spec.NegativeEvents {
		if acceptanceNameRe.MatchString(ev) {
			return fmt.Errorf("scenario %q: negative event %q must not match ACCEPTANCE regex", spec.Name, ev)
		}
	}
	return nil
}

// ValidateEmittedModel enforces post-emission structural invariants on generated ProVerif text.
func ValidateEmittedModel(spec ScenarioSpec, content string) error {
	if err := validateModelTextHygiene(spec.Name, content); err != nil {
		return err
	}
	body := stripPVComments(content)
	if err := validateModelPhaseAndBroken(spec, body); err != nil {
		return err
	}
	if err := validateNegativeEvents(spec, body); err != nil {
		return err
	}
	return validateAcceptancePlacement(spec, body)
}

func validateModelTextHygiene(name, content string) error {
	if strings.Contains(content, "\u2014") {
		return fmt.Errorf("scenario %q: emitted model contains prohibited em-dash", name)
	}
	if ph := placeholderRe.FindString(content); ph != "" {
		return fmt.Errorf("scenario %q: emitted model contains unreplaced placeholder %q", name, ph)
	}
	return validateHeaderComment(name, content)
}

func validateModelPhaseAndBroken(spec ScenarioSpec, body string) error {
	if spec.PQ1Broken && strings.Contains(body, "kem1_break(") {
		return fmt.Errorf("scenario %q: PQ1Broken harness must not use injective kem1_break(ct1)", spec.Name)
	}
	hasPhase := phaseWordRe.MatchString(body)
	if !spec.AllowPhase && hasPhase {
		return fmt.Errorf("scenario %q: unexpected phase keyword in non-phase scenario", spec.Name)
	}
	if spec.AllowPhase && !hasPhase {
		return fmt.Errorf("scenario %q: AllowPhase scenario missing phase statement", spec.Name)
	}
	return nil
}

func validateHeaderComment(name, content string) error {
	if !strings.HasPrefix(content, "(* Code generated by tools/ctaudit/cmd/go2pv; DO NOT EDIT.") {
		return fmt.Errorf("scenario %q: missing canonical go2pv header banner", name)
	}
	end := strings.Index(content, "*)")
	if end < 0 {
		return fmt.Errorf("scenario %q: unterminated header comment", name)
	}
	header := content[2:end]
	if strings.Contains(header, "(*") {
		return fmt.Errorf("scenario %q: nested comment opener in header", name)
	}
	for i := range len(header) {
		if header[i] > 127 {
			return fmt.Errorf("scenario %q: non-ASCII byte in header comment", name)
		}
	}
	return nil
}

func stripPVComments(s string) string {
	return commentBlockRe.ReplaceAllString(s, "")
}

func validateNegativeEvents(spec ScenarioSpec, body string) error {
	for _, ev := range spec.NegativeEvents {
		decl := regexp.MustCompile(`(?m)^event\s+` + regexp.QuoteMeta(ev) + `\s*\(`)
		if !decl.MatchString(body) {
			return fmt.Errorf("scenario %q: declared negative event %q missing event declaration", spec.Name, ev)
		}
		if !strings.Contains(body, "event("+ev+"(") {
			return fmt.Errorf("scenario %q: declared negative event %q missing query reference", spec.Name, ev)
		}
	}
	return nil
}

func validateAcceptancePlacement(spec ScenarioSpec, body string) error {
	for _, ev := range spec.AcceptanceEvents {
		if !strings.Contains(body, "event "+ev+"(") {
			return fmt.Errorf("scenario %q: declared acceptance event %q never emitted", spec.Name, ev)
		}
	}
	for _, ev := range spec.FallbackWitnessEvents {
		decl := regexp.MustCompile(`(?m)^event\s+` + regexp.QuoteMeta(ev) + `\s*\(`)
		if !decl.MatchString(body) {
			return fmt.Errorf("scenario %q: declared fallback witness event %q missing event declaration", spec.Name, ev)
		}
		if !strings.Contains(body, "event "+ev+"(") {
			return fmt.Errorf("scenario %q: declared fallback witness event %q never emitted", spec.Name, ev)
		}
	}
	return checkEventsAfterGuards(spec, body)
}

func checkEventsAfterGuards(spec ScenarioSpec, body string) error {
	acceptSet := make(map[string]bool, len(spec.AcceptanceEvents))
	for _, ev := range spec.AcceptanceEvents {
		acceptSet[ev] = true
	}
	fallbackSet := make(map[string]bool, len(spec.FallbackWitnessEvents))
	for _, ev := range spec.FallbackWitnessEvents {
		fallbackSet[ev] = true
	}
	for _, sec := range splitRoleSections(body) {
		if err := checkSectionGuards(spec.Name, sec, acceptSet, fallbackSet); err != nil {
			return err
		}
	}
	return nil
}

func isTopLevelRoleStart(line, tr string) bool {
	if tr == "process" {
		return true
	}
	if strings.HasPrefix(line, " ") || strings.HasPrefix(line, "\t") {
		return false
	}
	return topLetStartRe.MatchString(tr)
}

func splitRoleSections(body string) []string {
	var sections []string
	var cur strings.Builder
	inBody := false
	for line := range strings.SplitSeq(body, "\n") {
		if isTopLevelRoleStart(line, strings.TrimSpace(line)) {
			if inBody {
				sections = append(sections, cur.String())
				cur.Reset()
			}
			inBody = true
		}
		if inBody {
			cur.WriteString(line)
			cur.WriteByte('\n')
		}
	}
	if inBody && cur.Len() > 0 {
		sections = append(sections, cur.String())
	}
	return sections
}

func lineHasCryptoGuard(line string) bool {
	if cryptoGuardRe.MatchString(line) {
		return true
	}
	if condGuardRe.MatchString(line) && !nonCryptoCondRe.MatchString(line) {
		return true
	}
	return false
}

type sectionGuardState struct {
	scenarioName     string
	acceptSet        map[string]bool
	fallbackSet      map[string]bool
	guardSeen        bool
	cryptoGuardSeen  bool
	preIfCryptoStack []bool
}

func (s *sectionGuardState) enterElse() {
	s.guardSeen = false
	if n := len(s.preIfCryptoStack); n > 0 {
		s.cryptoGuardSeen = s.preIfCryptoStack[n-1]
		s.preIfCryptoStack = s.preIfCryptoStack[:n-1]
	} else {
		s.cryptoGuardSeen = false
	}
}

func checkSectionGuards(scenarioName, sec string, acceptSet, fallbackSet map[string]bool) error {
	st := &sectionGuardState{
		scenarioName: scenarioName,
		acceptSet:    acceptSet,
		fallbackSet:  fallbackSet,
	}
	for line := range strings.SplitSeq(sec, "\n") {
		if elseBranchRe.MatchString(line) {
			st.enterElse()
		}
		if err := st.checkLineEvents(line); err != nil {
			return err
		}
	}
	return nil
}

func (s *sectionGuardState) checkLineEvents(line string) error {
	for stmt := range strings.SplitSeq(line, ";") {
		if err := s.checkStmt(stmt); err != nil {
			return err
		}
	}
	return nil
}

func (s *sectionGuardState) observeGuards(fragment string) {
	if cryptoGuardRe.MatchString(fragment) {
		s.cryptoGuardSeen = true
	}
	if lineHasCryptoGuard(fragment) {
		s.guardSeen = true
	}
}

func (s *sectionGuardState) checkStmt(stmt string) error {
	if condGuardRe.MatchString(stmt) {
		s.preIfCryptoStack = append(s.preIfCryptoStack, s.cryptoGuardSeen)
	}
	if evLoc := eventEmitRe.FindStringSubmatchIndex(stmt); evLoc != nil {
		s.observeGuards(stmt[:evLoc[0]])
		if err := s.checkEventAllowed(stmt[evLoc[2]:evLoc[3]]); err != nil {
			return err
		}
	}
	s.observeGuards(stmt)
	return nil
}

func (s *sectionGuardState) checkEventAllowed(evName string) error {
	if s.acceptSet[evName] && !s.guardSeen {
		return fmt.Errorf("scenario %q: acceptance event %q emitted before any verification/decryption guard", s.scenarioName, evName)
	}
	if s.fallbackSet[evName] && !s.cryptoGuardSeen {
		return fmt.Errorf("scenario %q: fallback witness event %q emitted without a dominating decryption/verification guard", s.scenarioName, evName)
	}
	return nil
}
