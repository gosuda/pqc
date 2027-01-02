package main

import (
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"maps"
	"path/filepath"
	"slices"
	"strings"
)

type go2leanUnit struct {
	Name  string
	GoPkg string
	Files []string
}

type goFuncInfo struct {
	CanonicalName string
	IsPure        bool
}

type extractedTheorem struct {
	FullName       string
	FAll           map[string]bool
	FCore          map[string]bool
	IsCascadeTrace bool
	CascadeTargets map[string]bool
}

type go2leanParser struct {
	units   []go2leanUnit
	inUnits bool
	inFiles bool
}

func parseGo2LeanUnits(path string) ([]go2leanUnit, error) {
	data, err := readInput(path)
	if err != nil {
		return nil, fmt.Errorf("read go2lean config: %w", err)
	}
	var p go2leanParser
	for raw := range strings.SplitSeq(string(data), "\n") {
		p.feedLine(stripYAMLComment(raw))
	}
	return validateGo2LeanUnits(p.units)
}

func (p *go2leanParser) feedLine(line string) {
	trimmed := strings.TrimSpace(line)
	if trimmed == "" {
		return
	}
	if !strings.HasPrefix(line, " ") && !strings.HasPrefix(line, "\t") {
		p.inUnits = trimmed == "units:"
		p.inFiles = false
		return
	}
	if !p.inUnits {
		return
	}
	if name, ok := strings.CutPrefix(line, "  - name:"); ok {
		p.units = append(p.units, go2leanUnit{Name: cleanYAMLScalar(name)})
		p.inFiles = false
		return
	}
	if len(p.units) == 0 {
		return
	}
	p.feedUnitField(line, &p.units[len(p.units)-1])
}

func (p *go2leanParser) feedUnitField(line string, cur *go2leanUnit) {
	if pkg, ok := strings.CutPrefix(line, "    go_pkg:"); ok {
		cur.GoPkg = cleanYAMLScalar(pkg)
		p.inFiles = false
		return
	}
	if filesVal, ok := strings.CutPrefix(line, "    files:"); ok {
		rest := strings.TrimSpace(filesVal)
		p.inFiles = rest == ""
		if !p.inFiles {
			cur.Files = append(cur.Files, parseYAMLInlineList(rest)...)
		}
		return
	}
	if p.inFiles && strings.HasPrefix(line, "      - ") {
		cur.Files = append(cur.Files, cleanYAMLScalar(strings.TrimPrefix(line, "      - ")))
		return
	}
	if strings.HasPrefix(line, "    ") && !strings.HasPrefix(line, "      ") {
		p.inFiles = false
	}
}

func validateGo2LeanUnits(units []go2leanUnit) ([]go2leanUnit, error) {
	if len(units) == 0 {
		return nil, errors.New("no units parsed from verify/go2lean.yml")
	}
	for _, u := range units {
		if u.Name == "" || u.GoPkg == "" {
			return nil, fmt.Errorf("incomplete go2lean unit %+v", u)
		}
	}
	return units, nil
}

func stripYAMLComment(line string) string {
	before, _, _ := strings.Cut(line, "#")
	return before
}

func cleanYAMLScalar(s string) string {
	return strings.Trim(strings.TrimSpace(s), `"'`)
}

func parseYAMLInlineList(s string) []string {
	s = strings.TrimSpace(strings.TrimSuffix(strings.TrimPrefix(strings.TrimSpace(s), "["), "]"))
	if s == "" {
		return nil
	}
	var out []string
	for part := range strings.SplitSeq(s, ",") {
		if item := cleanYAMLScalar(part); item != "" {
			out = append(out, item)
		}
	}
	return out
}

func loadUnitGoFuncs(repoRoot string, units []go2leanUnit) (map[string]map[string]goFuncInfo, error) {
	result := make(map[string]map[string]goFuncInfo, len(units))
	for _, u := range units {
		relDir, err := unitRelDir(u)
		if err != nil {
			return nil, err
		}
		funcs := make(map[string]goFuncInfo)
		for _, fileName := range u.Files {
			if err := parseGoFileFuncs(filepath.Join(repoRoot, relDir, fileName), u.GoPkg, funcs); err != nil {
				return nil, err
			}
		}
		result[u.Name] = funcs
	}
	return result, nil
}

func unitRelDir(u go2leanUnit) (string, error) {
	if u.GoPkg == module {
		return ".", nil
	}
	rel, ok := strings.CutPrefix(u.GoPkg, module+"/")
	if !ok {
		return "", fmt.Errorf("go2lean unit %s has unexpected go_pkg %s", u.Name, u.GoPkg)
	}
	return filepath.FromSlash(rel), nil
}

func parseGoFileFuncs(path, pkgPath string, out map[string]goFuncInfo) error {
	src, err := readInput(path)
	if err != nil {
		return fmt.Errorf("read go source %s: %w", path, err)
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, path, src, parser.ParseComments)
	if err != nil {
		return fmt.Errorf("parse go source %s: %w", path, err)
	}
	for i, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok {
			continue
		}
		prevEnd := file.Package
		if i > 0 {
			prevEnd = file.Decls[i-1].End()
		}
		leanIdent, canonical := declSymbolNames(pkgPath, fn)
		if leanIdent == "" {
			continue
		}
		out[leanIdent] = goFuncInfo{
			CanonicalName: canonical,
			IsPure:        hasGobraPureComment(file.Comments, prevEnd, fn.Pos()),
		}
	}
	return nil
}

func declSymbolNames(pkgPath string, fn *ast.FuncDecl) (string, string) {
	if fn.Recv == nil || len(fn.Recv.List) == 0 {
		return fn.Name.Name, pkgPath + "." + fn.Name.Name
	}
	recvType, isPtr := receiverTypeName(fn.Recv.List[0].Type)
	if recvType == "" {
		return "", ""
	}
	leanIdent := recvType + "_" + fn.Name.Name
	if isPtr {
		return leanIdent, fmt.Sprintf("%s.(*%s).%s", pkgPath, recvType, fn.Name.Name)
	}
	return leanIdent, fmt.Sprintf("%s.%s.%s", pkgPath, recvType, fn.Name.Name)
}

func receiverTypeName(expr ast.Expr) (string, bool) {
	switch t := expr.(type) {
	case *ast.StarExpr:
		name, _ := receiverTypeName(t.X)
		return name, true
	case *ast.Ident:
		return t.Name, false
	case *ast.IndexExpr:
		return receiverTypeName(t.X)
	case *ast.IndexListExpr:
		return receiverTypeName(t.X)
	default:
		return "", false
	}
}

func hasGobraPureComment(groups []*ast.CommentGroup, after, before token.Pos) bool {
	for _, g := range groups {
		if g.End() <= after || g.Pos() >= before {
			continue
		}
		if commentGroupHasPure(g) {
			return true
		}
	}
	return false
}

func commentGroupHasPure(g *ast.CommentGroup) bool {
	for _, c := range g.List {
		if isGobraPureText(c.Text) {
			return true
		}
	}
	return false
}

func isGobraPureText(text string) bool {
	if body, ok := cutBlockGobraComment(text); ok {
		for line := range strings.SplitSeq(body, "\n") {
			if hasLeadingPureKeyword(line) {
				return true
			}
		}
		return false
	}
	if rest, ok := strings.CutPrefix(text, "//@"); ok {
		return hasLeadingPureKeyword(rest)
	}
	return false
}

func cutBlockGobraComment(text string) (string, bool) {
	rest, ok := strings.CutPrefix(text, "/*@")
	if !ok {
		return "", false
	}
	return strings.CutSuffix(rest, "@*/")
}

func hasLeadingPureKeyword(line string) bool {
	trimmed := strings.TrimSpace(line)
	return trimmed == "pure" || strings.HasPrefix(trimmed, "pure ") || strings.HasPrefix(trimmed, "pure\t")
}

func extractPolicyTheorems(m *policy, repoRoot string) (map[string]extractedTheorem, error) {
	cited := collectCitedRefinementTheorems(m)
	units, err := parseGo2LeanUnits(filepath.Join(repoRoot, "verify", "go2lean.yml"))
	if err != nil {
		return nil, err
	}
	unitFuncs, err := loadUnitGoFuncs(repoRoot, units)
	if err != nil {
		return nil, err
	}
	modules := make(map[string]*leanModule)
	result := make(map[string]extractedTheorem, len(cited))
	for _, fullName := range cited {
		ex, err := extractOneTheorem(fullName, repoRoot, modules, unitFuncs)
		if err != nil {
			return nil, err
		}
		result[fullName] = ex
	}
	return result, nil
}

func extractOneTheorem(fullName, repoRoot string, modules map[string]*leanModule, unitFuncs map[string]map[string]goFuncInfo) (extractedTheorem, error) {
	modName, _, ok := splitRefinementTheorem(fullName)
	if !ok {
		return extractedTheorem{}, fmt.Errorf("invalid refinement theorem name %q", fullName)
	}
	mod, err := loadCachedLeanModule(repoRoot, modName, modules)
	if err != nil {
		return extractedTheorem{}, err
	}
	thm, exists := mod.Theorems[fullName]
	if !exists {
		return extractedTheorem{}, fmt.Errorf("theorem %s not found in Spec/Refinement/%s.lean", fullName, modName)
	}
	return extractTheoremFuncs(mod, thm, unitFuncs)
}

func loadCachedLeanModule(repoRoot, modName string, modules map[string]*leanModule) (*leanModule, error) {
	if mod := modules[modName]; mod != nil {
		return mod, nil
	}
	leanPath := filepath.Join(repoRoot, "spec", "lean4", "Spec", "Refinement", modName+".lean")
	mod, err := parseLeanModule(leanPath, modName)
	if err != nil {
		return nil, err
	}
	modules[modName] = mod
	return mod, nil
}

func collectCitedRefinementTheorems(m *policy) []string {
	seen := make(map[string]bool)
	for _, ops := range m.Families {
		for _, op := range ops {
			addRefinementClaims(seen, op.Theorems)
		}
	}
	for _, c := range m.Components {
		addRefinementClaims(seen, c.Functional)
	}
	return slices.Sorted(maps.Keys(seen))
}

func splitRefinementTheorem(fullName string) (string, string, bool) {
	rest, ok := strings.CutPrefix(fullName, refinementPrefix)
	if !ok {
		return "", "", false
	}
	mod, name, ok := strings.Cut(rest, ".")
	if !ok || mod == "" || name == "" || strings.Contains(name, ".") {
		return "", "", false
	}
	return mod, name, true
}

type theoremUnfolder struct {
	mod       *leanModule
	unitFuncs map[string]map[string]goFuncInfo
	allInfos  map[string]goFuncInfo
	seenDefs  map[string]bool
	queue     []string
}

func extractTheoremFuncs(mod *leanModule, thm leanTheorem, unitFuncs map[string]map[string]goFuncInfo) (extractedTheorem, error) {
	u := theoremUnfolder{
		mod:       mod,
		unitFuncs: unitFuncs,
		allInfos:  make(map[string]goFuncInfo),
		seenDefs:  make(map[string]bool),
		queue:     []string{thm.Signature},
	}
	if err := u.run(); err != nil {
		return extractedTheorem{}, fmt.Errorf("theorem %s: %w", thm.FullName, err)
	}
	if len(u.allInfos) == 0 {
		return extractedTheorem{}, fmt.Errorf("theorem %s resolved to zero Go functions from verify/go2lean.yml", thm.FullName)
	}
	fAll, fCore := partitionPureAndCore(u.allInfos)
	ex := extractedTheorem{FullName: thm.FullName, FAll: fAll, FCore: fCore}
	if !isCascadeTraceTheorem(thm.FullName, thm.Signature) {
		return ex, nil
	}
	ex.IsCascadeTrace = true
	ex.CascadeTargets = extractCascadeTraceTargets(thm.Conclusion)
	if len(ex.CascadeTargets) == 0 {
		return extractedTheorem{}, fmt.Errorf("whole-session trace theorem %s matched no CascadeHistory surface target constructors", thm.FullName)
	}
	return ex, nil
}

func (u *theoremUnfolder) run() error {
	for len(u.queue) > 0 {
		text := u.queue[0]
		u.queue = u.queue[1:]
		if err := u.scanText(text); err != nil {
			return err
		}
	}
	return nil
}

func (u *theoremUnfolder) scanText(text string) error {
	for _, tok := range scanLeanTokens(text) {
		if strings.HasPrefix(tok, ".") {
			continue
		}
		info, ok, err := resolveGoModelToken(tok, u.mod, u.unitFuncs)
		if err != nil {
			return err
		}
		if ok {
			u.allInfos[info.CanonicalName] = info
		}
		if body, ok := u.mod.Defs[tok]; ok && !u.seenDefs[tok] {
			u.seenDefs[tok] = true
			u.queue = append(u.queue, body)
		}
	}
	return nil
}

func partitionPureAndCore(allInfos map[string]goFuncInfo) (map[string]bool, map[string]bool) {
	fAll := make(map[string]bool, len(allInfos))
	fCore := make(map[string]bool, len(allInfos))
	for name, info := range allInfos {
		fAll[name] = true
		if !info.IsPure {
			fCore[name] = true
		}
	}
	if len(fCore) == 0 {
		fCore = maps.Clone(fAll)
	}
	return fAll, fCore
}

func resolveGoModelToken(tok string, mod *leanModule, unitFuncs map[string]map[string]goFuncInfo) (goFuncInfo, bool, error) {
	if rest, ok := strings.CutPrefix(tok, "Spec.GoModel."); ok {
		info, exists := lookupQualifiedUnitFunc(rest, unitFuncs)
		return info, exists, nil
	}
	if strings.Contains(tok, ".") {
		if !mod.OpenGoModel {
			return goFuncInfo{}, false, nil
		}
		info, exists := lookupQualifiedUnitFunc(tok, unitFuncs)
		return info, exists, nil
	}
	return lookupOpenedUnitFunc(tok, mod.OpenUnits, unitFuncs)
}

func lookupQualifiedUnitFunc(unitDotSym string, unitFuncs map[string]map[string]goFuncInfo) (goFuncInfo, bool) {
	unit, sym, ok := strings.Cut(unitDotSym, ".")
	if !ok || strings.Contains(sym, ".") {
		return goFuncInfo{}, false
	}
	info, exists := unitFuncs[unit][sym]
	return info, exists
}

func lookupOpenedUnitFunc(sym string, openUnits map[string]map[string]bool, unitFuncs map[string]map[string]goFuncInfo) (goFuncInfo, bool, error) {
	var matched goFuncInfo
	var matchedUnits []string
	for _, unit := range slices.Sorted(maps.Keys(openUnits)) {
		selective := openUnits[unit]
		if selective != nil && !selective[sym] {
			continue
		}
		if info, exists := unitFuncs[unit][sym]; exists {
			matched = info
			matchedUnits = append(matchedUnits, unit)
		}
	}
	if len(matchedUnits) > 1 {
		return goFuncInfo{}, false, fmt.Errorf("ambiguous unqualified GoModel symbol %s across opened units %v", sym, matchedUnits)
	}
	return matched, len(matchedUnits) == 1, nil
}

func isCascadeTraceTheorem(fullName, sig string) bool {
	if !strings.HasPrefix(fullName, "Spec.Refinement.CascadeHistory.") {
		return false
	}
	for _, tok := range scanLeanTokens(sig) {
		if tok == "initial" || tok == "step" || tok == "run" {
			return true
		}
	}
	return false
}

var cascadeReceiveTargets = []string{
	module + "/cascade.stepEpochRecvOpenCore",
	module + "/cascade.(*replayWindow).check",
	module + "/cascade.(*replayWindow).mark",
	module + "/cascade.stepDatagramPromotePendingCore",
	module + "/cascade.stepDatagramEpochAuthCore",
	module + "/cascade.stepKEMRatchetInitRecvCore",
	module + "/cascade.stepKEMRatchetRespRecvCore",
}

var cascadeStreamTargets = []string{
	module + "/cascade.stepAcquireStreamRoleCore",
	module + "/cascade.stepStreamSendFrameCore",
	module + "/cascade.stepStreamRecvFrameCore",
}

var cascadeTokenTargets = map[string][]string{
	".nextPSK":           {module + "/cascade.canExportNextPSKCore"},
	"Input.nextPSK":      {module + "/cascade.canExportNextPSKCore"},
	".openPacket":        cascadeReceiveTargets,
	"Input.openPacket":   cascadeReceiveTargets,
	".recvInit":          cascadeReceiveTargets,
	"Input.recvInit":     cascadeReceiveTargets,
	".recvResponse":      cascadeReceiveTargets,
	"Input.recvResponse": cascadeReceiveTargets,
	"deliveries":         cascadeReceiveTargets,
	".packet":            cascadeReceiveTargets,
	"Output.packet":      cascadeReceiveTargets,
	"replayToModel":      cascadeReceiveTargets,
	".datagramMode":      {module + "/cascade.stepAcquireDatagramModeCore"},
	"Input.datagramMode": {module + "/cascade.stepAcquireDatagramModeCore"},
	".streamRole":        cascadeStreamTargets,
	"Input.streamRole":   cascadeStreamTargets,
	".streamFrame":       cascadeStreamTargets,
	"Input.streamFrame":  cascadeStreamTargets,
}

// extractCascadeTraceTargets maps surface tokens in a whole-session CascadeHistory
// conclusion directly to production core targets so helper predicates like
// confirmedDuring do not pull unrelated receive/stream transitions into NextPSK.
func extractCascadeTraceTargets(conclusion string) map[string]bool {
	targets := make(map[string]bool)
	for _, tok := range scanLeanTokens(conclusion) {
		for _, fn := range cascadeTokenTargets[tok] {
			targets[fn] = true
		}
	}
	return targets
}
