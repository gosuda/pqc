package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

const probabilisticCTRelPath = "spec/lean4/Spec/ProbabilisticCT.lean"

var (
	leanTheoremDeclRe   = regexp.MustCompile(`^(\s*(?:(?:@\[[^\]]*\]|(?:private|protected|scoped))\s+)*)(?:theorem|lemma)\s+([A-Za-z0-9_.]+)`)
	leanPrivateModRe    = regexp.MustCompile(`\bprivate\b`)
	leanNamespaceRe     = regexp.MustCompile(`^\s*namespace\s+([A-Za-z0-9_.]+)`)
	leanEndNamespaceRe  = regexp.MustCompile(`^\s*end\s+([A-Za-z0-9_.]+)`)
	leanPrintAxiomsRe   = regexp.MustCompile(`^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$`)
	leanForbiddenWordRe = regexp.MustCompile(`(?:^|[^A-Za-z0-9_])(sorry|admit|partial|native_decide|unsafe|implemented_by|extern)(?:[^A-Za-z0-9_]|$)`)
	leanAxiomDeclRe     = regexp.MustCompile(`^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|scoped|local)\s+)*axiom(?:[^A-Za-z0-9_]|$)`)
	declassifyTagRe     = regexp.MustCompile(`pqc:declassify=([^\s]*)`)
	leanIdentRe         = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)

	declassifySkippedDirs = map[string]bool{
		".git":    true,
		".lake":   true,
		"tools":   true,
		"test":    true,
		"vendor":  true,
		"spec":    true,
		"verify":  true,
		"scripts": true,
	}
)

type leanTheoremInfo struct {
	bare      string
	qualified string
}

type declassifyFileCtx struct {
	parsed       *ast.File
	fset         *token.FileSet
	srcLines     []string
	rel          string
	theorems     map[string]bool
	usedTheorems map[string]bool
	usedComments map[token.Pos]int
}

type declassifyTagMatch struct {
	pos  token.Pos
	line int
	name string
}

type leanCommentState struct {
	depth         int
	inLineComment bool
	inString      bool
	escaped       bool
}

// CheckDeclassify enforces a strict 1:1 link between every non-test DeclassifyBool
// callsite in the repository and a verified, sorry-free theorem with #print axioms
// in spec/lean4/Spec/ProbabilisticCT.lean.
func CheckDeclassify(ctx context.Context, repoRoot string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	repoRoot = filepath.Clean(repoRoot)
	theorems, err := loadProbabilisticCTTheorems(repoRoot)
	if err != nil {
		return err
	}
	usedTheorems := make(map[string]bool, len(theorems))
	callCount, violations, err := scanDeclassifyCallsites(ctx, repoRoot, theorems, usedTheorems)
	if err != nil {
		return err
	}
	if len(violations) > 0 {
		slices.Sort(violations)
		return fmt.Errorf("ctaudit declassify: %d violation(s):\n  %s",
			len(violations), strings.Join(violations, "\n  "))
	}
	if callCount == 0 {
		return fmt.Errorf("ctaudit declassify: found 0 DeclassifyBool callsites across %s", repoRoot)
	}
	return checkOrphanedDeclassifyTheorems(theorems, usedTheorems)
}

func checkOrphanedDeclassifyTheorems(theorems, usedTheorems map[string]bool) error {
	var orphaned []string
	for thm := range theorems {
		if !usedTheorems[thm] {
			orphaned = append(orphaned, thm)
		}
	}
	if len(orphaned) > 0 {
		slices.Sort(orphaned)
		return fmt.Errorf("ctaudit declassify: orphaned public theorem(s) in %s not referenced by any Go DeclassifyBool callsite: %s",
			probabilisticCTRelPath, strings.Join(orphaned, ", "))
	}
	return nil
}

func loadProbabilisticCTTheorems(repoRoot string) (map[string]bool, error) {
	leanPath := filepath.Join(repoRoot, filepath.FromSlash(probabilisticCTRelPath))
	raw, err := os.ReadFile(filepath.Clean(leanPath))
	if err != nil {
		return nil, fmt.Errorf("ctaudit declassify: read %s: %w", probabilisticCTRelPath, err)
	}
	return parseProbabilisticCTLean(stripLeanComments(string(raw)))
}

func stripLeanComments(src string) string {
	var out strings.Builder
	out.Grow(len(src))
	var st leanCommentState
	for i := 0; i < len(src); i++ {
		i += st.step(src, i, &out)
	}
	return out.String()
}

func (st *leanCommentState) step(src string, i int, out *strings.Builder) int {
	ch := src[i]
	if st.inString {
		return st.stepString(ch, out)
	}
	if st.inLineComment {
		if ch == '\n' {
			st.inLineComment = false
			out.WriteByte('\n')
		}
		return 0
	}
	if st.depth > 0 {
		return st.stepBlockComment(src, i, out)
	}
	return st.stepCode(src, i, out)
}

func (st *leanCommentState) stepString(ch byte, out *strings.Builder) int {
	out.WriteByte(ch)
	if st.escaped {
		st.escaped = false
		return 0
	}
	if ch == '\\' {
		st.escaped = true
		return 0
	}
	if ch == '"' {
		st.inString = false
	}
	return 0
}

func (st *leanCommentState) stepBlockComment(src string, i int, out *strings.Builder) int {
	if hasPairAt(src, i, '/', '-') {
		st.depth++
		return 1
	}
	if hasPairAt(src, i, '-', '/') {
		st.depth--
		return 1
	}
	if src[i] == '\n' {
		out.WriteByte('\n')
	}
	return 0
}

func (st *leanCommentState) stepCode(src string, i int, out *strings.Builder) int {
	if src[i] == '"' {
		st.inString = true
		out.WriteByte('"')
		return 0
	}
	if hasPairAt(src, i, '-', '-') {
		st.inLineComment = true
		return 1
	}
	if hasPairAt(src, i, '/', '-') {
		st.depth = 1
		return 1
	}
	out.WriteByte(src[i])
	return 0
}

func hasPairAt(s string, i int, a, b byte) bool {
	return i+1 < len(s) && s[i] == a && s[i+1] == b
}

func parseProbabilisticCTLean(stripped string) (map[string]bool, error) {
	lines := strings.Split(strings.ReplaceAll(stripped, "\r\n", "\n"), "\n")
	var ns []string
	var decls []leanTheoremInfo
	printed := make(map[string]bool)

	for idx, line := range lines {
		if err := checkForbiddenLeanLine(line, idx+1); err != nil {
			return nil, err
		}
		ns = updateLeanNamespace(ns, line)
		if info, ok := matchPublicTheorem(ns, line); ok {
			decls = append(decls, info)
		}
		if m := leanPrintAxiomsRe.FindStringSubmatch(line); m != nil {
			printed[m[1]] = true
		}
	}
	if len(decls) == 0 {
		return nil, fmt.Errorf("ctaudit declassify: no public theorems found in %s", probabilisticCTRelPath)
	}
	return verifyPrintedAxioms(decls, printed)
}

func matchPublicTheorem(ns []string, line string) (leanTheoremInfo, bool) {
	m := leanTheoremDeclRe.FindStringSubmatch(line)
	if m == nil || leanPrivateModRe.MatchString(m[1]) {
		return leanTheoremInfo{}, false
	}
	bare := m[2]
	qual := bare
	if len(ns) > 0 {
		qual = strings.Join(ns, ".") + "." + bare
	}
	return leanTheoremInfo{bare: bare, qualified: qual}, true
}

func checkForbiddenLeanLine(line string, lineNo int) error {
	if m := leanForbiddenWordRe.FindStringSubmatch(line); m != nil {
		return fmt.Errorf("ctaudit declassify: forbidden token %q in %s:%d",
			m[1], probabilisticCTRelPath, lineNo)
	}
	if leanAxiomDeclRe.MatchString(line) {
		return fmt.Errorf("ctaudit declassify: forbidden axiom declaration in %s:%d",
			probabilisticCTRelPath, lineNo)
	}
	return nil
}

func updateLeanNamespace(ns []string, line string) []string {
	if m := leanNamespaceRe.FindStringSubmatch(line); m != nil {
		return append(ns, m[1])
	}
	if m := leanEndNamespaceRe.FindStringSubmatch(line); m != nil {
		if len(ns) > 0 && ns[len(ns)-1] == m[1] {
			return ns[:len(ns)-1]
		}
	}
	return ns
}

func verifyPrintedAxioms(decls []leanTheoremInfo, printed map[string]bool) (map[string]bool, error) {
	theorems := make(map[string]bool, len(decls))
	var missing []string
	for _, d := range decls {
		if !printed[d.bare] && !printed[d.qualified] {
			missing = append(missing, d.bare)
			continue
		}
		theorems[d.bare] = true
	}
	if len(missing) > 0 {
		slices.Sort(missing)
		return nil, fmt.Errorf("ctaudit declassify: theorem(s) in %s missing #print axioms: %s",
			probabilisticCTRelPath, strings.Join(missing, ", "))
	}
	return theorems, nil
}

func scanDeclassifyCallsites(ctx context.Context, repoRoot string, theorems, usedTheorems map[string]bool) (int, []string, error) {
	repoRoot = filepath.Clean(repoRoot)
	var callCount int
	var violations []string

	err := filepath.WalkDir(repoRoot, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if err := ctx.Err(); err != nil {
			return err
		}
		if d.IsDir() {
			return shouldSkipDeclassifyDir(repoRoot, path, d.Name())
		}
		name := d.Name()
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			return nil
		}
		n, fileViolations, err := auditGoFileDeclassify(repoRoot, path, theorems, usedTheorems)
		if err != nil {
			return err
		}
		callCount += n
		violations = append(violations, fileViolations...)
		return nil
	})
	if err != nil {
		return 0, nil, fmt.Errorf("ctaudit declassify: walk %s: %w", repoRoot, err)
	}
	return callCount, violations, nil
}

func shouldSkipDeclassifyDir(repoRoot, path, name string) error {
	if path == repoRoot {
		return nil
	}
	if declassifySkippedDirs[name] && filepath.Dir(path) == repoRoot {
		return filepath.SkipDir
	}
	if name == ".git" || name == "vendor" || name == "testdata" {
		return filepath.SkipDir
	}
	return nil
}

func auditGoFileDeclassify(repoRoot, path string, theorems, usedTheorems map[string]bool) (int, []string, error) {
	raw, err := os.ReadFile(filepath.Clean(path))
	if err != nil {
		return 0, nil, fmt.Errorf("read %s: %w", path, err)
	}
	fset := token.NewFileSet()
	parsed, err := parser.ParseFile(fset, path, raw, parser.ParseComments)
	if err != nil {
		return 0, nil, fmt.Errorf("parse %s: %w", path, err)
	}
	rel, err := filepath.Rel(repoRoot, path)
	if err != nil {
		rel = path
	}
	fctx := &declassifyFileCtx{
		parsed:       parsed,
		fset:         fset,
		srcLines:     strings.Split(strings.ReplaceAll(string(raw), "\r\n", "\n"), "\n"),
		rel:          filepath.ToSlash(rel),
		theorems:     theorems,
		usedTheorems: usedTheorems,
		usedComments: make(map[token.Pos]int),
	}
	calls, allowedIdents := collectDeclassifyCalls(parsed)
	violations := collectNonCallDeclassifyRefs(fctx, allowedIdents)
	for _, call := range calls {
		if msg := fctx.validateCallsite(call); msg != "" {
			violations = append(violations, msg)
		}
	}
	return len(calls), violations, nil
}

func collectDeclassifyCalls(parsed *ast.File) ([]*ast.CallExpr, map[*ast.Ident]bool) {
	allowedIdents := make(map[*ast.Ident]bool)
	var calls []*ast.CallExpr
	ast.Inspect(parsed, func(n ast.Node) bool {
		switch node := n.(type) {
		case *ast.FuncDecl:
			if node.Name != nil && node.Name.Name == "DeclassifyBool" {
				allowedIdents[node.Name] = true
			}
		case *ast.CallExpr:
			if id := declassifyCallIdent(node.Fun); id != nil {
				allowedIdents[id] = true
				calls = append(calls, node)
			}
		}
		return true
	})
	return calls, allowedIdents
}

func collectNonCallDeclassifyRefs(fctx *declassifyFileCtx, allowedIdents map[*ast.Ident]bool) []string {
	var violations []string
	ast.Inspect(fctx.parsed, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if ok && id.Name == "DeclassifyBool" && !allowedIdents[id] {
			ln := fctx.fset.Position(id.Pos()).Line
			violations = append(violations, fmt.Sprintf("%s:%d: DeclassifyBool cannot be referenced as a non-call function value", fctx.rel, ln))
		}
		return true
	})
	return violations
}

func declassifyCallIdent(fun ast.Expr) *ast.Ident {
	switch f := fun.(type) {
	case *ast.ParenExpr:
		return declassifyCallIdent(f.X)
	case *ast.Ident:
		if f.Name == "DeclassifyBool" {
			return f
		}
	case *ast.SelectorExpr:
		if f.Sel != nil && f.Sel.Name == "DeclassifyBool" {
			return f.Sel
		}
	}
	return nil
}

func (fctx *declassifyFileCtx) validateCallsite(call *ast.CallExpr) string {
	callLine := fctx.fset.Position(call.Pos()).Line
	matches, errMsg := fctx.extractTags(call, callLine)
	if errMsg != "" {
		return errMsg
	}
	if len(matches) == 0 {
		return fmt.Sprintf("%s:%d: DeclassifyBool callsite missing // pqc:declassify=<theorem> annotation",
			fctx.rel, callLine)
	}
	if len(matches) > 1 {
		names := make([]string, len(matches))
		for i, m := range matches {
			names[i] = m.name
		}
		return fmt.Sprintf("%s:%d: ambiguous pqc:declassify annotations: %s",
			fctx.rel, callLine, strings.Join(names, ", "))
	}
	m := matches[0]
	if prevLine, shared := fctx.usedComments[m.pos]; shared {
		return fmt.Sprintf("%s:%d: pqc:declassify annotation on line %d cannot be shared with callsite on line %d",
			fctx.rel, callLine, m.line, prevLine)
	}
	fctx.usedComments[m.pos] = callLine
	if !fctx.theorems[m.name] {
		return fmt.Sprintf("%s:%d: unknown theorem %q (not proved in %s)",
			fctx.rel, callLine, m.name, probabilisticCTRelPath)
	}
	fctx.usedTheorems[m.name] = true
	return ""
}

func (fctx *declassifyFileCtx) extractTags(call *ast.CallExpr, callLine int) ([]declassifyTagMatch, string) {
	var matches []declassifyTagMatch
	earlierStmt := fctx.hasEarlierStmtOnLine(callLine, call.Pos())
	for _, cg := range fctx.parsed.Comments {
		var errMsg string
		matches, errMsg = fctx.appendCommentGroupTags(cg, callLine, earlierStmt, matches)
		if errMsg != "" {
			return nil, errMsg
		}
	}
	return matches, ""
}

func (fctx *declassifyFileCtx) appendCommentGroupTags(
	cg *ast.CommentGroup,
	callLine int,
	earlierStmt bool,
	matches []declassifyTagMatch,
) ([]declassifyTagMatch, string) {
	for _, c := range cg.List {
		cPos := fctx.fset.Position(c.Pos())
		cEndLine := fctx.fset.Position(c.End()).Line
		if !strings.HasPrefix(c.Text, "//") {
			if cEndLine >= callLine-1 && cPos.Line <= callLine && declassifyTagRe.MatchString(c.Text) {
				return nil, fmt.Sprintf("%s:%d: block comment cannot carry pqc:declassify annotation (use // line comment)",
					fctx.rel, callLine)
			}
			continue
		}
		if !fctx.isEligibleLineComment(cPos, callLine, earlierStmt) {
			continue
		}
		var errMsg string
		matches, errMsg = fctx.appendCommentTextTags(c, callLine, matches)
		if errMsg != "" {
			return nil, errMsg
		}
	}
	return matches, ""
}

func (fctx *declassifyFileCtx) isEligibleLineComment(cPos token.Position, callLine int, earlierStmt bool) bool {
	if cPos.Line == callLine {
		return true
	}
	if cPos.Line != callLine-1 || earlierStmt {
		return false
	}
	return isStandaloneLineComment(fctx.srcLines, cPos.Line, cPos.Column)
}

func isStandaloneLineComment(srcLines []string, lineNo, col int) bool {
	if lineNo < 1 || lineNo > len(srcLines) || col < 1 {
		return false
	}
	line := srcLines[lineNo-1]
	if col-1 > len(line) {
		return false
	}
	return strings.TrimSpace(line[:col-1]) == ""
}

func (fctx *declassifyFileCtx) hasEarlierStmtOnLine(callLine int, callPos token.Pos) bool {
	found := false
	ast.Inspect(fctx.parsed, func(n ast.Node) bool {
		if found || n == nil {
			return false
		}
		stmt, ok := n.(ast.Stmt)
		if !ok {
			return true
		}
		if fctx.fset.Position(stmt.End()).Line == callLine && stmt.End() < callPos {
			found = true
			return false
		}
		return true
	})
	return found
}

func (fctx *declassifyFileCtx) appendCommentTextTags(
	c *ast.Comment,
	callLine int,
	matches []declassifyTagMatch,
) ([]declassifyTagMatch, string) {
	cLine := fctx.fset.Position(c.Pos()).Line
	for _, m := range declassifyTagRe.FindAllStringSubmatch(c.Text, -1) {
		rawName := m[1]
		if !leanIdentRe.MatchString(rawName) {
			return nil, fmt.Sprintf("%s:%d: malformed pqc:declassify annotation %q", fctx.rel, callLine, m[0])
		}
		matches = append(matches, declassifyTagMatch{pos: c.Pos(), line: cLine, name: rawName})
	}
	return matches, ""
}
