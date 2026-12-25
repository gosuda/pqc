package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

var (
	textHeaderRe = regexp.MustCompile(`^TEXT\s+(\S+)\(SB\)`)
	divAmd64Re   = regexp.MustCompile(`\bI?DIV[BWLQ]?\b`)
	divArm64Re   = regexp.MustCompile(`\b[SU]DIVW?\b`)
	condJmpAmd64 = regexp.MustCompile(`\b(J(E|NE|Z|NZ|L|LE|G|GE|B|BE|A|AE|S|NS|O|NO|P|NP|CXZ|ECXZ|RCXZ)|LOOP(E|NE)?)\b`)
	condJmpArm64 = regexp.MustCompile(`\b(B\.?(EQ|NE|CS|HS|CC|LO|MI|PL|VS|VC|HI|LS|GE|LT|GT|LE)|CBZW?|CBNZW?|TBZ|TBNZ)\b`)
	callInstRe   = regexp.MustCompile(`\bCALL\s+(\S+)`)
	callRelocRe  = regexp.MustCompile(`R_CALL[A-Z0-9_]*:(\S+)`)
	zeroStoreRe  = regexp.MustCompile(`runtime\.memclr|STOS|\$0x0,|MOVUPS\s+X15|XORPS|STP\s+\(ZR,\s*ZR\)|STR[BHW]?\s+ZR,|MOV[BHWDU]\s+ZR,`)
	retInstRe    = regexp.MustCompile(`\bRET\b`)
	uncondJmpRe  = regexp.MustCompile(`\b(JMP|B)\s+`)
	hexTargetRe  = regexp.MustCompile(`0x[0-9a-fA-F]+`)
	pcRelRe      = regexp.MustCompile(`(-?\d+)\(PC\)`)
)

type strictFuncMeta struct {
	fullSym      string
	file         string
	publicLoops  map[int]bool
	publicBranch map[int]bool
}

var forbiddenStrictRuntimeCalls = []string{
	"runtime.newobject", "runtime.makeslice", "runtime.growslice",
	"runtime.convT", "runtime.mallocgc", "runtime.gopanic",
	"runtime.panicIndex", "runtime.panicSlice", "runtime.panicshift",
	"runtime.panicdivide", "runtime.panicmem",
}

type objdumpSession struct {
	repoRoot    string
	tmpDir      string
	tgt         bceTarget
	divRe       *regexp.Regexp
	jmpRe       *regexp.Regexp
	strictFuncs map[string]strictFuncMeta
	observed    map[string]bool
}

// CheckObjdump cross-compiles target package archives for linux/amd64, linux/arm64, and
// linux/amd64 -tags=purego, enforcing DIV-freedom, strict callee closure, constant public loops,
// and non-vacuous DSE zero-store checks.
func CheckObjdump(ctx context.Context, repoRoot string, pkgPatterns []string) error {
	targets := []bceTarget{
		{goarch: "amd64", tags: ""},
		{goarch: "arm64", tags: ""},
		{goarch: "amd64", tags: "purego"},
	}
	for _, tgt := range targets {
		if err := checkObjdumpTarget(ctx, repoRoot, pkgPatterns, tgt); err != nil {
			return err
		}
	}
	return nil
}

// CheckObjdumpArch runs the objdump audit for a single GOARCH ("amd64" or "arm64").
func CheckObjdumpArch(ctx context.Context, repoRoot string, pkgPatterns []string, goarch string) error {
	return checkObjdumpTarget(ctx, repoRoot, pkgPatterns, bceTarget{goarch: goarch})
}

func checkObjdumpTarget(ctx context.Context, repoRoot string, pkgPatterns []string, tgt bceTarget) error {
	pkgInfos, err := listCompiledPkgs(ctx, repoRoot, pkgPatterns, tgt)
	if err != nil {
		return err
	}
	strictFuncs, err := collectStrictMetadataForTarget(pkgInfos)
	if err != nil {
		return err
	}
	tmpDir, err := os.MkdirTemp("", "ctaudit-objdump-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmpDir)

	sess := newObjdumpSession(repoRoot, tmpDir, tgt, strictFuncs)
	for _, info := range pkgInfos {
		if err := sess.auditPkgArchive(ctx, info.impPath); err != nil {
			return err
		}
	}
	for sym := range strictFuncs {
		if !sess.observed[sym] {
			return fmt.Errorf("ctaudit objdump (%s/%s): //ct:strict symbol %s missing from disassembly", tgt.goarch, tgt.tags, sym)
		}
	}
	return nil
}

func newObjdumpSession(repoRoot, tmpDir string, tgt bceTarget, strictFuncs map[string]strictFuncMeta) *objdumpSession {
	divRe, jmpRe := divAmd64Re, condJmpAmd64
	if tgt.goarch == "arm64" {
		divRe, jmpRe = divArm64Re, condJmpArm64
	}
	return &objdumpSession{
		repoRoot:    repoRoot,
		tmpDir:      tmpDir,
		tgt:         tgt,
		divRe:       divRe,
		jmpRe:       jmpRe,
		strictFuncs: strictFuncs,
		observed:    make(map[string]bool),
	}
}

type strictFileScanner struct {
	impPath string
	file    string
	fset    *token.FileSet
	lines   []string
	result  map[string]strictFuncMeta
}

func collectStrictMetadataForTarget(pkgInfos []pkgCompiledInfo) (map[string]strictFuncMeta, error) {
	result := make(map[string]strictFuncMeta)
	for _, info := range pkgInfos {
		for _, file := range info.goFiles {
			if err := collectFileStrictMeta(info.impPath, file, result); err != nil {
				return nil, err
			}
		}
	}
	return result, nil
}

func collectFileStrictMeta(impPath, file string, result map[string]strictFuncMeta) error {
	raw, err := os.ReadFile(file) //nolint:gosec // compiled package source file
	if err != nil {
		return err
	}
	fset := token.NewFileSet()
	parsed, err := parser.ParseFile(fset, file, raw, parser.ParseComments)
	if err != nil {
		return fmt.Errorf("parse %s: %w", file, err)
	}
	sc := strictFileScanner{
		impPath: impPath,
		file:    file,
		fset:    fset,
		lines:   strings.Split(string(raw), "\n"),
		result:  result,
	}
	for _, decl := range parsed.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Doc == nil || !hasStrictDirective(fn.Doc) {
			continue
		}
		if err := sc.registerStrictFunc(fn); err != nil {
			return err
		}
	}
	return nil
}

func hasStrictDirective(doc *ast.CommentGroup) bool {
	for _, c := range doc.List {
		if strings.TrimSpace(c.Text) == "//ct:strict" {
			return true
		}
	}
	return false
}

func hasNoInlineDirective(doc *ast.CommentGroup) bool {
	for _, c := range doc.List {
		if strings.TrimSpace(c.Text) == "//go:noinline" {
			return true
		}
	}
	return false
}

func (sc strictFileScanner) registerStrictFunc(fn *ast.FuncDecl) error {
	if !hasNoInlineDirective(fn.Doc) {
		return fmt.Errorf("ctaudit objdump: //ct:strict function %s in %s must also carry //go:noinline", fn.Name.Name, sc.file)
	}
	meta := sc.buildMeta(fn)
	if err := sc.checkStrictBodyAST(fn, meta); err != nil {
		return err
	}
	sc.result[meta.fullSym] = meta
	return nil
}

func (sc strictFileScanner) buildMeta(fn *ast.FuncDecl) strictFuncMeta {
	meta := strictFuncMeta{
		fullSym:      funcFullSymbol(sc.impPath, fn),
		file:         filepath.Base(sc.file),
		publicLoops:  make(map[int]bool),
		publicBranch: make(map[int]bool),
	}
	startLine := sc.fset.Position(fn.Pos()).Line
	endLine := sc.fset.Position(fn.End()).Line
	for ln := startLine; ln <= endLine && ln <= len(sc.lines); ln++ {
		text := sc.lines[ln-1]
		if strings.Contains(text, "ct:public-loop") {
			meta.publicLoops[ln] = true
		}
		if strings.Contains(text, "ct:public-branch(") || strings.Contains(text, "bce:allow-entry-guard(") {
			meta.publicBranch[ln] = true
		}
	}
	return meta
}

func funcFullSymbol(impPath string, fn *ast.FuncDecl) string {
	if fn.Recv == nil || len(fn.Recv.List) == 0 {
		return impPath + "." + fn.Name.Name
	}
	switch rt := fn.Recv.List[0].Type.(type) {
	case *ast.StarExpr:
		if id, ok := rt.X.(*ast.Ident); ok {
			return fmt.Sprintf("%s.(*%s).%s", impPath, id.Name, fn.Name.Name)
		}
	case *ast.Ident:
		return fmt.Sprintf("%s.%s.%s", impPath, rt.Name, fn.Name.Name)
	}
	return impPath + "." + fn.Name.Name
}

func (sc strictFileScanner) checkStrictBodyAST(fn *ast.FuncDecl, meta strictFuncMeta) error {
	if fn.Body == nil {
		return nil
	}
	var badErr error
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if badErr != nil || n == nil {
			return false
		}
		badErr = sc.inspectStrictNode(fn.Name.Name, meta, n)
		return badErr == nil
	})
	return badErr
}

func (sc strictFileScanner) inspectStrictNode(fnName string, meta strictFuncMeta, n ast.Node) error {
	ln := sc.fset.Position(n.Pos()).Line
	switch node := n.(type) {
	case *ast.CallExpr:
		return checkStrictCallExpr(fnName, sc.file, ln, node)
	case *ast.BinaryExpr:
		if node.Op == token.LAND || node.Op == token.LOR {
			return fmt.Errorf("ctaudit objdump: short-circuit %s inside //ct:strict %s (%s:%d)", node.Op, fnName, sc.file, ln)
		}
		return nil
	default:
		return sc.inspectStrictControlFlow(fnName, meta, n, ln)
	}
}

func (sc strictFileScanner) inspectStrictControlFlow(fnName string, meta strictFuncMeta, n ast.Node, ln int) error {
	switch n.(type) {
	case *ast.IfStmt:
		if !meta.publicBranch[ln] {
			return fmt.Errorf("ctaudit objdump: unannotated if inside //ct:strict %s (%s:%d)", fnName, sc.file, ln)
		}
	case *ast.RangeStmt, *ast.ForStmt:
		return sc.inspectStrictLoop(fnName, meta, n, ln)
	case *ast.SwitchStmt, *ast.TypeSwitchStmt, *ast.SelectStmt, *ast.FuncLit:
		return fmt.Errorf("ctaudit objdump: forbidden control/closure construct inside //ct:strict %s (%s:%d)", fnName, sc.file, ln)
	}
	return nil
}

func (sc strictFileScanner) inspectStrictLoop(fnName string, meta strictFuncMeta, n ast.Node, ln int) error {
	if !meta.publicLoops[ln] {
		return fmt.Errorf("ctaudit objdump: unannotated loop inside //ct:strict %s (%s:%d)", fnName, sc.file, ln)
	}
	switch loop := n.(type) {
	case *ast.RangeStmt:
		if !isConstIntExpr(loop.X) || !bodyPreservesLoopControl(loop.Body, "") {
			return fmt.Errorf("ctaudit objdump: non-constant range loop inside //ct:strict %s (%s:%d)", fnName, sc.file, ln)
		}
	case *ast.ForStmt:
		if !isConstBoundForLoop(loop) {
			return fmt.Errorf("ctaudit objdump: non-constant for loop inside //ct:strict %s (%s:%d)", fnName, sc.file, ln)
		}
	}
	return nil
}

func isConstIntExpr(e ast.Expr) bool {
	_, ok := parseConstIntExpr(e)
	return ok
}

func parseConstIntExpr(e ast.Expr) (int64, bool) {
	switch x := e.(type) {
	case *ast.BasicLit:
		if x.Kind != token.INT {
			return 0, false
		}
		v, err := strconv.ParseInt(x.Value, 0, 64)
		return v, err == nil
	case *ast.CallExpr:
		if len(x.Args) != 1 {
			return 0, false
		}
		id, ok := x.Fun.(*ast.Ident)
		if !ok || !isFixedOrIntTypeName(id.Name) {
			return 0, false
		}
		return parseConstIntExpr(x.Args[0])
	}
	return 0, false
}

func isFixedOrIntTypeName(name string) bool {
	switch name {
	case "int", "uint", "byte", "int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64":
		return true
	default:
		return false
	}
}

func isConstBoundForLoop(fs *ast.ForStmt) bool {
	idxName, ok := extractConstForInit(fs.Init)
	if !ok {
		return false
	}
	if !checkConstForCond(fs.Cond, idxName) || !checkConstForPost(fs.Post, idxName) {
		return false
	}
	return bodyPreservesLoopControl(fs.Body, idxName)
}

func extractConstForInit(init ast.Stmt) (string, bool) {
	as, ok := init.(*ast.AssignStmt)
	if !ok || !isSingleConstAssign(as) {
		return "", false
	}
	id, ok := as.Lhs[0].(*ast.Ident)
	if !ok || id.Name == "" || id.Name == "_" {
		return "", false
	}
	return id.Name, true
}

func isSingleConstAssign(as *ast.AssignStmt) bool {
	if as.Tok != token.DEFINE || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return false
	}
	return isConstIntExpr(as.Rhs[0])
}

func checkConstForCond(cond ast.Expr, idxName string) bool {
	cmp, ok := cond.(*ast.BinaryExpr)
	if !ok || (cmp.Op != token.LSS && cmp.Op != token.LEQ) {
		return false
	}
	id, ok := cmp.X.(*ast.Ident)
	return ok && id.Name == idxName && isConstIntExpr(cmp.Y)
}

func checkConstForPost(post ast.Stmt, idxName string) bool {
	switch p := post.(type) {
	case *ast.IncDecStmt:
		return isIdentInc(p, idxName)
	case *ast.AssignStmt:
		return isPositiveConstAddAssign(p, idxName)
	}
	return false
}

func isIdentInc(p *ast.IncDecStmt, idxName string) bool {
	id, ok := p.X.(*ast.Ident)
	return ok && p.Tok == token.INC && id.Name == idxName
}

func isPositiveConstAddAssign(p *ast.AssignStmt, idxName string) bool {
	if p.Tok != token.ADD_ASSIGN || len(p.Lhs) != 1 || len(p.Rhs) != 1 {
		return false
	}
	id, ok := p.Lhs[0].(*ast.Ident)
	if !ok || id.Name != idxName {
		return false
	}
	step, stepOK := parseConstIntExpr(p.Rhs[0])
	return stepOK && step > 0
}

func bodyPreservesLoopControl(body *ast.BlockStmt, idxName string) bool {
	if body == nil {
		return true
	}
	ok := true
	ast.Inspect(body, func(n ast.Node) bool {
		if !ok || n == nil {
			return false
		}
		if !nodePreservesLoopControl(n, idxName) {
			ok = false
			return false
		}
		return true
	})
	return ok
}

func nodePreservesLoopControl(n ast.Node, idxName string) bool {
	switch n.(type) {
	case *ast.BranchStmt, *ast.ReturnStmt:
		return false
	}
	if idxName == "" {
		return true
	}
	return !nodeMutatesLoopIdent(n, idxName)
}

func nodeMutatesLoopIdent(n ast.Node, idxName string) bool {
	switch node := n.(type) {
	case *ast.AssignStmt:
		return exprListWritesIdent(node.Lhs, idxName)
	case *ast.IncDecStmt:
		return exprRootIdentName(node.X) == idxName
	case *ast.UnaryExpr:
		return node.Op == token.AND && exprRootIdentName(node.X) == idxName
	case *ast.RangeStmt:
		return node.Tok == token.ASSIGN && (exprRootIdentName(node.Key) == idxName || exprRootIdentName(node.Value) == idxName)
	}
	return false
}

func exprListWritesIdent(list []ast.Expr, name string) bool {
	for _, e := range list {
		if exprRootIdentName(e) == name {
			return true
		}
	}
	return false
}

func exprRootIdentName(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.Ident:
		return x.Name
	case *ast.ParenExpr:
		return exprRootIdentName(x.X)
	}
	return ""
}

func checkStrictCallExpr(fnName, file string, ln int, call *ast.CallExpr) error {
	switch fun := call.Fun.(type) {
	case *ast.Ident:
		if fun.Name == "copy" || fun.Name == "clear" || fun.Name == "DeclassifyBool" {
			return fmt.Errorf("ctaudit objdump: forbidden call %s inside //ct:strict %s (%s:%d)", fun.Name, fnName, file, ln)
		}
	case *ast.SelectorExpr:
		if fun.Sel.Name == "DeclassifyBool" || fun.Sel.Name == "ConstantTimeCopy" {
			return fmt.Errorf("ctaudit objdump: forbidden call %s inside //ct:strict %s (%s:%d)", fun.Sel.Name, fnName, file, ln)
		}
	}
	return nil
}

func (s *objdumpSession) auditPkgArchive(ctx context.Context, impPath string) error {
	archivePath := filepath.Join(s.tmpDir, strings.ReplaceAll(impPath, "/", "_")+".a")
	args := []string{"build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=", "-o", archivePath}
	if s.tgt.tags != "" {
		args = append(args, "-tags="+s.tgt.tags)
	}
	args = append(args, impPath)
	buildCmd := exec.CommandContext(ctx, "go", args...) //nolint:gosec // fixed go build invocation
	buildCmd.Dir = s.repoRoot
	buildCmd.Env = append(os.Environ(), "CGO_ENABLED=0", "GOOS=linux", "GOARCH="+s.tgt.goarch)
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("build archive %s (%s/%s): %w\n%s", impPath, s.tgt.goarch, s.tgt.tags, err, string(out))
	}
	dumpCmd := exec.CommandContext(ctx, "go", "tool", "objdump", archivePath) //nolint:gosec // temp archive built above
	dumpOut, err := dumpCmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("objdump %s (%s/%s): %w\n%s", impPath, s.tgt.goarch, s.tgt.tags, err, string(dumpOut))
	}
	return s.scanOutput(impPath, string(dumpOut))
}

type objFuncBlock struct {
	name  string
	lines []string
}

func parseObjdumpBlocks(dump string) []objFuncBlock {
	var blocks []objFuncBlock
	for line := range strings.SplitSeq(dump, "\n") {
		if m := textHeaderRe.FindStringSubmatch(line); m != nil {
			blocks = append(blocks, objFuncBlock{name: m[1]})
			continue
		}
		if len(blocks) > 0 {
			blocks[len(blocks)-1].lines = append(blocks[len(blocks)-1].lines, line)
		}
	}
	return blocks
}

func (s *objdumpSession) scanOutput(impPath, dump string) error {
	for _, blk := range parseObjdumpBlocks(dump) {
		normSym := normalizeArchiveSym(impPath, blk.name)
		meta, isStrict := s.strictFuncs[normSym]
		if isStrict {
			s.observed[normSym] = true
		}
		if err := s.auditBlock(blk, normSym, meta, isStrict); err != nil {
			return fmt.Errorf("%s (%s/%s): %w", impPath, s.tgt.goarch, s.tgt.tags, err)
		}
	}
	return nil
}

func normalizeArchiveSym(impPath, sym string) string {
	if rest, ok := strings.CutPrefix(sym, `"".`); ok {
		return impPath + "." + rest
	}
	return sym
}

func (s *objdumpSession) auditBlock(blk objFuncBlock, normSym string, meta strictFuncMeta, isStrict bool) error {
	morestackPCs := findMorestackLandingPCs(blk.lines)
	for _, line := range blk.lines {
		if s.divRe.MatchString(line) {
			return fmt.Errorf("forbidden hardware division in %s: %s", normSym, strings.TrimSpace(line))
		}
		if !isStrict {
			continue
		}
		if err := s.checkStrictLine(normSym, line, meta, morestackPCs); err != nil {
			return err
		}
	}
	if isZeroizeSymbol(normSym) {
		return verifyClearNotEliminated(normSym, blk.lines)
	}
	return nil
}

func isZeroizeSymbol(sym string) bool {
	for _, suffix := range []string{".ClearBytes", ".Clear32", ".Zeroize", ".Clear", ".clear"} {
		if strings.HasSuffix(sym, suffix) {
			return true
		}
	}
	return false
}

func (s *objdumpSession) checkStrictLine(normSym, line string, meta strictFuncMeta, morestackPCs map[string]bool) error {
	for _, forbidden := range forbiddenStrictRuntimeCalls {
		if strings.Contains(line, forbidden) {
			return fmt.Errorf("forbidden runtime call %s in //ct:strict %s: %s", forbidden, normSym, strings.TrimSpace(line))
		}
	}
	if err := s.checkStrictCallTarget(normSym, line); err != nil {
		return err
	}
	if !s.jmpRe.MatchString(line) || isMorestackBranch(line, s.tgt.goarch, morestackPCs) {
		return nil
	}
	if !lineMatchesAllowedAnnotation(line, meta) {
		return fmt.Errorf("unauthorized conditional branch in //ct:strict %s: %s", normSym, strings.TrimSpace(line))
	}
	return nil
}

func (s *objdumpSession) checkStrictCallTarget(callerSym, line string) error {
	m := callInstRe.FindStringSubmatch(line)
	if m == nil {
		return nil
	}
	callee := extractCallCallee(line, m[1])
	if callee == "" {
		return fmt.Errorf("indirect or unresolved CALL inside //ct:strict %s: %s", callerSym, strings.TrimSpace(line))
	}
	if strings.HasPrefix(callee, "runtime.morestack") || strings.HasPrefix(callee, "math/bits.") {
		return nil
	}
	norm := normalizeArchiveSym(symbolPkgPath(callerSym), callee)
	if _, ok := s.strictFuncs[norm]; ok {
		return nil
	}
	return fmt.Errorf("non-//ct:strict callee %s called from //ct:strict %s", norm, callerSym)
}

func extractCallCallee(line, operand string) string {
	if rm := callRelocRe.FindStringSubmatch(line); rm != nil {
		return rm[1]
	}
	if sym, ok := strings.CutSuffix(operand, "(SB)"); ok {
		return sym
	}
	return ""
}

func symbolPkgPath(fullSym string) string {
	idx := strings.LastIndexByte(fullSym, '.')
	if idx <= 0 {
		return ""
	}
	prefix := fullSym[:idx]
	// Handle method symbols like pkg.(*Type).Method
	if strings.HasSuffix(prefix, ")") {
		if dot := strings.LastIndexByte(prefix, '.'); dot > 0 {
			return prefix[:dot]
		}
	}
	return prefix
}

func verifyClearNotEliminated(normSym string, lines []string) error {
	if slices.ContainsFunc(lines, zeroStoreRe.MatchString) {
		return nil
	}
	return fmt.Errorf("ctaudit objdump: zeroing stores eliminated by DSE in %s", normSym)
}

func findMorestackLandingPCs(lines []string) map[string]bool {
	pcs := make(map[string]bool)
	for i, line := range lines {
		if !strings.Contains(line, "runtime.morestack") {
			continue
		}
		for j := i; j >= 0 && j >= i-12; j-- {
			if j < i && (retInstRe.MatchString(lines[j]) || uncondJmpRe.MatchString(lines[j])) {
				break
			}
			if pc := extractLinePC(lines[j]); pc != "" {
				pcs[pc] = true
			}
		}
	}
	return pcs
}

func extractLinePC(line string) string {
	fields := strings.Fields(strings.TrimSpace(line))
	if len(fields) >= 2 && strings.HasPrefix(fields[1], "0x") {
		return strings.ToLower(fields[1])
	}
	return ""
}

func resolvePCRelTarget(line, goarch string) string {
	m := pcRelRe.FindStringSubmatch(line)
	if m == nil {
		return ""
	}
	var curPC, delta int64
	if _, err := fmt.Sscanf(extractLinePC(line), "0x%x", &curPC); err != nil {
		return ""
	}
	if _, err := fmt.Sscanf(m[1], "%d", &delta); err != nil {
		return ""
	}
	stride := int64(1)
	if goarch == "arm64" {
		stride = 4
	}
	return fmt.Sprintf("0x%x", curPC+delta*stride)
}

func isMorestackBranch(line, goarch string, morestackPCs map[string]bool) bool {
	if strings.Contains(line, "morestack") {
		return true
	}
	if target := resolvePCRelTarget(line, goarch); target != "" && morestackPCs[target] {
		return true
	}
	matches := hexTargetRe.FindAllString(line, -1)
	if len(matches) < 2 {
		return false
	}
	return morestackPCs[strings.ToLower(matches[len(matches)-1])]
}

func lineMatchesAllowedAnnotation(objdumpLine string, meta strictFuncMeta) bool {
	if meta.file == "" {
		return false
	}
	fields := strings.Fields(strings.TrimSpace(objdumpLine))
	if len(fields) == 0 {
		return false
	}
	fName, lnStr, ok := strings.Cut(fields[0], ":")
	if !ok || filepath.Base(fName) != meta.file {
		return false
	}
	var ln int
	if _, err := fmt.Sscanf(lnStr, "%d", &ln); err != nil {
		return false
	}
	return meta.publicLoops[ln] || meta.publicBranch[ln]
}
