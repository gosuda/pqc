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
	"strconv"
	"strings"
)

var zeroizeLeafSuffixes = []string{
	".ClearBytes", ".Clear32", ".Clear56", ".ClearU64", ".ClearAtomicU64",
	".ClearI8", ".ClearI16", ".ClearU16", ".ClearU32", ".Clear32Slice",
	".Zeroize", ".Clear", ".clear",
	".clearExpandedSK", ".clearSignScratch", ".clearSeedSlice", ".clearScratchLocked",
	".clearPoly", ".clearPolyVec", ".clearPolyL", ".clearPolyK",
	".clearHints", ".clearW1", ".clearBlock16", ".clearBuf4",
	".clearBlk4", ".clearLanes2", ".clearLanes4", ".clearLanes2SIMD", ".clearLanes4SIMD",
	".clearSIMDVec25", ".clearSIMDVec25Arm64", ".clearSIMDVec5", ".clearSIMDVec5Arm64",
}

func compileClearLeafRefRe() *regexp.Regexp {
	names := make([]string, len(zeroizeLeafSuffixes))
	for i, s := range zeroizeLeafSuffixes {
		names[i] = regexp.QuoteMeta(strings.TrimPrefix(s, "."))
	}
	return regexp.MustCompile(`\.(` + strings.Join(names, "|") + `)\b`)
}

var (
	textHeaderRe   = regexp.MustCompile(`^TEXT\s+(\S+)\(SB\)`)
	divAmd64Re     = regexp.MustCompile(`\bI?DIV[BWLQ]?\b`)
	divArm64Re     = regexp.MustCompile(`\b[SU]DIVW?\b`)
	condJmpAmd64   = regexp.MustCompile(`\b(J(E|NE|Z|NZ|L|LE|G|GE|B|BE|A|AE|S|NS|O|NO|P|NP|CXZ|ECXZ|RCXZ)|LOOP(E|NE)?)\b`)
	condJmpArm64   = regexp.MustCompile(`\b(B\.?(EQ|NE|CS|HS|CC|LO|MI|PL|VS|VC|HI|LS|GE|LT|GT|LE)|CBZW?|CBNZW?|TBZ|TBNZ)\b`)
	callInstRe     = regexp.MustCompile(`\bCALL\s+(\S+)`)
	tailJmpInstRe  = regexp.MustCompile(`\b(?:JMP|B)\s+(\S+)`)
	indJmpArm64Re  = regexp.MustCompile(`\b(BR|BLR)\s+\S+`)
	callRelocRe    = regexp.MustCompile(`(?:R_CALL[A-Z0-9_]*|R_PCREL[A-Z0-9_]*):(\S+)`)
	clearLeafRefRe = compileClearLeafRefRe()
	retInstRe      = regexp.MustCompile(`\bRET\b`)
	uncondJmpRe    = regexp.MustCompile(`\b(JMP|B)\s+`)
	hexTargetRe    = regexp.MustCompile(`0x[0-9a-fA-F]+`)
	pcRelRe        = regexp.MustCompile(`(-?\d+)\(PC\)`)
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
	tgt         auditTarget
	divRe       *regexp.Regexp
	jmpRe       *regexp.Regexp
	strictFuncs map[string]strictFuncMeta
	observed    map[string]bool
}

const objdumpMaxWorkers = 3

var objdumpTargets = []auditTarget{
	{goos: "linux", goarch: "amd64"},
	{goos: "linux", goarch: "arm64"},
	{goos: "linux", goarch: "amd64", tags: "purego"},
	{goos: "linux", goarch: "amd64", goexp: "simd"},
	{goos: "linux", goarch: "arm64", goexp: "simd"},
	{goos: "darwin", goarch: "arm64"},
	{goos: "windows", goarch: "amd64"},
}

// CheckObjdump cross-compiles target package archives across linux/amd64 (default, purego, simd),
// linux/arm64 (default, simd), darwin/arm64, and windows/amd64 with bounded parallelism,
// enforcing DIV-freedom, strict callee closure, constant public loops, and non-vacuous DSE zero-store checks.
func CheckObjdump(ctx context.Context, repoRoot string, pkgPatterns []string) error {
	return runAuditTargets(ctx, objdumpTargets, objdumpMaxWorkers, func(runCtx context.Context, tgt auditTarget) error {
		return checkObjdumpTarget(runCtx, repoRoot, pkgPatterns, tgt)
	})
}

// CheckObjdumpArch runs the objdump audit for a single GOARCH ("amd64" or "arm64").
func CheckObjdumpArch(ctx context.Context, repoRoot string, pkgPatterns []string, goarch string) error {
	return checkObjdumpTarget(ctx, repoRoot, pkgPatterns, auditTarget{goos: "linux", goarch: goarch})
}

func checkObjdumpTarget(ctx context.Context, repoRoot string, pkgPatterns []string, tgt auditTarget) error {
	pkgInfos, err := listCompiledPkgsWithExport(ctx, repoRoot, pkgPatterns, tgt)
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
		if err := sess.auditPkgArchive(ctx, info); err != nil {
			return err
		}
	}
	for sym := range strictFuncs {
		if !sess.observed[sym] {
			return fmt.Errorf("ctaudit objdump (%s): //ct:strict symbol %s missing from disassembly", tgt.label(), sym)
		}
	}
	return nil
}

func newObjdumpSession(repoRoot, tmpDir string, tgt auditTarget, strictFuncs map[string]strictFuncMeta) *objdumpSession {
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
	if fn.Body != nil && !hasNoInlineDirective(fn.Doc) {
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

func (s *objdumpSession) auditPkgArchive(ctx context.Context, info pkgCompiledInfo) error {
	impPath := info.impPath
	archivePath := info.export
	if archivePath == "" {
		archivePath = filepath.Join(s.tmpDir, strings.ReplaceAll(impPath, "/", "_")+".a")
		if err := s.buildPkgArchive(ctx, impPath, archivePath); err != nil {
			return err
		}
	}
	objs, err := extractArchiveObjects(archivePath, s.tmpDir, strings.ReplaceAll(impPath, "/", "_"))
	if err != nil {
		return fmt.Errorf("extract archive %s (%s): %w", impPath, s.tgt.label(), err)
	}
	for _, objPath := range objs {
		dumpCmd := exec.CommandContext(ctx, "go", "tool", "objdump", objPath) //nolint:gosec // temp object extracted above
		dumpOut, err := dumpCmd.CombinedOutput()
		if err != nil {
			return fmt.Errorf("objdump %s (%s): %w\n%s", impPath, s.tgt.label(), err, string(dumpOut))
		}
		if err := s.scanOutput(impPath, string(dumpOut)); err != nil {
			return err
		}
	}
	return nil
}

func (s *objdumpSession) buildPkgArchive(ctx context.Context, impPath, archivePath string) error {
	args := []string{"build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=", "-o", archivePath}
	if s.tgt.tags != "" {
		args = append(args, "-tags="+s.tgt.tags)
	}
	args = append(args, impPath)
	buildCmd := exec.CommandContext(ctx, "go", args...) //nolint:gosec // fixed go build invocation
	buildCmd.Dir = s.repoRoot
	buildCmd.Env = s.tgt.env()
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("build archive %s (%s): %w\n%s", impPath, s.tgt.label(), err, string(out))
	}
	return nil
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
			return fmt.Errorf("%s (%s): %w", impPath, s.tgt.label(), err)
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

func (s *objdumpSession) skipGo126VexDesync(normSym string) bool {
	if !go126ObjdumpVexBug || s.tgt.goarch != "amd64" || s.tgt.tags != "" {
		return false
	}
	const prefix = "gosuda.org/pqc/internal/kernels."
	if !strings.HasPrefix(normSym, prefix) || !strings.HasSuffix(normSym, "Asm") {
		return false
	}
	name := strings.TrimPrefix(normSym, prefix)
	return strings.HasPrefix(name, "mlkem") || strings.HasPrefix(name, "mldsa")
}

func (s *objdumpSession) auditBlock(blk objFuncBlock, normSym string, meta strictFuncMeta, isStrict bool) error {
	if s.skipGo126VexDesync(normSym) {
		return nil
	}
	morestackPCs := findMorestackLandingPCs(blk.lines)
	validPCs := collectBlockPCs(blk.lines)
	loopBranchCounts := make(map[int]int)
	for _, line := range blk.lines {
		if s.divRe.MatchString(line) {
			return fmt.Errorf("forbidden hardware division in %s: %s", normSym, strings.TrimSpace(line))
		}
		if !isStrict {
			continue
		}
		if err := s.checkStrictLine(strictLineCheck{
			normSym: normSym, line: line, meta: meta,
			morestackPCs: morestackPCs, validPCs: validPCs, loopBranchCounts: loopBranchCounts,
		}); err != nil {
			return err
		}
	}
	if isZeroizeSymbol(normSym) {
		return verifyClearNotEliminated(normSym, blk.lines, s.tgt.goarch)
	}
	return nil
}

func collectBlockPCs(lines []string) map[string]bool {
	pcs := make(map[string]bool, len(lines))
	for _, line := range lines {
		if pc := extractLinePC(line); pc != "" {
			pcs[pc] = true
		}
	}
	return pcs
}

func isZeroizeLeafSymbol(sym string) bool {
	for _, suffix := range zeroizeLeafSuffixes {
		if strings.HasSuffix(sym, suffix) {
			return true
		}
	}
	return false
}

func isZeroizeSymbol(sym string) bool {
	return isZeroizeLeafSymbol(sym) || strings.HasSuffix(sym, ".Destroy")
}

type strictLineCheck struct {
	normSym          string
	line             string
	meta             strictFuncMeta
	morestackPCs     map[string]bool
	validPCs         map[string]bool
	loopBranchCounts map[int]int
}

func (s *objdumpSession) checkStrictLine(c strictLineCheck) error {
	for _, forbidden := range forbiddenStrictRuntimeCalls {
		if strings.Contains(c.line, forbidden) {
			return fmt.Errorf("forbidden runtime call %s in //ct:strict %s: %s", forbidden, c.normSym, strings.TrimSpace(c.line))
		}
	}
	if err := s.checkStrictCallTarget(c.normSym, c.line, c.validPCs); err != nil {
		return err
	}
	if !s.jmpRe.MatchString(c.line) || isMorestackBranch(c.line, s.tgt.goarch, c.morestackPCs) {
		return nil
	}
	if err := s.validateAnnotatedBranch(c); err != nil {
		return err
	}
	return nil
}

func (s *objdumpSession) validateAnnotatedBranch(c strictLineCheck) error {
	ln, matched := extractMatchingSourceLine(c.line, c.meta)
	if !matched {
		return fmt.Errorf("unauthorized conditional branch in //ct:strict %s: %s", c.normSym, strings.TrimSpace(c.line))
	}
	if c.meta.publicBranch[ln] {
		return nil
	}
	if !c.meta.publicLoops[ln] {
		return fmt.Errorf("unauthorized conditional branch in //ct:strict %s: %s", c.normSym, strings.TrimSpace(c.line))
	}
	// CFG validation for // ct:public-loop: branch target must stay within this function's PCs
	// and each annotated loop header may emit at most 2 loop-control branches (entry check + latch).
	target := resolveJumpTargetPC(c.line, s.tgt.goarch)
	if target == "" || !c.validPCs[target] {
		return fmt.Errorf("public-loop branch target %q outside function CFG in %s: %s", target, c.normSym, strings.TrimSpace(c.line))
	}
	c.loopBranchCounts[ln]++
	if c.loopBranchCounts[ln] > 2 {
		return fmt.Errorf("excessive branches (%d) on // ct:public-loop line %d in %s", c.loopBranchCounts[ln], ln, c.normSym)
	}
	return nil
}

func resolveJumpTargetPC(line, goarch string) string {
	if target := resolvePCRelTarget(line, goarch); target != "" {
		return target
	}
	matches := hexTargetRe.FindAllString(line, -1)
	if len(matches) < 2 {
		return ""
	}
	return strings.ToLower(matches[len(matches)-1])
}

func (s *objdumpSession) checkStrictCallTarget(callerSym, line string, validPCs map[string]bool) error {
	if s.tgt.goarch == "arm64" && indJmpArm64Re.MatchString(line) {
		return fmt.Errorf("indirect branch inside //ct:strict %s: %s", callerSym, strings.TrimSpace(line))
	}
	if m := callInstRe.FindStringSubmatch(line); m != nil {
		return s.validateStrictCallee(callerSym, line, m[1], "CALL")
	}
	return s.checkStrictTailJump(callerSym, line, validPCs)
}

func (s *objdumpSession) checkStrictTailJump(callerSym, line string, validPCs map[string]bool) error {
	m := tailJmpInstRe.FindStringSubmatch(line)
	if m == nil {
		return nil
	}
	op := m[1]
	if callRelocRe.MatchString(line) {
		return s.validateStrictCallee(callerSym, line, op, "tail-jump")
	}
	if isIntraFuncJump(line, op, s.tgt.goarch, validPCs) {
		return nil
	}
	return s.validateStrictCallee(callerSym, line, op, "tail-jump")
}

func isIntraFuncJump(line, _ /* op */, goarch string, validPCs map[string]bool) bool {
	if target := resolveJumpTargetPC(line, goarch); target != "" && validPCs[target] {
		return true
	}
	return false
}

func (s *objdumpSession) validateStrictCallee(callerSym, line, operand, kind string) error {
	callee := extractCallCallee(line, operand)
	if callee == "" {
		return fmt.Errorf("indirect or unresolved %s inside //ct:strict %s: %s", kind, callerSym, strings.TrimSpace(line))
	}
	if strings.HasPrefix(callee, "runtime.morestack") ||
		strings.Contains(callee, "/internal/cpu.Has") {
		return nil
	}
	if fnName, ok := strings.CutPrefix(callee, "math/bits."); ok {
		if !strings.HasPrefix(fnName, "Div") && !strings.HasPrefix(fnName, "Rem") {
			return nil
		}
	}
	norm := normalizeArchiveSym(symbolPkgPath(callerSym), callee)
	if _, ok := s.strictFuncs[norm]; ok {
		return nil
	}
	return fmt.Errorf("non-//ct:strict callee %s via %s from //ct:strict %s", norm, kind, callerSym)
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
	lastSlash := strings.LastIndexByte(fullSym, '/')
	searchFrom := 0
	if lastSlash >= 0 {
		searchFrom = lastSlash + 1
	}
	dot := strings.IndexByte(fullSym[searchFrom:], '.')
	if dot <= 0 {
		return ""
	}
	return fullSym[:searchFrom+dot]
}
