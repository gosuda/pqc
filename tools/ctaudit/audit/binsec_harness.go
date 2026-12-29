package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"slices"
	"sort"
	"strconv"
	"strings"
)

const (
	binsecModulePrefix    = "gosuda.org/pqc"
	maxBinsecHarnessStmts = 16
	maxBinsecArgs         = 9
)

var binsecShardNames = []string{"core", "conservative", "exp"}

type binsecShardCtx struct {
	cleanRoot string
	shard     string
	relPath   string
}

type binsecManifestEntry struct {
	shard      string
	buildMode  string
	pkg        string
	targetMode string
	symbol     string
	argSpec    string
	line       int
}

type binsecParamKind uint8

const (
	binsecParamOther binsecParamKind = iota
	binsecParamScalar
	binsecParamPtr
)

type binsecHarnessDecl struct {
	pkg         string
	symbol      string
	funcName    string
	relFile     string
	line        int
	stmtCount   int
	hasNoInline bool
	callsProd   bool
	params      []binsecParamKind
}

type pkgProdSymbols struct {
	funcs   map[string]bool
	methods map[string]bool
}

// CheckBinsecHarnesses audits the sharded Binsec/Rel manifests under verify/binsec/shards/
// and every binsec* test harness function across the root module. It enforces:
//  1. Non-empty core, conservative, and exp shard manifests with valid 5-column entries and no duplicates.
//  2. Zero duplication: every binsec* harness carries //go:noinline, stays within the bounded
//     thin-wrapper statement limit, and calls at least one production function or method defined
//     in its own package.
//  3. 1:1 parity between binsec* harness functions in *_test.go files and manifest registrations,
//     including AST parameter arity and pointer-vs-scalar target_mode matching.
func CheckBinsecHarnesses(ctx context.Context, repoRoot string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	cleanRoot := filepath.Clean(repoRoot)
	entries, err := parseAllBinsecShards(cleanRoot)
	if err != nil {
		return err
	}
	decls, err := scanBinsecHarnesses(ctx, cleanRoot)
	if err != nil {
		return err
	}
	if err := validateBinsecHarnessDecls(decls); err != nil {
		return err
	}
	return checkBinsecManifestParity(cleanRoot, entries, decls)
}

func parseAllBinsecShards(cleanRoot string) ([]binsecManifestEntry, error) {
	var all []binsecManifestEntry
	seen := make(map[string]string)
	for _, shard := range binsecShardNames {
		entries, err := parseBinsecShardFile(cleanRoot, shard, seen)
		if err != nil {
			return nil, err
		}
		all = append(all, entries...)
	}
	return all, nil
}

func parseBinsecShardFile(cleanRoot, shard string, seen map[string]string) ([]binsecManifestEntry, error) {
	relPath := filepath.Join("verify", "binsec", "shards", shard+".txt")
	fullPath := filepath.Join(cleanRoot, relPath)
	raw, err := os.ReadFile(fullPath) //nolint:gosec // audited repo shard manifest
	if err != nil {
		return nil, fmt.Errorf("ctaudit binsec-harness: read %s: %w", relPath, err)
	}
	sctx := binsecShardCtx{cleanRoot: cleanRoot, shard: shard, relPath: relPath}
	var entries []binsecManifestEntry
	lines := strings.Split(strings.ReplaceAll(string(raw), "\r\n", "\n"), "\n")
	for idx, rawLine := range lines {
		line := strings.TrimSpace(rawLine)
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		entry, err := parseBinsecManifestLine(sctx, idx+1, line)
		if err != nil {
			return nil, err
		}
		dedupKey := entry.buildMode + "|" + entry.pkg + "|" + entry.symbol
		if prev, dup := seen[dedupKey]; dup {
			return nil, fmt.Errorf("ctaudit binsec-harness: %s:%d: duplicate entry (%s, %s, %s), already declared at %s",
				relPath, entry.line, entry.buildMode, entry.pkg, entry.symbol, prev)
		}
		seen[dedupKey] = fmt.Sprintf("%s:%d", relPath, entry.line)
		entries = append(entries, entry)
	}
	if len(entries) == 0 {
		return nil, fmt.Errorf("ctaudit binsec-harness: shard manifest %s is empty", relPath)
	}
	return entries, nil
}

func parseBinsecManifestLine(sctx binsecShardCtx, lineNo int, line string) (binsecManifestEntry, error) {
	parts := strings.Split(line, "|")
	if len(parts) != 5 {
		return binsecManifestEntry{}, fmt.Errorf("ctaudit binsec-harness: %s:%d: expected 5 '|'-delimited fields, got %d",
			sctx.relPath, lineNo, len(parts))
	}
	if slices.Contains(parts, "") {
		return binsecManifestEntry{}, fmt.Errorf("ctaudit binsec-harness: %s:%d: empty manifest field in %q",
			sctx.relPath, lineNo, line)
	}
	entry := binsecManifestEntry{
		shard:      sctx.shard,
		buildMode:  parts[0],
		pkg:        parts[1],
		targetMode: parts[2],
		symbol:     parts[3],
		argSpec:    parts[4],
		line:       lineNo,
	}
	if err := validateBinsecManifestEntry(sctx, entry); err != nil {
		return binsecManifestEntry{}, err
	}
	return entry, nil
}

func validateBinsecManifestEntry(sctx binsecShardCtx, e binsecManifestEntry) error {
	if e.buildMode != "purego" && e.buildMode != "default" {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: invalid build_mode %q", sctx.relPath, e.line, e.buildMode)
	}
	if err := validateBinsecPkgPath(sctx, e.line, e.pkg); err != nil {
		return err
	}
	if e.targetMode != "scalar" && e.targetMode != "ptr" && e.targetMode != "abi0_ptr" {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: invalid target_mode %q", sctx.relPath, e.line, e.targetMode)
	}
	if _, _, err := splitBinsecSymbol(e.symbol); err != nil {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: %w", sctx.relPath, e.line, err)
	}
	if err := validateBinsecArgSpec(e.targetMode, e.argSpec); err != nil {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: %w", sctx.relPath, e.line, err)
	}
	return nil
}

func validateBinsecPkgPath(sctx binsecShardCtx, lineNo int, pkg string) error {
	if !strings.HasPrefix(pkg, "./") || strings.Contains(pkg, "..") {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: invalid pkg %q", sctx.relPath, lineNo, pkg)
	}
	dir := filepath.Join(sctx.cleanRoot, filepath.FromSlash(strings.TrimPrefix(pkg, "./")))
	info, err := os.Stat(dir)
	if err != nil || !info.IsDir() {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: package directory %q does not exist", sctx.relPath, lineNo, pkg)
	}
	return nil
}

func splitBinsecSymbol(sym string) (impPath, funcName string, err error) {
	if !strings.HasPrefix(sym, binsecModulePrefix+"/") {
		return "", "", fmt.Errorf("invalid symbol %q (must start with %s/)", sym, binsecModulePrefix)
	}
	dot := strings.LastIndexByte(sym, '.')
	slash := strings.LastIndexByte(sym, '/')
	if dot <= slash || dot+1 >= len(sym) {
		return "", "", fmt.Errorf("invalid symbol %q (missing package.func separator)", sym)
	}
	return sym[:dot], sym[dot+1:], nil
}

func validateBinsecArgSpec(targetMode, argSpec string) error {
	tokens := strings.Split(argSpec, ",")
	if len(tokens) == 0 || len(tokens) > maxBinsecArgs {
		return fmt.Errorf("arg_spec %q must have 1..%d entries", argSpec, maxBinsecArgs)
	}
	if targetMode == "scalar" {
		return validateScalarArgSpec(tokens, argSpec)
	}
	return validatePtrArgSpec(tokens, argSpec)
}

func validateScalarArgSpec(tokens []string, argSpec string) error {
	for _, tok := range tokens {
		if tok != "S" && tok != "P" {
			return fmt.Errorf("invalid scalar arg_spec token %q in %q", tok, argSpec)
		}
	}
	return nil
}

func validatePtrArgSpec(tokens []string, argSpec string) error {
	for _, tok := range tokens {
		kind, sizeStr, ok := strings.Cut(tok, ":")
		if !ok || (kind != "S" && kind != "P" && kind != "C") {
			return fmt.Errorf("invalid pointer arg_spec token %q in %q", tok, argSpec)
		}
		n, err := strconv.Atoi(sizeStr)
		if err != nil || n <= 0 {
			return fmt.Errorf("invalid pointer arg_spec size %q in %q", tok, argSpec)
		}
	}
	return nil
}

type binsecScanner struct {
	fset      *token.FileSet
	cleanRoot string
	prodCache map[string]pkgProdSymbols
}

func scanBinsecHarnesses(ctx context.Context, cleanRoot string) ([]binsecHarnessDecl, error) {
	sc := &binsecScanner{
		fset:      token.NewFileSet(),
		cleanRoot: cleanRoot,
		prodCache: make(map[string]pkgProdSymbols),
	}
	var decls []binsecHarnessDecl
	seenSym := make(map[string]string)

	err := filepath.WalkDir(cleanRoot, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if err := ctx.Err(); err != nil {
			return err
		}
		if d.IsDir() {
			return skipBinsecWalkDir(cleanRoot, path, d.Name())
		}
		if !strings.HasSuffix(d.Name(), "_test.go") {
			return nil
		}
		fileDecls, err := sc.scanTestFile(path)
		if err != nil {
			return err
		}
		return appendUniqueBinsecDecls(&decls, seenSym, fileDecls)
	})
	if err != nil {
		return nil, err
	}
	return decls, nil
}

func appendUniqueBinsecDecls(dst *[]binsecHarnessDecl, seen map[string]string, items []binsecHarnessDecl) error {
	for _, fd := range items {
		if prev, dup := seen[fd.symbol]; dup {
			return fmt.Errorf("ctaudit binsec-harness: duplicate declaration %s in %s:%d (already in %s)",
				fd.symbol, fd.relFile, fd.line, prev)
		}
		seen[fd.symbol] = fmt.Sprintf("%s:%d", fd.relFile, fd.line)
		*dst = append(*dst, fd)
	}
	return nil
}

func skipBinsecWalkDir(cleanRoot, dirPath, name string) error {
	if name == ".git" || name == "testdata" || name == ".lake" || name == "vendor" {
		return filepath.SkipDir
	}
	if strings.HasPrefix(name, ".") && dirPath != cleanRoot {
		return filepath.SkipDir
	}
	rel, err := filepath.Rel(cleanRoot, dirPath)
	if err != nil {
		return err
	}
	switch filepath.ToSlash(rel) {
	case "tools", "test", "verify", "spec", "docs", "scripts":
		return filepath.SkipDir
	}
	return nil
}

func collectBinsecFuncDecls(parsed *ast.File) []*ast.FuncDecl {
	var out []*ast.FuncDecl
	for _, decl := range parsed.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if ok && fn.Recv == nil && strings.HasPrefix(fn.Name.Name, "binsec") {
			out = append(out, fn)
		}
	}
	return out
}

func (sc *binsecScanner) scanTestFile(filePath string) ([]binsecHarnessDecl, error) {
	parsed, err := parser.ParseFile(sc.fset, filePath, nil, parser.ParseComments)
	if err != nil {
		return nil, fmt.Errorf("ctaudit binsec-harness: parse %s: %w", filePath, err)
	}
	harnessFns := collectBinsecFuncDecls(parsed)
	if len(harnessFns) == 0 {
		return nil, nil
	}
	relFile, err := filepath.Rel(sc.cleanRoot, filePath)
	if err != nil {
		return nil, err
	}
	relFile = filepath.ToSlash(relFile)
	if strings.HasSuffix(parsed.Name.Name, "_test") {
		return nil, fmt.Errorf("ctaudit binsec-harness: %s declares binsec* harness in external test package %q (must use internal package)",
			relFile, parsed.Name.Name)
	}
	return sc.buildDecls(filePath, relFile, parsed, harnessFns)
}

func (sc *binsecScanner) buildDecls(filePath, relFile string, parsed *ast.File, harnessFns []*ast.FuncDecl) ([]binsecHarnessDecl, error) {
	dir := filepath.Dir(filePath)
	relDir, err := filepath.Rel(sc.cleanRoot, dir)
	if err != nil {
		return nil, err
	}
	pkgRel, impPath := relDirToPkgAndImport(filepath.ToSlash(relDir))
	prodSyms, err := loadPkgProdSymbols(dir, sc.prodCache)
	if err != nil {
		return nil, err
	}
	imports := collectFileImportMap(parsed)
	out := make([]binsecHarnessDecl, 0, len(harnessFns))
	for _, fn := range harnessFns {
		out = append(out, binsecHarnessDecl{
			pkg:         pkgRel,
			symbol:      impPath + "." + fn.Name.Name,
			funcName:    fn.Name.Name,
			relFile:     relFile,
			line:        sc.fset.Position(fn.Pos()).Line,
			stmtCount:   countBodyStmts(fn.Body),
			hasNoInline: hasGoNoInlineDirective(fn.Doc),
			callsProd:   bodyCallsProduction(fn.Body, imports, prodSyms),
			params:      extractBinsecParams(fn),
		})
	}
	return out, nil
}

func relDirToPkgAndImport(relSlash string) (pkgRel, impPath string) {
	if relSlash == "." || relSlash == "" {
		return ".", binsecModulePrefix
	}
	return "./" + relSlash, binsecModulePrefix + "/" + relSlash
}

func loadPkgProdSymbols(dir string, cache map[string]pkgProdSymbols) (pkgProdSymbols, error) {
	if cached, ok := cache[dir]; ok {
		return cached, nil
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return pkgProdSymbols{}, fmt.Errorf("ctaudit binsec-harness: read dir %s: %w", dir, err)
	}
	syms := pkgProdSymbols{
		funcs:   make(map[string]bool),
		methods: make(map[string]bool),
	}
	fset := token.NewFileSet()
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		parsed, err := parser.ParseFile(fset, filepath.Join(dir, name), nil, 0)
		if err != nil {
			return pkgProdSymbols{}, fmt.Errorf("ctaudit binsec-harness: parse %s: %w", filepath.Join(dir, name), err)
		}
		collectProdDecls(parsed, &syms)
	}
	cache[dir] = syms
	return syms, nil
}

func collectProdDecls(parsed *ast.File, syms *pkgProdSymbols) {
	for _, decl := range parsed.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name == nil {
			continue
		}
		if fn.Recv == nil {
			syms.funcs[fn.Name.Name] = true
		} else {
			syms.methods[fn.Name.Name] = true
		}
	}
}

func collectFileImportMap(parsed *ast.File) map[string]string {
	out := make(map[string]string, len(parsed.Imports))
	for _, imp := range parsed.Imports {
		impPath, err := strconv.Unquote(imp.Path.Value)
		if err != nil {
			continue
		}
		var alias string
		if imp.Name != nil {
			alias = imp.Name.Name
		} else {
			alias = path.Base(impPath)
		}
		if alias == "_" || alias == "." {
			continue
		}
		out[alias] = impPath
	}
	return out
}

func hasGoNoInlineDirective(doc *ast.CommentGroup) bool {
	if doc == nil {
		return false
	}
	for _, c := range doc.List {
		if strings.TrimSpace(c.Text) == "//go:noinline" {
			return true
		}
	}
	return false
}

func countBodyStmts(body *ast.BlockStmt) int {
	if body == nil {
		return 0
	}
	count := 0
	ast.Inspect(body, func(n ast.Node) bool {
		if n == nil {
			return false
		}
		if _, isBlock := n.(*ast.BlockStmt); isBlock {
			return true
		}
		if _, isStmt := n.(ast.Stmt); isStmt {
			count++
		}
		return true
	})
	return count
}

func bodyCallsProduction(body *ast.BlockStmt, imports map[string]string, prod pkgProdSymbols) bool {
	if body == nil {
		return false
	}
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if found {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		if isProductionCall(call.Fun, imports, prod) {
			found = true
			return false
		}
		return true
	})
	return found
}

func extractBinsecParams(fn *ast.FuncDecl) []binsecParamKind {
	if fn == nil || fn.Type == nil || fn.Type.Params == nil {
		return nil
	}
	var out []binsecParamKind
	for _, field := range fn.Type.Params.List {
		kind := classifyBinsecParamType(field.Type)
		count := max(1, len(field.Names))
		for range count {
			out = append(out, kind)
		}
	}
	return out
}

func classifyBinsecParamType(expr ast.Expr) binsecParamKind {
	switch t := expr.(type) {
	case *ast.StarExpr:
		return binsecParamPtr
	case *ast.Ident:
		if isBuiltinScalarIdent(t.Name) {
			return binsecParamScalar
		}
		return binsecParamOther
	default:
		return binsecParamOther
	}
}

func isBuiltinScalarIdent(name string) bool {
	switch name {
	case "bool", "byte", "rune",
		"int", "int8", "int16", "int32", "int64",
		"uint", "uint8", "uint16", "uint32", "uint64", "uintptr":
		return true
	default:
		return false
	}
}

func unwrapCallFun(fun ast.Expr) ast.Expr {
	switch expr := fun.(type) {
	case *ast.IndexExpr:
		return unwrapCallFun(expr.X)
	case *ast.IndexListExpr:
		return unwrapCallFun(expr.X)
	case *ast.ParenExpr:
		return unwrapCallFun(expr.X)
	default:
		return fun
	}
}

func isProductionCall(fun ast.Expr, imports map[string]string, prod pkgProdSymbols) bool {
	switch expr := unwrapCallFun(fun).(type) {
	case *ast.Ident:
		return !strings.HasPrefix(expr.Name, "binsec") && prod.funcs[expr.Name]
	case *ast.SelectorExpr:
		if strings.HasPrefix(expr.Sel.Name, "binsec") {
			return false
		}
		if pkgID, ok := expr.X.(*ast.Ident); ok {
			if _, isImp := imports[pkgID.Name]; isImp {
				return false
			}
		}
		return prod.methods[expr.Sel.Name]
	default:
		return false
	}
}

func validateBinsecHarnessDecls(decls []binsecHarnessDecl) error {
	for _, d := range decls {
		if !d.hasNoInline {
			return fmt.Errorf("ctaudit binsec-harness: %s:%d (%s): missing required //go:noinline directive",
				d.relFile, d.line, d.symbol)
		}
		if d.stmtCount > maxBinsecHarnessStmts {
			return fmt.Errorf("ctaudit binsec-harness: %s:%d (%s): thin-wrapper limit exceeded (%d statements > max %d)",
				d.relFile, d.line, d.symbol, d.stmtCount, maxBinsecHarnessStmts)
		}
		if !d.callsProd {
			return fmt.Errorf("ctaudit binsec-harness: %s:%d (%s): zero-duplication violation (must call at least one production function or method defined in package %s)",
				d.relFile, d.line, d.symbol, d.pkg)
		}
	}
	return nil
}

func checkBinsecManifestParity(cleanRoot string, entries []binsecManifestEntry, decls []binsecHarnessDecl) error {
	declBySym := make(map[string]binsecHarnessDecl, len(decls))
	for _, d := range decls {
		declBySym[d.symbol] = d
	}
	manifestBinsec, err := indexManifestBinsec(cleanRoot, entries, declBySym)
	if err != nil {
		return err
	}
	return checkUnregisteredHarnesses(decls, manifestBinsec)
}

func indexManifestBinsec(cleanRoot string, entries []binsecManifestEntry, declBySym map[string]binsecHarnessDecl) (map[string]binsecManifestEntry, error) {
	manifestBinsec := make(map[string]binsecManifestEntry)
	for _, e := range entries {
		impPath, funcName, err := splitBinsecSymbol(e.symbol)
		if err != nil {
			return nil, err
		}
		if strings.HasPrefix(funcName, "binsec") {
			if err := checkManifestBinsecEntry(e, impPath, declBySym); err != nil {
				return nil, err
			}
			manifestBinsec[e.symbol] = e
			continue
		}
		if err := checkManifestProdSymbolDir(cleanRoot, e, impPath); err != nil {
			return nil, err
		}
	}
	return manifestBinsec, nil
}

func checkUnregisteredHarnesses(decls []binsecHarnessDecl, manifestBinsec map[string]binsecManifestEntry) error {
	var unregistered []string
	for _, d := range decls {
		if _, ok := manifestBinsec[d.symbol]; !ok {
			unregistered = append(unregistered, fmt.Sprintf("%s (%s:%d)", d.symbol, d.relFile, d.line))
		}
	}
	if len(unregistered) > 0 {
		sort.Strings(unregistered)
		return fmt.Errorf("ctaudit binsec-harness: unregistered binsec* harness function(s) missing from verify/binsec/shards/*.txt: %s",
			strings.Join(unregistered, ", "))
	}
	return nil
}

func checkManifestBinsecEntry(e binsecManifestEntry, impPath string, declBySym map[string]binsecHarnessDecl) error {
	expectedImp := binsecModulePrefix + "/" + strings.TrimPrefix(e.pkg, "./")
	if impPath != expectedImp {
		return fmt.Errorf("ctaudit binsec-harness: verify/binsec/shards/%s.txt:%d: symbol %s does not match package %s",
			e.shard, e.line, e.symbol, e.pkg)
	}
	d, ok := declBySym[e.symbol]
	if !ok || d.pkg != e.pkg {
		return fmt.Errorf("ctaudit binsec-harness: verify/binsec/shards/%s.txt:%d: registered harness %s not found in %s/*_test.go",
			e.shard, e.line, e.symbol, e.pkg)
	}
	return validateBinsecHarnessParams(e, d)
}

func validateBinsecHarnessParams(e binsecManifestEntry, d binsecHarnessDecl) error {
	tokens := strings.Split(e.argSpec, ",")
	if len(d.params) != len(tokens) {
		return fmt.Errorf("ctaudit binsec-harness: verify/binsec/shards/%s.txt:%d: arg_spec %q has %d arg(s), but %s (%s:%d) declares %d parameter(s)",
			e.shard, e.line, e.argSpec, len(tokens), e.symbol, d.relFile, d.line, len(d.params))
	}
	wantKind := binsecParamPtr
	wantDesc := "pointer"
	if e.targetMode == "scalar" {
		wantKind = binsecParamScalar
		wantDesc = "non-pointer scalar"
	}
	for i, gotKind := range d.params {
		if gotKind != wantKind {
			return fmt.Errorf("ctaudit binsec-harness: verify/binsec/shards/%s.txt:%d: target_mode %q requires %s parameters, but parameter %d of %s (%s:%d) mismatches",
				e.shard, e.line, e.targetMode, wantDesc, i, e.symbol, d.relFile, d.line)
		}
	}
	return nil
}

func checkManifestProdSymbolDir(cleanRoot string, e binsecManifestEntry, impPath string) error {
	relPkg := strings.TrimPrefix(impPath, binsecModulePrefix+"/")
	dir := filepath.Join(cleanRoot, filepath.FromSlash(relPkg))
	info, err := os.Stat(dir)
	if err != nil || !info.IsDir() {
		return fmt.Errorf("ctaudit binsec-harness: verify/binsec/shards/%s.txt:%d: symbol package dir %q for %s does not exist",
			e.shard, e.line, relPkg, e.symbol)
	}
	return nil
}
