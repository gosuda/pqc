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
	maxBinsecPtrBytes     = 0x10000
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

type binsecHarnessDecl struct {
	pkg         string
	symbol      string
	relFile     string
	line        int
	stmtCount   int
	hasNoInline bool
}

// CheckBinsecHarnesses checks manifest parity, linux/amd64 ABI and flat memory
// layout, and direct local flow from each secret to an unconditional production
// call. Binsec/Rel itself checks bounded noninterference on the linked ELF and
// can pass vacuously if secrets never reach the intended code. Its arm64 runs
// and the assembly audit cover the arm64 stubs, not this source gate.
//
// The source gate does not track pointer/slice aliases, indirect overwrites
// through pointer fields/elements, zeroing individual fields/elements, or
// algebraic cancellation. Those and the FNDSA return exception need review.
func CheckBinsecHarnesses(ctx context.Context, repoRoot string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	cleanRoot, err := filepath.Abs(repoRoot)
	if err != nil {
		return err
	}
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
	if err := checkBinsecManifestParity(entries, decls); err != nil {
		return err
	}
	return checkBinsecTypedEntries(ctx, cleanRoot, entries)
}

func parseAllBinsecShards(cleanRoot string) ([]binsecManifestEntry, error) {
	if err := requireBinsecPath(cleanRoot, fs.ModeDir); err != nil {
		return nil, fmt.Errorf("ctaudit binsec-harness: %w", err)
	}
	if err := requireBinsecDirs(cleanRoot, "verify/binsec/shards"); err != nil {
		return nil, fmt.Errorf("ctaudit binsec-harness: %w", err)
	}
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
	if err := requireBinsecPath(fullPath, 0); err != nil {
		return nil, fmt.Errorf("ctaudit binsec-harness: shard %s: %w", relPath, err)
	}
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
	if err := validateBinsecModes(e); err != nil {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: %w", sctx.relPath, e.line, err)
	}
	if err := validateBinsecPkgPath(sctx, e.line, e.pkg); err != nil {
		return err
	}
	impPath, _, err := splitBinsecSymbol(e.symbol)
	if err != nil {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: %w", sctx.relPath, e.line, err)
	}
	symbolPkg := "./" + strings.TrimPrefix(impPath, binsecModulePrefix+"/")
	if symbolPkg != e.pkg {
		if err := validateBinsecPkgPath(sctx, e.line, symbolPkg); err != nil {
			return err
		}
	}
	if err := validateBinsecArgSpec(e.targetMode, e.argSpec); err != nil {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: %w", sctx.relPath, e.line, err)
	}
	return nil
}

func validateBinsecModes(e binsecManifestEntry) error {
	if e.buildMode != "purego" && e.buildMode != "default" {
		return fmt.Errorf("invalid build_mode %q", e.buildMode)
	}
	if e.targetMode != "scalar" && e.targetMode != "ptr" && e.targetMode != "abi0_ptr" {
		return fmt.Errorf("invalid target_mode %q", e.targetMode)
	}
	return nil
}

func validateBinsecPkgPath(sctx binsecShardCtx, lineNo int, pkg string) error {
	rel, ok := strings.CutPrefix(pkg, "./")
	if !ok || rel == "." || !fs.ValidPath(rel) || strings.Contains(rel, `\`) || strings.Contains(rel, "...") {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: invalid pkg %q", sctx.relPath, lineNo, pkg)
	}
	base, _, _ := strings.Cut(rel, "/")
	switch base {
	case "verify", "tools", "test", "spec", "docs", "scripts", "testdata", "vendor":
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: non-production package %q", sctx.relPath, lineNo, pkg)
	}
	if err := requireBinsecDirs(sctx.cleanRoot, rel); err != nil {
		return fmt.Errorf("ctaudit binsec-harness: %s:%d: package %q: %w", sctx.relPath, lineNo, pkg, err)
	}
	return nil
}

func requireBinsecDirs(root, rel string) error {
	for part := range strings.SplitSeq(rel, "/") {
		root = filepath.Join(root, part)
		if err := requireBinsecPath(root, fs.ModeDir); err != nil {
			return err
		}
	}
	return nil
}

func requireBinsecPath(name string, mode fs.FileMode) error {
	info, err := os.Lstat(name)
	if err != nil {
		return err
	}
	if info.Mode()&fs.ModeSymlink != 0 {
		return fmt.Errorf("unexpected symbolic link %s", name)
	}
	if info.Mode().Type() != mode {
		return fmt.Errorf("unexpected file type for %s: %v", name, info.Mode().Type())
	}
	return nil
}

func splitBinsecSymbol(sym string) (impPath, funcName string, err error) {
	if !strings.HasPrefix(sym, binsecModulePrefix+"/") {
		return "", "", fmt.Errorf("invalid symbol %q (must start with %s/)", sym, binsecModulePrefix)
	}
	dot := strings.LastIndexByte(sym, '.')
	slash := strings.LastIndexByte(sym, '/')
	if dot <= slash || !token.IsIdentifier(sym[dot+1:]) {
		return "", "", fmt.Errorf("invalid symbol %q (missing package.func separator)", sym)
	}
	return sym[:dot], sym[dot+1:], nil
}

func validateBinsecArgSpec(targetMode, argSpec string) error {
	tokens := strings.Split(argSpec, ",")
	if len(tokens) == 0 || len(tokens) > maxBinsecArgs {
		return fmt.Errorf("arg_spec %q must have 1..%d entries", argSpec, maxBinsecArgs)
	}
	validate := validatePtrArgSpec
	if targetMode == "scalar" {
		validate = validateScalarArgSpec
	}
	if err := validate(tokens, argSpec); err != nil {
		return err
	}
	if !slices.ContainsFunc(tokens, binsecSecretArg) {
		return fmt.Errorf("arg_spec %q must have at least one secret argument", argSpec)
	}
	return nil
}

func binsecSecretArg(arg string) bool {
	return arg == "S" || strings.HasPrefix(arg, "S:")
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
		if !ok || (kind != "S" && kind != "P") {
			return fmt.Errorf("invalid pointer arg_spec token %q in %q", tok, argSpec)
		}
		n, err := strconv.Atoi(sizeStr)
		if err != nil || n < 1 || n > maxBinsecPtrBytes || sizeStr[0] < '1' {
			return fmt.Errorf("invalid pointer arg_spec size %q in %q", tok, argSpec)
		}
	}
	return nil
}

type binsecScanner struct {
	fset      *token.FileSet
	cleanRoot string
}

func scanBinsecHarnesses(ctx context.Context, cleanRoot string) ([]binsecHarnessDecl, error) {
	sc := &binsecScanner{
		fset:      token.NewFileSet(),
		cleanRoot: cleanRoot,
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
		if d.Type()&fs.ModeSymlink != 0 {
			return fmt.Errorf("ctaudit binsec-harness: unexpected symbolic link %s", path)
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
	return sc.buildDecls(relFile, harnessFns), nil
}

func (sc *binsecScanner) buildDecls(relFile string, harnessFns []*ast.FuncDecl) []binsecHarnessDecl {
	pkgRel, impPath := relDirToPkgAndImport(path.Dir(relFile))
	out := make([]binsecHarnessDecl, 0, len(harnessFns))
	for _, fn := range harnessFns {
		out = append(out, binsecHarnessDecl{
			pkg:         pkgRel,
			symbol:      impPath + "." + fn.Name.Name,
			relFile:     relFile,
			line:        sc.fset.Position(fn.Pos()).Line,
			stmtCount:   countBodyStmts(fn.Body),
			hasNoInline: hasGoNoInlineDirective(fn.Doc),
		})
	}
	return out
}

func relDirToPkgAndImport(relSlash string) (pkgRel, impPath string) {
	if relSlash == "." || relSlash == "" {
		return ".", binsecModulePrefix
	}
	return "./" + relSlash, binsecModulePrefix + "/" + relSlash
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
	}
	return nil
}

func checkBinsecManifestParity(entries []binsecManifestEntry, decls []binsecHarnessDecl) error {
	declBySym := make(map[string]binsecHarnessDecl, len(decls))
	for _, d := range decls {
		declBySym[d.symbol] = d
	}
	manifestBinsec, err := indexManifestBinsec(entries, declBySym)
	if err != nil {
		return err
	}
	return checkUnregisteredHarnesses(decls, manifestBinsec)
}

type binsecManifestKey struct {
	buildMode string
	symbol    string
}

func indexManifestBinsec(entries []binsecManifestEntry, declBySym map[string]binsecHarnessDecl) (map[binsecManifestKey]binsecManifestEntry, error) {
	manifestBinsec := make(map[binsecManifestKey]binsecManifestEntry)
	for _, e := range entries {
		impPath, funcName, err := splitBinsecSymbol(e.symbol)
		if err != nil {
			return nil, err
		}
		if !strings.HasPrefix(funcName, "binsec") {
			continue
		}
		if err := checkManifestBinsecEntry(e, impPath, declBySym); err != nil {
			return nil, err
		}
		key := binsecManifestKey{buildMode: e.buildMode, symbol: e.symbol}
		if prev, dup := manifestBinsec[key]; dup {
			return nil, fmt.Errorf("ctaudit binsec-harness: duplicate entry for harness (%s, %s) in %s:%d and %s:%d", e.buildMode, e.symbol, prev.shard, prev.line, e.shard, e.line)
		}
		manifestBinsec[key] = e
	}
	return manifestBinsec, nil
}

func hasRegisteredBinsecHarness(manifestBinsec map[binsecManifestKey]binsecManifestEntry, symbol string) bool {
	if _, ok := manifestBinsec[binsecManifestKey{buildMode: "purego", symbol: symbol}]; ok {
		return true
	}
	_, ok := manifestBinsec[binsecManifestKey{buildMode: "default", symbol: symbol}]
	return ok
}

func checkUnregisteredHarnesses(decls []binsecHarnessDecl, manifestBinsec map[binsecManifestKey]binsecManifestEntry) error {
	var unregistered []string
	for _, d := range decls {
		if !hasRegisteredBinsecHarness(manifestBinsec, d.symbol) {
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
	return nil
}
