package audit

import (
	"bufio"
	"context"
	"fmt"
	"go/ast"
	"go/build"
	"go/build/constraint"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"unicode"
)

const (
	runtimeSecretTag          = "goexperiment.runtimesecret"
	expectedSecretLinuxTag    = runtimeSecretTag + " && linux && (amd64 || arm64)"
	expectedSecretFallbackTag = "!(" + expectedSecretLinuxTag + ")"
	secretmemFallbackFile     = "secret_fallback.go"
	secretmemLinuxFile        = "secret_linux.go"
)

// CheckDIT locks the two internal/secretmem implementations to their build matrix and
// rejects runtime-secret build tags elsewhere. Each required package must have a
// secretmem.Do call with a non-stub callback in every zeroize build context, and
// critical entrypoints listed in ditRequiredEntrypoints must invoke secretmem.Do directly.
// The existing Gobra core and //ct:strict restrictions also apply. These are source
// checks, not proofs of callback reachability, data flow, or hardware DIT.
func CheckDIT(ctx context.Context, repoRoot string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	gobra, err := loadGobraManifest(repoRoot)
	if err != nil {
		return fmt.Errorf("ctaudit dit: %w", err)
	}
	modPath, err := readModulePathFromGoMod(repoRoot)
	if err != nil {
		return fmt.Errorf("ctaudit dit: %w", err)
	}
	secretmemDir := filepath.Join(repoRoot, "internal", "secretmem")
	if err := checkSecretmemImplementations(secretmemDir); err != nil {
		return fmt.Errorf("ctaudit dit: %w", err)
	}
	if err := checkRuntimeSecretTagLocations(ctx, filepath.Clean(repoRoot), secretmemDir); err != nil {
		return fmt.Errorf("ctaudit dit: %w", err)
	}
	secretmemImp := modPath + "/internal/secretmem"
	if err := checkDITRequiredPackages(ctx, repoRoot, secretmemImp); err != nil {
		return fmt.Errorf("ctaudit dit: %w", err)
	}
	if err := checkDITForbiddenLocations(ctx, repoRoot, secretmemImp, gobra); err != nil {
		return fmt.Errorf("ctaudit dit: %w", err)
	}
	return nil
}

func readModulePathFromGoMod(repoRoot string) (string, error) {
	raw, err := os.ReadFile(filepath.Join(repoRoot, "go.mod")) //nolint:gosec // repo root go.mod
	if err != nil {
		return "", fmt.Errorf("read go.mod: %w", err)
	}
	sc := bufio.NewScanner(strings.NewReader(string(raw)))
	for sc.Scan() {
		line := strings.TrimSpace(sc.Text())
		if rest, ok := strings.CutPrefix(line, "module "); ok {
			fields := strings.Fields(rest)
			if len(fields) > 0 {
				return strings.Trim(fields[0], `"`), nil
			}
		}
	}
	if err := sc.Err(); err != nil {
		return "", fmt.Errorf("scan go.mod: %w", err)
	}
	return "", fmt.Errorf("module directive missing in go.mod")
}

func checkSecretmemImplementations(dir string) error {
	if err := checkSecretmemImplementation(filepath.Join(dir, secretmemFallbackFile), false); err != nil {
		return err
	}
	if err := checkSecretmemImplementation(filepath.Join(dir, secretmemLinuxFile), true); err != nil {
		return err
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return fmt.Errorf("read %s: %w", dir, err)
	}
	for _, tc := range [...]struct{ os, arch, experimentFile string }{
		{"linux", "amd64", secretmemLinuxFile},
		{"linux", "arm64", secretmemLinuxFile},
		{"linux", "386", secretmemFallbackFile},
		{"darwin", "arm64", secretmemFallbackFile},
	} {
		tgt := auditTarget{goos: tc.os, goarch: tc.arch}
		if err := checkSecretmemSelection(dir, entries, tgt, secretmemFallbackFile); err != nil {
			return err
		}
		tgt.goexp = "runtimesecret"
		if err := checkSecretmemSelection(dir, entries, tgt, tc.experimentFile); err != nil {
			return err
		}
	}
	return nil
}

func checkSecretmemSelection(dir string, entries []fs.DirEntry, tgt auditTarget, want string) error {
	buildCtx := ditBuildContext(tgt)
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !(isNonTestGoFile(name) || strings.HasSuffix(name, ".s")) {
			continue
		}
		match, err := buildCtx.MatchFile(dir, name)
		if err != nil {
			return fmt.Errorf("MatchFile %s (%s): %w", filepath.Join(dir, name), tgt.label(), err)
		}
		if match != (name == want) {
			return fmt.Errorf("MatchFile %s (%s) = %t; only %s should match", filepath.Join(dir, name), tgt.label(), match, want)
		}
	}
	return nil
}

func ditBuildContext(tgt auditTarget) build.Context {
	ctx := build.Context{
		GOOS: tgt.effectiveGOOS(), GOARCH: tgt.goarch, Compiler: "gc",
		BuildTags: strings.Fields(tgt.tags), ReleaseTags: build.Default.ReleaseTags,
	}
	if tgt.goexp != "" {
		ctx.BuildTags = append(ctx.BuildTags, "goexperiment."+tgt.goexp)
	}
	return ctx
}

func checkSecretmemImplementation(filePath string, active bool) error {
	parsed, err := parseDITGoFile(token.NewFileSet(), filePath, parser.ParseComments|parser.SkipObjectResolution)
	if err != nil {
		return err
	}
	want := expectedSecretFallbackTag
	if active {
		want = expectedSecretLinuxTag
	}
	if err := checkSecretmemConstraint(filePath, parsed, want); err != nil {
		return err
	}
	if _, _, cgo := inspectImport(parsed, "C"); cgo {
		return fmt.Errorf("%s: secretmem implementation must not depend on cgo", filePath)
	}
	if err := checkSecretmemDo(filePath, parsed, active); err != nil {
		return err
	}
	if !isRuntimeSecretActiveFunc(findDITFunc(parsed, "RuntimeSecretActive"), active) {
		return fmt.Errorf("%s: RuntimeSecretActive must consist of a single return %t", filePath, active)
	}
	return nil
}

func checkSecretmemConstraint(filePath string, parsed *ast.File, want string) error {
	dirs, err := extractASTBuildDirectives(parsed)
	if err != nil {
		return fmt.Errorf("%s: %w", filePath, err)
	}
	if len(dirs) != 1 || !dirs[0].isGoBuild || dirs[0].attachedToPkg || dirs[0].expr.String() != want {
		return fmt.Errorf("%s: must have exactly the //go:build constraint %s, separated from the package clause", filePath, want)
	}
	return nil
}

func checkSecretmemDo(filePath string, parsed *ast.File, active bool) error {
	subtleAlias := findImportAlias(parsed, "crypto/subtle")
	if subtleAlias == "" {
		return fmt.Errorf("%s must import crypto/subtle", filePath)
	}
	fn := findDITFunc(parsed, "Do")
	if fn == nil {
		return fmt.Errorf("%s: missing func Do(fn func())", filePath)
	}
	paramName, ok := extractSingleFuncParam(fn)
	if !ok {
		return fmt.Errorf("%s: func Do must accept a single func() parameter and return nothing", filePath)
	}
	if !active {
		if !isDITCallWithParam(fn.Body.List, subtleAlias, paramName) {
			return fmt.Errorf("%s: Do must unconditionally invoke %s.WithDataIndependentTiming(%s) as its sole statement", filePath, subtleAlias, paramName)
		}
		return nil
	}
	secretAlias := findImportAlias(parsed, "runtime/secret")
	if secretAlias == "" {
		return fmt.Errorf("%s must import runtime/secret", filePath)
	}
	body, ok := secretDoBodyStmts(fn.Body.List, secretAlias)
	if !ok || !isDITCallWithParam(body, subtleAlias, paramName) {
		return fmt.Errorf("%s: Do must unconditionally wrap %s.WithDataIndependentTiming(%s) inside %s.Do, with one statement at each level", filePath, subtleAlias, paramName, secretAlias)
	}
	return nil
}

func parseDITGoFile(fset *token.FileSet, filePath string, mode parser.Mode) (*ast.File, error) {
	parsed, err := parser.ParseFile(fset, filePath, nil, mode)
	if err != nil {
		return nil, fmt.Errorf("parse %s: %w", filePath, err)
	}
	return parsed, nil
}

type astBuildDirective struct {
	expr          constraint.Expr
	text          string
	isGoBuild     bool
	attachedToPkg bool
}

func extractASTBuildDirectives(file *ast.File) ([]astBuildDirective, error) {
	var dirs []astBuildDirective
	for _, cg := range file.Comments {
		if cg.End() >= file.Package {
			continue
		}
		for _, comment := range cg.List {
			expr, err := parseBuildDirective(comment.Text)
			if err != nil {
				return nil, err
			}
			if expr != nil {
				dirs = append(dirs, astBuildDirective{
					expr: expr, text: comment.Text, isGoBuild: constraint.IsGoBuild(comment.Text), attachedToPkg: cg == file.Doc,
				})
			}
		}
	}
	return dirs, nil
}

func extractAsmBuildDirectives(raw string) ([]constraint.Expr, error) {
	header := strings.TrimPrefix(raw, "\uFEFF")
	var dirs []constraint.Expr
	for {
		header = strings.TrimLeftFunc(header, unicode.IsSpace)
		if strings.HasPrefix(header, "/*") {
			_, rest, ok := strings.Cut(header[2:], "*/")
			if !ok {
				return nil, fmt.Errorf("unterminated assembly header comment")
			}
			header = rest
			continue
		}
		if !strings.HasPrefix(header, "//") {
			return dirs, nil
		}
		line, rest, _ := strings.Cut(header, "\n")
		header = rest
		expr, err := parseBuildDirective(strings.TrimSuffix(line, "\r"))
		if err != nil {
			return nil, err
		}
		if expr != nil {
			dirs = append(dirs, expr)
		}
	}
}

func checkRuntimeSecretTagLocations(ctx context.Context, root, secretmemDir string) error {
	fallback := filepath.Join(secretmemDir, secretmemFallbackFile)
	linux := filepath.Join(secretmemDir, secretmemLinuxFile)
	return filepath.WalkDir(root, func(path string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if err := ctx.Err(); err != nil {
			return err
		}
		if entry.IsDir() {
			if entry.Name() == ".git" {
				return filepath.SkipDir
			}
			return nil
		}
		if path == fallback || path == linux {
			return nil
		}
		return checkRuntimeSecretSource(path, entry.Type())
	})
}

func checkRuntimeSecretSource(path string, mode fs.FileMode) error {
	ext := filepath.Ext(path)
	if ext != ".go" && ext != ".s" {
		return nil
	}
	if mode&fs.ModeSymlink != 0 {
		return fmt.Errorf("symbolic link %s", path)
	}
	if ext == ".go" {
		return checkRuntimeSecretGoFile(path)
	}
	return checkRuntimeSecretAsmFile(path)
}

func checkRuntimeSecretGoFile(path string) error {
	mode := parser.PackageClauseOnly | parser.ParseComments | parser.SkipObjectResolution
	file, err := parseDITGoFile(token.NewFileSet(), path, mode)
	if err != nil {
		return err
	}
	dirs, err := extractASTBuildDirectives(file)
	if err != nil {
		return fmt.Errorf("%s: %w", path, err)
	}
	for _, dir := range dirs {
		if constraintExprHasTag(dir.expr, runtimeSecretTag) {
			return fmt.Errorf("%s: forbidden build tag %s", path, runtimeSecretTag)
		}
	}
	return nil
}

func checkRuntimeSecretAsmFile(path string) error {
	raw, err := os.ReadFile(path) //nolint:gosec // audited repository assembly file
	if err != nil {
		return fmt.Errorf("read %s: %w", path, err)
	}
	dirs, err := extractAsmBuildDirectives(string(raw))
	if err != nil {
		return fmt.Errorf("%s: %w", path, err)
	}
	for _, expr := range dirs {
		if constraintExprHasTag(expr, runtimeSecretTag) {
			return fmt.Errorf("%s: forbidden build tag %s", path, runtimeSecretTag)
		}
	}
	return nil
}

func parseBuildDirective(line string) (constraint.Expr, error) {
	if !constraint.IsGoBuild(line) && !constraint.IsPlusBuild(line) {
		return nil, nil
	}
	expr, err := constraint.Parse(line)
	if err != nil {
		return nil, fmt.Errorf("invalid build directive %q: %w", line, err)
	}
	return expr, nil
}

func constraintExprHasTag(expr constraint.Expr, tag string) bool {
	switch e := expr.(type) {
	case *constraint.TagExpr:
		return e.Tag == tag
	case *constraint.NotExpr:
		return constraintExprHasTag(e.X, tag)
	case *constraint.AndExpr:
		return constraintExprHasTag(e.X, tag) || constraintExprHasTag(e.Y, tag)
	case *constraint.OrExpr:
		return constraintExprHasTag(e.X, tag) || constraintExprHasTag(e.Y, tag)
	default:
		return false
	}
}

func inspectImport(file *ast.File, targetPath string) (alias string, isDot, anyImport bool) {
	for _, imp := range file.Imports {
		pathVal, err := strconv.Unquote(imp.Path.Value)
		if err != nil || pathVal != targetPath {
			continue
		}
		anyImport = true
		if imp.Name == nil {
			if _, after, ok := strings.CutLast(pathVal, "/"); ok {
				return after, false, true
			}
			return pathVal, false, true
		}
		if imp.Name.Name == "." {
			return "", true, true
		}
		if imp.Name.Name != "_" {
			return imp.Name.Name, false, true
		}
	}
	return "", false, anyImport
}

func findImportAlias(file *ast.File, targetPath string) string {
	alias, _, _ := inspectImport(file, targetPath)
	return alias
}

func findDITFunc(file *ast.File, name string) *ast.FuncDecl {
	for _, decl := range file.Decls {
		if fn, ok := decl.(*ast.FuncDecl); ok && fn.Recv == nil && fn.Name.Name == name &&
			fn.Body != nil && fn.Type.TypeParams == nil {
			return fn
		}
	}
	return nil
}

func isRuntimeSecretActiveFunc(fn *ast.FuncDecl, active bool) bool {
	if fn == nil || len(fn.Type.Params.List) != 0 || !hasDITBoolResult(fn.Type.Results) || len(fn.Body.List) != 1 {
		return false
	}
	ret, ok := fn.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return false
	}
	value, ok := ret.Results[0].(*ast.Ident)
	return ok && value.Name == strconv.FormatBool(active)
}

func hasDITBoolResult(results *ast.FieldList) bool {
	if results == nil || len(results.List) != 1 {
		return false
	}
	result := results.List[0]
	typ, ok := result.Type.(*ast.Ident)
	return ok && typ.Name == "bool" && len(result.Names) == 0
}

func extractSingleFuncParam(fn *ast.FuncDecl) (string, bool) {
	if len(fn.Type.Params.List) != 1 || !emptyDITFields(fn.Type.Results) {
		return "", false
	}
	field := fn.Type.Params.List[0]
	if len(field.Names) != 1 {
		return "", false
	}
	ft, ok := field.Type.(*ast.FuncType)
	if !ok || !emptyDITFields(ft.Params) || !emptyDITFields(ft.Results) {
		return "", false
	}
	return field.Names[0].Name, true
}

func emptyDITFields(fields *ast.FieldList) bool {
	return fields == nil || len(fields.List) == 0
}

func isDITCallWithParam(stmts []ast.Stmt, subtleAlias, paramName string) bool {
	if len(stmts) != 1 {
		return false
	}
	call, ok := exprStmtCall(stmts[0])
	if !ok || !isIdentSelectorCall(call, subtleAlias, "WithDataIndependentTiming") || len(call.Args) != 1 {
		return false
	}
	id, ok := call.Args[0].(*ast.Ident)
	return ok && id.Name == paramName
}

func secretDoBodyStmts(stmts []ast.Stmt, secretAlias string) ([]ast.Stmt, bool) {
	if len(stmts) != 1 {
		return nil, false
	}
	call, ok := exprStmtCall(stmts[0])
	if !ok || !isIdentSelectorCall(call, secretAlias, "Do") || len(call.Args) != 1 {
		return nil, false
	}
	lit, ok := call.Args[0].(*ast.FuncLit)
	if !ok || !emptyDITFields(lit.Type.Params) || !emptyDITFields(lit.Type.Results) {
		return nil, false
	}
	return lit.Body.List, true
}

func exprStmtCall(stmt ast.Stmt) (*ast.CallExpr, bool) {
	es, ok := stmt.(*ast.ExprStmt)
	if !ok {
		return nil, false
	}
	call, ok := es.X.(*ast.CallExpr)
	return call, ok
}

func isIdentSelectorCall(call *ast.CallExpr, pkgIdent, funcName string) bool {
	sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != funcName {
		return false
	}
	id, ok := ast.Unparen(sel.X).(*ast.Ident)
	return ok && id.Name == pkgIdent
}

func isNonTestGoFile(name string) bool {
	return strings.HasSuffix(name, ".go") && !strings.HasSuffix(name, "_test.go")
}

func countSecretmemDoCallsInFile(file *ast.File, alias string) int {
	count := 0
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Body == nil {
			continue
		}
		count += countSecretmemDoCallsInNode(fn.Body, alias)
	}
	return count
}

func countSecretmemDoCallsInNode(root ast.Node, alias string) int {
	count := 0
	ast.Inspect(root, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if ok && isIdentSelectorCall(call, alias, "Do") {
			count++
		}
		return true
	})
	return count
}

func isGobraCoreFile(filePath, base string, gobra *gobraIndex) bool {
	if gobra != nil && gobra.isGobraFile(filePath) {
		return true
	}
	if base == "statemachine_core.go" || base == "core_verified.go" {
		return true
	}
	return strings.HasSuffix(base, "_core_verified.go") || strings.HasPrefix(base, "core_verified_")
}

func checkDITForbiddenLocations(ctx context.Context, repoRoot, secretmemImp string, gobra *gobraIndex) error {
	absRoot, err := filepath.Abs(repoRoot)
	if err != nil {
		return fmt.Errorf("abs repoRoot: %w", err)
	}
	absRoot = filepath.Clean(absRoot)
	return filepath.WalkDir(absRoot, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if err := ctx.Err(); err != nil {
			return err
		}
		if d.Type()&fs.ModeSymlink != 0 {
			return fmt.Errorf("symbolic link %s", path)
		}
		if d.IsDir() {
			return shouldSkipDITDir(absRoot, path, d.Name())
		}
		if !isNonTestGoFile(d.Name()) {
			return nil
		}
		return auditFileNoForbiddenSecretmemDo(path, d.Name(), secretmemImp, gobra)
	})
}

func shouldSkipDITDir(cleanRoot, path, name string) error {
	if path == cleanRoot {
		return nil
	}
	if strings.HasPrefix(name, ".") {
		return filepath.SkipDir
	}
	if err := skipNonProdDir(cleanRoot, path, name); err != nil {
		return err
	}
	// Skip only a real nested module, not a symlink to another go.mod.
	goMod := filepath.Join(path, "go.mod")
	info, err := os.Lstat(goMod)
	if os.IsNotExist(err) {
		return nil
	}
	if err != nil {
		return err
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("%s is not a regular file (mode %s)", goMod, info.Mode())
	}
	return filepath.SkipDir
}

func auditFileNoForbiddenSecretmemDo(filePath, base, secretmemImp string, gobra *gobraIndex) error {
	fset := token.NewFileSet()
	raw, err := os.ReadFile(filePath) //nolint:gosec // audited repository Go file
	if err != nil {
		return fmt.Errorf("read %s: %w", filePath, err)
	}
	parsed, err := parser.ParseFile(fset, filePath, raw, parser.ParseComments)
	if err != nil {
		return fmt.Errorf("parse %s: %w", filePath, err)
	}
	alias, isDot, anyImport := inspectImport(parsed, secretmemImp)
	if isGobraCoreFile(filePath, base, gobra) {
		if isDot {
			return fmt.Errorf("forbidden dot-import of %s in Gobra core file %s", secretmemImp, filePath)
		}
		if anyImport || countSecretmemDoCallsInFile(parsed, "secretmem") > 0 {
			return fmt.Errorf("forbidden secretmem usage in Gobra core file %s", filePath)
		}
	}
	if isDot && fileHasStrictFunc(parsed) {
		return fmt.Errorf("forbidden dot-import of %s in //ct:strict file %s", secretmemImp, filePath)
	}
	return checkNoSecretmemDoInStrictFuncs(fset, filePath, parsed, alias)
}

func fileHasStrictFunc(parsed *ast.File) bool {
	for _, decl := range parsed.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if ok && fn.Doc != nil && hasStrictDirective(fn.Doc) {
			return true
		}
	}
	return false
}

func checkNoSecretmemDoInStrictFuncs(fset *token.FileSet, filePath string, parsed *ast.File, alias string) error {
	for _, decl := range parsed.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Body == nil || fn.Doc == nil || !hasStrictDirective(fn.Doc) {
			continue
		}
		if (alias != "" && countSecretmemDoCallsInNode(fn.Body, alias) > 0) ||
			countSecretmemDoCallsInNode(fn.Body, "secretmem") > 0 {
			ln := fset.Position(fn.Pos()).Line
			return fmt.Errorf("forbidden secretmem.Do call inside //ct:strict function %s (%s:%d)", fn.Name.Name, filePath, ln)
		}
	}
	return nil
}
