package audit

import (
	"bufio"
	"context"
	"fmt"
	"go/ast"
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
	expectedSecretFallbackTag = "!(goexperiment.runtimesecret && linux && (amd64 || arm64))"
	expectedSecretLinuxTag    = "goexperiment.runtimesecret && linux && (amd64 || arm64)"
)

var ditRequiredPkgs = []string{
	"curve/x448",
	"curve/ed448",
	"curve/decaf448",
	"aead/aegis256",
	"aead/aesgcmsiv",
	"aead/xaes256gcm",
	"internal/ctxaead",
	"internal/boxaead",
	"internal/cascade",
	"kem/mlkem",
	"kem/sntrup",
	"kem/hqc",
	"kem/frodo",
	"kem/mceliece",
	"kem/hybrid/xwing",
	"kem/hybrid/mlkemecdh",
	"kem/hybrid/openssh",
	"sign/mldsa",
	"sign/slhdsa",
	"sign/hybrid/mldsaed25519",
	"sign/hybrid/mldsaed448",
	"sign/stateful/lms",
	"sign/stateful/xmss",
	"hpke",
	"cascade",
	"cascade/cookie",
	"sign/exp/fndsa",
	"sign/exp/faest",
	"sign/exp/mayo",
	"sign/exp/uov",
	"sign/exp/sdith",
}

// CheckDIT enforces standardized hardware data-independent timing (DIT) and runtime/secret usage:
//  1. internal/secretmem/secret_fallback.go and secret_linux.go unconditionally invoke
//     subtle.WithDataIndependentTiming, and secret_linux.go wraps it inside secret.Do
//     under //go:build goexperiment.runtimesecret && linux && (amd64 || arm64).
//  2. Every cleanroom secret-key compute package in the root module invokes secretmem.Do
//     in non-test code.
//  3. No secretmem usage or dot-import appears inside Gobra verified core files (from
//     verify/gobra/manifest.json or core filename patterns) or //ct:strict leaf functions.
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
	if err := checkSecretmemFallback(filepath.Join(repoRoot, "internal", "secretmem", "secret_fallback.go")); err != nil {
		return fmt.Errorf("ctaudit dit: %w", err)
	}
	if err := checkSecretmemLinux(filepath.Join(repoRoot, "internal", "secretmem", "secret_linux.go")); err != nil {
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

func checkSecretmemFallback(filePath string) error {
	parsed, raw, err := parseGoFileRaw(filePath)
	if err != nil {
		return err
	}
	if err := verifyGoBuildConstraint(filePath, raw, expectedSecretFallbackTag); err != nil {
		return err
	}
	subtleAlias := findImportAlias(parsed, "crypto/subtle")
	if subtleAlias == "" {
		return fmt.Errorf("%s must import crypto/subtle", filePath)
	}
	fn, paramName, err := findSecretmemDoFunc(filePath, parsed)
	if err != nil {
		return err
	}
	if !stmtsUnconditionallyCallDIT(fn.Body.List, subtleAlias, paramName) {
		return fmt.Errorf("%s: Do must unconditionally invoke %s.WithDataIndependentTiming(%s)", filePath, subtleAlias, paramName)
	}
	return nil
}

func checkSecretmemLinux(filePath string) error {
	parsed, raw, err := parseGoFileRaw(filePath)
	if err != nil {
		return err
	}
	if err := verifyGoBuildConstraint(filePath, raw, expectedSecretLinuxTag); err != nil {
		return err
	}
	subtleAlias := findImportAlias(parsed, "crypto/subtle")
	if subtleAlias == "" {
		return fmt.Errorf("%s must import crypto/subtle", filePath)
	}
	secretAlias := findImportAlias(parsed, "runtime/secret")
	if secretAlias == "" {
		return fmt.Errorf("%s must import runtime/secret", filePath)
	}
	fn, paramName, err := findSecretmemDoFunc(filePath, parsed)
	if err != nil {
		return err
	}
	if !stmtsUnconditionallyWrapSecretDIT(fn.Body.List, secretAlias, subtleAlias, paramName) {
		return fmt.Errorf("%s: Do must unconditionally wrap %s.WithDataIndependentTiming(%s) inside %s.Do", filePath, subtleAlias, paramName, secretAlias)
	}
	return nil
}

func parseGoFileRaw(filePath string) (*ast.File, string, error) {
	raw, err := os.ReadFile(filePath) //nolint:gosec // audited repository Go file
	if err != nil {
		return nil, "", fmt.Errorf("read %s: %w", filePath, err)
	}
	fset := token.NewFileSet()
	parsed, err := parser.ParseFile(fset, filePath, raw, parser.ParseComments)
	if err != nil {
		return nil, "", fmt.Errorf("parse %s: %w", filePath, err)
	}
	return parsed, string(raw), nil
}

func verifyGoBuildConstraint(filePath, raw, wantExpr string) error {
	wantParsed, err := constraint.Parse("//go:build " + wantExpr)
	if err != nil {
		return err
	}
	for line := range strings.SplitSeq(raw, "\n") {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "package ") {
			break
		}
		if !constraint.IsGoBuild(trimmed) {
			continue
		}
		got, err := constraint.Parse(trimmed)
		if err != nil {
			return fmt.Errorf("%s: invalid //go:build directive %q: %w", filePath, trimmed, err)
		}
		if got.String() != wantParsed.String() {
			return fmt.Errorf("%s: //go:build constraint = %q, want %q", filePath, got.String(), wantParsed.String())
		}
		return nil
	}
	return fmt.Errorf("%s: missing //go:build %s directive", filePath, wantExpr)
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
			idx := strings.LastIndexByte(pathVal, '/')
			if idx >= 0 {
				return pathVal[idx+1:], false, true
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

func findSecretmemDoFunc(filePath string, file *ast.File) (*ast.FuncDecl, string, error) {
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Name.Name != "Do" || fn.Body == nil {
			continue
		}
		paramName, ok := extractSingleFuncParam(fn)
		if !ok {
			return nil, "", fmt.Errorf("%s: func Do must accept a single func() parameter", filePath)
		}
		return fn, paramName, nil
	}
	return nil, "", fmt.Errorf("%s: missing func Do(fn func())", filePath)
}

func extractSingleFuncParam(fn *ast.FuncDecl) (string, bool) {
	if fn.Type.Params == nil || len(fn.Type.Params.List) != 1 {
		return "", false
	}
	field := fn.Type.Params.List[0]
	if len(field.Names) != 1 {
		return "", false
	}
	ft, ok := field.Type.(*ast.FuncType)
	if !ok || (ft.Params != nil && len(ft.Params.List) != 0) || (ft.Results != nil && len(ft.Results.List) != 0) {
		return "", false
	}
	return field.Names[0].Name, true
}

func stmtsUnconditionallyCallDIT(stmts []ast.Stmt, subtleAlias, paramName string) bool {
	for _, stmt := range stmts {
		if stmtMayEarlyExit(stmt) || stmtReassignsIdent(stmt, paramName) {
			return false
		}
		if isDITCallWithParam(stmt, subtleAlias, paramName) {
			return true
		}
	}
	return false
}

func isDITCallWithParam(stmt ast.Stmt, subtleAlias, paramName string) bool {
	call, ok := exprStmtCall(stmt)
	if !ok || !isIdentSelectorCall(call, subtleAlias, "WithDataIndependentTiming") || len(call.Args) != 1 {
		return false
	}
	id, ok := call.Args[0].(*ast.Ident)
	return ok && id.Name == paramName
}

func stmtsUnconditionallyWrapSecretDIT(stmts []ast.Stmt, secretAlias, subtleAlias, paramName string) bool {
	for _, stmt := range stmts {
		if stmtMayEarlyExit(stmt) || stmtReassignsIdent(stmt, paramName) {
			return false
		}
		body, ok := secretDoBodyStmts(stmt, secretAlias)
		if ok && stmtsUnconditionallyCallDIT(body, subtleAlias, paramName) {
			return true
		}
	}
	return false
}

func secretDoBodyStmts(stmt ast.Stmt, secretAlias string) ([]ast.Stmt, bool) {
	call, ok := exprStmtCall(stmt)
	if !ok || !isIdentSelectorCall(call, secretAlias, "Do") || len(call.Args) != 1 {
		return nil, false
	}
	lit, ok := call.Args[0].(*ast.FuncLit)
	if !ok || lit.Body == nil {
		return nil, false
	}
	return lit.Body.List, true
}

func stmtMayEarlyExit(stmt ast.Stmt) bool {
	switch stmt.(type) {
	case *ast.ReturnStmt, *ast.IfStmt, *ast.SwitchStmt, *ast.TypeSwitchStmt,
		*ast.SelectStmt, *ast.BranchStmt, *ast.ForStmt, *ast.RangeStmt, *ast.BlockStmt:
		return true
	}
	return false
}

func stmtReassignsIdent(stmt ast.Stmt, identName string) bool {
	mutated := false
	ast.Inspect(stmt, func(n ast.Node) bool {
		if mutated || n == nil {
			return false
		}
		switch node := n.(type) {
		case *ast.AssignStmt:
			for _, lhs := range node.Lhs {
				if exprRefersIdent(lhs, identName) {
					mutated = true
					return false
				}
			}
		case *ast.UnaryExpr:
			if node.Op == token.AND && exprRefersIdent(node.X, identName) {
				mutated = true
				return false
			}
		}
		return true
	})
	return mutated
}

func exprRefersIdent(expr ast.Expr, identName string) bool {
	for {
		p, ok := expr.(*ast.ParenExpr)
		if !ok {
			break
		}
		expr = p.X
	}
	id, ok := expr.(*ast.Ident)
	return ok && id.Name == identName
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
	sel, ok := call.Fun.(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != funcName {
		return false
	}
	id, ok := sel.X.(*ast.Ident)
	return ok && id.Name == pkgIdent
}

func checkDITRequiredPackages(ctx context.Context, repoRoot, secretmemImp string) error {
	for _, relPkg := range ditRequiredPkgs {
		if err := ctx.Err(); err != nil {
			return err
		}
		pkgDir := filepath.Join(repoRoot, filepath.FromSlash(relPkg))
		calls, err := countPkgSecretmemDoCalls(pkgDir, secretmemImp)
		if err != nil {
			return fmt.Errorf("package %s: %w", relPkg, err)
		}
		if calls == 0 {
			return fmt.Errorf("required secret-key package %s has 0 non-test calls to secretmem.Do", relPkg)
		}
	}
	return nil
}

func countPkgSecretmemDoCalls(pkgDir, secretmemImp string) (int, error) {
	entries, err := os.ReadDir(pkgDir)
	if err != nil {
		return 0, fmt.Errorf("read directory: %w", err)
	}
	total := 0
	for _, ent := range entries {
		if ent.IsDir() || !isNonTestGoFile(ent.Name()) {
			continue
		}
		filePath := filepath.Join(pkgDir, ent.Name())
		parsed, _, err := parseGoFileRaw(filePath)
		if err != nil {
			return 0, err
		}
		alias := findImportAlias(parsed, secretmemImp)
		if alias == "" {
			continue
		}
		total += countSecretmemDoCallsInFile(parsed, alias)
	}
	return total, nil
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
