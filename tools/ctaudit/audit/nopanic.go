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
	"strings"
)

type noPanicTarget struct {
	goos   string
	goarch string
	tags   string
}

func (t noPanicTarget) env() []string {
	return append(os.Environ(), "GOOS="+t.goos, "GOARCH="+t.goarch, "CGO_ENABLED=0")
}

// CheckNoPanic verifies that public library packages contain zero caller-reachable panic(...)
// calls across linux/amd64, linux/arm64, windows/amd64, darwin/arm64, purego, and pqckat builds,
// scanning both functions and package-level var initializers.
// Allows only annotated crypto.Encapsulator.Encapsulate() methods
// (// nopanic:allow-stdlib-encapsulator), annotated cipher.AEAD.Seal() methods
// (// nopanic:allow-stdlib-aead-seal), and unexported sign/mldsa/pack.go BCE guards
// (// nopanic:allow-internal-bce).
func CheckNoPanic(ctx context.Context, modDir string, pkgPatterns []string) error {
	pubPatterns := filterPublicPatterns(pkgPatterns)
	if len(pubPatterns) == 0 {
		return nil
	}
	targets := []noPanicTarget{
		{goos: "linux", goarch: "amd64"},
		{goos: "linux", goarch: "arm64"},
		{goos: "windows", goarch: "amd64"},
		{goos: "darwin", goarch: "arm64"},
		{goos: "linux", goarch: "amd64", tags: "purego"},
		{goos: "linux", goarch: "amd64", tags: "pqckat"},
	}
	scanned := make(map[string]bool)
	var violations []string
	for _, tgt := range targets {
		out, err := listNoPanicTarget(ctx, modDir, pubPatterns, tgt)
		if err != nil {
			return err
		}
		vs, err := scanNoPanicListOutput(out, scanned)
		if err != nil {
			return err
		}
		violations = append(violations, vs...)
	}
	if len(violations) > 0 {
		return fmt.Errorf("nopanic violations (%d):\n%s", len(violations), strings.Join(violations, "\n"))
	}
	return nil
}

func filterPublicPatterns(pkgPatterns []string) []string {
	var pub []string
	for _, p := range pkgPatterns {
		if !isInternalOrToolPattern(p) {
			pub = append(pub, p)
		}
	}
	return pub
}

func listNoPanicTarget(ctx context.Context, modDir string, pubPatterns []string, tgt noPanicTarget) (string, error) {
	args := []string{"list"}
	if tgt.tags != "" {
		args = append(args, "-tags="+tgt.tags)
	}
	args = append(args, "-f", `{{.ImportPath}}|{{.Dir}}|{{join .GoFiles ","}}`)
	args = append(args, pubPatterns...)
	cmd := exec.CommandContext(ctx, "go", args...)
	cmd.Dir = modDir
	cmd.Env = tgt.env()
	out, err := cmd.CombinedOutput()
	if err != nil {
		return "", fmt.Errorf("nopanic go list (%s/%s %s) in %s: %w\n%s", tgt.goos, tgt.goarch, tgt.tags, modDir, err, string(out))
	}
	return string(out), nil
}

func scanNoPanicListOutput(out string, scanned map[string]bool) ([]string, error) {
	var violations []string
	for line := range strings.SplitSeq(strings.TrimSpace(out), "\n") {
		parts := strings.Split(line, "|")
		if len(parts) != 3 || parts[2] == "" {
			continue
		}
		importPath, dir, filesCSV := parts[0], parts[1], parts[2]
		if strings.Contains(importPath, "/internal/") || strings.HasSuffix(importPath, "/internal") {
			continue
		}
		vs, err := scanNoPanicPkgFiles(importPath, dir, filesCSV, scanned)
		if err != nil {
			return nil, err
		}
		violations = append(violations, vs...)
	}
	return violations, nil
}

func scanNoPanicPkgFiles(importPath, dir, filesCSV string, scanned map[string]bool) ([]string, error) {
	var violations []string
	for fn := range strings.SplitSeq(filesCSV, ",") {
		if fn == "" || strings.HasSuffix(fn, "_test.go") {
			continue
		}
		fullPath := filepath.Join(dir, fn)
		if scanned[fullPath] {
			continue
		}
		scanned[fullPath] = true
		vs, err := scanFileNoPanic(importPath, fullPath)
		if err != nil {
			return nil, err
		}
		violations = append(violations, vs...)
	}
	return violations, nil
}

func isInternalOrToolPattern(p string) bool {
	return strings.Contains(p, "/internal/") || strings.HasSuffix(p, "/internal") ||
		strings.HasPrefix(p, "./internal") || strings.HasPrefix(p, "./tools") ||
		strings.HasPrefix(p, "./test") || strings.HasPrefix(p, "./verify")
}

func scanFileNoPanic(importPath, filePath string) ([]string, error) {
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, filePath, nil, parser.ParseComments)
	if err != nil {
		return nil, fmt.Errorf("nopanic parse %s: %w", filePath, err)
	}
	ctx := noPanicFileCtx{
		fset:       fset,
		cmap:       ast.NewCommentMap(fset, f, f.Comments),
		importPath: importPath,
		baseName:   filepath.Base(filePath),
	}
	var violations []string
	for _, decl := range f.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			violations = append(violations, ctx.scanFuncDecl(d)...)
		case *ast.GenDecl:
			if d.Tok == token.VAR {
				violations = append(violations, ctx.scanVarDecl(d)...)
			}
		}
	}
	return violations, nil
}

type noPanicFileCtx struct {
	fset       *token.FileSet
	cmap       ast.CommentMap
	importPath string
	baseName   string
}

func (c noPanicFileCtx) scanFuncDecl(d *ast.FuncDecl) []string {
	if d.Body == nil {
		return nil
	}
	allowedEncap := isAllowedStdlibEncapsulate(d)
	allowedAEADSeal := isAllowedStdlibAEADSeal(d)
	inMLDSAPack := isMLDSAPackUnexported(c.importPath, c.baseName, d)
	allowedPackBCE := inMLDSAPack && d.Doc != nil && strings.Contains(d.Doc.Text(), "nopanic:allow-internal-bce")
	var violations []string
	ast.Inspect(d.Body, func(n ast.Node) bool {
		call := panicCallExpr(n)
		if call == nil {
			return true
		}
		if allowedEncap || allowedAEADSeal || allowedPackBCE || (inMLDSAPack && hasAllowComment(c.cmap, call)) {
			return true
		}
		pos := c.fset.Position(call.Pos())
		violations = append(violations, fmt.Sprintf("%s:%d: forbidden panic() in public package %s (%s)", pos.Filename, pos.Line, c.importPath, d.Name.Name))
		return true
	})
	return violations
}

func (c noPanicFileCtx) scanVarDecl(d *ast.GenDecl) []string {
	var violations []string
	ast.Inspect(d, func(n ast.Node) bool {
		call := panicCallExpr(n)
		if call == nil {
			return true
		}
		pos := c.fset.Position(call.Pos())
		violations = append(violations, fmt.Sprintf("%s:%d: forbidden panic() in package var initializer of %s", pos.Filename, pos.Line, c.importPath))
		return true
	})
	return violations
}

func panicCallExpr(n ast.Node) *ast.CallExpr {
	call, ok := n.(*ast.CallExpr)
	if !ok {
		return nil
	}
	ident, ok := call.Fun.(*ast.Ident)
	if !ok || ident.Name != "panic" {
		return nil
	}
	return call
}

func isAllowedStdlibEncapsulate(fn *ast.FuncDecl) bool {
	if fn.Name == nil || fn.Name.Name != "Encapsulate" || !hasPtrReceiver(fn.Recv) {
		return false
	}
	if !hasEncapsulateSignature(fn.Type) {
		return false
	}
	return fn.Doc != nil && strings.Contains(fn.Doc.Text(), "nopanic:allow-stdlib-encapsulator")
}

func isAllowedStdlibAEADSeal(fn *ast.FuncDecl) bool {
	if fn.Name == nil || fn.Name.Name != "Seal" || !hasPtrReceiver(fn.Recv) {
		return false
	}
	if !hasAEADSealSignature(fn.Type) {
		return false
	}
	return fn.Doc != nil && strings.Contains(fn.Doc.Text(), "nopanic:allow-stdlib-aead-seal")
}

func hasAEADSealSignature(ft *ast.FuncType) bool {
	if ft.Params == nil || ft.Params.NumFields() != 4 {
		return false
	}
	for _, field := range ft.Params.List {
		if !isByteSliceType(field.Type) {
			return false
		}
	}
	if ft.Results == nil || ft.Results.NumFields() != 1 || len(ft.Results.List) != 1 {
		return false
	}
	return isByteSliceType(ft.Results.List[0].Type)
}

func isByteSliceType(expr ast.Expr) bool {
	arr, ok := expr.(*ast.ArrayType)
	if !ok || arr.Len != nil {
		return false
	}
	id, ok := arr.Elt.(*ast.Ident)
	return ok && id.Name == "byte"
}

func hasPtrReceiver(recv *ast.FieldList) bool {
	if recv == nil || len(recv.List) != 1 {
		return false
	}
	_, ok := recv.List[0].Type.(*ast.StarExpr)
	return ok
}

func hasEncapsulateSignature(ft *ast.FuncType) bool {
	if ft.Params != nil && len(ft.Params.List) != 0 {
		return false
	}
	return ft.Results != nil && ft.Results.NumFields() == 2
}

func isMLDSAPackUnexported(importPath, baseName string, fn *ast.FuncDecl) bool {
	if !strings.HasSuffix(importPath, "/sign/mldsa") || baseName != "pack.go" {
		return false
	}
	return fn.Name != nil && !fn.Name.IsExported()
}

func hasAllowComment(cmap ast.CommentMap, call *ast.CallExpr) bool {
	for _, cg := range cmap[call] {
		if strings.Contains(cg.Text(), "nopanic:allow-internal-bce") {
			return true
		}
	}
	return false
}
