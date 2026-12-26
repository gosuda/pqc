package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os/exec"
	"path/filepath"
	"strings"
)

// CheckNoPanic verifies that public library packages contain zero caller-reachable panic(...)
// calls, allowing only annotated crypto.Encapsulator.Encapsulate() methods
// (// nopanic:allow-stdlib-encapsulator) and unexported sign/mldsa/pack.go BCE guards
// (// nopanic:allow-internal-bce).
func CheckNoPanic(ctx context.Context, modDir string, pkgPatterns []string) error {
	var pubPatterns []string
	for _, p := range pkgPatterns {
		if isInternalOrToolPattern(p) {
			continue
		}
		pubPatterns = append(pubPatterns, p)
	}
	if len(pubPatterns) == 0 {
		return nil
	}
	args := append([]string{"list", "-f", `{{.ImportPath}}|{{.Dir}}|{{join .GoFiles ","}}`}, pubPatterns...)
	cmd := exec.CommandContext(ctx, "go", args...) //nolint:gosec // fixed internal go list args
	cmd.Dir = modDir
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("nopanic go list in %s: %w\n%s", modDir, err, string(out))
	}
	var violations []string
	for line := range strings.SplitSeq(strings.TrimSpace(string(out)), "\n") {
		parts := strings.Split(line, "|")
		if len(parts) != 3 || parts[2] == "" {
			continue
		}
		importPath, dir, filesCSV := parts[0], parts[1], parts[2]
		if strings.Contains(importPath, "/internal/") || strings.HasSuffix(importPath, "/internal") {
			continue
		}
		for fn := range strings.SplitSeq(filesCSV, ",") {
			if fn == "" || strings.HasSuffix(fn, "_test.go") {
				continue
			}
			vs, err := scanFileNoPanic(importPath, filepath.Join(dir, fn))
			if err != nil {
				return err
			}
			violations = append(violations, vs...)
		}
	}
	if len(violations) > 0 {
		return fmt.Errorf("nopanic violations (%d):\n%s", len(violations), strings.Join(violations, "\n"))
	}
	return nil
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
	cmap := ast.NewCommentMap(fset, f, f.Comments)
	var violations []string
	for _, decl := range f.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Body == nil {
			continue
		}
		allowedEncap := isAllowedStdlibEncapsulate(fn)
		allowedPackBCE := isAllowedMLDSAPackBCE(importPath, filepath.Base(filePath), fn)
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			call, ok := n.(*ast.CallExpr)
			if !ok {
				return true
			}
			ident, ok := call.Fun.(*ast.Ident)
			if !ok || ident.Name != "panic" {
				return true
			}
			if allowedEncap || allowedPackBCE || hasAllowComment(cmap, call, importPath, filepath.Base(filePath), fn) {
				return true
			}
			pos := fset.Position(call.Pos())
			violations = append(violations, fmt.Sprintf("%s:%d: forbidden panic() in public package %s (%s)", pos.Filename, pos.Line, importPath, fn.Name.Name))
			return true
		})
	}
	return violations, nil
}

func isAllowedStdlibEncapsulate(fn *ast.FuncDecl) bool {
	if fn.Name == nil || fn.Name.Name != "Encapsulate" || fn.Recv == nil || len(fn.Recv.List) != 1 {
		return false
	}
	if _, ok := fn.Recv.List[0].Type.(*ast.StarExpr); !ok {
		return false
	}
	if fn.Type.Params != nil && len(fn.Type.Params.List) != 0 {
		return false
	}
	if fn.Type.Results == nil || fn.Type.Results.NumFields() != 2 {
		return false
	}
	return fn.Doc != nil && strings.Contains(fn.Doc.Text(), "nopanic:allow-stdlib-encapsulator")
}

func isAllowedMLDSAPackBCE(importPath, baseName string, fn *ast.FuncDecl) bool {
	if !strings.HasSuffix(importPath, "/sign/mldsa") || baseName != "pack.go" {
		return false
	}
	if fn.Name == nil || fn.Name.IsExported() {
		return false
	}
	return fn.Doc != nil && strings.Contains(fn.Doc.Text(), "nopanic:allow-internal-bce")
}

func hasAllowComment(cmap ast.CommentMap, call *ast.CallExpr, importPath, baseName string, fn *ast.FuncDecl) bool {
	if !strings.HasSuffix(importPath, "/sign/mldsa") || baseName != "pack.go" || fn.Name == nil || fn.Name.IsExported() {
		return false
	}
	for _, cg := range cmap[call] {
		if strings.Contains(cg.Text(), "nopanic:allow-internal-bce") {
			return true
		}
	}
	return false
}
