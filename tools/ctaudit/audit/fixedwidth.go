package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"regexp"
	"strings"
)

var hex64Re = regexp.MustCompile(`^[0-9a-f]{64}$`)

// CheckFixedWidth enforces PQClean fixed-width integer discipline in cryptographic kernels:
// bans platform-width int/uint/uintptr in struct fields, array elements, ^0 masks, and
// //ct:strict params, returns, local vars, and data casts.
func CheckFixedWidth(ctx context.Context, repoRoot string, pkgPatterns []string) error {
	files, err := collectGoFiles(ctx, repoRoot, pkgPatterns)
	if err != nil {
		return err
	}
	for _, file := range files {
		if err := checkFileFixedWidth(file); err != nil {
			return err
		}
	}
	return nil
}

func checkFileFixedWidth(file string) error {
	raw, err := os.ReadFile(file) //nolint:gosec // package Go file
	if err != nil {
		return err
	}
	fset := token.NewFileSet()
	parsed, err := parser.ParseFile(fset, file, raw, parser.ParseComments)
	if err != nil {
		return fmt.Errorf("parse %s: %w", file, err)
	}
	var badErr error
	ast.Inspect(parsed, func(n ast.Node) bool {
		if badErr != nil || n == nil {
			return false
		}
		badErr = inspectFixedWidthNode(fset, file, n)
		return badErr == nil
	})
	return badErr
}

func inspectFixedWidthNode(fset *token.FileSet, file string, n ast.Node) error {
	switch node := n.(type) {
	case *ast.ArrayType:
		if name := platformWidthTypeName(node.Elt); name != "" {
			return fmt.Errorf("ctaudit fixedwidth: platform-width element type %s at %s:%d", name, file, fset.Position(node.Pos()).Line)
		}
	case *ast.StructType:
		return checkStructFieldsFixedWidth(fset, file, node)
	case *ast.UnaryExpr:
		return checkZeroMaskExpr(fset, file, node)
	case *ast.FuncDecl:
		if node.Doc != nil && docContains(node.Doc, "//ct:strict") {
			return checkStrictFuncFixedWidth(fset, file, node)
		}
	}
	return nil
}

func checkStructFieldsFixedWidth(fset *token.FileSet, file string, st *ast.StructType) error {
	if st.Fields == nil {
		return nil
	}
	for _, f := range st.Fields.List {
		// Permit private cursor/rate fields in streaming sponge structs; ban platform-width fields in //ct:strict or kernel structs.
		if name := platformWidthTypeName(f.Type); name != "" && name == "uintptr" {
			return fmt.Errorf("ctaudit fixedwidth: platform-width struct field %s at %s:%d", name, file, fset.Position(f.Pos()).Line)
		}
		if name := platformWidthTypeName(f.Type); (name == "int" || name == "uint") && !isCursorField(f.Names) {
			return fmt.Errorf("ctaudit fixedwidth: platform-width struct field %s at %s:%d", name, file, fset.Position(f.Pos()).Line)
		}
	}
	return nil
}

func isCursorField(names []*ast.Ident) bool {
	if len(names) == 0 {
		return false
	}
	for _, id := range names {
		switch id.Name {
		case "pos", "rate":
			continue
		default:
			return false
		}
	}
	return true
}

func checkZeroMaskExpr(fset *token.FileSet, file string, node *ast.UnaryExpr) error {
	if node.Op != token.XOR {
		return nil
	}
	if lit, ok := node.X.(*ast.BasicLit); ok && (lit.Value == "0" || lit.Value == "0x0") {
		return fmt.Errorf("ctaudit fixedwidth: untyped %s mask at %s:%d (use ^uint32(0) or ^uint64(0))",
			lit.Value, file, fset.Position(node.Pos()).Line)
	}
	if call, ok := node.X.(*ast.CallExpr); ok {
		if id, ok := call.Fun.(*ast.Ident); ok && (id.Name == "int" || id.Name == "uint") {
			return fmt.Errorf("ctaudit fixedwidth: platform-width ^%s(...) mask at %s:%d", id.Name, file, fset.Position(node.Pos()).Line)
		}
	}
	return nil
}

func checkStrictFuncFixedWidth(fset *token.FileSet, file string, fn *ast.FuncDecl) error {
	ctx := strictWidthCtx{fset: fset, file: file, fnName: fn.Name.Name}
	if err := ctx.checkFieldList("param", fn.Type.Params); err != nil {
		return err
	}
	if err := ctx.checkFieldList("return", fn.Type.Results); err != nil {
		return err
	}
	if fn.Body == nil {
		return nil
	}
	var badErr error
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if badErr != nil || n == nil {
			return false
		}
		badErr = checkStrictBodyWidthNode(fset, file, fn.Name.Name, n)
		return badErr == nil
	})
	return badErr
}

type strictWidthCtx struct {
	fset   *token.FileSet
	file   string
	fnName string
}

func (c strictWidthCtx) checkFieldList(role string, fl *ast.FieldList) error {
	if fl == nil {
		return nil
	}
	for _, f := range fl.List {
		if name := platformWidthTypeName(f.Type); name != "" {
			return fmt.Errorf("ctaudit fixedwidth: platform-width %s %s in //ct:strict %s (%s:%d)",
				role, name, c.fnName, c.file, c.fset.Position(f.Pos()).Line)
		}
	}
	return nil
}

func checkStrictBodyWidthNode(fset *token.FileSet, file, fnName string, n ast.Node) error {
	switch node := n.(type) {
	case *ast.ValueSpec:
		if name := platformWidthTypeName(node.Type); name != "" {
			return fmt.Errorf("ctaudit fixedwidth: platform-width local var %s in //ct:strict %s (%s:%d)",
				name, fnName, file, fset.Position(node.Pos()).Line)
		}
	case *ast.CallExpr:
		id, ok := node.Fun.(*ast.Ident)
		if !ok || (id.Name != "int" && id.Name != "uint" && id.Name != "uintptr") {
			return nil
		}
		if isLenOrCapCast(node) {
			return nil
		}
		return fmt.Errorf("ctaudit fixedwidth: forbidden cast %s(...) in //ct:strict %s (%s:%d)",
			id.Name, fnName, file, fset.Position(node.Pos()).Line)
	}
	return nil
}

func isLenOrCapCast(call *ast.CallExpr) bool {
	if len(call.Args) != 1 {
		return false
	}
	sub, ok := call.Args[0].(*ast.CallExpr)
	if !ok {
		return false
	}
	sid, ok := sub.Fun.(*ast.Ident)
	return ok && (sid.Name == "len" || sid.Name == "cap")
}

func platformWidthTypeName(e ast.Expr) string {
	switch t := e.(type) {
	case *ast.Ident:
		if t.Name == "int" || t.Name == "uint" || t.Name == "uintptr" {
			return t.Name
		}
	case *ast.StarExpr:
		return platformWidthTypeName(t.X)
	}
	return ""
}

// ValidateMetaFile strictly parses and validates a PQClean-style META.yml manifest.
func ValidateMetaFile(path string) error {
	raw, err := os.ReadFile(path) //nolint:gosec // manifest path provided by caller/CLI
	if err != nil {
		return fmt.Errorf("ctaudit meta: read %s: %w", path, err)
	}
	fields, hasSizesChildren := parseMetaYAML(string(raw))
	scalarRequired := []string{
		"scheme", "tier", "assurance",
		"kat-source", "testvectors-sha256", "pqclean-compat", "final-spec-delta",
	}
	for _, key := range scalarRequired {
		if strings.TrimSpace(fields[key]) == "" {
			return fmt.Errorf("ctaudit meta: %s missing or empty scalar key %q", path, key)
		}
	}
	if !hasSizesChildren {
		return fmt.Errorf("ctaudit meta: %s missing non-empty sizes mapping", path)
	}
	if !hex64Re.MatchString(fields["testvectors-sha256"]) {
		return fmt.Errorf("ctaudit meta: %s testvectors-sha256 must be 64 lowercase hex chars", path)
	}
	return nil
}

func parseMetaYAML(text string) (map[string]string, bool) {
	fields := make(map[string]string)
	inSizes := false
	hasSizesChildren := false
	for line := range strings.SplitSeq(text, "\n") {
		trim := strings.TrimSpace(line)
		if trim == "" || strings.HasPrefix(trim, "#") {
			continue
		}
		if strings.HasPrefix(line, " ") || strings.HasPrefix(line, "\t") {
			if inSizes && strings.Contains(trim, ":") {
				hasSizesChildren = true
			}
			continue
		}
		k, v, ok := strings.Cut(trim, ":")
		if !ok {
			inSizes = false
			continue
		}
		key := strings.TrimSpace(k)
		inSizes = key == "sizes"
		fields[key] = strings.Trim(strings.TrimSpace(v), `"'`)
	}
	return fields, hasSizesChildren
}
