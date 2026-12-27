package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"
)

var (
	tier1PublicPkgs = []string{
		".",
		"./x448",
		"./ed448",
		"./kem/mlkem",
		"./kem/hybrid/xwing",
		"./kem/hybrid/mlkemecdh",
		"./sign/mldsa",
		"./sign/slhdsa",
		"./sign/hybrid/mldsaed25519",
		"./sign/hybrid/mldsaed448",
		"./hpke",
		"./secretbox",
		"./sealbox",
		"./authbox",
		"./authbox/psk",
		"./x509key",
		"./registry",
	}
	tier2PublicPkgs = []string{
		".",
		"./kem/sntrup",
		"./kem/openssh",
		"./kem/hqc",
		"./kem/frodo",
		"./kem/mceliece",
		"./sign/stateful",
		"./sign/stateful/lms",
		"./sign/stateful/xmss",
		"./suite",
	}
	tier3ExpHeaderPkgs = []string{
		".",
		"./cascade",
		"./sign/fndsa",
		"./sign/faest",
		"./sign/mayo",
		"./sign/sdith",
		"./sign/uov",
	}
	kemDocWarningPkgs = map[string]bool{
		"./kem/mlkem":            true,
		"./kem/hybrid/xwing":     true,
		"./kem/hybrid/mlkemecdh": true,
		"./kem/sntrup":           true,
		"./kem/openssh":          true,
		"./kem/hqc":              true,
		"./kem/frodo":            true,
		"./kem/mceliece":         true,
	}
)

type docGroupCfg struct {
	baseRoot     string
	labelPrefix  string
	pkgs         []string
	checkSymbols bool
	checkKEMWarn bool
}

// CheckDocs verifies 100% GoDoc coverage for all public Tier 1 and Tier 2 packages,
// enforces KEM randomness-only and rejection-behavior warnings in KEM package docs,
// and ensures every public exp package carries a package doc header.
func CheckDocs(_ context.Context, repoRoot string) error {
	groups := []docGroupCfg{
		{baseRoot: repoRoot, pkgs: tier1PublicPkgs, checkSymbols: true, checkKEMWarn: true},
		{baseRoot: filepath.Join(repoRoot, "conservative"), labelPrefix: "conservative/", pkgs: tier2PublicPkgs, checkSymbols: true, checkKEMWarn: true},
		{baseRoot: filepath.Join(repoRoot, "exp"), labelPrefix: "exp/", pkgs: tier3ExpHeaderPkgs},
	}
	for _, g := range groups {
		if err := auditDocGroup(g); err != nil {
			return err
		}
	}
	return nil
}

func auditDocGroup(g docGroupCfg) error {
	for _, rel := range g.pkgs {
		dir := filepath.Join(g.baseRoot, rel)
		label := rel
		if g.labelPrefix != "" {
			label = g.labelPrefix + strings.TrimPrefix(rel, "./")
		}
		if err := auditPublicPkgDocs(dir, label, g.checkSymbols); err != nil {
			return err
		}
		if g.checkKEMWarn && kemDocWarningPkgs[rel] {
			if err := checkKEMDocWarning(dir, label); err != nil {
				return err
			}
		}
	}
	return nil
}

func listPkgGoFiles(dir, label string) ([]string, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, fmt.Errorf("ctaudit docs: read %s: %w", label, err)
	}
	var goFiles []string
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		goFiles = append(goFiles, filepath.Join(dir, name))
	}
	return goFiles, nil
}

func hasCommentText(cg *ast.CommentGroup) bool {
	return cg != nil && strings.TrimSpace(cg.Text()) != ""
}

func auditPublicPkgDocs(dir, label string, checkSymbols bool) error {
	goFiles, err := listPkgGoFiles(dir, label)
	if err != nil {
		return err
	}
	if len(goFiles) == 0 {
		return fmt.Errorf("ctaudit docs: no Go files in %s", label)
	}
	hasPkgDoc, missing, err := auditFilesDocs(goFiles, checkSymbols)
	if err != nil {
		return err
	}
	if !hasPkgDoc {
		return fmt.Errorf("ctaudit docs: package %s missing package doc comment", label)
	}
	if len(missing) > 0 {
		limit := min(len(missing), 12)
		return fmt.Errorf("ctaudit docs: %s has %d undocumented exported symbol(s): %s",
			label, len(missing), strings.Join(missing[:limit], ", "))
	}
	return nil
}

func auditFilesDocs(goFiles []string, checkSymbols bool) (bool, []string, error) {
	hasPkgDoc := false
	var missing []string
	for _, file := range goFiles {
		fset := token.NewFileSet()
		parsed, err := parser.ParseFile(fset, file, nil, parser.ParseComments)
		if err != nil {
			return false, nil, fmt.Errorf("ctaudit docs: parse %s: %w", file, err)
		}
		if hasCommentText(parsed.Doc) {
			hasPkgDoc = true
		}
		if checkSymbols {
			missing = append(missing, collectMissingExportDocs(parsed, fset, filepath.Base(file))...)
		}
	}
	return hasPkgDoc, missing, nil
}

func collectMissingExportDocs(parsed *ast.File, fset *token.FileSet, base string) []string {
	var missing []string
	for _, decl := range parsed.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if msg := checkFuncDeclDoc(d, fset, base); msg != "" {
				missing = append(missing, msg)
			}
		case *ast.GenDecl:
			missing = append(missing, collectMissingGenDeclDocs(d, fset, base)...)
		}
	}
	return missing
}

func checkFuncDeclDoc(d *ast.FuncDecl, fset *token.FileSet, base string) string {
	if !d.Name.IsExported() || hasUnexportedReceiver(d.Recv) || hasCommentText(d.Doc) {
		return ""
	}
	return fmt.Sprintf("%s:%d (%s)", base, fset.Position(d.Pos()).Line, d.Name.Name)
}

func hasUnexportedReceiver(recv *ast.FieldList) bool {
	if recv == nil || len(recv.List) == 0 {
		return false
	}
	rt := receiverTypeName(recv.List[0].Type)
	return rt != "" && !ast.IsExported(rt)
}

func collectMissingGenDeclDocs(d *ast.GenDecl, fset *token.FileSet, base string) []string {
	if d.Tok != token.TYPE && d.Tok != token.CONST && d.Tok != token.VAR {
		return nil
	}
	blockHasDoc := hasCommentText(d.Doc)
	var missing []string
	for _, spec := range d.Specs {
		switch s := spec.(type) {
		case *ast.TypeSpec:
			if msg := checkTypeSpecDoc(s, blockHasDoc, fset, base); msg != "" {
				missing = append(missing, msg)
			}
		case *ast.ValueSpec:
			missing = append(missing, checkValueSpecDocs(s, blockHasDoc, fset, base)...)
		}
	}
	return missing
}

func checkTypeSpecDoc(s *ast.TypeSpec, blockHasDoc bool, fset *token.FileSet, base string) string {
	if !s.Name.IsExported() || blockHasDoc || hasCommentText(s.Doc) {
		return ""
	}
	return fmt.Sprintf("%s:%d (type %s)", base, fset.Position(s.Pos()).Line, s.Name.Name)
}

func checkValueSpecDocs(s *ast.ValueSpec, blockHasDoc bool, fset *token.FileSet, base string) []string {
	if blockHasDoc || hasCommentText(s.Doc) || hasCommentText(s.Comment) {
		return nil
	}
	var missing []string
	for _, id := range s.Names {
		if id.IsExported() {
			missing = append(missing, fmt.Sprintf("%s:%d (%s)", base, fset.Position(id.Pos()).Line, id.Name))
		}
	}
	return missing
}

func checkKEMDocWarning(dir, label string) error {
	goFiles, err := listPkgGoFiles(dir, label)
	if err != nil {
		return err
	}
	var combined strings.Builder
	for _, file := range goFiles {
		fset := token.NewFileSet()
		parsed, err := parser.ParseFile(fset, file, nil, parser.ParseComments)
		if err != nil {
			return err
		}
		if parsed.Doc != nil {
			combined.WriteString(strings.ToLower(parsed.Doc.Text()))
			combined.WriteByte('\n')
		}
	}
	doc := combined.String()
	hasRandWarn := strings.Contains(doc, "random") || strings.Contains(doc, "arbitrary")
	hasRejectWarn := strings.Contains(doc, "implicit") || strings.Contains(doc, "rejection")
	if !hasRandWarn || !hasRejectWarn {
		return fmt.Errorf("ctaudit docs: KEM package %s package doc must warn about randomness-only encapsulation and implicit/mixed rejection", label)
	}
	return nil
}
