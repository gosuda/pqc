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

// CheckDocs verifies 100% GoDoc coverage for all public Tier 1 and Tier 2 packages,
// enforces KEM randomness-only and rejection-behavior warnings in KEM package docs,
// and ensures every public exp package carries a package doc header.
func CheckDocs(_ context.Context, repoRoot string) error {
	for _, rel := range tier1PublicPkgs {
		if err := auditPublicPkgDocs(filepath.Join(repoRoot, rel), rel, true); err != nil {
			return err
		}
	}
	consRoot := filepath.Join(repoRoot, "conservative")
	for _, rel := range tier2PublicPkgs {
		if err := auditPublicPkgDocs(filepath.Join(consRoot, rel), "conservative/"+strings.TrimPrefix(rel, "./"), true); err != nil {
			return err
		}
		if kemDocWarningPkgs[rel] {
			if err := checkKEMDocWarning(filepath.Join(consRoot, rel), "conservative/"+strings.TrimPrefix(rel, "./")); err != nil {
				return err
			}
		}
	}
	for _, rel := range tier1PublicPkgs {
		if kemDocWarningPkgs[rel] {
			if err := checkKEMDocWarning(filepath.Join(repoRoot, rel), rel); err != nil {
				return err
			}
		}
	}
	expRoot := filepath.Join(repoRoot, "exp")
	for _, rel := range tier3ExpHeaderPkgs {
		if err := auditPublicPkgDocs(filepath.Join(expRoot, rel), "exp/"+strings.TrimPrefix(rel, "./"), false); err != nil {
			return err
		}
	}
	return nil
}

func auditPublicPkgDocs(dir, label string, checkSymbols bool) error {
	entries, err := os.ReadDir(dir) //nolint:gosec // audited repo package directory
	if err != nil {
		return fmt.Errorf("ctaudit docs: read %s: %w", label, err)
	}
	var goFiles []string
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		goFiles = append(goFiles, filepath.Join(dir, name))
	}
	if len(goFiles) == 0 {
		return fmt.Errorf("ctaudit docs: no Go files in %s", label)
	}

	hasPkgDoc := false
	var missing []string
	for _, file := range goFiles {
		fset := token.NewFileSet()
		parsed, err := parser.ParseFile(fset, file, nil, parser.ParseComments)
		if err != nil {
			return fmt.Errorf("ctaudit docs: parse %s: %w", file, err)
		}
		if parsed.Doc != nil && strings.TrimSpace(parsed.Doc.Text()) != "" {
			hasPkgDoc = true
		}
		if !checkSymbols {
			continue
		}
		missing = append(missing, collectMissingExportDocs(parsed, fset, filepath.Base(file))...)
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

func collectMissingExportDocs(parsed *ast.File, fset *token.FileSet, base string) []string {
	var missing []string
	for _, decl := range parsed.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if !d.Name.IsExported() {
				continue
			}
			if d.Recv != nil && len(d.Recv.List) > 0 {
				if rt := receiverTypeName(d.Recv.List[0].Type); rt != "" && !ast.IsExported(rt) {
					continue
				}
			}
			if d.Doc == nil || strings.TrimSpace(d.Doc.Text()) == "" {
				ln := fset.Position(d.Pos()).Line
				missing = append(missing, fmt.Sprintf("%s:%d (%s)", base, ln, d.Name.Name))
			}
		case *ast.GenDecl:
			missing = append(missing, collectMissingGenDeclDocs(d, fset, base)...)
		}
	}
	return missing
}

func collectMissingGenDeclDocs(d *ast.GenDecl, fset *token.FileSet, base string) []string {
	if d.Tok != token.TYPE && d.Tok != token.CONST && d.Tok != token.VAR {
		return nil
	}
	blockHasDoc := d.Doc != nil && strings.TrimSpace(d.Doc.Text()) != ""
	var missing []string
	for _, spec := range d.Specs {
		switch s := spec.(type) {
		case *ast.TypeSpec:
			if !s.Name.IsExported() {
				continue
			}
			if !blockHasDoc && (s.Doc == nil || strings.TrimSpace(s.Doc.Text()) == "") {
				ln := fset.Position(s.Pos()).Line
				missing = append(missing, fmt.Sprintf("%s:%d (type %s)", base, ln, s.Name.Name))
			}
		case *ast.ValueSpec:
			specHasDoc := blockHasDoc || (s.Doc != nil && strings.TrimSpace(s.Doc.Text()) != "") || (s.Comment != nil && strings.TrimSpace(s.Comment.Text()) != "")
			if specHasDoc {
				continue
			}
			for _, id := range s.Names {
				if id.IsExported() {
					ln := fset.Position(id.Pos()).Line
					missing = append(missing, fmt.Sprintf("%s:%d (%s)", base, ln, id.Name))
				}
			}
		}
	}
	return missing
}

func checkKEMDocWarning(dir, label string) error {
	entries, err := os.ReadDir(dir) //nolint:gosec // audited repo package directory
	if err != nil {
		return err
	}
	var combined strings.Builder
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		fset := token.NewFileSet()
		parsed, err := parser.ParseFile(fset, filepath.Join(dir, name), nil, parser.ParseComments)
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
