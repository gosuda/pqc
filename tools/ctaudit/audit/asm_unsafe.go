package audit

import (
	"context"
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

var allowedProductionUnsafeFiles = map[string]bool{
	"internal/kernels/mvp_unsafe_le_gen.go": true,
	"internal/slicealias/alias.go":          true,
}

// CheckUnsafeAllowlist walks every non-test Go file across all build tags in the single
// root production module and fails if any file outside the audited 2-file allowlist
// imports "unsafe" or if an allowlisted file stops importing "unsafe".
func CheckUnsafeAllowlist(ctx context.Context, repoRoot string) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	cleanRoot := filepath.Clean(repoRoot)
	var foundUnsafe []string
	var violations []string
	fset := token.NewFileSet()

	err := filepath.WalkDir(cleanRoot, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			return skipNonProdDir(cleanRoot, path, d.Name())
		}
		if !strings.HasSuffix(d.Name(), ".go") || strings.HasSuffix(d.Name(), "_test.go") {
			return nil
		}
		rel, err := filepath.Rel(cleanRoot, path)
		if err != nil {
			return err
		}
		rel = filepath.ToSlash(rel)
		hasUnsafe, err := fileImportsUnsafe(fset, path)
		if err != nil {
			return fmt.Errorf("parse %s: %w", rel, err)
		}
		if hasUnsafe {
			foundUnsafe = append(foundUnsafe, rel)
			if !allowedProductionUnsafeFiles[rel] {
				violations = append(violations, rel)
			}
		}
		return nil
	})
	if err != nil {
		return err
	}
	if len(violations) > 0 {
		sort.Strings(violations)
		return fmt.Errorf("ctaudit unsafe-allowlist: unapproved production unsafe import(s): %s", strings.Join(violations, ", "))
	}
	return checkAllowedUnsafePresent(cleanRoot, foundUnsafe)
}

func skipNonProdDir(cleanRoot, path, name string) error {
	if name == ".git" || name == "testdata" || name == ".lake" || name == "vendor" {
		return filepath.SkipDir
	}
	rel, err := filepath.Rel(cleanRoot, path)
	if err != nil {
		return err
	}
	rel = filepath.ToSlash(rel)
	switch rel {
	case "tools", "test", "verify", "spec", "docs", "scripts":
		return filepath.SkipDir
	}
	return nil
}

func fileImportsUnsafe(fset *token.FileSet, path string) (bool, error) {
	f, err := parser.ParseFile(fset, path, nil, parser.ImportsOnly)
	if err != nil {
		return false, err
	}
	for _, imp := range f.Imports {
		unquoted, err := strconv.Unquote(imp.Path.Value)
		if err != nil {
			return false, fmt.Errorf("invalid import path %s: %w", imp.Path.Value, err)
		}
		if unquoted == "unsafe" {
			return true, nil
		}
	}
	return false, nil
}

func isMainPQCModule(cleanRoot string) (bool, error) {
	raw, err := os.ReadFile(filepath.Join(cleanRoot, "go.mod")) //nolint:gosec // audited repo go.mod
	if errors.Is(err, fs.ErrNotExist) {
		return false, nil
	}
	if err != nil {
		return false, err
	}
	for line := range strings.SplitSeq(string(raw), "\n") {
		if code, _, ok := strings.Cut(line, "//"); ok {
			line = code
		}
		fields := strings.Fields(line)
		if len(fields) == 2 && fields[0] == "module" {
			return fields[1] == "gosuda.org/pqc", nil
		}
	}
	return false, nil
}

func checkAllowedUnsafePresent(cleanRoot string, foundUnsafe []string) error {
	foundSet := make(map[string]bool, len(foundUnsafe))
	for _, rel := range foundUnsafe {
		foundSet[rel] = true
	}
	// Only check missing allowlist entries when running against the gosuda.org/pqc module
	// (synthetic temp-module negative tests use module example.com/ctneg).
	ok, err := isMainPQCModule(cleanRoot)
	if err != nil || !ok {
		return err
	}
	var missing []string
	for rel := range allowedProductionUnsafeFiles {
		if !foundSet[rel] {
			missing = append(missing, rel)
		}
	}
	if len(missing) > 0 {
		sort.Strings(missing)
		return fmt.Errorf("ctaudit unsafe-allowlist: stale allowlist entry (no longer imports unsafe): %s", strings.Join(missing, ", "))
	}
	return nil
}
