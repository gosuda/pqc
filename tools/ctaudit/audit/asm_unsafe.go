package audit

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
)

var allowedProductionUnsafeFiles = map[string]bool{
	"internal/kernels/mvp_unsafe_le_gen.go":                 true,
	"conservative/internal/kernels/phase2_unsafe_le_gen.go": true,
	"internal/slicealias/alias.go":                          true,
	"conservative/internal/slicealias/alias.go":             true,
	"exp/internal/slicealias/alias.go":                      true,
}

var syncedSliceAliasGroups = [][]string{
	{
		"internal/slicealias/alias.go",
		"conservative/internal/slicealias/alias.go",
		"exp/internal/slicealias/alias.go",
	},
	{
		"internal/slicealias/prospective.go",
		"conservative/internal/slicealias/prospective.go",
		"exp/internal/slicealias/prospective.go",
	},
}

// CheckUnsafeAllowlist walks every non-test Go file across all build tags in the three
// production modules (root, conservative, exp), fails if any file outside the audited
// 5-file allowlist imports "unsafe", and enforces byte-for-byte parity across the three
// internal/slicealias copies.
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
	if err := checkAllowedUnsafePresent(cleanRoot, foundUnsafe); err != nil {
		return err
	}
	return checkSliceAliasParity(cleanRoot)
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
		if strings.Trim(imp.Path.Value, `"`) == "unsafe" {
			return true, nil
		}
	}
	return false, nil
}

func hasConservativeModule(cleanRoot string) (bool, error) {
	_, err := os.Stat(filepath.Join(cleanRoot, "conservative", "go.mod"))
	if errors.Is(err, fs.ErrNotExist) {
		return false, nil
	}
	if err != nil {
		return false, err
	}
	return true, nil
}

func checkAllowedUnsafePresent(cleanRoot string, foundUnsafe []string) error {
	foundSet := make(map[string]bool, len(foundUnsafe))
	for _, rel := range foundUnsafe {
		foundSet[rel] = true
	}
	// Only check missing allowlist entries when running against a full repository containing
	// the conservative/exp modules (synthetic temp-module negative tests only have ".").
	ok, err := hasConservativeModule(cleanRoot)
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

func checkSliceAliasParity(cleanRoot string) error {
	ok, err := hasConservativeModule(cleanRoot)
	if err != nil || !ok {
		return err
	}
	for _, group := range syncedSliceAliasGroups {
		refPath := filepath.Join(cleanRoot, filepath.FromSlash(group[0]))
		refData, err := os.ReadFile(refPath) //nolint:gosec // audited repo path
		if err != nil {
			return fmt.Errorf("ctaudit unsafe-allowlist: read %s: %w", group[0], err)
		}
		for _, other := range group[1:] {
			otherPath := filepath.Join(cleanRoot, filepath.FromSlash(other))
			otherData, err := os.ReadFile(otherPath) //nolint:gosec // audited repo path
			if err != nil {
				return fmt.Errorf("ctaudit unsafe-allowlist: read %s: %w", other, err)
			}
			if !bytes.Equal(refData, otherData) {
				return fmt.Errorf("ctaudit unsafe-allowlist: %s drifted from %s", other, group[0])
			}
		}
	}
	return nil
}
