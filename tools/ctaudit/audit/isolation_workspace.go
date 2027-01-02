package audit

import (
	"context"
	"encoding/json"
	"fmt"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"unicode"
)

var isolatedTestModules = [...]struct{ dir, dependency string }{
	{"test/circlinterop", "github.com/cloudflare/circl"},
	{"test/wycheproof", "github.com/c2sp/wycheproof"},
	{"test/interop40", "gosuda.org/pqc/test/interop40"},
}

func requireIsolationRegularFile(path string) error {
	info, err := os.Lstat(path)
	if err != nil {
		return fmt.Errorf("isolation violation: %w", err)
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("isolation violation: %s is not a regular file (mode %s)", path, info.Mode())
	}
	return nil
}

func checkWorkspaceIsolation(ctx context.Context, repoRoot string) error {
	if err := requireIsolationRegularFile(filepath.Join(repoRoot, "go.work")); err != nil {
		return err
	}
	if err := checkWorkspaceSum(filepath.Join(repoRoot, "go.work.sum")); err != nil {
		return err
	}
	if err := checkWorkspaceManifest(ctx, repoRoot); err != nil {
		return err
	}
	if err := checkWorkspaceGraph(ctx, repoRoot); err != nil {
		return err
	}
	if err := requireIsolationDir(filepath.Join(repoRoot, "test")); err != nil {
		return err
	}
	for _, mod := range isolatedTestModules {
		if err := checkExternalTestModule(ctx, filepath.Join(repoRoot, mod.dir)); err != nil {
			return err
		}
	}
	return nil
}

// A dependency can be recorded in a member's go.sum without appearing in go.work.sum.
func checkWorkspaceGraph(ctx context.Context, root string) error {
	work, err := filepath.Abs(filepath.Join(root, "go.work"))
	if err != nil {
		return err
	}
	cmd := isolationGoCommand(ctx, root, "list", "-m", "-f", "{{.Path}}{{with .Replace}} {{.Path}}{{end}}", "all")
	cmd.Env = append(cmd.Env, "GOWORK="+work, "GOPROXY=off")
	out, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("isolation workspace graph: %w%s", err, isolationGoStderr(err))
	}
	for path := range strings.FieldsSeq(string(out)) {
		for _, mod := range isolatedTestModules {
			if matchesPkgPrefix(path, mod.dependency) {
				return fmt.Errorf("isolation violation: workspace depends on isolated module %s", path)
			}
		}
	}
	return nil
}

func checkWorkspaceSum(path string) error {
	if err := requireIsolationRegularFile(path); err != nil {
		return err
	}
	sum, err := os.ReadFile(path) //nolint:gosec // audited workspace checksum file
	if err != nil {
		return fmt.Errorf("isolation read %s: %w", path, err)
	}
	for line := range strings.Lines(string(sum)) {
		module := strings.TrimSpace(line)
		if n := strings.IndexFunc(module, unicode.IsSpace); n >= 0 {
			module = module[:n]
		}
		for _, mod := range isolatedTestModules {
			if matchesPkgPrefix(module, mod.dependency) {
				return fmt.Errorf("isolation violation: go.work.sum contains isolated dependency %s", module)
			}
		}
	}
	return nil
}

type workspaceUse struct {
	DiskPath string `json:"DiskPath"`
}

func checkWorkspaceManifest(ctx context.Context, repoRoot string) error {
	cmd := isolationGoCommand(ctx, repoRoot, "work", "edit", "-json", "go.work")
	out, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("isolation read go.work: %w%s", err, isolationGoStderr(err))
	}
	var parsed struct {
		Use     []workspaceUse    `json:"Use"`
		Replace []json.RawMessage `json:"Replace"`
	}
	if err := json.Unmarshal(out, &parsed); err != nil {
		return fmt.Errorf("isolation parse go.work: %w", err)
	}
	if len(parsed.Replace) != 0 {
		return fmt.Errorf("isolation violation: go.work must not contain replace directives")
	}
	if err := checkWorkspaceUses(parsed.Use); err != nil {
		return err
	}
	// Parse -print output because -json omits godebug directives. The canonical
	// form includes both single directives and parenthesized blocks.
	formatted, err := isolationGoCommand(ctx, repoRoot, "work", "edit", "-print", "go.work").Output()
	if err != nil {
		return fmt.Errorf("isolation format go.work: %w%s", err, isolationGoStderr(err))
	}
	for line := range strings.Lines(string(formatted)) {
		if strings.HasPrefix(line, "godebug ") {
			return fmt.Errorf("isolation violation: go.work must not contain godebug directives")
		}
	}
	return nil
}

func checkWorkspaceUses(use []workspaceUse) error {
	seen := make(map[string]bool, len(use))
	for _, u := range use {
		dir := filepath.ToSlash(filepath.Clean(u.DiskPath))
		if !slices.Contains(workspaceModules[:], dir) {
			return fmt.Errorf("isolation violation: go.work uses unexpected workspace module %q", dir)
		}
		if seen[dir] {
			return fmt.Errorf("isolation violation: duplicate go.work use of %q", dir)
		}
		seen[dir] = true
	}
	if len(use) != len(workspaceModules) || len(seen) != len(workspaceModules) {
		return fmt.Errorf("isolation violation: go.work must use exactly %d workspace modules", len(workspaceModules))
	}
	return nil
}

func requireIsolationDir(path string) error {
	info, err := os.Lstat(path)
	if err != nil {
		return fmt.Errorf("isolation violation: %w", err)
	}
	if !info.IsDir() {
		return fmt.Errorf("isolation violation: %s is not a directory (mode %s)", path, info.Mode())
	}
	return nil
}

func checkExternalTestModule(ctx context.Context, dir string) error {
	if err := requireIsolationDir(dir); err != nil {
		return err
	}
	hasGoFile := false
	fset := token.NewFileSet()
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if err := ctx.Err(); err != nil {
			return err
		}
		if d.Type()&fs.ModeSymlink != 0 {
			return fmt.Errorf("isolation violation: symbolic link %s", path)
		}
		if d.IsDir() && (d.Name() == ".git" || d.Name() == "testdata") {
			return filepath.SkipDir
		}
		if d.IsDir() || !strings.HasSuffix(d.Name(), ".go") {
			return nil
		}
		hasGoFile = true
		return checkExternalTestImports(fset, path)
	})
	if err != nil {
		return err
	}
	if !hasGoFile {
		return fmt.Errorf("isolation violation: %s contains no Go files", dir)
	}
	return nil
}

func checkExternalTestImports(fset *token.FileSet, path string) error {
	file, err := parser.ParseFile(fset, path, nil, parser.ImportsOnly)
	if err != nil {
		return fmt.Errorf("isolation parse %s: %w", path, err)
	}
	for _, spec := range file.Imports {
		imp, err := strconv.Unquote(spec.Path.Value)
		if err != nil {
			return fmt.Errorf("isolation parse %s: invalid import: %w", path, err)
		}
		if matchesPkgPrefix(imp, expPrefix) {
			return fmt.Errorf("isolation violation: %s imports forbidden %s", path, imp)
		}
	}
	return nil
}
