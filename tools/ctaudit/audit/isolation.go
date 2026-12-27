package audit

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

// CheckModuleIsolation verifies:
//  1. Root module packages never import conservative or exp modules.
//  2. Conservative module packages never import root internal/* or exp modules.
//  3. Non-test production packages never import test-helper packages (kemtest, statefultest).
//  4. A standalone binary importing only gosuda.org/pqc/kem/hybrid/xwing contains
//     zero conservative symbols (no sntrup/hqc/frodo/mceliece/lms/xmss bloat).
func CheckModuleIsolation(ctx context.Context, repoRoot string) error {
	consDir := filepath.Join(repoRoot, "conservative")
	expDir := filepath.Join(repoRoot, "exp")
	if err := checkCrossModuleRules(ctx, repoRoot, consDir, expDir); err != nil {
		return err
	}
	if err := checkRootRuntimeModules(ctx, repoRoot); err != nil {
		return err
	}
	return checkXWingBinaryIsolation(ctx, repoRoot)
}

func checkCrossModuleRules(ctx context.Context, repoRoot, consDir, expDir string) error {
	// Include both transitive runtime deps and test imports for cross-module boundaries.
	strictModChecks := [][2]string{
		{repoRoot, "gosuda.org/pqc/conservative"},
		{repoRoot, "gosuda.org/pqc/exp"},
		{consDir, "gosuda.org/pqc/exp"},
		{expDir, "gosuda.org/pqc/conservative"},
		{filepath.Join(repoRoot, "test", "diffuzz"), "gosuda.org/pqc/exp"},
		{filepath.Join(repoRoot, "tools", "pqcgen"), "gosuda.org/pqc/exp"},
		{filepath.Join(repoRoot, "tools", "pqctv"), "gosuda.org/pqc/exp"},
		{filepath.Join(repoRoot, "tools", "ctaudit"), "gosuda.org/pqc/exp"},
	}
	for _, c := range strictModChecks {
		if err := checkListFieldPrefix(ctx, c[0], `{{.ImportPath}}|{{join .Deps ","}},{{join .Imports ","}},{{join .TestImports ","}},{{join .XTestImports ","}}`, c[1]); err != nil {
			return err
		}
	}
	// Direct imports (runtime + test) must never cross into another module's internal/ tree.
	directInternalChecks := [][2]string{
		{consDir, "gosuda.org/pqc/internal/"},
		{expDir, "gosuda.org/pqc/internal/"},
	}
	for _, c := range directInternalChecks {
		if err := checkListFieldPrefix(ctx, c[0], `{{.ImportPath}}|{{join .Imports ","}},{{join .TestImports ","}},{{join .XTestImports ","}}`, c[1]); err != nil {
			return err
		}
	}
	// Production packages must never depend on test-helper packages (tests may import them).
	prodHelperChecks := [][2]string{
		{repoRoot, "gosuda.org/pqc/internal/kemtest"},
		{consDir, "gosuda.org/pqc/internal/kemtest"},
		{consDir, "gosuda.org/pqc/conservative/internal/kemtest"},
		{consDir, "gosuda.org/pqc/conservative/sign/stateful/statefultest"},
		{expDir, "gosuda.org/pqc/internal/kemtest"},
		{expDir, "gosuda.org/pqc/conservative/sign/stateful/statefultest"},
		{expDir, "gosuda.org/pqc/exp/internal/sigtest"},
	}
	for _, c := range prodHelperChecks {
		if err := checkListFieldPrefix(ctx, c[0], `{{.ImportPath}}|{{join .Deps ","}}`, c[1]); err != nil {
			return err
		}
	}
	return nil
}

func checkRootRuntimeModules(ctx context.Context, repoRoot string) error {
	if err := checkRootDirectRequires(ctx, repoRoot); err != nil {
		return err
	}
	if err := checkRootRuntimeDepModules(ctx, repoRoot); err != nil {
		return err
	}
	return checkRootXCryptoImports(ctx, repoRoot)
}

func checkRootDirectRequires(ctx context.Context, repoRoot string) error {
	cmd := exec.CommandContext(ctx, "go", "list", "-m", "-f", "{{if not .Indirect}}{{.Path}}{{end}}", "all")
	cmd.Dir = repoRoot
	cmd.Env = append(os.Environ(), "GOWORK=off")
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("isolation direct requires: %w\n%s", err, string(out))
	}
	for mod := range strings.SplitSeq(strings.TrimSpace(string(out)), "\n") {
		mod = strings.TrimSpace(mod)
		if mod == "" {
			continue
		}
		if mod != "gosuda.org/pqc" && mod != "golang.org/x/sys" && mod != "golang.org/x/crypto" {
			return fmt.Errorf("isolation violation: unexpected root direct require %q", mod)
		}
	}
	return nil
}

func checkRootRuntimeDepModules(ctx context.Context, repoRoot string) error {
	cmd := exec.CommandContext(ctx, "go", "list", "-f", "{{if .Module}}{{.Module.Path}}{{end}}", "-deps", "./...")
	cmd.Dir = repoRoot
	cmd.Env = append(os.Environ(), "GOWORK=off")
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("isolation runtime deps: %w\n%s", err, string(out))
	}
	for mod := range strings.SplitSeq(strings.TrimSpace(string(out)), "\n") {
		mod = strings.TrimSpace(mod)
		if mod == "" {
			continue
		}
		if mod != "gosuda.org/pqc" && mod != "golang.org/x/sys" && mod != "golang.org/x/crypto" {
			return fmt.Errorf("isolation violation: unexpected root runtime dep module %q", mod)
		}
	}
	return nil
}

func checkRootXCryptoImports(ctx context.Context, repoRoot string) error {
	cmd := exec.CommandContext(ctx, "go", "list", "-f", `{{.ImportPath}}|{{join .Imports ","}}`, "./...")
	cmd.Dir = repoRoot
	cmd.Env = append(os.Environ(), "GOWORK=off")
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("isolation x/crypto imports: %w\n%s", err, string(out))
	}
	for line := range strings.SplitSeq(strings.TrimSpace(string(out)), "\n") {
		pkg, imps, ok := strings.Cut(line, "|")
		if !ok || imps == "" {
			continue
		}
		for imp := range strings.SplitSeq(imps, ",") {
			if strings.HasPrefix(imp, "golang.org/x/crypto/") && imp != "golang.org/x/crypto/chacha20poly1305" {
				return fmt.Errorf("isolation violation: %s imports disallowed x/crypto package %q", pkg, imp)
			}
		}
	}
	return nil
}

func checkListFieldPrefix(ctx context.Context, modDir, tmpl, forbiddenPrefix string) error {
	cmd := exec.CommandContext(ctx, "go", "list", "-f", tmpl, "./...") //nolint:gosec // fixed internal go list template
	cmd.Dir = modDir
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("isolation go list in %s: %w\n%s", modDir, err, string(out))
	}
	for line := range strings.SplitSeq(strings.TrimSpace(string(out)), "\n") {
		pkg, depsStr, ok := strings.Cut(line, "|")
		if !ok || depsStr == "" || pkg == forbiddenPrefix {
			continue
		}
		for dep := range strings.SplitSeq(depsStr, ",") {
			if strings.HasPrefix(dep, forbiddenPrefix) {
				return fmt.Errorf("isolation violation: %s depends on forbidden %s", pkg, dep)
			}
		}
	}
	return nil
}

func readGoModVersion(goModPath, modPath string) (string, error) {
	raw, err := os.ReadFile(goModPath) //nolint:gosec // repo root go.mod
	if err != nil {
		return "", err
	}
	inBlock := false
	for line := range strings.SplitSeq(string(raw), "\n") {
		if ver, ok := matchGoModRequireLine(line, modPath, &inBlock); ok {
			return ver, nil
		}
	}
	return "", fmt.Errorf("isolation: module %s version not found in %s", modPath, goModPath)
}

func matchGoModRequireLine(line, modPath string, inBlock *bool) (string, bool) {
	if code, _, ok := strings.Cut(line, "//"); ok {
		line = code
	}
	fields := strings.Fields(line)
	if len(fields) == 0 {
		return "", false
	}
	if fields[0] == "require" {
		return parseRequireDirective(fields, modPath, inBlock)
	}
	if !*inBlock {
		return "", false
	}
	if fields[0] == ")" {
		*inBlock = false
		return "", false
	}
	if len(fields) >= 2 && fields[0] == modPath {
		return fields[1], true
	}
	return "", false
}

func parseRequireDirective(fields []string, modPath string, inBlock *bool) (string, bool) {
	if len(fields) >= 2 && fields[1] == "(" {
		*inBlock = true
		return "", false
	}
	if len(fields) >= 3 && fields[1] == modPath {
		return fields[2], true
	}
	return "", false
}

func writeXWingIsoProject(tmpDir, absRoot string) error {
	rootGoMod := filepath.Join(absRoot, "go.mod")
	xCryptoVer, err := readGoModVersion(rootGoMod, "golang.org/x/crypto")
	if err != nil {
		return err
	}
	xSysVer, err := readGoModVersion(rootGoMod, "golang.org/x/sys")
	if err != nil {
		return err
	}
	goMod := fmt.Sprintf("module iso\ngo 1.26.0\nrequire (\n\tgolang.org/x/crypto %s\n\tgolang.org/x/sys %s\n\tgosuda.org/pqc v0.0.0\n)\nreplace gosuda.org/pqc => %s\n", xCryptoVer, xSysVer, filepath.ToSlash(absRoot))
	const mainGo = `package main
import (
	"fmt"
	"gosuda.org/pqc/kem/hybrid/xwing"
)
func main() {
	dk, err := xwing.GenerateKey()
	if err != nil { panic(err) }
	ss, ct := dk.PublicKey().Encapsulate()
	fmt.Println(len(ct), len(ss))
}
`
	if sumBytes, err := os.ReadFile(filepath.Join(absRoot, "go.sum")); err == nil { //nolint:gosec // repo root go.sum
		if err := os.WriteFile(filepath.Join(tmpDir, "go.sum"), sumBytes, 0o600); err != nil { //nolint:gosec // temp isolation dir
			return err
		}
	}
	if err := os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(goMod), 0o600); err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(tmpDir, "main.go"), []byte(mainGo), 0o600)
}

func checkXWingBinaryIsolation(ctx context.Context, repoRoot string) error {
	absRoot, err := filepath.Abs(repoRoot)
	if err != nil {
		return err
	}
	tmpDir, err := os.MkdirTemp("", "ctaudit-iso-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmpDir)

	if err := writeXWingIsoProject(tmpDir, absRoot); err != nil {
		return err
	}
	binPath := filepath.Join(tmpDir, "xwing_iso")
	buildCmd := exec.CommandContext(ctx, "go", "build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=", "-o", binPath, ".") //nolint:gosec // temp isolation binary
	buildCmd.Dir = tmpDir
	buildCmd.Env = append(os.Environ(), "CGO_ENABLED=0", "GOWORK=off")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("isolation build xwing binary: %w\n%s", err, string(out))
	}
	nmCmd := exec.CommandContext(ctx, "go", "tool", "nm", binPath) //nolint:gosec // temp isolation binary
	nmOut, err := nmCmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("isolation nm xwing binary: %w\n%s", err, string(nmOut))
	}
	for _, forbidden := range []string{"gosuda.org/pqc/conservative", "gosuda.org/pqc/exp", "/mldsa.", "/slhdsa.", "/sntrup.", "/hqc.", "/frodo.", "/mceliece.", "/lms.", "/xmss."} {
		if strings.Contains(string(nmOut), forbidden) {
			return fmt.Errorf("isolation violation: xwing-only binary links forbidden symbol %q", forbidden)
		}
	}
	return nil
}
