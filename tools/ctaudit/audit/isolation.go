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
	checks := [][2]string{
		{repoRoot, "gosuda.org/pqc/conservative"},
		{repoRoot, "gosuda.org/pqc/exp"},
		{repoRoot, "gosuda.org/pqc/kem/kemtest"},
		{consDir, "gosuda.org/pqc/internal/"},
		{consDir, "gosuda.org/pqc/exp"},
		{consDir, "gosuda.org/pqc/kem/kemtest"},
		{consDir, "gosuda.org/pqc/conservative/kem/kemtest"},
		{consDir, "gosuda.org/pqc/conservative/sign/stateful/statefultest"},
	}
	for _, c := range checks {
		if err := checkDepsPrefix(ctx, c[0], c[1]); err != nil {
			return err
		}
	}
	return checkXWingBinaryIsolation(ctx, repoRoot)
}

func checkDepsPrefix(ctx context.Context, modDir, forbiddenPrefix string) error {
	cmd := exec.CommandContext(ctx, "go", "list", "-f", `{{.ImportPath}}|{{join .Deps ","}}`, "./...")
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

func writeXWingIsoProject(tmpDir, absRoot string) error {
	goMod := fmt.Sprintf("module iso\ngo 1.26.0\nrequire (\n\tgolang.org/x/sys v0.51.0\n\tgosuda.org/pqc v0.0.0\n)\nreplace gosuda.org/pqc => %s\n", filepath.ToSlash(absRoot))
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
	buildCmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("isolation build xwing binary: %w\n%s", err, string(out))
	}
	nmCmd := exec.CommandContext(ctx, "go", "tool", "nm", binPath) //nolint:gosec // temp isolation binary
	nmOut, err := nmCmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("isolation nm xwing binary: %w\n%s", err, string(nmOut))
	}
	for _, forbidden := range []string{"gosuda.org/pqc/conservative", "/sntrup.", "/hqc.", "/frodo.", "/mceliece.", "/lms.", "/xmss."} {
		if strings.Contains(string(nmOut), forbidden) {
			return fmt.Errorf("isolation violation: xwing-only binary links forbidden symbol %q", forbidden)
		}
	}
	return nil
}
