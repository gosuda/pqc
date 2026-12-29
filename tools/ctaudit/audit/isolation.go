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
//  1. Core packages (every package in gosuda.org/pqc except sign/exp/...), test/diffuzz,
//     tools/pqcgen, tools/pqctv, tools/ctaudit, and tools/go2lean never import
//     gosuda.org/pqc/sign/exp/...
//  2. Non-test production packages never depend on test-helper packages
//     (internal/kemtest, sign/stateful/statefultest, sign/exp/internal/sigtest).
//  3. Baseline packages (sealbox, authbox, cascade, secretbox, kem/hybrid/xwing, registry)
//     never transitively depend on conservative KEMs or stateful hash signature packages,
//     kem/hybrid/xwing never depends on sign/mldsa or sign/slhdsa, and secretbox, sealbox,
//     authbox, and kem/hybrid/xwing never depend on gosuda.org/pqc/cascade.
//  4. Root direct requires and runtime dependency modules remain restricted to
//     gosuda.org/pqc, golang.org/x/sys, and golang.org/x/crypto (chacha20poly1305 only).
//  5. Standalone binaries for secretbox, xwing, sealbox, authbox, cascade, and registry link zero heavy
//     conservative, stateful, or experimental symbols (xwing links zero mldsa/slhdsa/cascade symbols,
//     sealbox and authbox link zero gosuda.org/pqc/cascade symbols, and secretbox links zero
//     mldsa/slhdsa/mlkem/cascade symbols).
func CheckModuleIsolation(ctx context.Context, repoRoot string) error {
	if err := checkPackageIsolationRules(ctx, repoRoot); err != nil {
		return err
	}
	if err := checkRootRuntimeModules(ctx, repoRoot); err != nil {
		return err
	}
	return checkBinaryIsolation(ctx, repoRoot)
}

type pkgIsolationCheck struct {
	modDir          string
	tmpl            string
	forbiddenPrefix string
	skipPrefix      string
}

func checkPackageIsolationRules(ctx context.Context, repoRoot string) error {
	const (
		allDepsTmpl  = `{{.ImportPath}}|{{join .Deps ","}},{{join .Imports ","}},{{join .TestImports ","}},{{join .XTestImports ","}}`
		prodDepsTmpl = `{{.ImportPath}}|{{join .Deps ","}}`
		expPrefix    = "gosuda.org/pqc/sign/exp"
	)
	checks := []pkgIsolationCheck{
		{modDir: repoRoot, tmpl: allDepsTmpl, forbiddenPrefix: expPrefix, skipPrefix: expPrefix},
		{modDir: filepath.Join(repoRoot, "test", "diffuzz"), tmpl: allDepsTmpl, forbiddenPrefix: expPrefix},
		{modDir: filepath.Join(repoRoot, "tools", "pqcgen"), tmpl: allDepsTmpl, forbiddenPrefix: expPrefix},
		{modDir: filepath.Join(repoRoot, "tools", "pqctv"), tmpl: allDepsTmpl, forbiddenPrefix: expPrefix},
		{modDir: filepath.Join(repoRoot, "tools", "ctaudit"), tmpl: allDepsTmpl, forbiddenPrefix: expPrefix},
		{modDir: filepath.Join(repoRoot, "tools", "go2lean"), tmpl: allDepsTmpl, forbiddenPrefix: expPrefix},
		{modDir: repoRoot, tmpl: prodDepsTmpl, forbiddenPrefix: "gosuda.org/pqc/internal/kemtest", skipPrefix: "gosuda.org/pqc/internal/kemtest"},
		{modDir: repoRoot, tmpl: prodDepsTmpl, forbiddenPrefix: "gosuda.org/pqc/sign/stateful/statefultest", skipPrefix: "gosuda.org/pqc/sign/stateful/statefultest"},
		{modDir: repoRoot, tmpl: prodDepsTmpl, forbiddenPrefix: "gosuda.org/pqc/sign/exp/internal/sigtest", skipPrefix: "gosuda.org/pqc/sign/exp/internal/sigtest"},
	}
	for _, c := range checks {
		if err := checkListFieldPrefix(ctx, c); err != nil {
			return err
		}
	}
	return checkBaselinePackageDeps(ctx, repoRoot)
}

type baselineDepRule struct {
	pkgPrefixes       []string
	forbiddenPrefixes []string
}

func checkBaselinePackageDeps(ctx context.Context, repoRoot string) error {
	cmd := exec.CommandContext(ctx, "go", "list", "-f", `{{.ImportPath}}|{{join .Deps ","}}`, "./...")
	cmd.Dir = repoRoot
	cmd.Env = append(os.Environ(), "GOWORK=off")
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("isolation baseline deps in %s: %w\n%s", repoRoot, err, string(out))
	}
	conservativeAndStateful := []string{
		"gosuda.org/pqc/kem/sntrup",
		"gosuda.org/pqc/kem/hqc",
		"gosuda.org/pqc/kem/frodo",
		"gosuda.org/pqc/kem/mceliece",
		"gosuda.org/pqc/sign/stateful/lms",
		"gosuda.org/pqc/sign/stateful/xmss",
	}
	rules := []baselineDepRule{
		{
			pkgPrefixes: []string{
				"gosuda.org/pqc/sealbox",
				"gosuda.org/pqc/authbox",
				"gosuda.org/pqc/cascade",
				"gosuda.org/pqc/secretbox",
				"gosuda.org/pqc/kem/hybrid/xwing",
				"gosuda.org/pqc/registry",
			},
			forbiddenPrefixes: conservativeAndStateful,
		},
		{
			pkgPrefixes: []string{"gosuda.org/pqc/kem/hybrid/xwing"},
			forbiddenPrefixes: []string{
				"gosuda.org/pqc/sign/mldsa",
				"gosuda.org/pqc/sign/slhdsa",
			},
		},
		{
			pkgPrefixes: []string{
				"gosuda.org/pqc/secretbox",
				"gosuda.org/pqc/sealbox",
				"gosuda.org/pqc/authbox",
				"gosuda.org/pqc/kem/hybrid/xwing",
			},
			forbiddenPrefixes: []string{
				"gosuda.org/pqc/cascade",
			},
		},
	}
	for line := range strings.SplitSeq(strings.TrimSpace(string(out)), "\n") {
		pkg, depsStr, ok := strings.Cut(line, "|")
		if !ok || depsStr == "" {
			continue
		}
		if err := checkBaselineDepsLine(pkg, depsStr, rules); err != nil {
			return err
		}
	}
	return nil
}

func matchesAnyPkgPrefix(pkg string, prefixes []string) bool {
	for _, p := range prefixes {
		if matchesPkgPrefix(pkg, p) {
			return true
		}
	}
	return false
}

func checkBaselineDepsLine(pkg, depsStr string, rules []baselineDepRule) error {
	for _, r := range rules {
		if !matchesAnyPkgPrefix(pkg, r.pkgPrefixes) {
			continue
		}
		for dep := range strings.SplitSeq(depsStr, ",") {
			if matchesAnyPkgPrefix(dep, r.forbiddenPrefixes) {
				return fmt.Errorf("isolation violation: baseline package %s depends on forbidden %s", pkg, dep)
			}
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

func matchesPkgPrefix(pkg, prefix string) bool {
	return prefix != "" && (pkg == prefix || strings.HasPrefix(pkg, prefix+"/"))
}

func checkListFieldPrefix(ctx context.Context, c pkgIsolationCheck) error {
	cmd := exec.CommandContext(ctx, "go", "list", "-f", c.tmpl, "./...") //nolint:gosec // fixed internal go list template
	cmd.Dir = c.modDir
	cmd.Env = append(os.Environ(), "GOWORK=off")
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("isolation go list in %s: %w\n%s", c.modDir, err, string(out))
	}
	for line := range strings.SplitSeq(strings.TrimSpace(string(out)), "\n") {
		pkg, depsStr, ok := strings.Cut(line, "|")
		if !ok || depsStr == "" || matchesPkgPrefix(pkg, c.skipPrefix) {
			continue
		}
		for dep := range strings.SplitSeq(depsStr, ",") {
			if matchesPkgPrefix(dep, c.forbiddenPrefix) {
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

type binaryProbeSpec struct {
	name      string
	mainGo    string
	forbidden []string
}

const (
	secretboxProbeMainGo = `package main
import (
	"fmt"
	"gosuda.org/pqc/secretbox"
)
func main() {
	s := secretbox.Default()
	k, err := s.GenerateKey()
	if err != nil { panic(err) }
	defer k.Destroy()
	ct, err := k.Seal([]byte("probe"), nil)
	if err != nil { panic(err) }
	pt, err := k.Open(ct, nil)
	if err != nil { panic(err) }
	fmt.Println(len(ct), len(pt))
}
`
	xwingProbeMainGo = `package main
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
	sealboxProbeMainGo = `package main
import (
	"fmt"
	"os"
	"gosuda.org/pqc"
	"gosuda.org/pqc/sealbox"
)
func main() {
	s := sealbox.Default()
	if opt, err := sealbox.SuiteByID(pqc.SuiteID(len(os.Args))); err == nil {
		s = opt
	}
	sk, err := s.GenerateKey()
	if err != nil { panic(err) }
	defer sk.Destroy()
	ct, err := sk.PublicKey().Seal([]byte("probe"), nil)
	if err != nil { panic(err) }
	fmt.Println(len(ct))
}
`
	authboxProbeMainGo = `package main
import (
	"fmt"
	"os"
	"gosuda.org/pqc"
	"gosuda.org/pqc/authbox"
)
func main() {
	s := authbox.Default()
	if opt, err := authbox.SuiteByID(pqc.SuiteID(len(os.Args))); err == nil {
		s = opt
	}
	sender, err := s.GenerateSigningKey()
	if err != nil { panic(err) }
	defer sender.Destroy()
	recip, err := s.GenerateRecipientKey()
	if err != nil { panic(err) }
	defer recip.Destroy()
	ct, err := sender.SealTo(recip.PublicKey(), []byte("probe"), nil)
	if err != nil { panic(err) }
	fmt.Println(len(ct))
}
`
	cascadeProbeMainGo = `package main
import (
	"fmt"
	"os"
	"gosuda.org/pqc"
	"gosuda.org/pqc/cascade"
)
func main() {
	s := cascade.Default()
	if opt, err := cascade.SuiteByID(pqc.SuiteID(len(os.Args))); err == nil {
		s = opt
	}
	cliID, err := s.GenerateIdentity()
	if err != nil { panic(err) }
	defer cliID.Destroy()
	srvID, err := s.GenerateIdentity()
	if err != nil { panic(err) }
	defer srvID.Destroy()
	cli, err := cascade.NewClient(&cascade.Config{
		Suite:         s,
		LocalIdentity: cliID,
		RemoteStatic:  srvID.PublicKey(),
	})
	if err != nil { panic(err) }
	defer cli.Destroy()
	srv, err := cascade.NewServer(&cascade.Config{
		Suite:         s,
		LocalIdentity: srvID,
	})
	if err != nil { panic(err) }
	defer srv.Destroy()
	f1, err := cli.WriteFlight(nil, nil)
	if err != nil { panic(err) }
	if _, err := srv.ReadFlight(f1); err != nil { panic(err) }
	f2, err := srv.WriteFlight(nil, nil)
	if err != nil { panic(err) }
	if _, err := cli.ReadFlight(f2); err != nil { panic(err) }
	cliSess, _, err := cli.Finish()
	if err != nil { panic(err) }
	defer cliSess.Destroy()
	srvSess, _, err := srv.Finish()
	if err != nil { panic(err) }
	defer srvSess.Destroy()
	pkt, err := cliSess.Seal([]byte("probe"), nil)
	if err != nil { panic(err) }
	_, pt, err := srvSess.Open(pkt, nil)
	if err != nil { panic(err) }
	fmt.Println(len(f1), len(f2), len(pt))
}
`
	registryProbeMainGo = `package main
import (
	"fmt"
	"os"
	"gosuda.org/pqc"
	"gosuda.org/pqc/registry"
)
func main() {
	reg := registry.NewDefault()
	e, ok := reg.Lookup(pqc.SuiteID(len(os.Args)))
	fmt.Println(len(reg.List()), ok, e.Name)
}
`
)

func binaryIsolationProbes() []binaryProbeSpec {
	baseForbidden := []string{
		"/sntrup.", "/hqc.", "/frodo.", "/mceliece.",
		"/lms.", "/xmss.", "/sign/exp/",
	}
	noPublicCascade := append([]string{"gosuda.org/pqc/cascade.", "gosuda.org/pqc/cascade/"}, baseForbidden...)
	return []binaryProbeSpec{
		{name: "secretbox", forbidden: append([]string{"/mldsa.", "/slhdsa.", "/mlkem.", "/cascade."}, baseForbidden...), mainGo: secretboxProbeMainGo},
		{name: "xwing", forbidden: append([]string{"/mldsa.", "/slhdsa.", "/cascade."}, baseForbidden...), mainGo: xwingProbeMainGo},
		{name: "sealbox", forbidden: noPublicCascade, mainGo: sealboxProbeMainGo},
		{name: "authbox", forbidden: noPublicCascade, mainGo: authboxProbeMainGo},
		{name: "cascade", forbidden: baseForbidden, mainGo: cascadeProbeMainGo},
		{name: "registry", forbidden: baseForbidden, mainGo: registryProbeMainGo},
	}
}

func writeIsoModuleBase(tmpDir, absRoot string) error {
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
	if sumBytes, err := os.ReadFile(filepath.Join(absRoot, "go.sum")); err == nil { //nolint:gosec // repo root go.sum
		if err := os.WriteFile(filepath.Join(tmpDir, "go.sum"), sumBytes, 0o600); err != nil { //nolint:gosec // temp isolation dir
			return err
		}
	}
	return os.WriteFile(filepath.Join(tmpDir, "go.mod"), []byte(goMod), 0o600)
}

func checkSingleBinaryProbe(ctx context.Context, tmpDir string, probe binaryProbeSpec) error {
	probeDir := filepath.Join(tmpDir, probe.name)
	if err := os.MkdirAll(probeDir, 0o750); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(probeDir, "main.go"), []byte(probe.mainGo), 0o600); err != nil {
		return err
	}
	binPath := filepath.Join(tmpDir, probe.name+"_iso")
	buildCmd := exec.CommandContext(ctx, "go", "build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=", "-o", binPath, "./"+probe.name) //nolint:gosec // temp isolation binary
	buildCmd.Dir = tmpDir
	buildCmd.Env = append(os.Environ(), "CGO_ENABLED=0", "GOWORK=off")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("isolation build %s binary: %w\n%s", probe.name, err, string(out))
	}
	nmCmd := exec.CommandContext(ctx, "go", "tool", "nm", binPath) //nolint:gosec // temp isolation binary
	nmOut, err := nmCmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("isolation nm %s binary: %w\n%s", probe.name, err, string(nmOut))
	}
	symbols := string(nmOut)
	for _, forbidden := range probe.forbidden {
		if strings.Contains(symbols, forbidden) {
			return fmt.Errorf("isolation violation: %s binary links forbidden symbol %q", probe.name, forbidden)
		}
	}
	return nil
}

func checkBinaryIsolation(ctx context.Context, repoRoot string) error {
	absRoot, err := filepath.Abs(repoRoot)
	if err != nil {
		return err
	}
	tmpDir, err := os.MkdirTemp("", "ctaudit-iso-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmpDir)

	if err := writeIsoModuleBase(tmpDir, absRoot); err != nil {
		return err
	}
	for _, probe := range binaryIsolationProbes() {
		if err := checkSingleBinaryProbe(ctx, tmpDir, probe); err != nil {
			return err
		}
	}
	return nil
}
