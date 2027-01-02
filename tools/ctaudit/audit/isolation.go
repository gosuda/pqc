package audit

import (
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/build"
	"go/parser"
	"go/token"
	"io/fs"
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
//     (internal/kemtest, internal/acvptest, sign/stateful/statefultest, sign/exp/internal/sigtest) or testing.
//  3. Baseline packages (sealbox, authbox, cascade, secretbox, kem/hybrid/xwing, registry)
//     never transitively depend on conservative KEMs or stateful hash signature packages,
//     kem/hybrid/xwing never depends on sign/mldsa or sign/slhdsa, and secretbox, sealbox,
//     authbox, and kem/hybrid/xwing never depend on gosuda.org/pqc/cascade.
//  4. Root direct requires and runtime dependency modules remain restricted to
//     gosuda.org/pqc, golang.org/x/sys, and golang.org/x/crypto (chacha20poly1305 only).
//  5. KAT-only code stays out of default builds, and standalone interoperability test modules
//     and their dependencies stay out of the workspace.
//  6. Standalone binaries for secretbox, xwing, sealbox, authbox, cascade, and registry link zero heavy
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
	if err := checkKATIsolation(ctx, repoRoot); err != nil {
		return err
	}
	if err := checkWorkspaceIsolation(ctx, repoRoot); err != nil {
		return err
	}
	return checkBinaryIsolation(ctx, repoRoot)
}

const (
	expPrefix   = "gosuda.org/pqc/sign/exp"
	katTag      = "pqckat"
	packageTmpl = `{{.ImportPath}}|{{join .Deps ","}}|{{join .Imports ","}}|{{join .TestImports ","}}|{{join .XTestImports ","}}`
)

var (
	workspaceModules = [...]string{".", "test/diffuzz", "tools/ctaudit", "tools/go2lean", "tools/pqcgen", "tools/pqctv"}
	rootBuildTags    = [...]string{"", katTag}
)

func isolationGoCommand(ctx context.Context, dir string, args ...string) *exec.Cmd {
	cmd := exec.CommandContext(ctx, "go", args...) //nolint:gosec // fixed internal go commands
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOWORK=off", "GOFLAGS=", "GOEXPERIMENT=", "CGO_ENABLED=0")
	return cmd
}

func checkPackageIsolationRules(ctx context.Context, repoRoot string) error {
	if err := requireIsolationRegularFile(filepath.Join(repoRoot, "go.mod")); err != nil {
		return err
	}
	for _, tags := range rootBuildTags {
		if err := checkListedPackages(ctx, repoRoot, tags, true); err != nil {
			return err
		}
	}
	for _, dir := range workspaceModules[1:] {
		if err := checkListedPackages(ctx, filepath.Join(repoRoot, dir), "", false); err != nil {
			return err
		}
	}
	return nil
}

func checkListedPackages(ctx context.Context, modDir, tags string, rootModule bool) error {
	cmd := isolationGoCommand(ctx, modDir, "list", "-tags="+tags, "-f", packageTmpl, "./...")
	out, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("isolation go list in %s (tags %q): %w%s", modDir, tags, err, isolationGoStderr(err))
	}
	for line := range strings.Lines(string(out)) {
		if err := checkPackageRecord(line, rootModule); err != nil {
			return err
		}
	}
	return nil
}

func checkPackageRecord(line string, rootModule bool) error {
	fields := strings.Split(strings.TrimSpace(line), "|")
	if len(fields) != 5 || fields[0] == "" {
		return fmt.Errorf("isolation go list: invalid package record %q", line)
	}
	pkg := fields[0]
	if !rootModule || !matchesPkgPrefix(pkg, expPrefix) {
		for _, list := range fields[1:] {
			if err := checkForbiddenDep(pkg, list, expPrefix); err != nil {
				return err
			}
		}
	}
	if rootModule {
		return checkRootPackageDeps(pkg, fields[1], fields[2])
	}
	return nil
}

func isolationGoStderr(err error) string {
	if exit, ok := errors.AsType[*exec.ExitError](err); ok && len(exit.Stderr) != 0 {
		return "\n" + string(exit.Stderr)
	}
	return ""
}

func checkForbiddenDep(pkg, deps, forbidden string) error {
	for dep := range strings.SplitSeq(deps, ",") {
		if matchesPkgPrefix(dep, forbidden) {
			return fmt.Errorf("isolation violation: %s depends on forbidden %s", pkg, dep)
		}
	}
	return nil
}

func checkRootPackageDeps(pkg, deps, imports string) error {
	const sigtest = "gosuda.org/pqc/sign/exp/internal/sigtest"
	const statefultest = "gosuda.org/pqc/sign/stateful/statefultest"
	for _, rule := range [...]struct{ forbidden, skip string }{
		{"gosuda.org/pqc/internal/kemtest", "gosuda.org/pqc/internal/kemtest"},
		{"gosuda.org/pqc/internal/acvptest", "gosuda.org/pqc/internal/acvptest"},
		{statefultest, statefultest},
		{sigtest, sigtest},
	} {
		if !matchesPkgPrefix(pkg, rule.skip) {
			if err := checkForbiddenDep(pkg, deps, rule.forbidden); err != nil {
				return err
			}
		}
	}
	if pkg != sigtest && pkg != statefultest {
		if err := checkForbiddenDep(pkg, deps, "testing"); err != nil {
			return err
		}
	}
	if err := checkBaselinePackageDeps(pkg, deps); err != nil {
		return err
	}
	return checkRootXCryptoImports(pkg, imports)
}

type baselineDepRule struct {
	pkgPrefixes       []string
	forbiddenPrefixes []string
}

var conservativeAndStateful = []string{
	"gosuda.org/pqc/kem/sntrup",
	"gosuda.org/pqc/kem/hqc",
	"gosuda.org/pqc/kem/frodo",
	"gosuda.org/pqc/kem/mceliece",
	"gosuda.org/pqc/sign/stateful/lms",
	"gosuda.org/pqc/sign/stateful/xmss",
}

var baselineDepRules = []baselineDepRule{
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

func matchesAnyPkgPrefix(pkg string, prefixes []string) bool {
	for _, p := range prefixes {
		if matchesPkgPrefix(pkg, p) {
			return true
		}
	}
	return false
}

func checkBaselinePackageDeps(pkg, depsStr string) error {
	for _, r := range baselineDepRules {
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
	for _, tags := range rootBuildTags {
		if err := checkRootRuntimeDepModules(ctx, repoRoot, tags); err != nil {
			return err
		}
	}
	return nil
}

func checkRootDirectRequires(ctx context.Context, repoRoot string) error {
	cmd := isolationGoCommand(ctx, repoRoot, "list", "-m", "-f", "{{if not .Indirect}}{{.Path}}{{end}}", "all")
	out, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("isolation direct requires: %w%s", err, isolationGoStderr(err))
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

func checkRootRuntimeDepModules(ctx context.Context, repoRoot, tags string) error {
	cmd := isolationGoCommand(ctx, repoRoot, "list", "-tags="+tags, "-f", "{{if .Module}}{{.Module.Path}}{{end}}", "-deps", "./...")
	out, err := cmd.Output()
	if err != nil {
		return fmt.Errorf("isolation runtime deps (tags %q): %w%s", tags, err, isolationGoStderr(err))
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

func checkRootXCryptoImports(pkg, imports string) error {
	for imp := range strings.SplitSeq(imports, ",") {
		if matchesPkgPrefix(imp, "golang.org/x/crypto") && imp != "golang.org/x/crypto/chacha20poly1305" {
			return fmt.Errorf("isolation violation: %s imports disallowed x/crypto package %q", pkg, imp)
		}
	}
	return nil
}

func matchesPkgPrefix(pkg, prefix string) bool {
	return prefix != "" && (pkg == prefix || strings.HasPrefix(pkg, prefix+"/"))
}

func checkKATIsolation(ctx context.Context, repoRoot string) error {
	cleanRoot := filepath.Clean(repoRoot)
	return filepath.WalkDir(cleanRoot, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if err := ctx.Err(); err != nil {
			return err
		}
		if d.Type()&fs.ModeSymlink != 0 {
			return fmt.Errorf("isolation violation: symbolic link %s", path)
		}
		if d.IsDir() {
			return shouldSkipDITDir(cleanRoot, path, d.Name())
		}
		switch {
		case isNonTestGoFile(d.Name()):
			return checkKATGoFile(path, d.Name())
		case strings.HasSuffix(d.Name(), ".s"):
			return checkKATAsmFile(path)
		}
		return nil
	})
}

func checkKATGoFile(path, name string) error {
	file, err := parser.ParseFile(token.NewFileSet(), path, nil, parser.ParseComments|parser.SkipObjectResolution)
	if err != nil {
		return fmt.Errorf("isolation parse %s: %w", path, err)
	}
	dirs, err := extractASTBuildDirectives(file)
	if err != nil {
		return fmt.Errorf("isolation parse %s: %w", path, err)
	}

	if strings.HasSuffix(name, "_pqckat.go") {
		return checkKATOnlyGoFile(path, file, dirs)
	}
	return checkOrdinaryGoFile(path, file, dirs)
}

func checkOrdinaryGoFile(path string, file *ast.File, dirs []astBuildDirective) error {
	for _, dir := range dirs {
		if constraintExprHasTag(dir.expr, katTag) {
			return fmt.Errorf("isolation violation: pqckat build tag outside a _pqckat.go file: %s", path)
		}
	}
	for _, decl := range file.Decls {
		if fn, ok := decl.(*ast.FuncDecl); ok && strings.Contains(fn.Name.Name, "ForKAT") {
			return fmt.Errorf("isolation violation: %s declares %s outside a _pqckat.go file", path, fn.Name.Name)
		}
	}
	return nil
}

func checkKATOnlyGoFile(path string, file *ast.File, dirs []astBuildDirective) error {
	if len(dirs) != 1 || !dirs[0].isGoBuild || dirs[0].attachedToPkg || dirs[0].text != "//go:build pqckat" {
		return fmt.Errorf("isolation violation: %s must have exactly //go:build pqckat, separated from the package clause", path)
	}
	if err := checkKATDeclarations(path, file); err != nil {
		return err
	}
	return checkKATMatchFile(path)
}

func checkKATDeclarations(path string, file *ast.File) error {
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *ast.FuncDecl:
			if d.Recv == nil && d.Name.Name == "init" {
				return fmt.Errorf("isolation violation: %s declares func init", path)
			}
		case *ast.GenDecl:
			if d.Tok == token.VAR {
				return fmt.Errorf("isolation violation: %s declares a package-level var", path)
			}
		}
	}
	return nil
}

func checkKATMatchFile(path string) error {
	dir, name := filepath.Split(path)
	buildCtx := build.Context{
		GOOS: "linux", GOARCH: "amd64", CgoEnabled: false, Compiler: "gc",
		ReleaseTags: build.Default.ReleaseTags,
	}
	for _, tags := range rootBuildTags {
		if tags != "" {
			buildCtx.BuildTags = []string{tags}
		}
		match, err := buildCtx.MatchFile(dir, name)
		if err != nil {
			return fmt.Errorf("isolation MatchFile %s (tags %q): %w", path, tags, err)
		}
		if match != (tags == katTag) {
			return fmt.Errorf("isolation violation: MatchFile %s (tags %q) = %t", path, tags, match)
		}
	}
	return nil
}

func checkKATAsmFile(path string) error {
	raw, err := os.ReadFile(path) //nolint:gosec // audited repository assembly file
	if err != nil {
		return fmt.Errorf("isolation read %s: %w", path, err)
	}
	dirs, err := extractAsmBuildDirectives(string(raw))
	if err != nil {
		return fmt.Errorf("isolation parse %s: %w", path, err)
	}
	for _, expr := range dirs {
		if constraintExprHasTag(expr, katTag) {
			return fmt.Errorf("isolation violation: pqckat build tag in assembly file %s", path)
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
	ss, ct, err := dk.PublicKey().Encapsulate()
	if err != nil { panic(err) }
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
	cli, err := cascade.NewClient(cascade.ClientConfig{Identity:cliID, Peer:cascade.PinnedPeer(srvID.PublicKey())})
	if err != nil { panic(err) }
	defer cli.Destroy()
	srv, err := cascade.NewServer(cascade.ServerConfig{Identity:srvID, Peer:cascade.PinnedPeer(cliID.PublicKey())})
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
	b := registry.NewBuilder()
	if err := b.AddBaseline(); err != nil { panic(err) }
	reg := b.Build()
	e, ok := reg.Lookup(pqc.SuiteID(len(os.Args)))
	fmt.Println(len(reg.List()), ok, e.Name)
}
`
)

func binaryIsolationProbes() []binaryProbeSpec {
	baseForbidden := []string{
		"/sntrup.", "/hqc.", "/frodo.", "/mceliece.",
		"/lms.", "/xmss.", "/sign/exp/", "ForKAT",
	}
	noPublicCascade := append([]string{"gosuda.org/pqc/cascade.", "gosuda.org/pqc/cascade/"}, baseForbidden...)
	return []binaryProbeSpec{
		{name: "secretbox", forbidden: append([]string{"/mldsa.", "/slhdsa.", "/mlkem.", "/cascade."}, baseForbidden...), mainGo: secretboxProbeMainGo},
		{name: "xwing", forbidden: append([]string{"/mldsa.", "/slhdsa.", "/cascade."}, baseForbidden...), mainGo: xwingProbeMainGo},
		{name: "sealbox", forbidden: noPublicCascade, mainGo: sealboxProbeMainGo},
		{name: "authbox", forbidden: append([]string{"/slhdsa."}, noPublicCascade...), mainGo: authboxProbeMainGo},
		{name: "cascade", forbidden: baseForbidden, mainGo: cascadeProbeMainGo},
		{name: "registry", forbidden: append([]string{"/slhdsa."}, baseForbidden...), mainGo: registryProbeMainGo},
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
	goMod := fmt.Sprintf("module iso\ngo 1.27.0\nrequire (\n\tgolang.org/x/crypto %s\n\tgolang.org/x/sys %s\n\tgosuda.org/pqc v0.0.0\n)\nreplace gosuda.org/pqc => %s\n", xCryptoVer, xSysVer, filepath.ToSlash(absRoot))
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
	buildCmd := isolationGoCommand(ctx, tmpDir, "build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=", "-o", binPath, "./"+probe.name)
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("isolation build %s binary: %w\n%s", probe.name, err, string(out))
	}
	nmCmd := isolationGoCommand(ctx, tmpDir, "tool", "nm", binPath)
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
