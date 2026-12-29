// Command go2lean translates pure fixed-width Go cryptographic cores declared in
// verify/go2lean.yml into total, deterministic Lean 4.16 modules under Spec.GoModel.
package main

import (
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"

	"gosuda.org/pqc/tools/go2lean/internal/emit"
	"gosuda.org/pqc/tools/go2lean/internal/extract"
	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
	"gosuda.org/pqc/tools/go2lean/internal/manifest"
)

// RunSummary reports verification and code generation metrics for a workspace run.
type RunSummary struct {
	Units          int
	Funcs          int
	Consts         int
	Tables         int
	Types          int
	RuntimeHelpers []string
}

func main() {
	if err := runCLI(os.Args[1:], os.Stdout, os.Stderr); err != nil {
		fmt.Fprintf(os.Stderr, "%v\n", err)
		os.Exit(1)
	}
}

func runCLI(args []string, stdout, stderr io.Writer) error {
	if len(args) == 0 {
		return fmt.Errorf("go2lean: usage: go2lean <generate|verify-soundness> [flags]")
	}
	switch args[0] {
	case "generate":
		return runGenerateCmd(args[1:], stdout, stderr)
	case "verify-soundness":
		return runVerifyCmd(args[1:], stdout, stderr)
	default:
		return fmt.Errorf("go2lean: unknown subcommand %q (want generate or verify-soundness)", args[0])
	}
}

func runGenerateCmd(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("generate", flag.ContinueOnError)
	fs.SetOutput(stderr)
	cfgPath := fs.String("config", "verify/go2lean.yml", "path to go2lean manifest YAML")
	repoRoot := fs.String("repo-root", ".", "path to target Go module root")
	outDir := fs.String("out", "spec/lean4/Spec/GoModel", "output directory for generated unit Lean files")
	umbrella := fs.String("umbrella", "", "optional override path for umbrella GoModel.lean")
	if err := fs.Parse(args); err != nil {
		return err
	}
	summary, err := Generate(*cfgPath, *repoRoot, *outDir, *umbrella)
	if err != nil {
		return err
	}
	_, _ = fmt.Fprintf(stdout, "go2lean: generated %d units (%d funcs, %d consts, %d tables, %d types)\n",
		summary.Units, summary.Funcs, summary.Consts, summary.Tables, summary.Types)
	return nil
}

func runVerifyCmd(args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("verify-soundness", flag.ContinueOnError)
	fs.SetOutput(stderr)
	cfgPath := fs.String("config", "verify/go2lean.yml", "path to go2lean manifest YAML")
	repoRoot := fs.String("repo-root", ".", "path to target Go module root")
	if err := fs.Parse(args); err != nil {
		return err
	}
	summary, err := VerifySoundness(*cfgPath, *repoRoot)
	if err != nil {
		return err
	}
	_, _ = fmt.Fprintf(stdout, "go2lean: verified %d units (%d funcs, %d consts, %d tables, %d types)\n",
		summary.Units, summary.Funcs, summary.Consts, summary.Tables, summary.Types)
	return nil
}

// VerifySoundness parses the manifest, loads all target Go packages, enforces the
// Go2Lean-Pure soundness subset, and verifies that every unit emits cleanly with zero
// forbidden Lean tokens without writing files to disk.
func VerifySoundness(cfgPath, repoRoot string) (RunSummary, error) {
	wsIR, results, _, err := buildAndEmit(cfgPath, repoRoot)
	if err != nil {
		return RunSummary{}, err
	}
	return summarize(wsIR, results), nil
}

var handwrittenLeanFiles = map[string]bool{
	"Runtime.lean":   true,
	"StdCrypto.lean": true,
}

// Generate verifies soundness and writes all generated Lean 4 unit modules and the
// umbrella GoModel.lean file deterministically to disk, pruning stale generated files.
func Generate(cfgPath, repoRoot, outDir, umbrellaPath string) (RunSummary, error) {
	wsIR, results, umbrellaSrc, err := buildAndEmit(cfgPath, repoRoot)
	if err != nil {
		return RunSummary{}, err
	}
	if err := os.MkdirAll(outDir, 0o750); err != nil {
		return RunSummary{}, fmt.Errorf("go2lean: mkdir %s: %w", outDir, err)
	}
	generated := make(map[string]bool, len(results))
	for _, res := range results {
		generated[res.FileName] = true
		dst := filepath.Join(outDir, res.FileName)
		if err := os.WriteFile(dst, []byte(res.Source), 0o600); err != nil {
			return RunSummary{}, fmt.Errorf("go2lean: write %s: %w", res.FileName, err)
		}
	}
	if err := pruneStaleLeanFiles(outDir, generated); err != nil {
		return RunSummary{}, err
	}
	umbPath := umbrellaPath
	if umbPath == "" {
		cleanOut := filepath.Clean(outDir)
		umbPath = filepath.Join(filepath.Dir(cleanOut), filepath.Base(cleanOut)+".lean")
	}
	if err := os.WriteFile(umbPath, []byte(umbrellaSrc), 0o600); err != nil {
		return RunSummary{}, fmt.Errorf("go2lean: write umbrella: %w", err)
	}
	return summarize(wsIR, results), nil
}

func pruneStaleLeanFiles(outDir string, generated map[string]bool) error {
	entries, err := os.ReadDir(outDir)
	if err != nil {
		return fmt.Errorf("go2lean: read output dir: %w", err)
	}
	for _, ent := range entries {
		if ent.IsDir() {
			continue
		}
		name := ent.Name()
		if filepath.Ext(name) != ".lean" || generated[name] || handwrittenLeanFiles[name] {
			continue
		}
		if err := os.Remove(filepath.Join(outDir, name)); err != nil {
			return fmt.Errorf("go2lean: remove stale %s: %w", name, err)
		}
	}
	return nil
}

func buildAndEmit(cfgPath, repoRoot string) (*ir.WorkspaceIR, []emit.UnitResult, string, error) {
	m, err := manifest.Parse(cfgPath)
	if err != nil {
		return nil, nil, "", err
	}
	ws, err := loader.Load(repoRoot, m)
	if err != nil {
		return nil, nil, "", err
	}
	wsIR, err := extract.Build(ws)
	if err != nil {
		return nil, nil, "", err
	}
	results := make([]emit.UnitResult, 0, len(wsIR.Units))
	for _, u := range wsIR.Units {
		res, err := emit.EmitUnit(u, wsIR.Summaries)
		if err != nil {
			return nil, nil, "", err
		}
		results = append(results, res)
	}
	umbrellaSrc, err := emit.EmitUmbrella(m, wsIR.Units)
	if err != nil {
		return nil, nil, "", err
	}
	return wsIR, results, umbrellaSrc, nil
}

func summarize(wsIR *ir.WorkspaceIR, results []emit.UnitResult) RunSummary {
	rtSet := make(map[string]bool)
	var sum RunSummary
	sum.Units = len(wsIR.Units)
	for _, u := range wsIR.Units {
		sum.Funcs += len(u.Funcs)
		sum.Consts += len(u.Consts)
		sum.Tables += len(u.Tables)
		sum.Types += len(u.Types)
	}
	for _, r := range results {
		for _, h := range r.RuntimeHelpers {
			rtSet[h] = true
		}
	}
	helpers := make([]string, 0, len(rtSet))
	for h := range rtSet {
		helpers = append(helpers, h)
	}
	sort.Strings(helpers)
	sum.RuntimeHelpers = helpers
	return sum
}
