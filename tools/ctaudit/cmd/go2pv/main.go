// Command go2pv extracts production Go protocol SSA across 14 packages in a
// single pass, proves public API VTA reachability, and generates or verifies
// the 40 shipped ProVerif models, manifest.txt, and ssa-schedule.json.
package main

import (
	"bytes"
	"flag"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/emit"
	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/extract"
)

type cliArgs struct {
	mode     string
	repoRoot string
	specDir  string
	outDir   string
}

func main() {
	if err := run(os.Args[1:]); err != nil {
		fmt.Fprintf(os.Stderr, "go2pv: %v\n", err)
		os.Exit(1)
	}
}

func parseArgs(args []string) (cliArgs, error) {
	if len(args) < 1 {
		return cliArgs{}, fmt.Errorf("usage: go2pv <generate|verify> [--repo-root DIR] [--spec-dir DIR] [--out DIR]")
	}
	mode := args[0]
	if mode != "generate" && mode != "verify" {
		return cliArgs{}, fmt.Errorf("unknown subcommand %q (want generate or verify)", mode)
	}
	fsFlags := flag.NewFlagSet("go2pv "+mode, flag.ContinueOnError)
	repoRoot := fsFlags.String("repo-root", ".", "repository root directory")
	specDir := fsFlags.String("spec-dir", "", "protocol YAML spec directory (default <repo-root>/spec/protocol)")
	outDir := fsFlags.String("out", "", "output directory (default <repo-root>/verify/proverif/generated)")
	if err := fsFlags.Parse(args[1:]); err != nil {
		return cliArgs{}, err
	}
	if fsFlags.NArg() != 0 {
		return cliArgs{}, fmt.Errorf("unexpected positional arguments: %v", fsFlags.Args())
	}
	cleanRoot := filepath.Clean(*repoRoot)
	sd := *specDir
	if sd == "" {
		sd = filepath.Join(cleanRoot, "spec", "protocol")
	}
	od := *outDir
	if od == "" {
		od = filepath.Join(cleanRoot, "verify", "proverif", "generated")
	}
	return cliArgs{mode: mode, repoRoot: cleanRoot, specDir: sd, outDir: od}, nil
}

func run(args []string) error {
	cfg, err := parseArgs(args)
	if err != nil {
		return err
	}
	prog, specs, err := extract.Extract(cfg.repoRoot, cfg.specDir)
	if err != nil {
		return err
	}
	out, err := emit.EmitAll(prog, specs)
	if err != nil {
		return err
	}
	expected := expectedFiles(out)
	if cfg.mode == "generate" {
		return writeOutputs(cfg.outDir, expected)
	}
	return verifyOutputs(cfg.outDir, expected)
}

func expectedFiles(out *emit.Output) map[string][]byte {
	files := make(map[string][]byte, len(out.Models)+2)
	for _, m := range out.Models {
		files[m.Filename] = m.Content
	}
	files["manifest.txt"] = out.Manifest
	files["ssa-schedule.json"] = out.ScheduleJSON
	return files
}

func writeOutputs(outDir string, expected map[string][]byte) error {
	if err := os.MkdirAll(outDir, 0o750); err != nil {
		return fmt.Errorf("mkdir %s: %w", outDir, err)
	}
	names := make([]string, 0, len(expected))
	for k := range expected {
		names = append(names, k)
	}
	slices.Sort(names)
	for _, name := range names {
		if err := writeIfChanged(filepath.Join(outDir, name), expected[name]); err != nil {
			return err
		}
	}
	return removeOrphanPVFiles(outDir, expected)
}

func writeIfChanged(path string, data []byte) error {
	if prev, err := os.ReadFile(path); err == nil && bytes.Equal(prev, data) { //nolint:gosec // CLI generator target file
		return nil
	}
	return os.WriteFile(path, data, 0o600)
}

func removeOrphanPVFiles(outDir string, expected map[string][]byte) error {
	entries, err := os.ReadDir(outDir)
	if err != nil {
		return fmt.Errorf("read %s: %w", outDir, err)
	}
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".pv") {
			continue
		}
		if _, keep := expected[e.Name()]; !keep {
			if err := os.Remove(filepath.Join(outDir, e.Name())); err != nil {
				return fmt.Errorf("remove orphan %s: %w", e.Name(), err)
			}
		}
	}
	return nil
}

func verifyOutputs(outDir string, expected map[string][]byte) error {
	if err := checkNoOrphansOrNested(outDir, expected); err != nil {
		return err
	}
	names := make([]string, 0, len(expected))
	for k := range expected {
		names = append(names, k)
	}
	slices.Sort(names)
	for _, name := range names {
		got, err := os.ReadFile(filepath.Join(outDir, name)) //nolint:gosec // CLI verifier target file
		if err != nil {
			return fmt.Errorf("missing generated file %s (run make go2pv): %w", name, err)
		}
		if !bytes.Equal(got, expected[name]) {
			return fmt.Errorf("generated file %s is stale or drifted from Go SSA (run make go2pv)", name)
		}
	}
	return nil
}

func checkNoOrphansOrNested(outDir string, expected map[string][]byte) error {
	return filepath.WalkDir(outDir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if path == outDir {
			return nil
		}
		rel, relErr := filepath.Rel(outDir, path)
		if relErr != nil {
			return relErr
		}
		rel = filepath.ToSlash(rel)
		if d.IsDir() {
			return fmt.Errorf("unexpected nested directory %s in %s", rel, outDir)
		}
		if _, ok := expected[rel]; !ok {
			return fmt.Errorf("unexpected orphan file %s in %s", rel, outDir)
		}
		return nil
	})
}
