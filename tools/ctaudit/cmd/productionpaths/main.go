// Command productionpaths inventories consumer builds, checks linked backend anchors,
// and verifies VTA SSA reachability from production entrypoints to Lean-verified cores.
package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"strings"
)

const (
	module = "gosuda.org/pqc"
	schema = 1
)

type configuration struct {
	GOOS     string   `json:"goos"`
	GOARCH   string   `json:"goarch"`
	WordBits int      `json:"word_bits"`
	Endian   string   `json:"endian"`
	Tags     []string `json:"tags"`
}

// These are the cross-build platforms in the production verification matrix.
var platforms = [...]string{
	"linux/amd64", "linux/arm64", "linux/386", "linux/riscv64", "linux/s390x", "linux/ppc64",
	"darwin/arm64", "darwin/amd64", "windows/amd64", "wasip1/wasm",
}

func config(platform, tag string) configuration {
	goos, arch, _ := strings.Cut(platform, "/")
	c := configuration{GOOS: goos, GOARCH: arch, WordBits: 64, Endian: "little", Tags: []string{}}
	switch arch {
	case "386":
		c.WordBits = 32
	case "s390x", "ppc64":
		c.Endian = "big"
	}
	if tag != "" {
		c.Tags = append(c.Tags, tag)
	}
	return c
}

func main() {
	if err := run(os.Args[1:], os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

type options struct {
	policy, output, box, cascade, target, tags string
	inventory, checkReachability               bool
}

func parseOptions(args []string) (options, error) {
	var o options
	f := flag.NewFlagSet("productionpaths", flag.ContinueOnError)
	f.StringVar(&o.policy, "manifest", "verify/production.yml", "reviewed production backend policy")
	f.StringVar(&o.output, "out", "", "write JSON evidence to this file instead of stdout")
	f.StringVar(&o.box, "box", "", "unmodified native Box probe executable")
	f.StringVar(&o.cascade, "cascade", "", "unmodified native Cascade probe executable")
	f.BoolVar(&o.inventory, "inventory", false, "collect compiled packages and dispatch SSA")
	f.BoolVar(&o.checkReachability, "check-reachability", false, "verify VTA SSA call-graph reachability from manifest anchors to Lean refinement symbols")
	f.StringVar(&o.target, "target", "", "inventory only the specified GOOS/GOARCH")
	f.StringVar(&o.tags, "tags", "", "inventory build tags (empty or purego)")
	if err := f.Parse(args); err != nil {
		return o, err
	}
	if f.NArg() != 0 || (o.tags != "" && o.tags != "purego") {
		return o, errors.New("unexpected positional arguments or build tags")
	}
	return o, nil
}

func run(args []string, stdout io.Writer) error {
	o, err := parseOptions(args)
	if errors.Is(err, flag.ErrHelp) {
		return nil
	}
	if err != nil {
		return err
	}
	if !supportedVersion(runtime.Version()) {
		return fmt.Errorf("unsupported Go version %s", runtime.Version())
	}
	m, err := readPolicy(o.policy)
	if err != nil {
		return err
	}
	report, err := o.collect(m)
	if err != nil {
		return err
	}
	if o.output == "" {
		return json.NewEncoder(stdout).Encode(report)
	}
	data, err := json.Marshal(report)
	if err != nil {
		return err
	}
	return writeReport(o.output, append(data, '\n'))
}

func (o options) collect(m *policy) (any, error) {
	if o.checkReachability {
		if o.hasOtherModeFlags() {
			return nil, errors.New("check-reachability is mutually exclusive with -inventory, -box, -cascade, -target, and -tags")
		}
		return checkReachability(m, o.policy)
	}
	if o.inventory {
		if o.box != "" || o.cascade != "" {
			return nil, errors.New("inventory does not accept linked binary inputs")
		}
		return collectInventory(m, o.target, o.tags)
	}
	if o.hasInvalidNativeFlags() {
		return nil, errors.New("native mode requires -box and -cascade; -target and -tags are inventory-only")
	}
	return collectNative(m, o.box, o.cascade)
}

func (o options) hasOtherModeFlags() bool {
	return o.inventory || o.box != "" || o.cascade != "" || o.target != "" || o.tags != ""
}

func (o options) hasInvalidNativeFlags() bool {
	return o.box == "" || o.cascade == "" || o.tags != "" || o.target != ""
}

// The caller chooses the input; constrain its leaf to the declared directory.
func openInput(path string) (*os.File, error) {
	r, err := os.OpenRoot(filepath.Dir(path))
	if err != nil {
		return nil, err
	}
	defer r.Close()
	return r.Open(filepath.Base(path))
}

func writeReport(path string, data []byte) error {
	r, err := os.OpenRoot(filepath.Dir(path))
	if err != nil {
		return err
	}
	defer r.Close()
	return r.WriteFile(filepath.Base(path), data, 0o600)
}

func supportedVersion(version string) bool {
	return strings.HasPrefix(version, "go1.27.")
}
