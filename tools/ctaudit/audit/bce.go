package audit

import (
	"bufio"
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
)

var bceLineRe = regexp.MustCompile(`^(.+\.go):(\d+):\d+: Found Is(?:Slice)?InBounds`)

type auditTarget struct {
	goos   string
	goarch string
	tags   string
	goexp  string
}

// bceTarget aliases auditTarget to keep sibling audit files compiling unchanged.
type bceTarget = auditTarget

var bceTargets = []auditTarget{
	{goos: "linux", goarch: "amd64"},
	{goos: "linux", goarch: "arm64"},
	{goos: "linux", goarch: "386"},
	{goos: "linux", goarch: "amd64", tags: "purego"},
	{goos: "linux", goarch: "amd64", goexp: "simd"},
	{goos: "linux", goarch: "arm64", goexp: "simd"},
	{goos: "darwin", goarch: "arm64"},
	{goos: "windows", goarch: "amd64"},
}

func (t auditTarget) effectiveGOOS() string {
	if t.goos != "" {
		return t.goos
	}
	return "linux"
}

func (t auditTarget) env() []string {
	env := append(os.Environ(), "CGO_ENABLED=0", "GOOS="+t.effectiveGOOS(), "GOARCH="+t.goarch)
	if t.goexp != "" {
		env = append(env, "GOEXPERIMENT="+t.goexp)
	}
	return env
}

func (t auditTarget) label() string {
	base := t.effectiveGOOS() + "/" + t.goarch
	switch {
	case t.tags != "" && t.goexp != "":
		return fmt.Sprintf("%s (%s, %s)", base, t.tags, t.goexp)
	case t.tags != "":
		return fmt.Sprintf("%s (%s)", base, t.tags)
	case t.goexp != "":
		return fmt.Sprintf("%s (%s)", base, t.goexp)
	default:
		return base
	}
}

type auditTargetRunner struct {
	cancel  context.CancelFunc
	targets []auditTarget
	next    atomic.Int64
	fn      func(context.Context, auditTarget) error
	mu      sync.Mutex
	// +checklocks:mu
	firstErr error
}

func (r *auditTargetRunner) work(ctx context.Context) {
	for {
		if ctx.Err() != nil {
			return
		}
		idx := int(r.next.Add(1) - 1)
		if idx >= len(r.targets) {
			return
		}
		err := r.fn(ctx, r.targets[idx])
		if err == nil {
			continue
		}
		r.mu.Lock()
		isFirst := r.firstErr == nil
		if isFirst {
			r.firstErr = err
		}
		r.mu.Unlock()
		if isFirst {
			r.cancel()
		}
		return
	}
}

func runAuditTargets(ctx context.Context, targets []auditTarget, maxWorkers int, fn func(context.Context, auditTarget) error) error {
	if len(targets) == 0 {
		return nil
	}
	const maxAllowedWorkers = 3
	workers := max(1, min(maxWorkers, len(targets), maxAllowedWorkers))
	runCtx, cancel := context.WithCancel(ctx)
	defer cancel()

	runner := &auditTargetRunner{
		cancel:  cancel,
		targets: targets,
		fn:      fn,
	}
	var wg sync.WaitGroup
	wg.Go(func() { runner.work(runCtx) })
	if workers >= 2 {
		wg.Go(func() { runner.work(runCtx) })
	}
	if workers >= 3 {
		wg.Go(func() { runner.work(runCtx) })
	}
	wg.Wait()
	runner.mu.Lock()
	firstErr := runner.firstErr
	runner.mu.Unlock()
	return firstErr
}

type pkgCompiledInfo struct {
	impPath string
	dir     string
	goFiles []string
	export  string
}

// CheckBCE runs the Go compiler's check_bce pass across amd64, arm64, 386, and purego builds
// on EVERY compiled function in target packages (build-tag aware, zero package exclusions).
func CheckBCE(ctx context.Context, repoRoot string, pkgPatterns []string) error {
	if len(pkgPatterns) == 0 {
		return nil
	}
	return runAuditTargets(ctx, bceTargets, objdumpMaxWorkers, func(runCtx context.Context, tgt auditTarget) error {
		if err := checkBCETarget(runCtx, repoRoot, pkgPatterns, tgt); err != nil {
			return fmt.Errorf("bce[%s]: %w", tgt.label(), err)
		}
		return nil
	})
}

func checkBCETarget(ctx context.Context, repoRoot string, pkgPatterns []string, tgt auditTarget) error {
	pkgInfos, err := listCompiledPkgs(ctx, repoRoot, pkgPatterns, tgt)
	if err != nil {
		return err
	}
	out, err := runBCEBuild(ctx, repoRoot, pkgPatterns, tgt)
	if err != nil {
		return err
	}
	pkgDirs := make(map[string]string, len(pkgInfos))
	for _, info := range pkgInfos {
		pkgDirs[info.impPath] = info.dir
	}
	reported, err := parseBCEDiagnostics(repoRoot, out, pkgDirs)
	if err != nil {
		return err
	}
	for _, info := range pkgInfos {
		for _, file := range info.goFiles {
			if err := auditFileBCE(file, reported[file]); err != nil {
				return err
			}
		}
	}
	return nil
}

func runBCEBuild(ctx context.Context, repoRoot string, pkgPatterns []string, tgt auditTarget) (string, error) {
	args := []string{
		"build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=",
		"-gcflags=-d=ssa/check_bce/debug=1",
	}
	if tgt.tags != "" {
		args = append(args, "-tags="+tgt.tags)
	}
	args = append(args, pkgPatterns...)
	cmd := exec.CommandContext(ctx, "go", args...)
	cmd.Dir = repoRoot
	cmd.Env = tgt.env()
	out, err := cmd.CombinedOutput()
	if err != nil {
		return "", fmt.Errorf("ctaudit check-bce build failed: %w\n%s", err, string(out))
	}
	return string(out), nil
}

func parseBCEDiagnostics(repoRoot, output string, pkgDirs map[string]string) (map[string]map[int]bool, error) {
	reported := make(map[string]map[int]bool)
	scanner := bufio.NewScanner(strings.NewReader(output))
	for scanner.Scan() {
		m := bceLineRe.FindStringSubmatch(strings.TrimSpace(scanner.Text()))
		if m == nil {
			continue
		}
		file := resolveTrimmedFile(repoRoot, m[1], pkgDirs)
		if file == "" {
			continue
		}
		lineNo, err := strconv.Atoi(m[2])
		if err != nil {
			return nil, fmt.Errorf("parse bce line number %q: %w", m[2], err)
		}
		if reported[file] == nil {
			reported[file] = make(map[int]bool)
		}
		reported[file][lineNo] = true
	}
	return reported, scanner.Err()
}

func resolveTrimmedFile(repoRoot, diagPath string, pkgDirs map[string]string) string {
	cleaned := filepath.ToSlash(filepath.Clean(diagPath))
	for impPath, dir := range pkgDirs {
		if rest, ok := strings.CutPrefix(cleaned, impPath+"/"); ok && !strings.Contains(rest, "/") {
			return filepath.Clean(filepath.Join(dir, rest))
		}
	}
	if !filepath.IsAbs(diagPath) {
		cand := filepath.Clean(filepath.Join(repoRoot, diagPath))
		if _, err := os.Stat(cand); err == nil {
			return cand
		}
	}
	return ""
}

func auditFileBCE(file string, hits map[int]bool) error {
	raw, err := os.ReadFile(file) //nolint:gosec // compiled package Go file
	if err != nil {
		return err
	}
	fset := token.NewFileSet()
	parsed, err := parser.ParseFile(fset, file, raw, parser.ParseComments)
	if err != nil {
		return fmt.Errorf("parse %s: %w", file, err)
	}
	strictRanges, entryRanges := collectAllFuncRanges(fset, parsed)
	annotated, err := collectBCEAnnotations(file, string(raw), entryRanges)
	if err != nil {
		return err
	}
	return verifyBCEHitsAndAnnotations(file, hits, annotated, strictRanges)
}

func collectAllFuncRanges(fset *token.FileSet, parsed *ast.File) (strictRanges, entryRanges [][2]int) {
	for _, decl := range parsed.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Body == nil {
			continue
		}
		start, end := fset.Position(fn.Body.Lbrace).Line, fset.Position(fn.Body.Rbrace).Line
		strictRanges = append(strictRanges, [2]int{start, end})
		entryRanges = append(entryRanges, [2]int{start, start + 5})
	}
	return strictRanges, entryRanges
}

func collectBCEAnnotations(file, src string, entryRanges [][2]int) (map[int]bool, error) {
	annotated := make(map[int]bool)
	lineNo := 0
	for text := range strings.SplitSeq(src, "\n") {
		lineNo++
		if !strings.Contains(text, "bce:allow-entry-guard(") {
			continue
		}
		if !lineInRanges(lineNo, entryRanges) {
			return nil, fmt.Errorf("ctaudit check-bce: %s:%d annotation outside top 5 lines of function body", file, lineNo)
		}
		annotated[lineNo] = true
	}
	return annotated, nil
}

func verifyBCEHitsAndAnnotations(file string, hits, annotated map[int]bool, strictRanges [][2]int) error {
	for hitLine := range hits {
		if lineInRanges(hitLine, strictRanges) && !annotated[hitLine] {
			return fmt.Errorf("ctaudit check-bce: unannotated bounds check at %s:%d", file, hitLine)
		}
	}
	for annLine := range annotated {
		if !hits[annLine] {
			return fmt.Errorf("ctaudit check-bce: stale // bce:allow-entry-guard annotation at %s:%d", file, annLine)
		}
	}
	return nil
}

func lineInRanges(line int, ranges [][2]int) bool {
	for _, r := range ranges {
		if line >= r[0] && line <= r[1] {
			return true
		}
	}
	return false
}

type compiledPkgListReq struct {
	repoRoot    string
	pkgPatterns []string
	tgt         auditTarget
	withExport  bool
}

func listCompiledPkgs(ctx context.Context, repoRoot string, pkgPatterns []string, tgt auditTarget) ([]pkgCompiledInfo, error) {
	return runListCompiledPkgs(ctx, compiledPkgListReq{
		repoRoot: repoRoot, pkgPatterns: pkgPatterns, tgt: tgt,
	})
}

func listCompiledPkgsWithExport(ctx context.Context, repoRoot string, pkgPatterns []string, tgt auditTarget) ([]pkgCompiledInfo, error) {
	return runListCompiledPkgs(ctx, compiledPkgListReq{
		repoRoot: repoRoot, pkgPatterns: pkgPatterns, tgt: tgt, withExport: true,
	})
}

func runListCompiledPkgs(ctx context.Context, req compiledPkgListReq) ([]pkgCompiledInfo, error) {
	args := []string{"list"}
	format := `{{.ImportPath}}|{{.Dir}}|{{join .GoFiles ","}}`
	if req.withExport {
		args = append(args, "-export", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=")
		format = `{{.ImportPath}}|{{.Dir}}|{{join .GoFiles ","}}|{{.Export}}`
	}
	args = append(args, "-f", format)
	if req.tgt.tags != "" {
		args = append(args, "-tags="+req.tgt.tags)
	}
	args = append(args, req.pkgPatterns...)
	cmd := exec.CommandContext(ctx, "go", args...)
	cmd.Dir = req.repoRoot
	cmd.Env = req.tgt.env()
	out, err := cmd.CombinedOutput()
	if err != nil {
		return nil, fmt.Errorf("go list (%s): %w\n%s", req.tgt.label(), err, string(out))
	}
	var infos []pkgCompiledInfo
	for line := range strings.SplitSeq(strings.TrimSpace(string(out)), "\n") {
		if info, ok := parseCompiledPkgLine(strings.TrimSpace(line)); ok {
			infos = append(infos, info)
		}
	}
	return infos, nil
}

func parseCompiledPkgLine(line string) (pkgCompiledInfo, bool) {
	parts := strings.Split(line, "|")
	if (len(parts) != 3 && len(parts) != 4) || parts[0] == "" || parts[1] == "" {
		return pkgCompiledInfo{}, false
	}
	dir := filepath.Clean(parts[1])
	var exp string
	if len(parts) == 4 && parts[3] != "" {
		exp = filepath.Clean(parts[3])
	}
	return pkgCompiledInfo{
		impPath: parts[0],
		dir:     dir,
		goFiles: splitCompiledGoFiles(dir, parts[2]),
		export:  exp,
	}, true
}

func splitCompiledGoFiles(dir, raw string) []string {
	if raw == "" {
		return nil
	}
	var files []string
	for name := range strings.SplitSeq(raw, ",") {
		if name != "" {
			files = append(files, filepath.Clean(filepath.Join(dir, name)))
		}
	}
	return files
}

func collectGoFiles(ctx context.Context, repoRoot string, pkgPatterns []string) ([]string, error) {
	infos, err := listCompiledPkgs(ctx, repoRoot, pkgPatterns, auditTarget{goos: "linux", goarch: "amd64"})
	if err != nil {
		return nil, err
	}
	var files []string
	for _, info := range infos {
		files = append(files, info.goFiles...)
	}
	return files, nil
}
