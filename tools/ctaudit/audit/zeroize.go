package audit

import (
	"context"
	"fmt"
	"go/ast"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

var (
	destructorMethodNames = map[string]bool{
		"Destroy":      true,
		"Close":        true,
		"destroyState": true,
		"cleanup":      true,
		"destroy":      true,
	}
	delegateDestroyRe = regexp.MustCompile(`\.(Destroy|Close|destroyState|cleanup|destroy|Clear|clear|Zeroize|clearScratchLocked)\b`)
	indCallAmd64Re    = regexp.MustCompile(`\bCALL\s+(?:[A-Z0-9]+|[^(\n]*\([^)\n]+\))`)
)

// CheckZeroizeObjdump enforces the four zeroization and DSE-preservation rules across
// linux/amd64, linux/arm64, and linux/amd64 -tags=purego without imposing the blanket
// non-strict DIV ban on high-level protocol, codec, and persistence packages:
//  1. AST 1-hop destructor audit forbidding raw clear(...) and verifying secret struct fields
//     are passed to a clearing/destroy call (respecting // zeroize:public, // zeroize:borrowed,
//     // zeroize:callback-destroy).
//  2. Per-symbol objdump presence across the union of each destructor and its 1-hop helpers
//     plus cross-package delegation.
//  3. Indirect callback CALL preservation for // zeroize:callback-destroy destructors and
//     ClearBytes preservation in codec packages (e.g., x509key).
//  4. Basic-block CFG zeroRegs invalidation in hasZeroMemoryStore.
func CheckZeroizeObjdump(ctx context.Context, repoRoot string, pkgPatterns []string) error {
	targets := []bceTarget{
		{goarch: "amd64"},
		{goarch: "arm64"},
		{goarch: "amd64", tags: "purego"},
	}
	for _, tgt := range targets {
		if err := checkZeroizeTarget(ctx, repoRoot, pkgPatterns, tgt); err != nil {
			return err
		}
	}
	return nil
}

// CheckZeroizeObjdumpArch runs CheckZeroizeObjdump for a single GOARCH ("amd64" or "arm64").
func CheckZeroizeObjdumpArch(ctx context.Context, repoRoot string, pkgPatterns []string, goarch string) error {
	return checkZeroizeTarget(ctx, repoRoot, pkgPatterns, bceTarget{goarch: goarch})
}

type destructorSpec struct {
	fullSym               string
	recvType              string
	methodName            string
	file                  string
	oneHopHelpers         []string
	needsCallback         bool
	hasDirectSecretFields bool
}

type zeroizePkgPlan struct {
	impPath       string
	destructors   map[string]*destructorSpec
	clearCallSyms map[string]bool // non-destructor symbols that must preserve ClearBytes/Clear* calls
}

func checkZeroizeTarget(ctx context.Context, repoRoot string, pkgPatterns []string, tgt bceTarget) error {
	pkgInfos, err := listCompiledPkgs(ctx, repoRoot, pkgPatterns, tgt)
	if err != nil {
		return err
	}
	tmpDir, err := os.MkdirTemp("", "ctaudit-zeroize-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmpDir)

	cfg := zeroizeBuildCfg{repoRoot: repoRoot, tmpDir: tmpDir, tgt: tgt}
	for _, info := range pkgInfos {
		plan, err := buildZeroizePkgPlan(info)
		if err != nil {
			return fmt.Errorf("ctaudit zeroize (%s) %s: %w", tgt.label(), info.impPath, err)
		}
		if len(plan.destructors) == 0 && len(plan.clearCallSyms) == 0 {
			continue
		}
		if err := auditZeroizePkgArchive(ctx, cfg, plan); err != nil {
			return fmt.Errorf("ctaudit zeroize (%s) %s: %w", tgt.label(), info.impPath, err)
		}
	}
	return nil
}

func isDestructorFunc(fn *ast.FuncDecl) bool {
	return fn.Recv != nil && len(fn.Recv.List) > 0 && destructorMethodNames[fn.Name.Name]
}

func buildZeroizePkgPlan(info pkgCompiledInfo) (*zeroizePkgPlan, error) {
	pkgAST, err := parseZeroizePkgAST(info)
	if err != nil {
		return nil, err
	}
	plan := &zeroizePkgPlan{
		impPath:       info.impPath,
		destructors:   make(map[string]*destructorSpec),
		clearCallSyms: make(map[string]bool),
	}
	isCodecPkg := strings.HasSuffix(info.impPath, "/x509key")
	for sym, fn := range pkgAST.funcs {
		if fn.Body == nil {
			continue
		}
		if isDestructorFunc(fn) {
			spec, err := auditDestructorAST(pkgAST, sym, fn)
			if err != nil {
				return nil, err
			}
			plan.destructors[sym] = spec
		} else if isCodecPkg && funcCallsSubtleextClear(fn.Body) {
			plan.clearCallSyms[sym] = true
		}
	}
	return plan, nil
}

func funcCallsSubtleextClear(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if found {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		sel, ok := call.Fun.(*ast.SelectorExpr)
		if !ok {
			return true
		}
		if strings.HasPrefix(sel.Sel.Name, "Clear") {
			found = true
			return false
		}
		return true
	})
	return found
}

type zeroizeBuildCfg struct {
	repoRoot string
	tmpDir   string
	tgt      bceTarget
}

func auditZeroizePkgArchive(ctx context.Context, cfg zeroizeBuildCfg, plan *zeroizePkgPlan) error {
	blocksBySym, err := disassembleZeroizeArchive(ctx, cfg, plan.impPath)
	if err != nil {
		return err
	}
	for sym, spec := range plan.destructors {
		if err := verifyDestructorObjdump(sym, spec, blocksBySym, cfg.tgt.goarch); err != nil {
			return err
		}
	}
	for sym := range plan.clearCallSyms {
		if err := verifyCodecClearSymbol(sym, blocksBySym, cfg.tgt.goarch); err != nil {
			return err
		}
	}
	return nil
}

func disassembleZeroizeArchive(ctx context.Context, cfg zeroizeBuildCfg, impPath string) (map[string][]string, error) {
	safeName := strings.ReplaceAll(impPath, "/", "_")
	archivePath := filepath.Join(cfg.tmpDir, safeName+"_zeroize.a")
	args := []string{"build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=", "-o", archivePath}
	if cfg.tgt.tags != "" {
		args = append(args, "-tags="+cfg.tgt.tags)
	}
	args = append(args, impPath)
	buildCmd := exec.CommandContext(ctx, "go", args...) //nolint:gosec // fixed go build invocation
	buildCmd.Dir = cfg.repoRoot
	buildCmd.Env = cfg.tgt.env()
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return nil, fmt.Errorf("build archive %s: %w\n%s", impPath, err, string(out))
	}
	objs, err := extractArchiveObjects(archivePath, cfg.tmpDir, safeName+"_z")
	if err != nil {
		return nil, err
	}
	return objdumpObjectsBySym(ctx, impPath, objs)
}

func objdumpObjectsBySym(ctx context.Context, impPath string, objs []string) (map[string][]string, error) {
	blocksBySym := make(map[string][]string)
	for _, objPath := range objs {
		dumpCmd := exec.CommandContext(ctx, "go", "tool", "objdump", objPath) //nolint:gosec // temp object extracted above
		dumpOut, err := dumpCmd.CombinedOutput()
		if err != nil {
			return nil, fmt.Errorf("objdump %s: %w\n%s", impPath, err, string(dumpOut))
		}
		for _, blk := range parseObjdumpBlocks(string(dumpOut)) {
			normSym := normalizeArchiveSym(impPath, blk.name)
			blocksBySym[normSym] = append(blocksBySym[normSym], blk.lines...)
		}
	}
	return blocksBySym, nil
}

func verifyCodecClearSymbol(sym string, blocksBySym map[string][]string, goarch string) error {
	if _, ok := blocksBySym[sym]; !ok {
		return fmt.Errorf("codec symbol %s missing from disassembly (add //go:noinline)", sym)
	}
	syms := []string{sym}
	deferPrefix := sym + ".deferwrap"
	funcPrefix := sym + ".func"
	for bSym := range blocksBySym {
		if strings.HasPrefix(bSym, deferPrefix) || strings.HasPrefix(bSym, funcPrefix) {
			syms = append(syms, bSym)
		}
	}
	slices.Sort(syms)
	for _, bSym := range syms {
		bLines := blocksBySym[bSym]
		if blockCallsClearLeaf(bSym, bLines) || hasZeroMemoryStore(bLines, goarch) {
			return nil
		}
	}
	return fmt.Errorf("codec symbol %s eliminated ClearBytes call by DSE", sym)
}

type symBlock struct {
	sym   string
	lines []string
}

func collectDestructorBlocks(sym string, lines, helpers []string, blocksBySym map[string][]string) []symBlock {
	blocks := make([]symBlock, 0, 1+len(helpers))
	blocks = append(blocks, symBlock{sym: sym, lines: lines})
	for _, hSym := range helpers {
		if hLines := blocksBySym[hSym]; len(hLines) > 0 {
			blocks = append(blocks, symBlock{sym: hSym, lines: hLines})
		}
	}
	return blocks
}

func blocksHaveIndirectCall(blocks []symBlock, goarch string) bool {
	for _, b := range blocks {
		if hasIndirectCall(b.lines, goarch) {
			return true
		}
	}
	return false
}

func verifyDestructorObjdump(sym string, spec *destructorSpec, blocksBySym map[string][]string, goarch string) error {
	lines, ok := blocksBySym[sym]
	if !ok {
		return fmt.Errorf("destructor symbol %s missing from disassembly", sym)
	}
	blocks := collectDestructorBlocks(sym, lines, spec.oneHopHelpers, blocksBySym)
	if spec.needsCallback {
		if !blocksHaveIndirectCall(blocks, goarch) {
			return fmt.Errorf("callback-destroy destructor %s missing indirect CALL in disassembly", sym)
		}
		if !spec.hasDirectSecretFields {
			return nil
		}
	}
	for _, b := range blocks {
		if blockCallsClearLeaf(b.sym, b.lines) || blockDelegatesDestroy(b.sym, b.lines) {
			return nil
		}
	}
	return fmt.Errorf("destructor %s has no verified clearing leaf or destructor delegation in disassembly", sym)
}

func blockDelegatesDestroy(bSym string, lines []string) bool {
	morestackPCs := findMorestackLandingPCs(lines)
	for _, line := range lines {
		if lineDelegatesDestroy(line) && !isSelfTargetOrMorestack(bSym, line, morestackPCs) {
			return true
		}
	}
	return false
}

func lineDelegatesDestroy(line string) bool {
	return (callInstRe.MatchString(line) || tailJmpInstRe.MatchString(line)) && delegateDestroyRe.MatchString(line)
}

func hasIndirectCall(lines []string, goarch string) bool {
	for _, line := range lines {
		if goarch == "arm64" && indJmpArm64Re.MatchString(line) {
			return true
		}
		if indCallAmd64Re.MatchString(line) && !strings.Contains(line, "(SB)") && !callRelocRe.MatchString(line) {
			return true
		}
	}
	return false
}
