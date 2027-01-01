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
		"Abort":        true,
		"destroyState": true,
		"cleanup":      true,
		"destroy":      true,
		"Clear":        true,
		"clear":        true,
		"Zeroize":      true,
	}
	delegateDestroyRe = regexp.MustCompile(`\.(Destroy|Close|Abort|destroyState|cleanup|destroy|Clear|clear|Zeroize|clearScratchLocked)\b`)
	indCallAmd64Re    = regexp.MustCompile(`\bCALL\s+(?:[A-Z0-9]+|[^(\n]*\([^)\n]+\))`)
)

const zeroizeMaxWorkers = 2

var zeroizeTargets = []auditTarget{
	{goos: "linux", goarch: "amd64"},
	{goos: "linux", goarch: "arm64"},
	{goos: "linux", goarch: "amd64", tags: "purego"},
	{goos: "darwin", goarch: "arm64"},
	{goos: "windows", goarch: "amd64"},
}

// CheckZeroizeObjdump enforces the four zeroization and DSE-preservation rules across
// linux/amd64 (default and purego), linux/arm64, darwin/arm64, and windows/amd64
// (plus linux/amd64 and linux/arm64 SIMD keccak builds) without imposing the blanket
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
	if err := checkZeroizeSIMDTargets(ctx, repoRoot, pkgPatterns); err != nil {
		return err
	}
	return runAuditTargets(ctx, zeroizeTargets, zeroizeMaxWorkers, func(runCtx context.Context, tgt auditTarget) error {
		return checkZeroizeTarget(runCtx, repoRoot, pkgPatterns, tgt)
	})
}

func checkZeroizeSIMDTargets(ctx context.Context, repoRoot string, pkgPatterns []string) error {
	var simdPkgs []string
	for _, p := range pkgPatterns {
		if strings.Contains(p, "keccak") {
			simdPkgs = append(simdPkgs, p)
		}
	}
	if len(simdPkgs) == 0 {
		return nil
	}
	simdTargets := []auditTarget{
		{goos: "linux", goarch: "amd64", goexp: "simd"},
		{goos: "linux", goarch: "arm64", goexp: "simd"},
	}
	return runAuditTargets(ctx, simdTargets, zeroizeMaxWorkers, func(runCtx context.Context, st auditTarget) error {
		return checkZeroizeTarget(runCtx, repoRoot, simdPkgs, st)
	})
}

// CheckZeroizeObjdumpArch runs CheckZeroizeObjdump for a single GOARCH ("amd64" or "arm64").
func CheckZeroizeObjdumpArch(ctx context.Context, repoRoot string, pkgPatterns []string, goarch string) error {
	return checkZeroizeTarget(ctx, repoRoot, pkgPatterns, auditTarget{goos: "linux", goarch: goarch})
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
	leafClearSyms map[string]bool // standalone clear*/wipe* leaf helpers -> true if declared //go:noinline
}

func (p *zeroizePkgPlan) empty() bool {
	return len(p.destructors) == 0 && len(p.clearCallSyms) == 0 && len(p.leafClearSyms) == 0
}

func checkZeroizeTarget(ctx context.Context, repoRoot string, pkgPatterns []string, tgt auditTarget) error {
	pkgInfos, err := listCompiledPkgsWithExport(ctx, repoRoot, pkgPatterns, tgt)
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
		if err := checkZeroizePkg(ctx, cfg, info); err != nil {
			return err
		}
	}
	return nil
}

func checkZeroizePkg(ctx context.Context, cfg zeroizeBuildCfg, info pkgCompiledInfo) error {
	plan, err := buildZeroizePkgPlan(info)
	if err != nil {
		return fmt.Errorf("ctaudit zeroize (%s) %s: %w", cfg.tgt.label(), info.impPath, err)
	}
	if plan.empty() {
		if info.impPath == "gosuda.org/pqc" {
			return nil
		}
		return fmt.Errorf("ctaudit zeroize (%s) %s: matched 0 destructors or clearing leaves (fail closed)", cfg.tgt.label(), info.impPath)
	}
	if err := auditZeroizePkgArchive(ctx, cfg, plan, info.export); err != nil {
		return fmt.Errorf("ctaudit zeroize (%s) %s: %w", cfg.tgt.label(), info.impPath, err)
	}
	return nil
}

func isDestructorFunc(fn *ast.FuncDecl) bool {
	return fn.Recv != nil && len(fn.Recv.List) > 0 && destructorMethodNames[fn.Name.Name]
}

func isStandaloneLeafClearFunc(fn *ast.FuncDecl) bool {
	if fn.Recv != nil || fn.Body == nil {
		return false
	}
	name := fn.Name.Name
	return strings.HasPrefix(name, "Clear") || strings.HasPrefix(name, "clear") ||
		strings.HasPrefix(name, "Wipe") || strings.HasPrefix(name, "wipe")
}

type zeroizePlanner struct {
	pkgAST     *parsedPkgAST
	plan       *zeroizePkgPlan
	isCodecPkg bool
}

func buildZeroizePkgPlan(info pkgCompiledInfo) (*zeroizePkgPlan, error) {
	pkgAST, err := parseZeroizePkgAST(info)
	if err != nil {
		return nil, err
	}
	planner := zeroizePlanner{
		pkgAST: pkgAST,
		plan: &zeroizePkgPlan{
			impPath:       info.impPath,
			destructors:   make(map[string]*destructorSpec),
			clearCallSyms: make(map[string]bool),
			leafClearSyms: make(map[string]bool),
		},
		isCodecPkg: strings.HasSuffix(info.impPath, "/x509key"),
	}
	for sym, fn := range pkgAST.funcs {
		if err := planner.classifyFunc(sym, fn); err != nil {
			return nil, err
		}
	}
	return planner.plan, nil
}

func (p *zeroizePlanner) classifyFunc(sym string, fn *ast.FuncDecl) error {
	if fn.Body == nil {
		return nil
	}
	if isDestructorFunc(fn) {
		spec, err := auditDestructorAST(p.pkgAST, sym, fn)
		if err != nil {
			return err
		}
		p.plan.destructors[sym] = spec
		return nil
	}
	if p.isCodecPkg && funcCallsSubtleextClear(fn.Body) {
		p.plan.clearCallSyms[sym] = true
		return nil
	}
	if isStandaloneLeafClearFunc(fn) {
		p.plan.leafClearSyms[sym] = fn.Doc != nil && hasNoInlineDirective(fn.Doc)
	}
	return nil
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
	tgt      auditTarget
}

type zeroizeObjdumpCtx struct {
	plan           *zeroizePkgPlan
	blocksBySym    map[string][]string
	verifiedLeaves map[string]bool
	goarch         string
}

func auditZeroizePkgArchive(ctx context.Context, cfg zeroizeBuildCfg, plan *zeroizePkgPlan, exportPath string) error {
	blocksBySym, err := disassembleZeroizeArchive(ctx, cfg, plan.impPath, exportPath)
	if err != nil {
		return err
	}
	verifiedLeaves, err := auditZeroizeLeafSymbols(plan, blocksBySym, cfg.tgt.goarch)
	if err != nil {
		return err
	}
	zctx := zeroizeObjdumpCtx{
		plan:           plan,
		blocksBySym:    blocksBySym,
		verifiedLeaves: verifiedLeaves,
		goarch:         cfg.tgt.goarch,
	}
	for sym, spec := range plan.destructors {
		if err := zctx.verifyDestructorObjdump(sym, spec); err != nil {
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

func auditZeroizeLeafSymbols(plan *zeroizePkgPlan, blocksBySym map[string][]string, goarch string) (map[string]bool, error) {
	verified := computeVerifiedLeafClearSyms(plan, blocksBySym, goarch)
	observedLeaves := 0
	for _, sym := range sortedStringKeys(plan.leafClearSyms) {
		isNoInline := plan.leafClearSyms[sym]
		if _, ok := blocksBySym[sym]; !ok {
			if isNoInline {
				return nil, fmt.Errorf("declared //go:noinline clearing leaf %s missing from disassembly", sym)
			}
			continue
		}
		observedLeaves++
		if !verified[sym] {
			return nil, fmt.Errorf("clearing leaf %s has no verified zero memory store in disassembly", sym)
		}
	}
	if len(plan.destructors) == 0 && len(plan.clearCallSyms) == 0 && observedLeaves == 0 {
		return nil, fmt.Errorf("verified 0 destructors, 0 codec clear callers, and 0 leaf wipers in disassembly (add //go:noinline)")
	}
	return verified, nil
}

func computeVerifiedLeafClearSyms(plan *zeroizePkgPlan, blocksBySym map[string][]string, goarch string) map[string]bool {
	verified := make(map[string]bool, len(plan.leafClearSyms))
	for sym := range plan.leafClearSyms {
		lines, ok := blocksBySym[sym]
		if ok && (blockCallsClearLeaf(sym, lines) || hasZeroMemoryStore(lines, goarch)) {
			verified[sym] = true
		}
	}
	for propagateVerifiedLeafSyms(plan, blocksBySym, verified) {
	}
	return verified
}

func propagateVerifiedLeafSyms(plan *zeroizePkgPlan, blocksBySym map[string][]string, verified map[string]bool) bool {
	changed := false
	for sym := range plan.leafClearSyms {
		if verified[sym] {
			continue
		}
		if lines, ok := blocksBySym[sym]; ok && blockCallsVerifiedSym(sym, lines, verified) {
			verified[sym] = true
			changed = true
		}
	}
	return changed
}

func blockCallsVerifiedSym(bSym string, lines []string, verified map[string]bool) bool {
	morestackPCs := findMorestackLandingPCs(lines)
	pkgPath := symbolPkgPath(bSym)
	for _, line := range lines {
		if isSelfTargetOrMorestack(bSym, line, morestackPCs) {
			continue
		}
		operand := extractCallOrJumpOperand(line)
		if operand == "" {
			continue
		}
		callee := stripCalleeDecorators(extractCallCallee(line, operand))
		if callee != "" && verified[normalizeArchiveSym(pkgPath, callee)] {
			return true
		}
	}
	return false
}

func disassembleZeroizeArchive(ctx context.Context, cfg zeroizeBuildCfg, impPath, exportPath string) (map[string][]string, error) {
	safeName := strings.ReplaceAll(impPath, "/", "_")
	archivePath := exportPath
	if archivePath == "" {
		archivePath = filepath.Join(cfg.tmpDir, safeName+"_zeroize.a")
		if err := buildZeroizeArchive(ctx, cfg, impPath, archivePath); err != nil {
			return nil, err
		}
	}
	objs, err := extractArchiveObjects(archivePath, cfg.tmpDir, safeName+"_z")
	if err != nil {
		return nil, err
	}
	return objdumpObjectsBySym(ctx, impPath, objs)
}

func buildZeroizeArchive(ctx context.Context, cfg zeroizeBuildCfg, impPath, archivePath string) error {
	args := []string{"build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=", "-o", archivePath}
	if cfg.tgt.tags != "" {
		args = append(args, "-tags="+cfg.tgt.tags)
	}
	args = append(args, impPath)
	buildCmd := exec.CommandContext(ctx, "go", args...) //nolint:gosec // fixed go build invocation
	buildCmd.Dir = cfg.repoRoot
	buildCmd.Env = cfg.tgt.env()
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("build archive %s: %w\n%s", impPath, err, string(out))
	}
	return nil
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

func (z zeroizeObjdumpCtx) verifyDestructorObjdump(sym string, spec *destructorSpec) error {
	lines, ok := z.blocksBySym[sym]
	if !ok {
		return fmt.Errorf("destructor symbol %s missing from disassembly", sym)
	}
	blocks := collectDestructorBlocks(sym, lines, spec.oneHopHelpers, z.blocksBySym)
	if spec.needsCallback && !blocksHaveIndirectCall(blocks, z.goarch) {
		return fmt.Errorf("callback-destroy destructor %s missing indirect CALL in disassembly", sym)
	}
	if err := z.verifyDestructorHelpers(sym, spec.oneHopHelpers); err != nil {
		return err
	}
	if spec.needsCallback && !spec.hasDirectSecretFields {
		return nil
	}
	if !z.anyBlockVerifiesDestructor(sym, blocks) {
		return fmt.Errorf("destructor %s has no verified clearing leaf or destructor delegation in disassembly", sym)
	}
	return nil
}

func (z zeroizeObjdumpCtx) anyBlockVerifiesDestructor(sym string, blocks []symBlock) bool {
	verified := false
	for _, b := range blocks {
		if z.blockVerifiesDestructor(sym, b) {
			verified = true
		}
	}
	return verified
}

func (z zeroizeObjdumpCtx) verifyDestructorHelpers(sym string, helpers []string) error {
	for _, hSym := range helpers {
		isNoInline, isLeaf := z.plan.leafClearSyms[hSym]
		if !isLeaf {
			continue
		}
		if _, present := z.blocksBySym[hSym]; !present {
			if isNoInline {
				return fmt.Errorf("destructor %s //go:noinline leaf helper %s missing from disassembly", sym, hSym)
			}
			continue
		}
		if !z.verifiedLeaves[hSym] {
			return fmt.Errorf("destructor %s leaf helper %s has no verified zero memory store in disassembly", sym, hSym)
		}
	}
	return nil
}

func (z zeroizeObjdumpCtx) blockVerifiesDestructor(sym string, b symBlock) bool {
	if blockCallsClearLeaf(b.sym, b.lines) || blockDelegatesDestroy(b.sym, b.lines) ||
		blockCallsVerifiedSym(b.sym, b.lines, z.verifiedLeaves) {
		return true
	}
	return isRawClearExempt(sym) && hasZeroMemoryStore(b.lines, z.goarch)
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
