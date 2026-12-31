package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/tools/go/packages"
)

type pkgGlobalAudit struct {
	pkg            *packages.Package
	isCPUPkg       bool
	pkgVars        map[types.Object]bool
	cpuInitAllowed map[types.Object]bool
	allowedNames   map[string]bool
}

// CheckGlobals enforces PQClean's zero-mutable-global discipline across two stages per GOARCH:
// Stage 1: Package-wide go/packages + go/types analysis (for both amd64 and arm64) enforcing
//
//	an immutable allowlist, rejecting cross-file writes, var _ initializers, pointer-receiver
//	mutations, &var escapes, and non-RODATA .s GLOBLs (space or tab separated, comment-stripped).
//
// Stage 2: go tool nm cross-check over compiled amd64 and arm64 archives rejecting any
//
//	non-synthetic D/d/B/b symbol absent from the Stage-1 immutable allowlist for that GOARCH.
func CheckGlobals(ctx context.Context, repoRoot string, pkgPatterns []string) error {
	tmpDir, err := os.MkdirTemp("", "ctaudit-globals-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmpDir)

	targets := []auditTarget{
		{goarch: "amd64"},
		{goarch: "arm64"},
		{goarch: "amd64", tags: "purego"},
		{goarch: "amd64", tags: "pqckat"},
		{goarch: "amd64", goexp: "simd"},
		{goarch: "arm64", goexp: "simd"},
	}
	return runAuditTargets(ctx, targets, objdumpMaxWorkers, func(runCtx context.Context, tgt auditTarget) error {
		gctx := globalsArchCtx{repoRoot: repoRoot, tmpDir: tmpDir, tgt: tgt}
		return gctx.check(runCtx, pkgPatterns)
	})
}

type globalsArchCtx struct {
	repoRoot string
	tmpDir   string
	tgt      bceTarget
}

func (g globalsArchCtx) check(ctx context.Context, pkgPatterns []string) error {
	cfg := &packages.Config{
		Context: ctx,
		Mode:    packages.NeedName | packages.NeedFiles | packages.NeedSyntax | packages.NeedTypes | packages.NeedTypesInfo | packages.NeedExportFile,
		Dir:     g.repoRoot,
		Env:     g.tgt.env(),
	}
	if g.tgt.tags != "" {
		cfg.BuildFlags = []string{"-tags=" + g.tgt.tags}
	}
	pkgs, err := packages.Load(cfg, pkgPatterns...) //nolint:contextcheck // ctx passed via packages.Config.Context
	if err != nil {
		return fmt.Errorf("ctaudit globals load (%s): %w", g.tgt.label(), err)
	}
	for _, pkg := range pkgs {
		if err := g.auditSinglePkg(ctx, pkg); err != nil {
			return err
		}
	}
	return nil
}

func (g globalsArchCtx) auditSinglePkg(ctx context.Context, pkg *packages.Package) error {
	if len(pkg.Errors) > 0 {
		return fmt.Errorf("ctaudit globals pkg %s (%s): %w", pkg.PkgPath, g.tgt.label(), pkg.Errors[0])
	}
	a := newPkgGlobalAudit(pkg)
	if err := a.runStage1(); err != nil {
		return err
	}
	if err := auditPkgAsmGlobals(pkg); err != nil {
		return err
	}
	return a.runStage2NM(ctx, g.repoRoot, g.tmpDir, g.tgt)
}

func newPkgGlobalAudit(pkg *packages.Package) *pkgGlobalAudit {
	return &pkgGlobalAudit{
		pkg:            pkg,
		isCPUPkg:       strings.HasSuffix(pkg.PkgPath, "/internal/cpu"),
		pkgVars:        make(map[types.Object]bool),
		cpuInitAllowed: make(map[types.Object]bool),
		allowedNames:   make(map[string]bool),
	}
}

func (a *pkgGlobalAudit) runStage1() error {
	for _, file := range a.pkg.Syntax {
		if err := a.collectFileVarDecls(file); err != nil {
			return err
		}
	}
	for _, file := range a.pkg.Syntax {
		if err := a.checkFileMutations(file); err != nil {
			return err
		}
	}
	return nil
}

func (a *pkgGlobalAudit) collectFileVarDecls(file *ast.File) error {
	for _, decl := range file.Decls {
		gen, ok := decl.(*ast.GenDecl)
		if !ok || gen.Tok != token.VAR {
			continue
		}
		allowCPU := a.isCPUPkg && docContains(gen.Doc, "globals:allow-cpu-init")
		for _, spec := range gen.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			if err := a.validateVarSpec(vs, allowCPU); err != nil {
				return err
			}
		}
	}
	return nil
}

func (a *pkgGlobalAudit) validateVarSpec(vs *ast.ValueSpec, allowCPU bool) error {
	for idx, name := range vs.Names {
		if name.Name == "_" {
			continue
		}
		obj := a.pkg.TypesInfo.Defs[name]
		if obj == nil {
			continue
		}
		a.pkgVars[obj] = true
		a.allowedNames[name.Name] = true
		if allowCPU {
			a.cpuInitAllowed[obj] = true
			continue
		}
		var initExpr ast.Expr
		if idx < len(vs.Values) {
			initExpr = vs.Values[idx]
		}
		if !a.isAllowedImmutableGlobal(obj.Type(), initExpr) {
			pos := a.pkg.Fset.Position(name.Pos())
			return fmt.Errorf("ctaudit globals: forbidden package global %q (%s) at %s", name.Name, obj.Type(), pos)
		}
	}
	return nil
}

func (a *pkgGlobalAudit) isAllowedImmutableGlobal(t types.Type, initExpr ast.Expr) bool {
	if a.isSentinelErrorGlobal(t, initExpr) {
		return true
	}
	if arr, ok := t.Underlying().(*types.Array); ok {
		return isPureValueType(arr.Elem())
	}
	return false
}

func (a *pkgGlobalAudit) isSentinelErrorGlobal(t types.Type, initExpr ast.Expr) bool {
	if t.String() != "error" || initExpr == nil {
		return false
	}
	call, ok := initExpr.(*ast.CallExpr)
	if !ok {
		return false
	}
	sel, ok := call.Fun.(*ast.SelectorExpr)
	if !ok {
		return false
	}
	fnObj, ok := a.pkg.TypesInfo.Uses[sel.Sel].(*types.Func)
	return ok && fnObj.Name() == "New" && fnObj.Pkg() != nil && fnObj.Pkg().Path() == "errors"
}

func isPureValueType(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Kind() != types.UnsafePointer
	case *types.Array:
		return isPureValueType(u.Elem())
	case *types.Struct:
		for field := range u.Fields() {
			if !isPureValueType(field.Type()) {
				return false
			}
		}
		return true
	default:
		return false
	}
}

func (a *pkgGlobalAudit) checkFileMutations(file *ast.File) error {
	for _, decl := range file.Decls {
		if err := a.checkDeclMutations(decl); err != nil {
			return err
		}
	}
	return nil
}

func (a *pkgGlobalAudit) checkDeclMutations(decl ast.Decl) error {
	switch d := decl.(type) {
	case *ast.FuncDecl:
		if d.Body != nil {
			return a.inspectNodeForMutation(d.Body, d.Name.Name == "init")
		}
	case *ast.GenDecl:
		if d.Tok == token.VAR {
			return a.checkVarInitMutations(d)
		}
	}
	return nil
}

func (a *pkgGlobalAudit) checkVarInitMutations(gen *ast.GenDecl) error {
	for _, spec := range gen.Specs {
		vs, ok := spec.(*ast.ValueSpec)
		if !ok {
			continue
		}
		for _, val := range vs.Values {
			if err := a.inspectNodeForMutation(val, false); err != nil {
				return err
			}
		}
	}
	return nil
}

func (a *pkgGlobalAudit) inspectNodeForMutation(root ast.Node, inInit bool) error {
	safeSlices := a.collectReadOnlyGlobalSlices(root)
	var badErr error
	ast.Inspect(root, func(n ast.Node) bool {
		if badErr != nil || n == nil {
			return false
		}
		badErr = a.checkMutationNode(n, inInit, safeSlices)
		return badErr == nil
	})
	return badErr
}

// collectReadOnlyGlobalSlices identifies *ast.SliceExpr nodes passed directly as read-only
// arguments to type-resolved trusted functions (builtin copy 2nd arg, crypto/subtle.ConstantTimeCompare,
// bytes.Equal, or keccak.(*Sponge).Write / stdlib hash.Hash.Write / io.Writer.Write).
func (a *pkgGlobalAudit) collectReadOnlyGlobalSlices(root ast.Node) map[*ast.SliceExpr]bool {
	safe := make(map[*ast.SliceExpr]bool)
	ast.Inspect(root, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		a.markSafeReadOnlyCallArgs(call, safe)
		return true
	})
	return safe
}

func (a *pkgGlobalAudit) markSafeReadOnlyCallArgs(call *ast.CallExpr, safe map[*ast.SliceExpr]bool) {
	if id, ok := call.Fun.(*ast.Ident); ok {
		if b, ok := a.pkg.TypesInfo.Uses[id].(*types.Builtin); ok && b.Name() == "copy" && len(call.Args) == 2 {
			markSliceExpr(call.Args[1], safe)
		}
		return
	}
	sel, ok := call.Fun.(*ast.SelectorExpr)
	if !ok {
		return
	}
	a.markSafeReadOnlySelArgs(sel, call.Args, safe)
}

func (a *pkgGlobalAudit) markSafeReadOnlySelArgs(sel *ast.SelectorExpr, args []ast.Expr, safe map[*ast.SliceExpr]bool) {
	fnObj, ok := a.pkg.TypesInfo.Uses[sel.Sel].(*types.Func)
	if !ok || fnObj.Pkg() == nil {
		return
	}
	pkgPath := fnObj.Pkg().Path()
	if isReadOnlyCompareFunc(pkgPath, fnObj.Name()) {
		for _, arg := range args {
			markSliceExpr(arg, safe)
		}
		return
	}
	if fnObj.Name() == "Write" && len(args) == 1 && isTrustedHashWrite(pkgPath) {
		markSliceExpr(args[0], safe)
	}
}

func isReadOnlyCompareFunc(pkgPath, name string) bool {
	return (pkgPath == "crypto/subtle" && name == "ConstantTimeCompare") ||
		(pkgPath == "bytes" && name == "Equal")
}

func isTrustedHashWrite(pkgPath string) bool {
	return pkgPath == "gosuda.org/pqc/internal/keccak" ||
		pkgPath == "io" || pkgPath == "hash" ||
		strings.HasPrefix(pkgPath, "crypto/")
}

func markSliceExpr(e ast.Expr, safe map[*ast.SliceExpr]bool) {
	for {
		p, ok := e.(*ast.ParenExpr)
		if !ok {
			break
		}
		e = p.X
	}
	if se, ok := e.(*ast.SliceExpr); ok {
		safe[se] = true
	}
}

func (a *pkgGlobalAudit) checkMutationNode(n ast.Node, inInit bool, safeSlices map[*ast.SliceExpr]bool) error {
	switch node := n.(type) {
	case *ast.AssignStmt:
		return a.checkAssignMutation(node, inInit)
	case *ast.RangeStmt:
		return a.checkRangeMutation(node, inInit)
	case *ast.IncDecStmt:
		return a.checkIncDecMutation(node)
	case *ast.UnaryExpr:
		return a.checkAddrEscape(node)
	case *ast.SliceExpr:
		return a.checkSliceEscape(node, safeSlices)
	case *ast.CallExpr:
		return a.checkMutatingCall(node)
	case *ast.SelectorExpr:
		return a.checkPtrReceiverMethodSel(node)
	}
	return nil
}

func (a *pkgGlobalAudit) checkIncDecMutation(node *ast.IncDecStmt) error {
	if obj := rootGlobalObject(a.pkg.TypesInfo, node.X, a.pkgVars); obj != nil {
		return fmt.Errorf("ctaudit globals: inc/dec of %q at %s", obj.Name(), a.pkg.Fset.Position(node.Pos()))
	}
	return nil
}

func (a *pkgGlobalAudit) checkSliceEscape(node *ast.SliceExpr, safeSlices map[*ast.SliceExpr]bool) error {
	if safeSlices[node] {
		return nil
	}
	if obj := rootGlobalObject(a.pkg.TypesInfo, node.X, a.pkgVars); obj != nil {
		return fmt.Errorf("ctaudit globals: mutable slice escape of %q at %s", obj.Name(), a.pkg.Fset.Position(node.Pos()))
	}
	return nil
}

func (a *pkgGlobalAudit) checkRangeMutation(node *ast.RangeStmt, inInit bool) error {
	if node.Tok != token.ASSIGN {
		return nil
	}
	for _, target := range []ast.Expr{node.Key, node.Value} {
		if target == nil {
			continue
		}
		obj := rootGlobalObject(a.pkg.TypesInfo, target, a.pkgVars)
		if obj == nil || (inInit && a.cpuInitAllowed[obj]) {
			continue
		}
		return fmt.Errorf("ctaudit globals: range assignment mutates %q at %s", obj.Name(), a.pkg.Fset.Position(node.Pos()))
	}
	return nil
}

func (a *pkgGlobalAudit) checkAssignMutation(node *ast.AssignStmt, inInit bool) error {
	for _, lhs := range node.Lhs {
		obj := rootGlobalObject(a.pkg.TypesInfo, lhs, a.pkgVars)
		if obj == nil || (inInit && a.cpuInitAllowed[obj]) {
			continue
		}
		return fmt.Errorf("ctaudit globals: mutation of %q at %s", obj.Name(), a.pkg.Fset.Position(node.Pos()))
	}
	return nil
}

func (a *pkgGlobalAudit) checkAddrEscape(node *ast.UnaryExpr) error {
	if node.Op != token.AND {
		return nil
	}
	if obj := rootGlobalObject(a.pkg.TypesInfo, node.X, a.pkgVars); obj != nil {
		return fmt.Errorf("ctaudit globals: mutable address escape &%s at %s", obj.Name(), a.pkg.Fset.Position(node.Pos()))
	}
	return nil
}

func (a *pkgGlobalAudit) checkMutatingCall(call *ast.CallExpr) error {
	if id, ok := call.Fun.(*ast.Ident); ok && (id.Name == "copy" || id.Name == "clear") && len(call.Args) > 0 {
		if obj := rootGlobalObject(a.pkg.TypesInfo, call.Args[0], a.pkgVars); obj != nil {
			return fmt.Errorf("ctaudit globals: %s mutates global %q at %s", id.Name, obj.Name(), a.pkg.Fset.Position(call.Pos()))
		}
	}
	return nil
}

func (a *pkgGlobalAudit) checkPtrReceiverMethodSel(selExpr *ast.SelectorExpr) error {
	sel, ok := a.pkg.TypesInfo.Selections[selExpr]
	if !ok || sel.Kind() != types.MethodVal {
		return nil
	}
	sig, ok := sel.Obj().Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return nil
	}
	if _, isPtr := sig.Recv().Type().(*types.Pointer); !isPtr {
		return nil
	}
	if obj := rootGlobalObject(a.pkg.TypesInfo, selExpr.X, a.pkgVars); obj != nil {
		return fmt.Errorf("ctaudit globals: pointer-receiver method %q on global %q at %s", selExpr.Sel.Name, obj.Name(), a.pkg.Fset.Position(selExpr.Pos()))
	}
	return nil
}

func rootGlobalObject(info *types.Info, e ast.Expr, pkgVars map[types.Object]bool) types.Object {
	switch x := e.(type) {
	case *ast.Ident:
		if obj := info.Uses[x]; pkgVars[obj] {
			return obj
		}
	case *ast.IndexExpr:
		return rootGlobalObject(info, x.X, pkgVars)
	case *ast.SliceExpr:
		return rootGlobalObject(info, x.X, pkgVars)
	case *ast.SelectorExpr:
		return rootGlobalObject(info, x.X, pkgVars)
	case *ast.ParenExpr:
		return rootGlobalObject(info, x.X, pkgVars)
	case *ast.StarExpr:
		return rootGlobalObject(info, x.X, pkgVars)
	}
	return nil
}

func auditPkgAsmGlobals(pkg *packages.Package) error {
	if len(pkg.GoFiles) == 0 {
		return nil
	}
	dir := filepath.Dir(pkg.GoFiles[0])
	entries, err := os.ReadDir(dir)
	if err != nil {
		return err
	}
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".s") {
			continue
		}
		if err := checkAsmFileRODATA(filepath.Join(dir, e.Name())); err != nil {
			return err
		}
	}
	return nil
}

func stripAsmComments(src string) string {
	var out strings.Builder
	for i := 0; i < len(src); {
		if strings.HasPrefix(src[i:], "//") {
			i = skipToNewline(src, i+2, &out)
			continue
		}
		if strings.HasPrefix(src[i:], "/*") {
			i = skipBlockComment(src, i+2, &out)
			continue
		}
		out.WriteByte(src[i])
		i++
	}
	return out.String()
}

func skipToNewline(src string, i int, out *strings.Builder) int {
	for i < len(src) && src[i] != '\n' {
		i++
	}
	if i < len(src) {
		out.WriteByte('\n')
		i++
	}
	return i
}

func skipBlockComment(src string, i int, out *strings.Builder) int {
	for i < len(src) {
		if strings.HasPrefix(src[i:], "*/") {
			return i + 2
		}
		if src[i] == '\n' {
			out.WriteByte('\n')
		}
		i++
	}
	return i
}

func checkAsmFileRODATA(path string) error {
	raw, err := os.ReadFile(path) //nolint:gosec // package assembly file
	if err != nil {
		return err
	}
	cleaned := stripAsmComments(string(raw))
	lineNo := 0
	for line := range strings.SplitSeq(cleaned, "\n") {
		lineNo++
		code, _, _ := strings.Cut(line, "//")
		fields := strings.Fields(code)
		if len(fields) == 0 || fields[0] != "GLOBL" {
			continue
		}
		if !hasAsmFlag(fields[1:], "RODATA") {
			return fmt.Errorf("ctaudit globals: assembly GLOBL without RODATA at %s:%d", path, lineNo)
		}
	}
	return nil
}

func hasAsmFlag(tokens []string, want string) bool {
	for _, tok := range tokens {
		for part := range strings.SplitSeq(strings.Trim(tok, ","), "|") {
			if strings.TrimSpace(part) == want {
				return true
			}
		}
	}
	return false
}

func (a *pkgGlobalAudit) runStage2NM(ctx context.Context, repoRoot, tmpDir string, tgt bceTarget) error {
	impPath := a.pkg.PkgPath
	archivePath := a.pkg.ExportFile
	if archivePath == "" {
		tagSlug := strings.NewReplacer("/", "_", "=", "_").Replace(tgt.label())
		archivePath = filepath.Join(tmpDir, strings.ReplaceAll(impPath, "/", "_")+"_"+tagSlug+".a")
		buildArgs := []string{"build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid="}
		if tgt.tags != "" {
			buildArgs = append(buildArgs, "-tags="+tgt.tags)
		}
		buildArgs = append(buildArgs, "-o", archivePath, impPath)
		buildCmd := exec.CommandContext(ctx, "go", buildArgs...)
		buildCmd.Dir = repoRoot
		buildCmd.Env = tgt.env()
		if out, err := buildCmd.CombinedOutput(); err != nil {
			return fmt.Errorf("ctaudit globals nm build %s (%s): %w\n%s", impPath, tgt.label(), err, string(out))
		}
	}
	nmCmd := exec.CommandContext(ctx, "go", "tool", "nm", archivePath) //nolint:gosec // compiled package archive
	nmOut, err := nmCmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("ctaudit globals nm %s (%s): %w\n%s", impPath, tgt.label(), err, string(nmOut))
	}
	for line := range strings.SplitSeq(string(nmOut), "\n") {
		if err := checkNMSymbolLine(impPath, line, a.allowedNames); err != nil {
			return fmt.Errorf("(%s) %w", tgt.label(), err)
		}
	}
	return nil
}

func checkNMSymbolLine(impPath, line string, allowedNames map[string]bool) error {
	fields := strings.Fields(line)
	if len(fields) < 2 {
		return nil
	}
	symType := fields[len(fields)-2]
	symName := fields[len(fields)-1]
	if symType != "D" && symType != "d" && symType != "B" && symType != "b" {
		return nil
	}
	if isSyntheticGoSymbol(symName) {
		return nil
	}
	localName := stripArchivePrefix(impPath, symName)
	if localName != "" && allowedNames[localName] {
		return nil
	}
	return fmt.Errorf("ctaudit globals (stage-2 nm): unexpected data/bss symbol %q (%s) in %s", symName, symType, impPath)
}

func isSyntheticGoSymbol(sym string) bool {
	synthetic := []string{"..inittask", "..dict", "..stmp_", "..typeAssert.", "..interfaceSwitch.", "type:", "go:", "..eq", "..hash", "gclocals", ".statictmp_"}
	return slices.ContainsFunc(synthetic, func(pat string) bool {
		return strings.Contains(sym, pat)
	})
}

func stripArchivePrefix(impPath, sym string) string {
	if rest, ok := strings.CutPrefix(sym, `"".`); ok {
		return rest
	}
	if rest, ok := strings.CutPrefix(sym, impPath+"."); ok {
		return rest
	}
	return ""
}

func docContains(cg *ast.CommentGroup, needle string) bool {
	if cg == nil {
		return false
	}
	for _, c := range cg.List {
		if strings.Contains(c.Text, needle) {
			return true
		}
	}
	return false
}
