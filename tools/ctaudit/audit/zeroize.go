package audit

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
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
	delegateDestroyRe = regexp.MustCompile(`\.(Destroy|Close|destroyState|cleanup|destroy|Clear|clear|Zeroize|Reset|clearScratchLocked)\b`)
	indCallAmd64Re    = regexp.MustCompile(`\bCALL\s+(?:[A-Z0-9]+|[^(\n]*\([^)\n]+\))`)
)

// CheckZeroizeObjdump enforces the four zeroization and DSE-preservation rules across
// linux/amd64 and linux/arm64 without imposing the blanket non-strict DIV ban on
// high-level protocol, codec, and persistence packages:
//  1. AST 1-hop destructor audit forbidding raw clear(...) and verifying secret struct fields
//     (respecting // zeroize:public, // zeroize:borrowed, // zeroize:callback-destroy).
//  2. Per-symbol objdump presence across the union of each destructor and its 1-hop helpers
//     plus cross-package delegation.
//  3. Indirect callback CALL preservation for // zeroize:callback-destroy destructors and
//     ClearBytes preservation in codec packages (e.g., x509key).
//  4. Basic-block CFG zeroRegs invalidation in hasZeroMemoryStore.
func CheckZeroizeObjdump(ctx context.Context, repoRoot string, pkgPatterns []string) error {
	targets := []bceTarget{
		{goarch: "amd64"},
		{goarch: "arm64"},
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
	fullSym         string
	recvType        string
	methodName      string
	file            string
	oneHopHelpers   []string
	needsCallback   bool
	delegatesOnly   bool
	hasSecretFields bool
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

	for _, info := range pkgInfos {
		plan, err := buildZeroizePkgPlan(info)
		if err != nil {
			return fmt.Errorf("ctaudit zeroize (%s) %s: %w", tgt.label(), info.impPath, err)
		}
		if len(plan.destructors) == 0 && len(plan.clearCallSyms) == 0 {
			continue
		}
		if err := auditZeroizePkgArchive(ctx, repoRoot, tmpDir, tgt, plan); err != nil {
			return fmt.Errorf("ctaudit zeroize (%s) %s: %w", tgt.label(), info.impPath, err)
		}
	}
	return nil
}

type parsedPkgAST struct {
	impPath     string
	structs     map[string]*ast.StructType
	structLines map[string][]string
	structFsets map[string]*token.FileSet
	funcs       map[string]*ast.FuncDecl
	funcFiles   map[string]string
	funcLines   map[string][]string
	funcFsets   map[string]*token.FileSet
}

func parseZeroizePkgAST(info pkgCompiledInfo) (*parsedPkgAST, error) {
	p := &parsedPkgAST{
		impPath:     info.impPath,
		structs:     make(map[string]*ast.StructType),
		structLines: make(map[string][]string),
		structFsets: make(map[string]*token.FileSet),
		funcs:       make(map[string]*ast.FuncDecl),
		funcFiles:   make(map[string]string),
		funcLines:   make(map[string][]string),
		funcFsets:   make(map[string]*token.FileSet),
	}
	for _, file := range info.goFiles {
		raw, err := os.ReadFile(file) //nolint:gosec // compiled package source file
		if err != nil {
			return nil, err
		}
		fset := token.NewFileSet()
		parsed, err := parser.ParseFile(fset, file, raw, parser.ParseComments)
		if err != nil {
			return nil, fmt.Errorf("parse %s: %w", file, err)
		}
		lines := strings.Split(string(raw), "\n")
		for _, decl := range parsed.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				collectStructDecls(p, d, fset, lines)
			case *ast.FuncDecl:
				sym := funcFullSymbol(info.impPath, d)
				p.funcs[sym] = d
				p.funcFiles[sym] = file
				p.funcLines[sym] = lines
				p.funcFsets[sym] = fset
			}
		}
	}
	return p, nil
}

func collectStructDecls(p *parsedPkgAST, d *ast.GenDecl, fset *token.FileSet, lines []string) {
	if d.Tok != token.TYPE {
		return
	}
	for _, spec := range d.Specs {
		ts, ok := spec.(*ast.TypeSpec)
		if !ok {
			continue
		}
		st, ok := ts.Type.(*ast.StructType)
		if !ok {
			continue
		}
		p.structs[ts.Name.Name] = st
		p.structLines[ts.Name.Name] = lines
		p.structFsets[ts.Name.Name] = fset
	}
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
	for sym, fn := range pkgAST.funcs {
		if fn.Body == nil {
			continue
		}
		if fn.Recv != nil && len(fn.Recv.List) > 0 && destructorMethodNames[fn.Name.Name] {
			spec, err := auditDestructorAST(pkgAST, sym, fn)
			if err != nil {
				return nil, err
			}
			plan.destructors[sym] = spec
			continue
		}
		if strings.HasSuffix(info.impPath, "/x509key") && funcCallsSubtleextClear(fn.Body) {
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

func auditDestructorAST(pkgAST *parsedPkgAST, sym string, fn *ast.FuncDecl) (*destructorSpec, error) {
	recvType := receiverTypeName(fn.Recv.List[0].Type)
	file := pkgAST.funcFiles[sym]
	lines := pkgAST.funcLines[sym]
	fset := pkgAST.funcFsets[sym]

	if err := forbidRawClearInBody(sym, file, fset, fn.Body); err != nil {
		return nil, err
	}
	helpers, needsCallback, touchedFields := collectDestructorCallsAndFields(pkgAST, recvType, fn, lines, fset)
	for _, hSym := range helpers {
		hFn := pkgAST.funcs[hSym]
		if hFn == nil || hFn.Body == nil {
			continue
		}
		if err := forbidRawClearInBody(hSym, pkgAST.funcFiles[hSym], pkgAST.funcFsets[hSym], hFn.Body); err != nil {
			return nil, err
		}
		_, hCB, hFields := collectDestructorCallsAndFields(pkgAST, recvType, hFn, pkgAST.funcLines[hSym], pkgAST.funcFsets[hSym])
		if hCB {
			needsCallback = true
		}
		for f := range hFields {
			touchedFields[f] = true
		}
	}
	hasSecrets, err := auditStructSecretFields(pkgAST, recvType, sym, touchedFields)
	if err != nil {
		return nil, err
	}
	return &destructorSpec{
		fullSym:         sym,
		recvType:        recvType,
		methodName:      fn.Name.Name,
		file:            file,
		oneHopHelpers:   helpers,
		needsCallback:   needsCallback,
		hasSecretFields: hasSecrets,
	}, nil
}

func receiverTypeName(expr ast.Expr) string {
	switch t := expr.(type) {
	case *ast.StarExpr:
		return receiverTypeName(t.X)
	case *ast.Ident:
		return t.Name
	}
	return ""
}

func isRawClearExempt(sym string) bool {
	exempt := []string{
		"/internal/subtleext.Clear",
		"/internal/keccak.(*Sponge).Zeroize",
		"/internal/keccak.(*State4x).Zeroize",
		"/internal/aegis256.(*Cipher).Clear",
		"/internal/aegis256.(*state).clear",
		"/internal/aesgcmsiv.(*Cipher).Clear",
		"/internal/aesgcmsiv.(*polyvalState).clear",
		"/sign/slhdsa.(*wots4xState).clear",
	}
	for _, sub := range exempt {
		if strings.Contains(sym, sub) {
			return true
		}
	}
	return false
}

func forbidRawClearInBody(sym, file string, fset *token.FileSet, body *ast.BlockStmt) error {
	if isRawClearExempt(sym) {
		return nil
	}
	var badErr error
	ast.Inspect(body, func(n ast.Node) bool {
		if badErr != nil || n == nil {
			return false
		}
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		id, ok := call.Fun.(*ast.Ident)
		if ok && id.Name == "clear" {
			ln := fset.Position(call.Pos()).Line
			badErr = fmt.Errorf("raw clear(...) builtin forbidden in destructor path %s (%s:%d); use subtleext.Clear*", sym, filepath.Base(file), ln)
			return false
		}
		return true
	})
	return badErr
}

func collectDestructorCallsAndFields(pkgAST *parsedPkgAST, recvType string, fn *ast.FuncDecl, lines []string, fset *token.FileSet) (helpers []string, needsCallback bool, touched map[string]bool) {
	touched = make(map[string]bool)
	seenHelper := make(map[string]bool)
	recvName := ""
	if fn.Recv != nil && len(fn.Recv.List) > 0 && len(fn.Recv.List[0].Names) > 0 {
		recvName = fn.Recv.List[0].Names[0].Name
	}
	startLine := fset.Position(fn.Pos()).Line
	endLine := fset.Position(fn.End()).Line
	for ln := startLine; ln <= endLine && ln <= len(lines); ln++ {
		if strings.Contains(lines[ln-1], "zeroize:callback-destroy") {
			needsCallback = true
		}
	}
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		switch node := n.(type) {
		case *ast.SelectorExpr:
			if recvName != "" {
				if id, ok := node.X.(*ast.Ident); ok && id.Name == recvName {
					touched[node.Sel.Name] = true
				}
			}
		case *ast.CallExpr:
			hSym := resolveSamePkgHelper(pkgAST, recvType, recvName, node)
			if hSym != "" && !seenHelper[hSym] {
				seenHelper[hSym] = true
				helpers = append(helpers, hSym)
			}
		}
		return true
	})
	return helpers, needsCallback, touched
}

func resolveSamePkgHelper(pkgAST *parsedPkgAST, recvType, recvName string, call *ast.CallExpr) string {
	switch fun := call.Fun.(type) {
	case *ast.Ident:
		cand := pkgAST.impPath + "." + fun.Name
		if _, ok := pkgAST.funcs[cand]; ok {
			return cand
		}
	case *ast.SelectorExpr:
		if recvName != "" {
			if id, ok := fun.X.(*ast.Ident); ok && id.Name == recvName {
				ptrCand := fmt.Sprintf("%s.(*%s).%s", pkgAST.impPath, recvType, fun.Sel.Name)
				if _, ok := pkgAST.funcs[ptrCand]; ok {
					return ptrCand
				}
				valCand := fmt.Sprintf("%s.%s.%s", pkgAST.impPath, recvType, fun.Sel.Name)
				if _, ok := pkgAST.funcs[valCand]; ok {
					return valCand
				}
			}
		}
		// Method on a same-package field type (e.g. s.ctx.destroy(), sw.cw.Destroy()).
		for sym, fn := range pkgAST.funcs {
			if fn.Recv != nil && fn.Name.Name == fun.Sel.Name {
				if strings.HasSuffix(sym, ")."+fun.Sel.Name) {
					return sym
				}
			}
		}
	}
	return ""
}

func auditStructSecretFields(pkgAST *parsedPkgAST, structName, sym string, touched map[string]bool) (bool, error) {
	st, ok := pkgAST.structs[structName]
	if !ok || st.Fields == nil {
		return false, nil
	}
	fset := pkgAST.structFsets[structName]
	lines := pkgAST.structLines[structName]
	hasSecret := false
	for _, field := range st.Fields.List {
		if fieldHasZeroizeExemption(field, fset, lines) {
			continue
		}
		if !isSecretFieldType(field.Type) {
			continue
		}
		hasSecret = true
		for _, name := range field.Names {
			if !touched[name.Name] {
				ln := fset.Position(name.Pos()).Line
				return true, fmt.Errorf("destructor %s does not clear or annotate secret field %s.%s (line %d); wipe it or annotate // zeroize:public|borrowed|callback-destroy", sym, structName, name.Name, ln)
			}
		}
	}
	return hasSecret, nil
}

func fieldHasZeroizeExemption(field *ast.Field, fset *token.FileSet, lines []string) bool {
	if field.Comment != nil {
		for _, c := range field.Comment.List {
			if isZeroizeTag(c.Text) {
				return true
			}
		}
	}
	if field.Doc != nil {
		for _, c := range field.Doc.List {
			if isZeroizeTag(c.Text) {
				return true
			}
		}
	}
	ln := fset.Position(field.Pos()).Line
	if ln > 0 && ln <= len(lines) && isZeroizeTag(lines[ln-1]) {
		return true
	}
	return false
}

func isZeroizeTag(text string) bool {
	return strings.Contains(text, "zeroize:public") ||
		strings.Contains(text, "zeroize:borrowed") ||
		strings.Contains(text, "zeroize:callback-destroy")
}

func isSecretFieldType(expr ast.Expr) bool {
	switch t := expr.(type) {
	case *ast.ArrayType:
		return isSecretElemType(t.Elt)
	case *ast.StarExpr:
		return isSecretPtrTarget(t.X)
	case *ast.Ident:
		switch t.Name {
		case "expandedSK", "benesScratch", "State", "StreamState", "Cipher":
			return true
		}
	case *ast.SelectorExpr:
		switch t.Sel.Name {
		case "PrivateKey", "SigningKey", "RecipientPrivateKey", "Key", "DeterministicKey",
			"State", "StreamState", "Cipher", "ChunkWriter", "ChunkReader", "PSK":
			return true
		}
	}
	return false
}

func isSecretElemType(elt ast.Expr) bool {
	switch e := elt.(type) {
	case *ast.Ident:
		switch e.Name {
		case "byte", "uint8", "int8", "uint16", "int16", "uint32", "int32", "uint64", "int64":
			return true
		}
	case *ast.ArrayType:
		return isSecretElemType(e.Elt)
	}
	return false
}

func isSecretPtrTarget(x ast.Expr) bool {
	switch t := x.(type) {
	case *ast.Ident:
		switch t.Name {
		case "PublicKey", "VerifyingKey", "Parameters", "Profile":
			return false
		case "hpkeCtx", "PrivateKey", "SigningKey", "RecipientPrivateKey", "Key", "StreamState", "Cipher", "ChunkWriter", "ChunkReader":
			return true
		}
	case *ast.SelectorExpr:
		switch t.Sel.Name {
		case "PublicKey", "VerifyingKey", "EncapsulationKey768", "EncapsulationKey1024", "Sender", "Recipient":
			return false
		case "PrivateKey", "SigningKey", "RecipientPrivateKey", "DecapsulationKey768", "DecapsulationKey1024",
			"StreamState", "ChunkWriter", "ChunkReader", "Cipher", "State", "PSK":
			return true
		}
	}
	return false
}

func auditZeroizePkgArchive(ctx context.Context, repoRoot, tmpDir string, tgt bceTarget, plan *zeroizePkgPlan) error {
	archivePath := filepath.Join(tmpDir, strings.ReplaceAll(plan.impPath, "/", "_")+"_zeroize.a")
	args := []string{"build", "-trimpath", "-buildvcs=false", "-ldflags=-buildid=", "-o", archivePath, plan.impPath}
	buildCmd := exec.CommandContext(ctx, "go", args...) //nolint:gosec // fixed go build invocation
	buildCmd.Dir = repoRoot
	buildCmd.Env = tgt.env()
	if out, err := buildCmd.CombinedOutput(); err != nil {
		return fmt.Errorf("build archive %s: %w\n%s", plan.impPath, err, string(out))
	}
	objs, err := extractArchiveObjects(archivePath, tmpDir, strings.ReplaceAll(plan.impPath, "/", "_")+"_z")
	if err != nil {
		return err
	}
	blocksBySym := make(map[string][]string)
	for _, objPath := range objs {
		dumpCmd := exec.CommandContext(ctx, "go", "tool", "objdump", objPath) //nolint:gosec // temp object extracted above
		dumpOut, err := dumpCmd.CombinedOutput()
		if err != nil {
			return fmt.Errorf("objdump %s: %w\n%s", plan.impPath, err, string(dumpOut))
		}
		for _, blk := range parseObjdumpBlocks(string(dumpOut)) {
			normSym := normalizeArchiveSym(plan.impPath, blk.name)
			blocksBySym[normSym] = append(blocksBySym[normSym], blk.lines...)
		}
	}
	for sym, spec := range plan.destructors {
		if err := verifyDestructorObjdump(sym, spec, blocksBySym, tgt.goarch); err != nil {
			return err
		}
	}
	for sym := range plan.clearCallSyms {
		lines, ok := blocksBySym[sym]
		if !ok {
			continue
		}
		union := append([]string(nil), lines...)
		deferPrefix := sym + ".deferwrap"
		for bSym, bLines := range blocksBySym {
			if strings.HasPrefix(bSym, deferPrefix) {
				union = append(union, bLines...)
			}
		}
		if !slices.ContainsFunc(union, lineCallsClearLeaf) && !hasZeroMemoryStore(union) {
			return fmt.Errorf("codec symbol %s eliminated ClearBytes call by DSE", sym)
		}
	}
	return nil
}

func verifyDestructorObjdump(sym string, spec *destructorSpec, blocksBySym map[string][]string, goarch string) error {
	lines, ok := blocksBySym[sym]
	if !ok {
		return fmt.Errorf("destructor symbol %s missing from disassembly", sym)
	}
	unionLines := append([]string(nil), lines...)
	for _, hSym := range spec.oneHopHelpers {
		unionLines = append(unionLines, blocksBySym[hSym]...)
	}
	if spec.needsCallback {
		if !hasIndirectCall(unionLines, goarch) {
			return fmt.Errorf("callback-destroy destructor %s missing indirect CALL in disassembly", sym)
		}
		return nil
	}
	if slices.ContainsFunc(unionLines, lineCallsClearLeaf) ||
		slices.ContainsFunc(unionLines, lineDelegatesDestroy) {
		return nil
	}
	return fmt.Errorf("destructor %s has no verified clearing leaf or destructor delegation in disassembly", sym)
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
