package checker

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
)

func (ws *walkState) checkExprNode(n ast.Node) error {
	if err := checkForbiddenExpr(ws.fc.unit, n); err != nil {
		return err
	}
	switch x := n.(type) {
	case *ast.CallExpr:
		return checkCallExpr(ws.fc.unit, x, ws.fc.summaries)
	case *ast.BinaryExpr:
		if err := checkBinaryExpr(ws.fc.unit, x); err != nil {
			return err
		}
	case *ast.CompositeLit:
		if err := checkCompositeLit(ws.fc.unit, x); err != nil {
			return err
		}
	}
	if e, isExpr := n.(ast.Expr); isExpr {
		return checkExprType(ws.fc.unit, e)
	}
	return nil
}

func checkForbiddenStmt(unit *ir.UnitIR, n ast.Node, inSwitch bool) error {
	pos := loader.FileForPos(unit.Pkg, unit.RepoRoot, n)
	switch s := n.(type) {
	case *ast.GoStmt:
		return fmt.Errorf("go2lean: %s: go statement rejected", pos)
	case *ast.DeferStmt:
		return fmt.Errorf("go2lean: %s: defer statement rejected", pos)
	case *ast.SelectStmt:
		return fmt.Errorf("go2lean: %s: select statement rejected", pos)
	case *ast.SendStmt:
		return fmt.Errorf("go2lean: %s: channel send rejected", pos)
	case *ast.TypeSwitchStmt:
		return fmt.Errorf("go2lean: %s: type switch rejected", pos)
	case *ast.LabeledStmt:
		return fmt.Errorf("go2lean: %s: labeled statement rejected", pos)
	case *ast.BranchStmt:
		return checkBranchStmt(pos, s, inSwitch)
	}
	return nil
}

func checkBranchStmt(pos string, s *ast.BranchStmt, inSwitch bool) error {
	if s.Tok == token.GOTO || s.Tok == token.FALLTHROUGH || s.Label != nil {
		return fmt.Errorf("go2lean: %s: goto/fallthrough/labeled branch rejected", pos)
	}
	if s.Tok == token.BREAK && inSwitch {
		return fmt.Errorf("go2lean: %s: break inside switch statement rejected in Go2Lean-Pure", pos)
	}
	return nil
}

func checkForbiddenExpr(unit *ir.UnitIR, n ast.Node) error {
	pos := loader.FileForPos(unit.Pkg, unit.RepoRoot, n)
	switch e := n.(type) {
	case *ast.FuncLit:
		return fmt.Errorf("go2lean: %s: function literal/closure rejected", pos)
	case *ast.TypeAssertExpr:
		return fmt.Errorf("go2lean: %s: type assertion rejected", pos)
	case *ast.BasicLit:
		if e.Kind == token.FLOAT || e.Kind == token.IMAG {
			return fmt.Errorf("go2lean: %s: floating/complex literal %s rejected", pos, e.Value)
		}
	}
	return nil
}

func checkBinaryExpr(unit *ir.UnitIR, b *ast.BinaryExpr) error {
	if b.Op != token.EQL && b.Op != token.NEQ {
		return nil
	}
	pos := loader.FileForPos(unit.Pkg, unit.RepoRoot, b)
	if isNilExpr(unit.Pkg, b.X) || isNilExpr(unit.Pkg, b.Y) {
		return fmt.Errorf("go2lean: %s: nil comparison on pointer/slice rejected in Go2Lean-Pure", pos)
	}
	if isPtrType(unit.Pkg.TypesInfo.TypeOf(b.X)) || isPtrType(unit.Pkg.TypesInfo.TypeOf(b.Y)) {
		return fmt.Errorf("go2lean: %s: pointer equality comparison rejected in Go2Lean-Pure", pos)
	}
	return nil
}

func isNilExpr(pkg *packages.Package, e ast.Expr) bool {
	if id, ok := unparen(e).(*ast.Ident); ok {
		if _, isNil := pkg.TypesInfo.Uses[id].(*types.Nil); isNil {
			return true
		}
	}
	if tv, ok := pkg.TypesInfo.Types[e]; ok && tv.Type != nil {
		if b, isBasic := tv.Type.(*types.Basic); isBasic && b.Kind() == types.UntypedNil {
			return true
		}
	}
	return false
}

func isPtrType(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

func checkCompositeLit(unit *ir.UnitIR, cl *ast.CompositeLit) error {
	t := unit.Pkg.TypesInfo.TypeOf(cl)
	if t == nil {
		return nil
	}
	if _, isSlice := t.Underlying().(*types.Slice); !isSlice {
		return nil
	}
	for _, elt := range cl.Elts {
		if _, isKV := elt.(*ast.KeyValueExpr); isKV {
			return fmt.Errorf("go2lean: %s: keyed slice literal rejected in Go2Lean-Pure",
				loader.FileForPos(unit.Pkg, unit.RepoRoot, elt))
		}
	}
	return nil
}

func checkMultiAssignOverlap(unit *ir.UnitIR, as *ast.AssignStmt) error {
	if len(as.Lhs) <= 1 {
		return nil
	}
	writtenAny := make(map[*types.Var]bool, len(as.Lhs))
	writtenDirect := make(map[*types.Var]bool, len(as.Lhs))
	for _, lhs := range as.Lhs {
		if err := checkLHSIndexAgainstWritten(unit, lhs, writtenAny, writtenDirect); err != nil {
			return err
		}
		if root, ind := RootVarOfExpr(unit.Pkg, lhs); root != nil {
			writtenAny[root] = true
			if !ind {
				writtenDirect[root] = true
			}
		}
	}
	return nil
}

func checkLHSIndexAgainstWritten(unit *ir.UnitIR, lhs ast.Expr, writtenAny, writtenDirect map[*types.Var]bool) error {
	pos := loader.FileForPos(unit.Pkg, unit.RepoRoot, lhs)
	if root, ind := RootVarOfExpr(unit.Pkg, lhs); root != nil && ind && writtenDirect[root] {
		return fmt.Errorf("go2lean: %s: overlapping multi-assign write to %q rejected", pos, root.Name())
	}
	var foundErr error
	ast.Inspect(lhs, func(n ast.Node) bool {
		if foundErr != nil {
			return false
		}
		if ix, isIx := n.(*ast.IndexExpr); isIx {
			foundErr = checkIndexDependsOnWritten(unit.Pkg, pos, ix.Index, writtenAny)
		}
		return foundErr == nil
	})
	return foundErr
}

func checkIndexDependsOnWritten(pkg *packages.Package, pos string, index ast.Expr, writtenAny map[*types.Var]bool) error {
	for v := range writtenAny {
		if exprReadsVar(pkg, index, v) {
			return fmt.Errorf("go2lean: %s: overlapping multi-assign LHS index depends on earlier LHS %q (rejected)",
				pos, v.Name())
		}
	}
	return nil
}

func rejectAnyPackageGlobalWrite(unit *ir.UnitIR, expr ast.Expr) error {
	root, _ := RootVarOfExpr(unit.Pkg, expr)
	if root == nil || root.Pkg() == nil {
		return nil
	}
	if root.Parent() == root.Pkg().Scope() {
		return fmt.Errorf("go2lean: %s: write to mutable package global %q rejected",
			loader.FileForPos(unit.Pkg, unit.RepoRoot, expr), root.Name())
	}
	return nil
}

func checkExprType(unit *ir.UnitIR, e ast.Expr) error {
	tv, ok := unit.Pkg.TypesInfo.Types[e]
	if !ok || isIgnoredExprType(tv) {
		return nil
	}
	if err := validatePureType(tv.Type, true); err != nil {
		return fmt.Errorf("go2lean: %s: %w", loader.FileForPos(unit.Pkg, unit.RepoRoot, e), err)
	}
	return nil
}

func isIgnoredExprType(tv types.TypeAndValue) bool {
	if tv.Type == nil || tv.IsType() || tv.IsBuiltin() || tv.IsVoid() {
		return true
	}
	if _, isTuple := tv.Type.(*types.Tuple); isTuple {
		return true
	}
	_, isSig := tv.Type.(*types.Signature)
	return isSig || isBinaryOrderType(tv.Type)
}

func checkCallExpr(unit *ir.UnitIR, call *ast.CallExpr, summaries map[*types.Func]*ir.FuncSummary) error {
	pos := loader.FileForPos(unit.Pkg, unit.RepoRoot, call)
	if tv, ok := unit.Pkg.TypesInfo.Types[call.Fun]; ok && tv.IsType() {
		return checkTypeConversion(unit.Pkg, pos, tv.Type, call.Args)
	}
	if id, ok := unparen(call.Fun).(*ast.Ident); ok {
		if b, isBuiltin := unit.Pkg.TypesInfo.Uses[id].(*types.Builtin); isBuiltin {
			return checkBuiltinCall(unit.Pkg, pos, b.Name(), call)
		}
	}
	if isAllowedBinaryCall(unit.Pkg, call) {
		return nil
	}
	callee, _ := ResolveCallTarget(unit.Pkg, call)
	if callee == nil {
		return fmt.Errorf("go2lean: %s: dynamic or indirect call rejected", pos)
	}
	return checkCalleeAllowed(unit, pos, callee, summaries)
}

func checkTypeConversion(pkg *packages.Package, pos string, to types.Type, args []ast.Expr) error {
	if err := validatePureType(to, true); err != nil {
		return fmt.Errorf("go2lean: %s: conversion to %s: %w", pos, to, err)
	}
	if len(args) != 1 {
		return nil
	}
	from := pkg.TypesInfo.TypeOf(args[0])
	if from == nil {
		return nil
	}
	if isStringConversionForbidden(from, to) {
		return fmt.Errorf("go2lean: %s: string/slice conversion (%s -> %s) rejected in Go2Lean-Pure", pos, from, to)
	}
	return checkPointerConversion(pos, from, to)
}

func checkPointerConversion(pos string, from, to types.Type) error {
	toPtr, isToPtr := to.Underlying().(*types.Pointer)
	if !isToPtr {
		return nil
	}
	fromPtr, isFromPtr := from.Underlying().(*types.Pointer)
	if !isFromPtr || !types.Identical(fromPtr.Elem().Underlying(), toPtr.Elem().Underlying()) {
		return fmt.Errorf("go2lean: %s: pointer conversion (%s -> %s) rejected in Go2Lean-Pure", pos, from, to)
	}
	return nil
}

func isStringConversionForbidden(from, to types.Type) bool {
	return isStringType(from) != isStringType(to)
}

func isStringType(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && (b.Kind() == types.String || b.Kind() == types.UntypedString)
}

func checkBuiltinCall(pkg *packages.Package, pos, name string, call *ast.CallExpr) error {
	switch name {
	case "len", "min", "max":
		return nil
	case "copy":
		return checkCopyBuiltin(pkg, pos, call)
	case "clear":
		return checkClearBuiltin(pkg, pos, call)
	case "make":
		if len(call.Args) != 2 {
			return fmt.Errorf("go2lean: %s: make requires exactly 2 arguments (slice type and length)", pos)
		}
		return nil
	default:
		return fmt.Errorf("go2lean: %s: builtin %q rejected in Go2Lean-Pure", pos, name)
	}
}

func checkCopyBuiltin(pkg *packages.Package, pos string, call *ast.CallExpr) error {
	if len(call.Args) != 2 {
		return fmt.Errorf("go2lean: %s: copy requires 2 slice arguments", pos)
	}
	srcT := pkg.TypesInfo.TypeOf(call.Args[1])
	if srcT == nil || isStringType(srcT) {
		return fmt.Errorf("go2lean: %s: copy from string rejected in Go2Lean-Pure", pos)
	}
	return nil
}

func checkClearBuiltin(pkg *packages.Package, pos string, call *ast.CallExpr) error {
	if len(call.Args) != 1 {
		return fmt.Errorf("go2lean: %s: clear requires 1 slice argument", pos)
	}
	t := pkg.TypesInfo.TypeOf(call.Args[0])
	if t == nil {
		return fmt.Errorf("go2lean: %s: untyped clear argument", pos)
	}
	if _, isSlice := t.Underlying().(*types.Slice); !isSlice {
		return fmt.Errorf("go2lean: %s: clear only allowed on slices in Go2Lean-Pure", pos)
	}
	return nil
}

func checkCalleeAllowed(unit *ir.UnitIR, pos string, callee *types.Func, summaries map[*types.Func]*ir.FuncSummary) error {
	if callee.Pkg() == unit.Pkg.Types {
		if _, ok := unit.FuncByObj[callee]; !ok {
			return fmt.Errorf("go2lean: %s: callee %s not in extracted unit closure", pos, callee.Name())
		}
		return nil
	}
	pkgPath := ""
	if callee.Pkg() != nil {
		pkgPath = callee.Pkg().Path()
	}
	if pkgPath == "runtime" && callee.Name() == "KeepAlive" {
		return nil
	}
	if pkgPath == "math/bits" && isAllowedBitsFunc(callee.Name()) {
		return nil
	}
	if _, ok := summaries[callee]; ok {
		return nil
	}
	return fmt.Errorf("go2lean: %s: external call %s.%s rejected in Go2Lean-Pure", pos, pkgPath, callee.Name())
}

func isAllowedBitsFunc(name string) bool {
	switch name {
	case "RotateLeft32", "RotateLeft64", "Mul64", "Add64", "Sub64",
		"LeadingZeros32", "LeadingZeros64", "TrailingZeros32", "TrailingZeros64",
		"OnesCount8", "OnesCount32", "OnesCount64":
		return true
	default:
		return false
	}
}

func isAllowedBinaryCall(pkg *packages.Package, call *ast.CallExpr) bool {
	sel, ok := unparen(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	pkgPath, _, ok := BinaryOrderOf(pkg, sel.X)
	if !ok || pkgPath != "encoding/binary" {
		return false
	}
	switch sel.Sel.Name {
	case "Uint16", "Uint32", "Uint64", "PutUint16", "PutUint32", "PutUint64":
		return true
	default:
		return false
	}
}

func isBinaryOrderType(t types.Type) bool {
	named, ok := t.(*types.Named)
	if !ok || named.Obj().Pkg() == nil {
		return false
	}
	return named.Obj().Pkg().Path() == "encoding/binary"
}

func validatePureType(t types.Type, allowPtr bool) error {
	if t == nil {
		return fmt.Errorf("nil type")
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return validateBasicType(u)
	case *types.Array:
		return validatePureType(u.Elem(), false)
	case *types.Slice:
		return validatePureType(u.Elem(), false)
	case *types.Struct:
		return validateStructType(u)
	case *types.Pointer:
		if !allowPtr {
			return fmt.Errorf("pointer type %s not allowed inside aggregate or return", t)
		}
		return validatePureType(u.Elem(), false)
	default:
		return fmt.Errorf("unsupported type %s in Go2Lean-Pure", t)
	}
}

func validateBasicType(b *types.Basic) error {
	switch b.Kind() {
	case types.Bool, types.UntypedBool,
		types.Int, types.Int8, types.Int16, types.Int32, types.Int64,
		types.Uint, types.Uint8, types.Uint16, types.Uint32, types.Uint64,
		types.UntypedInt, types.UntypedRune, types.UntypedNil,
		types.String, types.UntypedString:
		return nil
	default:
		return fmt.Errorf("forbidden basic type %s (floats/complex/uintptr/unsafe prohibited)", b.Name())
	}
}

func validateStructType(st *types.Struct) error {
	for f := range st.Fields() {
		if err := validatePureType(f.Type(), false); err != nil {
			return fmt.Errorf("field %s: %w", f.Name(), err)
		}
	}
	return nil
}

func checkRequiredSymbols(unit *ir.UnitIR) error {
	have := make(map[string]bool)
	for _, fn := range unit.Funcs {
		have[fn.GoName] = true
		have[fn.GoKey] = true
		addMethodAliases(have, fn.Obj)
	}
	for _, c := range unit.Consts {
		have[c.GoName] = true
	}
	for _, tb := range unit.Tables {
		have[tb.GoName] = true
	}
	for _, req := range unit.Spec.RequiredCoreSymbols {
		if !have[req] {
			return fmt.Errorf("go2lean: unit %s missing required_core_symbol %q", unit.Spec.Name, req)
		}
	}
	return nil
}

func addMethodAliases(have map[string]bool, fn *types.Func) {
	sig, ok := fn.Type().(*types.Signature)
	if !ok || sig.Recv() == nil {
		return
	}
	rt := sig.Recv().Type()
	if ptr, isPtr := rt.(*types.Pointer); isPtr {
		rt = ptr.Elem()
	}
	if named, okN := rt.(*types.Named); okN {
		base := named.Obj().Name()
		have[base+"."+fn.Name()] = true
		have["(*"+base+")."+fn.Name()] = true
	}
}

// ValidateDecreasesAnnotation inspects comments above a self-recursive function for
// //go2lean:decreases <param>, validating that <param> matches a declared integer
// parameter and returning its sanitized Lean name and Go type.
func ValidateDecreasesAnnotation(unit *ir.UnitIR, fn *ir.FuncDecl) (string, types.Type, error) {
	pos := loader.FileForPos(unit.Pkg, unit.RepoRoot, fn.Decl)
	if ann := parseDecreasesComment(fn.Decl.Doc); ann != "" {
		return findDecreasesParam(pos, fn, ann)
	}
	for _, p := range fn.Params {
		if isIntLike(p.Type) {
			return p.LeanName, p.Type, nil
		}
	}
	return "", nil, fmt.Errorf("go2lean: %s: recursive function %s has no integer termination measure", pos, fn.GoKey)
}

func findDecreasesParam(pos string, fn *ir.FuncDecl, ann string) (string, types.Type, error) {
	for _, p := range fn.Params {
		if p.GoName != ann {
			continue
		}
		if !isIntLike(p.Type) {
			return "", nil, fmt.Errorf("go2lean: %s: //go2lean:decreases param %q has non-integer type %s", pos, ann, p.Type)
		}
		return p.LeanName, p.Type, nil
	}
	return "", nil, fmt.Errorf("go2lean: %s: //go2lean:decreases %q does not match any parameter of %s", pos, ann, fn.GoKey)
}

func parseDecreasesComment(doc *ast.CommentGroup) string {
	if doc == nil {
		return ""
	}
	for _, c := range doc.List {
		t := strings.TrimSpace(strings.TrimPrefix(c.Text, "//"))
		if rest, ok := strings.CutPrefix(t, "go2lean:decreases"); ok {
			return strings.TrimSpace(rest)
		}
	}
	return ""
}
