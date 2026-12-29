package checker

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"sort"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
)

// ComputeMutParams runs a call-graph fixed point to determine which pointer, slice,
// or slice-containing parameters of each function in unit are observably mutated,
// and computes sound read-before-write pairs for call-site alias checking.
func ComputeMutParams(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) {
	for _, fn := range unit.Funcs {
		fn.MutParamSet = directMutatedParams(unit.Pkg, fn)
	}
	changed := true
	for changed {
		changed = propagateMutOnce(unit, summaries)
	}
	for _, fn := range unit.Funcs {
		finalizeMutIndices(fn)
	}
	rbm := rbmAnalyzer{pkg: unit.Pkg, local: unit.FuncByObj, summaries: summaries}
	for _, fn := range unit.Funcs {
		fn.ReadBeforeMut = rbm.compute(fn)
	}
}

// isMutObservableParamType reports whether writing through a parameter of type t
// can mutate caller-visible storage in Go (pointers, slices, or aggregates
// recursively containing slices or pointers).
func isMutObservableParamType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Pointer, *types.Slice:
		return true
	case *types.Array:
		return isMutObservableParamType(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if isMutObservableParamType(f.Type()) {
				return true
			}
		}
		return false
	default:
		return false
	}
}

func finalizeMutIndices(fn *ir.FuncDecl) {
	idxs := make([]int, 0, len(fn.MutParamSet))
	for i := range fn.MutParamSet {
		idxs = append(idxs, i)
	}
	sort.Ints(idxs)
	fn.MutParamIdx = idxs
	for i := range fn.Params {
		fn.Params[i].Mutated = fn.MutParamSet[i]
	}
}

func directMutatedParams(pkg *packages.Package, fn *ir.FuncDecl) map[int]bool {
	paramIdx := paramObjIndex(fn)
	mut := make(map[int]bool)
	if fn.Decl == nil || fn.Decl.Body == nil {
		return mut
	}
	ast.Inspect(fn.Decl.Body, func(n ast.Node) bool {
		markDirectMutation(pkg, n, paramIdx, mut)
		return true
	})
	return mut
}

func markDirectMutation(pkg *packages.Package, n ast.Node, paramIdx map[*types.Var]int, mut map[int]bool) {
	switch s := n.(type) {
	case *ast.AssignStmt:
		for _, lhs := range s.Lhs {
			markWriteTarget(pkg, lhs, paramIdx, mut)
		}
	case *ast.IncDecStmt:
		markWriteTarget(pkg, s.X, paramIdx, mut)
	case *ast.CallExpr:
		markBuiltinOrBinaryWrite(pkg, s, paramIdx, mut)
	}
}

func markWriteTarget(pkg *packages.Package, lhs ast.Expr, paramIdx map[*types.Var]int, mut map[int]bool) {
	root, indirect := RootVarOfExpr(pkg, lhs)
	if root == nil || !indirect || !isMutObservableParamType(root.Type()) {
		return
	}
	if idx, ok := paramIdx[root]; ok {
		mut[idx] = true
	}
}

func markBuiltinOrBinaryWrite(pkg *packages.Package, call *ast.CallExpr, paramIdx map[*types.Var]int, mut map[int]bool) {
	if isBuiltinCall(pkg, call, "copy") && len(call.Args) == 2 {
		markRootArgMut(pkg, call.Args[0], paramIdx, mut)
		return
	}
	if isBuiltinCall(pkg, call, "clear") && len(call.Args) == 1 {
		markRootArgMut(pkg, call.Args[0], paramIdx, mut)
		return
	}
	if isBinaryPutCall(pkg, call) && len(call.Args) == 2 {
		markRootArgMut(pkg, call.Args[0], paramIdx, mut)
	}
}

func markRootArgMut(pkg *packages.Package, arg ast.Expr, paramIdx map[*types.Var]int, mut map[int]bool) {
	root, _ := RootVarOfExpr(pkg, arg)
	if root == nil || !isMutObservableParamType(root.Type()) {
		return
	}
	if idx, ok := paramIdx[root]; ok {
		mut[idx] = true
	}
}

func propagateMutOnce(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) bool {
	changed := false
	for _, fn := range unit.Funcs {
		if propagateFuncMut(unit, fn, summaries) {
			changed = true
		}
	}
	return changed
}

type mutPropagator struct {
	unit      *ir.UnitIR
	fn        *ir.FuncDecl
	paramIdx  map[*types.Var]int
	summaries map[*types.Func]*ir.FuncSummary
}

func propagateFuncMut(unit *ir.UnitIR, fn *ir.FuncDecl, summaries map[*types.Func]*ir.FuncSummary) bool {
	if fn.Decl == nil || fn.Decl.Body == nil {
		return false
	}
	mp := mutPropagator{
		unit:      unit,
		fn:        fn,
		paramIdx:  paramObjIndex(fn),
		summaries: summaries,
	}
	changed := false
	ast.Inspect(fn.Decl.Body, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok && mp.propagateCall(call) {
			changed = true
		}
		return true
	})
	return changed
}

func (mp mutPropagator) propagateCall(call *ast.CallExpr) bool {
	callee, args := ResolveCallTarget(mp.unit.Pkg, call)
	if callee == nil {
		return false
	}
	changed := false
	for pos := range lookupCalleeMut(callee, mp.unit.FuncByObj, mp.summaries) {
		if pos >= len(args) {
			continue
		}
		root, _ := RootVarOfExpr(mp.unit.Pkg, args[pos])
		if root == nil || !isMutObservableParamType(root.Type()) {
			continue
		}
		if idx, isP := mp.paramIdx[root]; isP && !mp.fn.MutParamSet[idx] {
			mp.fn.MutParamSet[idx] = true
			changed = true
		}
	}
	return changed
}

// CheckAliases verifies that no call site passes overlapping mutating arguments,
// unsound mutated-vs-read aliases, or a package global to a mutating parameter.
func CheckAliases(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) error {
	for _, fn := range unit.Funcs {
		if err := checkFuncAliases(unit, fn, summaries); err != nil {
			return err
		}
	}
	return nil
}

func checkFuncAliases(unit *ir.UnitIR, fn *ir.FuncDecl, summaries map[*types.Func]*ir.FuncSummary) error {
	if fn.Decl == nil || fn.Decl.Body == nil {
		return nil
	}
	origins := computeFuncAliasOrigins(unit.Pkg, fn)
	var firstErr error
	ast.Inspect(fn.Decl.Body, func(n ast.Node) bool {
		if firstErr != nil {
			return false
		}
		if call, ok := n.(*ast.CallExpr); ok {
			firstErr = checkCallAliases(unit, call, origins, summaries)
		}
		return firstErr == nil
	})
	return firstErr
}

type argRef struct {
	pos     int
	root    *types.Var
	origins map[*types.Var]bool
	isSlice bool
	lo      int64
	hi      int64
	hasSpan bool
	mutated bool
}

type callAliasCtx struct {
	unit *ir.UnitIR
	call *ast.CallExpr
	rbm  map[[2]int]bool
}

func checkCallAliases(unit *ir.UnitIR, call *ast.CallExpr, aliasOrigins map[*types.Var]map[*types.Var]bool, summaries map[*types.Func]*ir.FuncSummary) error {
	if err := checkBuiltinMutGlobal(unit, call); err != nil {
		return err
	}
	callee, args := ResolveCallTarget(unit.Pkg, call)
	if callee == nil {
		return nil
	}
	calleeMut := lookupCalleeMut(callee, unit.FuncByObj, summaries)
	if len(calleeMut) == 0 {
		return nil
	}
	refs := collectArgRefs(unit.Pkg, args, calleeMut, aliasOrigins)
	if err := rejectMutatedGlobalArgs(unit, call, refs); err != nil {
		return err
	}
	ctx := callAliasCtx{
		unit: unit,
		call: call,
		rbm:  lookupCalleeRBM(callee, unit.FuncByObj, summaries),
	}
	return ctx.checkPairs(refs)
}

func checkBuiltinMutGlobal(unit *ir.UnitIR, call *ast.CallExpr) error {
	mutBuiltin := (isBuiltinCall(unit.Pkg, call, "copy") && len(call.Args) == 2) ||
		(isBuiltinCall(unit.Pkg, call, "clear") && len(call.Args) == 1) ||
		(isBinaryPutCall(unit.Pkg, call) && len(call.Args) == 2)
	if !mutBuiltin {
		return nil
	}
	return rejectAnyPackageGlobalWrite(unit, call.Args[0])
}

func rejectMutatedGlobalArgs(unit *ir.UnitIR, call *ast.CallExpr, refs []argRef) error {
	for _, r := range refs {
		if !r.mutated {
			continue
		}
		for orig := range r.origins {
			if orig.Pkg() != nil && orig.Parent() == orig.Pkg().Scope() {
				return fmt.Errorf("go2lean: %s: package global %q passed to mutating param %d rejected",
					loader.FileForPos(unit.Pkg, unit.RepoRoot, call), orig.Name(), r.pos)
			}
		}
	}
	return nil
}

func collectArgRefs(pkg *packages.Package, args []ast.Expr, calleeMut map[int]bool, aliasOrigins map[*types.Var]map[*types.Var]bool) []argRef {
	refs := make([]argRef, 0, len(args))
	for i, arg := range args {
		root, _ := RootVarOfExpr(pkg, arg)
		if root == nil {
			continue
		}
		lo, hi, isSub, hasSpan := extractSliceSpan(pkg, arg)
		origs, aliased := expandOrigins(root, aliasOrigins[root])
		if aliased {
			isSub = true
			hasSpan = false
		}
		refs = append(refs, argRef{
			pos:     i,
			root:    root,
			origins: origs,
			isSlice: isSub,
			lo:      lo,
			hi:      hi,
			hasSpan: hasSpan,
			mutated: calleeMut[i],
		})
	}
	return refs
}

func expandOrigins(root *types.Var, extra map[*types.Var]bool) (map[*types.Var]bool, bool) {
	origs := make(map[*types.Var]bool, len(extra)+1)
	origs[root] = true
	for o := range extra {
		origs[o] = true
	}
	return origs, len(extra) > 0
}

func (c callAliasCtx) checkPairs(refs []argRef) error {
	for i := range refs {
		for j := i + 1; j < len(refs); j++ {
			if err := c.checkPair(refs[i], refs[j]); err != nil {
				return err
			}
		}
	}
	return nil
}

func (c callAliasCtx) checkPair(a, b argRef) error {
	shared := sharedOrigin(a, b)
	if shared == nil || pairIsDisjointOrReadOnly(a, b) {
		return nil
	}
	pos := loader.FileForPos(c.unit.Pkg, c.unit.RepoRoot, c.call)
	if a.mutated && b.mutated {
		return fmt.Errorf("go2lean: %s: overlapping mutating alias on %q (args %d and %d)",
			pos, shared.Name(), a.pos, b.pos)
	}
	if pairSatisfiesRBM(c.rbm, a, b) {
		return nil
	}
	return fmt.Errorf("go2lean: %s: unsound mutating-vs-read alias on %q (args %d and %d)",
		pos, shared.Name(), a.pos, b.pos)
}

func pairIsDisjointOrReadOnly(a, b argRef) bool {
	if !a.mutated && !b.mutated {
		return true
	}
	return a.root == b.root && spansDisjoint(a, b)
}

func pairSatisfiesRBM(rbm map[[2]int]bool, a, b argRef) bool {
	return a.root == b.root && !a.isSlice && !b.isSlice && rbm[mutReadOrder(a, b)]
}

func sharedOrigin(a, b argRef) *types.Var {
	for v := range a.origins {
		if b.origins[v] {
			return v
		}
	}
	return nil
}

func mutReadOrder(a, b argRef) [2]int {
	if b.mutated {
		return [2]int{b.pos, a.pos}
	}
	return [2]int{a.pos, b.pos}
}

func spansDisjoint(a, b argRef) bool {
	if !a.hasSpan || !b.hasSpan {
		return false
	}
	return a.hi <= b.lo || b.hi <= a.lo
}

func extractSliceSpan(pkg *packages.Package, e ast.Expr) (lo, hi int64, isSub, hasSpan bool) {
	switch x := unparen(e).(type) {
	case *ast.SliceExpr:
		loVal, okLo := sliceBoundOrZero(pkg, x.Low)
		hiVal, okHi := evalIntConst(pkg, x.High)
		return loVal, hiVal, true, okLo && okHi
	case *ast.CallExpr:
		if isSliceRangeHelper(x) && len(x.Args) == 3 {
			loVal, okLo := evalIntConst(pkg, x.Args[1])
			hiVal, okHi := evalIntConst(pkg, x.Args[2])
			return loVal, hiVal, true, okLo && okHi
		}
	}
	return 0, 0, false, false
}

func sliceBoundOrZero(pkg *packages.Package, e ast.Expr) (int64, bool) {
	if e == nil {
		return 0, true
	}
	return evalIntConst(pkg, e)
}

// RootVarOfExpr peels indexing, field selection, slicing, pointer deref, address-of,
// pointer casts, and sliceRange calls to return the underlying *types.Var and whether
// accessing/writing it mutates through an element, field, deref, or slice view.
func RootVarOfExpr(pkg *packages.Package, e ast.Expr) (*types.Var, bool) {
	return rootVarWalk(pkg, e, false)
}

func rootVarWalk(pkg *packages.Package, e ast.Expr, indirect bool) (*types.Var, bool) {
	u := unparen(e)
	if id, ok := u.(*ast.Ident); ok {
		if v, okV := pkg.TypesInfo.Uses[id].(*types.Var); okV {
			return v, indirect
		}
		return nil, false
	}
	if inner, ok := peelIndirectExpr(u); ok {
		return rootVarWalk(pkg, inner, true)
	}
	if call, ok := u.(*ast.CallExpr); ok {
		return rootVarOfCall(pkg, call, indirect)
	}
	return nil, false
}

func peelIndirectExpr(e ast.Expr) (ast.Expr, bool) {
	switch x := e.(type) {
	case *ast.IndexExpr:
		return x.X, true
	case *ast.SelectorExpr:
		return x.X, true
	case *ast.StarExpr:
		return x.X, true
	case *ast.SliceExpr:
		return x.X, true
	case *ast.UnaryExpr:
		if x.Op == token.AND {
			return x.X, true
		}
	}
	return nil, false
}

func rootVarOfCall(pkg *packages.Package, call *ast.CallExpr, indirect bool) (*types.Var, bool) {
	if isSliceRangeHelper(call) && len(call.Args) == 3 {
		return rootVarWalk(pkg, call.Args[0], true)
	}
	if tv, ok := pkg.TypesInfo.Types[call.Fun]; ok && tv.IsType() && len(call.Args) == 1 {
		return rootVarWalk(pkg, call.Args[0], indirect)
	}
	return nil, false
}

// ResolveCallTarget returns the called *types.Func and full argument list (receiver
// prepended at index 0 for method calls), or nil for builtins and type conversions.
func ResolveCallTarget(pkg *packages.Package, call *ast.CallExpr) (*types.Func, []ast.Expr) {
	if tv, ok := pkg.TypesInfo.Types[call.Fun]; ok && tv.IsType() {
		return nil, nil
	}
	switch fn := unparen(call.Fun).(type) {
	case *ast.Ident:
		if f, ok := pkg.TypesInfo.Uses[fn].(*types.Func); ok {
			return f, call.Args
		}
	case *ast.SelectorExpr:
		if sel, ok := pkg.TypesInfo.Selections[fn]; ok {
			if f, isFunc := sel.Obj().(*types.Func); isFunc {
				args := make([]ast.Expr, 0, len(call.Args)+1)
				args = append(args, fn.X)
				args = append(args, call.Args...)
				return f, args
			}
		}
		if f, ok := pkg.TypesInfo.Uses[fn.Sel].(*types.Func); ok {
			return f, call.Args
		}
	}
	return nil, nil
}

func paramObjIndex(fn *ir.FuncDecl) map[*types.Var]int {
	m := make(map[*types.Var]int, len(fn.Params))
	for i, p := range fn.Params {
		if p.Obj != nil {
			m[p.Obj] = i
		}
	}
	return m
}

func lookupCalleeMut(callee *types.Func, local map[*types.Func]*ir.FuncDecl, summaries map[*types.Func]*ir.FuncSummary) map[int]bool {
	m, _ := lookupCalleeMutKnown(callee, local, summaries)
	return m
}

func lookupCalleeMutKnown(callee *types.Func, local map[*types.Func]*ir.FuncDecl, summaries map[*types.Func]*ir.FuncSummary) (map[int]bool, bool) {
	if f, ok := local[callee]; ok {
		return f.MutParamSet, true
	}
	if s, ok := summaries[callee]; ok {
		return s.MutParamSet, true
	}
	return nil, false
}

func lookupCalleeRBM(callee *types.Func, local map[*types.Func]*ir.FuncDecl, summaries map[*types.Func]*ir.FuncSummary) map[[2]int]bool {
	if f, ok := local[callee]; ok {
		return f.ReadBeforeMut
	}
	if s, ok := summaries[callee]; ok {
		return s.ReadBeforeMut
	}
	return nil
}

func isBuiltinCall(pkg *packages.Package, call *ast.CallExpr, name string) bool {
	id, ok := unparen(call.Fun).(*ast.Ident)
	if !ok || id.Name != name {
		return false
	}
	_, isBuiltin := pkg.TypesInfo.Uses[id].(*types.Builtin)
	return isBuiltin
}

func isBinaryPutCall(pkg *packages.Package, call *ast.CallExpr) bool {
	sel, ok := unparen(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	pkgPath, orderName, ok := BinaryOrderOf(pkg, sel.X)
	if !ok || pkgPath != "encoding/binary" || orderName == "" {
		return false
	}
	switch sel.Sel.Name {
	case "PutUint16", "PutUint32", "PutUint64":
		return true
	default:
		return false
	}
}

// BinaryOrderOf returns ("encoding/binary", "LittleEndian"|"BigEndian", true) when e
// refers to binary.LittleEndian or binary.BigEndian.
func BinaryOrderOf(pkg *packages.Package, e ast.Expr) (string, string, bool) {
	sel, ok := unparen(e).(*ast.SelectorExpr)
	if !ok {
		return "", "", false
	}
	pkgID, ok := unparen(sel.X).(*ast.Ident)
	if !ok {
		return "", "", false
	}
	pkgName, ok := pkg.TypesInfo.Uses[pkgID].(*types.PkgName)
	if !ok {
		return "", "", false
	}
	path := pkgName.Imported().Path()
	if path == "encoding/binary" && (sel.Sel.Name == "LittleEndian" || sel.Sel.Name == "BigEndian") {
		return path, sel.Sel.Name, true
	}
	return "", "", false
}

func isSliceRangeHelper(call *ast.CallExpr) bool {
	id, ok := unparen(call.Fun).(*ast.Ident)
	return ok && id.Name == "sliceRange"
}

func unparen(e ast.Expr) ast.Expr {
	for {
		p, ok := e.(*ast.ParenExpr)
		if !ok {
			return e
		}
		e = p.X
	}
}
