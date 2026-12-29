package checker

import (
	"fmt"
	"go/ast"
	"go/types"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/loader"
)

type aliasEdgeInfo struct {
	origin    *types.Var
	bindDepth int
	pos       ast.Node
}

type funcAliasState struct {
	pkg         *packages.Package
	unit        *ir.UnitIR
	fn          *ir.FuncDecl
	summaries   map[*types.Func]*ir.FuncSummary
	paramIdx    map[*types.Var]int
	declDepth   map[*types.Var]int
	useCount    map[*types.Var]int
	assignCount map[*types.Var]int
	directEdges map[*types.Var][]aliasEdgeInfo
	origins     map[*types.Var]map[*types.Var]bool
	mutated     map[*types.Var]bool
	firstErr    error
}

// CheckLocalAliases rejects local pointer bindings, reassignments of mutated slice
// parameters, and unsound local slice alias bindings whose alias or origin is mutated.
func CheckLocalAliases(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) error {
	for _, fn := range unit.Funcs {
		if err := checkFuncLocalAliases(unit, fn, summaries); err != nil {
			return err
		}
	}
	return nil
}

func checkFuncLocalAliases(unit *ir.UnitIR, fn *ir.FuncDecl, summaries map[*types.Func]*ir.FuncSummary) error {
	if fn.Decl == nil || fn.Decl.Body == nil {
		return nil
	}
	st := newFuncAliasState(unit, fn, summaries)
	st.scanStmts(fn.Decl.Body.List, 0)
	if st.firstErr != nil {
		return st.firstErr
	}
	st.computeTransitiveOrigins()
	return st.validateAliases()
}

func newFuncAliasState(unit *ir.UnitIR, fn *ir.FuncDecl, summaries map[*types.Func]*ir.FuncSummary) *funcAliasState {
	st := &funcAliasState{
		pkg:         unit.Pkg,
		unit:        unit,
		fn:          fn,
		summaries:   summaries,
		paramIdx:    paramObjIndex(fn),
		declDepth:   make(map[*types.Var]int),
		useCount:    make(map[*types.Var]int),
		assignCount: make(map[*types.Var]int),
		directEdges: make(map[*types.Var][]aliasEdgeInfo),
		origins:     make(map[*types.Var]map[*types.Var]bool),
		mutated:     make(map[*types.Var]bool),
	}
	for _, p := range fn.Params {
		if p.Obj != nil {
			st.declDepth[p.Obj] = -1
		}
	}
	for _, r := range fn.Returns {
		if r.Obj != nil {
			st.declDepth[r.Obj] = -1
		}
	}
	return st
}

func (s *funcAliasState) scanStmts(stmts []ast.Stmt, loopDepth int) {
	for _, st := range stmts {
		if s.firstErr != nil {
			return
		}
		s.scanStmt(st, loopDepth)
	}
}

func (s *funcAliasState) scanStmt(st ast.Stmt, loopDepth int) {
	if st == nil || s.firstErr != nil {
		return
	}
	switch x := st.(type) {
	case *ast.DeclStmt:
		s.scanDeclStmt(x, loopDepth)
	case *ast.AssignStmt:
		s.scanAssignStmt(x, loopDepth)
	case *ast.IncDecStmt:
		s.countUses(x.X)
		s.markIndirectWrite(x.X)
	case *ast.ExprStmt:
		s.countUses(x.X)
		s.scanExprMutations(x.X)
	case *ast.ReturnStmt:
		s.scanExprSlice(x.Results)
	default:
		s.scanControlStmt(st, loopDepth)
	}
}

func (s *funcAliasState) scanControlStmt(st ast.Stmt, loopDepth int) {
	switch x := st.(type) {
	case *ast.BlockStmt:
		s.scanStmts(x.List, loopDepth)
	case *ast.IfStmt:
		s.scanIfStmt(x, loopDepth)
	case *ast.SwitchStmt:
		s.scanSwitchStmt(x, loopDepth)
	case *ast.ForStmt:
		s.scanForStmt(x, loopDepth)
	case *ast.RangeStmt:
		s.scanRangeStmt(x, loopDepth)
	}
}

func (s *funcAliasState) scanExprSlice(exprs []ast.Expr) {
	for _, e := range exprs {
		s.countUses(e)
		s.scanExprMutations(e)
	}
}

func (s *funcAliasState) scanDeclStmt(ds *ast.DeclStmt, loopDepth int) {
	gd, ok := ds.Decl.(*ast.GenDecl)
	if !ok {
		return
	}
	for _, sp := range gd.Specs {
		if vs, okV := sp.(*ast.ValueSpec); okV {
			s.scanValueSpec(vs, loopDepth)
		}
	}
}

func (s *funcAliasState) scanValueSpec(vs *ast.ValueSpec, loopDepth int) {
	for i, id := range vs.Names {
		if id.Name == "_" {
			continue
		}
		v, okObj := s.pkg.TypesInfo.Defs[id].(*types.Var)
		if !okObj || s.rejectLocalPtr(v, id) {
			return
		}
		s.declDepth[v] = loopDepth
		if i < len(vs.Values) {
			s.countUses(vs.Values[i])
			s.scanExprMutations(vs.Values[i])
			s.assignCount[v]++
			s.recordAliasFromRHS(v, vs.Values[i], loopDepth, id)
		}
	}
}

func (s *funcAliasState) scanAssignStmt(as *ast.AssignStmt, loopDepth int) {
	s.scanExprSlice(as.Rhs)
	for i, lhs := range as.Lhs {
		s.scanAssignLHS(as, lhs, i, loopDepth)
		if s.firstErr != nil {
			return
		}
	}
}

func (s *funcAliasState) scanAssignLHS(as *ast.AssignStmt, lhs ast.Expr, idx, loopDepth int) {
	id, isID := unparen(lhs).(*ast.Ident)
	if !isID {
		s.countUses(lhs)
		s.markIndirectWrite(lhs)
		return
	}
	if id.Name == "_" {
		return
	}
	if defObj, isDef := s.pkg.TypesInfo.Defs[id].(*types.Var); isDef {
		if s.rejectLocalPtr(defObj, id) {
			return
		}
		s.declDepth[defObj] = loopDepth
		s.assignCount[defObj]++
		s.recordAssignRHSAlias(defObj, as, idx, loopDepth)
		return
	}
	s.scanAssignUseLHS(as, id, idx, loopDepth)
}

func (s *funcAliasState) scanAssignUseLHS(as *ast.AssignStmt, id *ast.Ident, idx, loopDepth int) {
	useObj, isUse := s.pkg.TypesInfo.Uses[id].(*types.Var)
	if !isUse {
		return
	}
	if _, isPtr := useObj.Type().Underlying().(*types.Pointer); isPtr {
		s.firstErr = fmt.Errorf("go2lean: %s: reassigning pointer variable %q rejected in Go2Lean-Pure",
			loader.FileForPos(s.pkg, s.unit.RepoRoot, id), useObj.Name())
		return
	}
	if pIdx, isParam := s.paramIdx[useObj]; isParam && s.fn.MutParamSet[pIdx] {
		if _, isSlice := useObj.Type().Underlying().(*types.Slice); isSlice {
			s.firstErr = fmt.Errorf("go2lean: %s: reassigning mutated slice parameter %q rejected in Go2Lean-Pure",
				loader.FileForPos(s.pkg, s.unit.RepoRoot, id), useObj.Name())
			return
		}
	}
	s.assignCount[useObj]++
	s.recordAssignRHSAlias(useObj, as, idx, loopDepth)
}

func (s *funcAliasState) recordAssignRHSAlias(v *types.Var, as *ast.AssignStmt, idx, loopDepth int) {
	if !isMutObservableParamType(v.Type()) {
		return
	}
	pos := as.Lhs[idx]
	if len(as.Rhs) == len(as.Lhs) {
		s.recordAliasFromRHS(v, as.Rhs[idx], loopDepth, pos)
		return
	}
	if len(as.Rhs) == 1 {
		s.recordAliasFromRHS(v, as.Rhs[0], loopDepth, pos)
	}
}

func (s *funcAliasState) rejectLocalPtr(v *types.Var, pos ast.Node) bool {
	if _, isPtr := v.Type().Underlying().(*types.Pointer); isPtr {
		s.firstErr = fmt.Errorf("go2lean: %s: local pointer variable %q rejected in Go2Lean-Pure",
			loader.FileForPos(s.pkg, s.unit.RepoRoot, pos), v.Name())
		return true
	}
	return false
}

func (s *funcAliasState) scanIfStmt(is *ast.IfStmt, loopDepth int) {
	if is.Init != nil {
		s.scanStmt(is.Init, loopDepth)
	}
	s.countUses(is.Cond)
	s.scanExprMutations(is.Cond)
	s.scanStmts(is.Body.List, loopDepth)
	if is.Else != nil {
		s.scanStmt(is.Else, loopDepth)
	}
}

func (s *funcAliasState) scanSwitchStmt(sw *ast.SwitchStmt, loopDepth int) {
	if sw.Init != nil {
		s.scanStmt(sw.Init, loopDepth)
	}
	if sw.Tag != nil {
		s.countUses(sw.Tag)
		s.scanExprMutations(sw.Tag)
	}
	for _, st := range sw.Body.List {
		if cc, ok := st.(*ast.CaseClause); ok {
			s.scanExprSlice(cc.List)
			s.scanStmts(cc.Body, loopDepth)
		}
	}
}

func (s *funcAliasState) scanForStmt(fs *ast.ForStmt, loopDepth int) {
	if fs.Init != nil {
		s.scanStmt(fs.Init, loopDepth)
	}
	if fs.Cond != nil {
		s.countUses(fs.Cond)
		s.scanExprMutations(fs.Cond)
	}
	if fs.Post != nil {
		s.scanStmt(fs.Post, loopDepth+1)
	}
	s.scanStmts(fs.Body.List, loopDepth+1)
}

func (s *funcAliasState) scanRangeStmt(rs *ast.RangeStmt, loopDepth int) {
	s.countUses(rs.X)
	s.scanExprMutations(rs.X)
	if kObj := defVarOfExpr(s.pkg, rs.Key); kObj != nil {
		s.declDepth[kObj] = loopDepth + 1
	}
	if vObj := defVarOfExpr(s.pkg, rs.Value); vObj != nil {
		if s.rejectLocalPtr(vObj, rs.Value) {
			return
		}
		s.declDepth[vObj] = loopDepth + 1
		if isMutObservableParamType(vObj.Type()) {
			s.assignCount[vObj]++
			s.recordAliasFromRHS(vObj, rs.X, loopDepth+1, rs.Value)
		}
	}
	s.scanStmts(rs.Body.List, loopDepth+1)
}

func (s *funcAliasState) countUses(node ast.Node) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok {
			if v, okV := s.pkg.TypesInfo.Uses[id].(*types.Var); okV {
				s.useCount[v]++
			}
		}
		return true
	})
}

func (s *funcAliasState) markIndirectWrite(lhs ast.Expr) {
	if r, ind := RootVarOfExpr(s.pkg, lhs); r != nil && ind {
		s.mutated[r] = true
	}
}

func (s *funcAliasState) scanExprMutations(node ast.Node) {
	if node == nil {
		return
	}
	ast.Inspect(node, func(n ast.Node) bool {
		if call, ok := n.(*ast.CallExpr); ok {
			s.markCallMutations(call)
		}
		return true
	})
}

func (s *funcAliasState) markCallMutations(call *ast.CallExpr) {
	if isMutatingBuiltinOrBinary(s.pkg, call) {
		if r, _ := RootVarOfExpr(s.pkg, call.Args[0]); r != nil {
			s.mutated[r] = true
		}
		return
	}
	callee, args := ResolveCallTarget(s.pkg, call)
	if callee == nil {
		return
	}
	s.markCalleeMutArgs(callee, args)
}

func isMutatingBuiltinOrBinary(pkg *packages.Package, call *ast.CallExpr) bool {
	if isBuiltinCall(pkg, call, "copy") && len(call.Args) == 2 {
		return true
	}
	if isBuiltinCall(pkg, call, "clear") && len(call.Args) == 1 {
		return true
	}
	return isBinaryPutCall(pkg, call) && len(call.Args) == 2
}

func (s *funcAliasState) markCalleeMutArgs(callee *types.Func, args []ast.Expr) {
	calleeMut := lookupCalleeMut(callee, s.unit.FuncByObj, s.summaries)
	for pos := range calleeMut {
		if pos >= len(args) {
			continue
		}
		if r, _ := RootVarOfExpr(s.pkg, args[pos]); r != nil {
			s.mutated[r] = true
		}
	}
}

func (s *funcAliasState) recordAliasFromRHS(dst *types.Var, rhs ast.Expr, loopDepth int, pos ast.Node) {
	if !isMutObservableParamType(dst.Type()) {
		return
	}
	for src := range collectAliasSourceVars(s.pkg, rhs) {
		if src == dst {
			continue
		}
		s.directEdges[dst] = append(s.directEdges[dst], aliasEdgeInfo{
			origin:    src,
			bindDepth: loopDepth,
			pos:       pos,
		})
	}
}

func collectAliasSourceVars(pkg *packages.Package, expr ast.Expr) map[*types.Var]bool {
	out := make(map[*types.Var]bool)
	collectAliasSourcesWalk(pkg, expr, out)
	return out
}

func collectAliasSourcesWalk(pkg *packages.Package, expr ast.Expr, out map[*types.Var]bool) {
	if expr == nil {
		return
	}
	u := unparen(expr)
	if call, isCall := u.(*ast.CallExpr); isCall {
		collectCallAliasSources(pkg, call, out)
		return
	}
	if cl, isCL := u.(*ast.CompositeLit); isCL {
		collectCompositeLitAliasSources(pkg, cl, out)
		return
	}
	if r, _ := RootVarOfExpr(pkg, u); r != nil {
		if _, isSl := u.(*ast.SliceExpr); isSl || isMutObservableParamType(pkg.TypesInfo.TypeOf(u)) {
			out[r] = true
		}
	}
}

func collectCompositeLitAliasSources(pkg *packages.Package, cl *ast.CompositeLit, out map[*types.Var]bool) {
	for _, elt := range cl.Elts {
		val := elt
		if kv, okKV := elt.(*ast.KeyValueExpr); okKV {
			val = kv.Value
		}
		collectAliasSourcesWalk(pkg, val, out)
	}
}

func collectCallAliasSources(pkg *packages.Package, call *ast.CallExpr, out map[*types.Var]bool) {
	if isBuiltinCall(pkg, call, "make") {
		return
	}
	if isSliceRangeHelper(call) && len(call.Args) == 3 {
		if r, _ := RootVarOfExpr(pkg, call.Args[0]); r != nil {
			out[r] = true
		}
		return
	}
	if tv, ok := pkg.TypesInfo.Types[call.Fun]; ok && tv.IsType() && len(call.Args) == 1 {
		collectAliasSourcesWalk(pkg, call.Args[0], out)
		return
	}
	_, args := ResolveCallTarget(pkg, call)
	collectCallArgAliasSources(pkg, args, out)
}

func collectCallArgAliasSources(pkg *packages.Package, args []ast.Expr, out map[*types.Var]bool) {
	for _, arg := range args {
		r, _ := RootVarOfExpr(pkg, arg)
		if r != nil && (isSliceOrArray(r.Type()) || isMutObservableParamType(r.Type())) {
			out[r] = true
		}
	}
}

func (s *funcAliasState) computeTransitiveOrigins() {
	for v, edges := range s.directEdges {
		if s.origins[v] == nil {
			s.origins[v] = make(map[*types.Var]bool)
		}
		for _, e := range edges {
			s.origins[v][e.origin] = true
		}
	}
	for s.propagateOriginsOnce() {
	}
}

func (s *funcAliasState) propagateOriginsOnce() bool {
	changed := false
	for v, set := range s.origins {
		if s.expandOriginsFor(v, set) {
			changed = true
		}
	}
	return changed
}

func (s *funcAliasState) expandOriginsFor(v *types.Var, set map[*types.Var]bool) bool {
	changed := false
	for o := range set {
		for o2 := range s.origins[o] {
			if o2 != v && !set[o2] {
				set[o2] = true
				changed = true
			}
		}
	}
	return changed
}

func (s *funcAliasState) validateAliases() error {
	for v, origs := range s.origins {
		pos := s.firstEdgePos(v)
		for orig := range origs {
			if err := s.validateAliasPair(v, orig, pos); err != nil {
				return err
			}
		}
	}
	return nil
}

func (s *funcAliasState) validateAliasPair(v, orig *types.Var, pos ast.Node) error {
	loc := loader.FileForPos(s.pkg, s.unit.RepoRoot, pos)
	if s.mutated[v] {
		if orig.Pkg() != nil && orig.Parent() == orig.Pkg().Scope() {
			return fmt.Errorf("go2lean: %s: mutation through local alias %q of package global %q rejected", loc, v.Name(), orig.Name())
		}
		if !s.isSoleOwnerDeadLocalMove(v, orig) {
			return fmt.Errorf("go2lean: %s: mutation through local slice alias %q of %q rejected", loc, v.Name(), orig.Name())
		}
	}
	if s.mutated[orig] {
		return fmt.Errorf("go2lean: %s: local slice alias %q invalidated by mutation of %q", loc, v.Name(), orig.Name())
	}
	return nil
}

func (s *funcAliasState) isSoleOwnerDeadLocalMove(v, orig *types.Var) bool {
	oDepth, ok := s.localMoveDepth(v, orig)
	if !ok {
		return false
	}
	if len(s.origins[v]) != 1 || len(s.origins[orig]) != 0 || s.assignCount[v] != 1 {
		return false
	}
	return s.isSingleDirectEdge(v, orig, oDepth) && s.useCount[orig] == 1 && !s.hasOtherAlias(v, orig)
}

func (s *funcAliasState) localMoveDepth(v, orig *types.Var) (int, bool) {
	vDepth, okV := s.declDepth[v]
	oDepth, okO := s.declDepth[orig]
	if !okV || !okO || vDepth < 0 || oDepth < 0 {
		return 0, false
	}
	return oDepth, true
}

func (s *funcAliasState) isSingleDirectEdge(v, orig *types.Var, oDepth int) bool {
	edges := s.directEdges[v]
	return len(edges) == 1 && edges[0].origin == orig && edges[0].bindDepth == oDepth
}

func (s *funcAliasState) hasOtherAlias(v, orig *types.Var) bool {
	for other, oSet := range s.origins {
		if other != v && (oSet[orig] || oSet[v]) {
			return true
		}
	}
	return false
}

func (s *funcAliasState) firstEdgePos(v *types.Var) ast.Node {
	if edges := s.directEdges[v]; len(edges) > 0 && edges[0].pos != nil {
		return edges[0].pos
	}
	return s.fn.Decl
}

func computeFuncAliasOrigins(pkg *packages.Package, fn *ir.FuncDecl) map[*types.Var]map[*types.Var]bool {
	st := &funcAliasState{
		pkg:         pkg,
		fn:          fn,
		declDepth:   make(map[*types.Var]int),
		useCount:    make(map[*types.Var]int),
		assignCount: make(map[*types.Var]int),
		directEdges: make(map[*types.Var][]aliasEdgeInfo),
		origins:     make(map[*types.Var]map[*types.Var]bool),
		mutated:     make(map[*types.Var]bool),
	}
	if fn.Decl != nil && fn.Decl.Body != nil {
		ast.Inspect(fn.Decl.Body, func(n ast.Node) bool {
			st.inspectAliasOriginNode(n)
			return true
		})
	}
	st.computeTransitiveOrigins()
	return st.origins
}

func (s *funcAliasState) inspectAliasOriginNode(n ast.Node) {
	switch x := n.(type) {
	case *ast.ValueSpec:
		for i, id := range x.Names {
			if v, ok := s.pkg.TypesInfo.Defs[id].(*types.Var); ok && i < len(x.Values) {
				s.recordAliasFromRHS(v, x.Values[i], 0, id)
			}
		}
	case *ast.AssignStmt:
		for i, lhs := range x.Lhs {
			if v := assignedIdentVar(s.pkg, lhs); v != nil {
				s.recordAssignRHSAlias(v, x, i, 0)
			}
		}
	}
}

func assignedIdentVar(pkg *packages.Package, lhs ast.Expr) *types.Var {
	id, ok := unparen(lhs).(*ast.Ident)
	if !ok || id.Name == "_" {
		return nil
	}
	if v, okDef := pkg.TypesInfo.Defs[id].(*types.Var); okDef {
		return v
	}
	v, _ := pkg.TypesInfo.Uses[id].(*types.Var)
	return v
}

// CheckRangeArrayMutation verifies after mutation propagation that no range loop
// over a by-value array with a bound value variable mutates that array via calls.
func CheckRangeArrayMutation(unit *ir.UnitIR, summaries map[*types.Func]*ir.FuncSummary) error {
	rbm := rbmAnalyzer{pkg: unit.Pkg, local: unit.FuncByObj, summaries: summaries}
	for _, fn := range unit.Funcs {
		if err := checkFuncRangeArrayMutation(unit, fn, rbm); err != nil {
			return err
		}
	}
	return nil
}

func checkFuncRangeArrayMutation(unit *ir.UnitIR, fn *ir.FuncDecl, rbm rbmAnalyzer) error {
	for node, info := range fn.Loops {
		rs, isRange := node.(*ast.RangeStmt)
		if !isRange || info.RangeSliceExpr == nil || info.ValName == "_" || info.ValName == "" {
			continue
		}
		if _, isValArr := info.RangeSliceType.Underlying().(*types.Array); !isValArr {
			continue
		}
		root, _ := RootVarOfExpr(unit.Pkg, info.RangeSliceExpr)
		if root != nil && rbm.nodeWritesVar(rs.Body, root) {
			return fmt.Errorf("go2lean: %s: mutating array %q while ranging over it by value rejected",
				loader.FileForPos(unit.Pkg, unit.RepoRoot, rs), root.Name())
		}
	}
	return nil
}
