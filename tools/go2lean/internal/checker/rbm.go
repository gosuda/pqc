package checker

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"

	"golang.org/x/tools/go/packages"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
)

type rbmAnalyzer struct {
	pkg       *packages.Package
	local     map[*types.Func]*ir.FuncDecl
	summaries map[*types.Func]*ir.FuncSummary
}

type rbmTarget struct {
	fn        *ir.FuncDecl
	mutObj    *types.Var
	readObj   *types.Var
	allowLoop bool
}

type rbmState struct {
	writtenAll bool
	writtenIdx map[int64]bool
}

func (s rbmState) clone() rbmState {
	out := rbmState{writtenAll: s.writtenAll}
	if len(s.writtenIdx) > 0 {
		out.writtenIdx = make(map[int64]bool, len(s.writtenIdx))
		maps.Copy(out.writtenIdx, s.writtenIdx)
	}
	return out
}

func (s rbmState) hasAnyWrite() bool {
	return s.writtenAll || len(s.writtenIdx) > 0
}

func (s *rbmState) markIdx(idx int64) {
	if s.writtenIdx == nil {
		s.writtenIdx = make(map[int64]bool)
	}
	s.writtenIdx[idx] = true
}

func mergeRBMState(a, b rbmState) rbmState {
	if a.writtenAll || b.writtenAll {
		return rbmState{writtenAll: true}
	}
	out := a.clone()
	for k := range b.writtenIdx {
		out.markIdx(k)
	}
	return out
}

func (a rbmAnalyzer) compute(fn *ir.FuncDecl) map[[2]int]bool {
	out := make(map[[2]int]bool)
	if fn.Decl == nil || fn.Decl.Body == nil {
		return out
	}
	for mutIdx := range fn.MutParamSet {
		mutObj := fn.Params[mutIdx].Obj
		for readIdx, p := range fn.Params {
			if readIdx == mutIdx || fn.MutParamSet[readIdx] {
				continue
			}
			tgt := rbmTarget{fn: fn, mutObj: mutObj, readObj: p.Obj, allowLoop: true}
			if _, ok := a.stepSeqBlock(tgt, fn.Decl.Body.List, rbmState{}); ok {
				out[[2]int{mutIdx, readIdx}] = true
			}
		}
	}
	return out
}

func (a rbmAnalyzer) stepSeqBlock(tgt rbmTarget, stmts []ast.Stmt, cur rbmState) (rbmState, bool) {
	st := cur
	for _, s := range stmts {
		next, ok := a.stepReadSafe(tgt, s, st)
		if !ok {
			return rbmState{writtenAll: true}, false
		}
		st = next
	}
	return st, true
}

func (a rbmAnalyzer) stepReadSafe(tgt rbmTarget, st ast.Stmt, cur rbmState) (rbmState, bool) {
	if !cur.hasAnyWrite() && a.isSafeLockstepOrDelegate(tgt, st) {
		return rbmState{writtenAll: true}, true
	}
	if blk, ok := st.(*ast.BlockStmt); ok {
		return a.stepSeqBlock(tgt, blk.List, cur)
	}
	if ifs, ok := st.(*ast.IfStmt); ok {
		return a.stepIfStmt(tgt, ifs, cur)
	}
	return a.stepSimpleStmt(tgt, st, cur)
}

func (a rbmAnalyzer) isSafeLockstepOrDelegate(tgt rbmTarget, st ast.Stmt) bool {
	if tgt.allowLoop && a.isPointwiseSameIdxLoop(tgt, st) {
		return true
	}
	return a.isSimpleDelegateCall(st, tgt.mutObj, tgt.readObj)
}

func (a rbmAnalyzer) stepSimpleStmt(tgt rbmTarget, st ast.Stmt, cur rbmState) (rbmState, bool) {
	if cur.writtenAll && exprReadsVar(a.pkg, st, tgt.readObj) {
		return rbmState{writtenAll: true}, false
	}
	if !a.nodeWritesVar(st, tgt.mutObj) {
		if exprReadsWrittenIdx(a.pkg, st, tgt.readObj, cur.writtenIdx) {
			return cur, false
		}
		return cur, true
	}
	return a.stepMutatingStmt(tgt, st, cur)
}

func (a rbmAnalyzer) stepMutatingStmt(tgt rbmTarget, st ast.Stmt, cur rbmState) (rbmState, bool) {
	if idx, okConst := a.constIdxSingleAssign(st, tgt.mutObj, tgt.readObj); okConst {
		if exprReadsWrittenIdx(a.pkg, st, tgt.readObj, cur.writtenIdx) {
			return cur, false
		}
		next := cur.clone()
		next.markIdx(idx)
		return next, true
	}
	if !cur.hasAnyWrite() && a.isSingleAssignReadingBeforeWrite(st, tgt.mutObj, tgt.readObj) {
		return rbmState{writtenAll: true}, true
	}
	return rbmState{writtenAll: true}, !exprReadsVar(a.pkg, st, tgt.readObj)
}

func (a rbmAnalyzer) stepIfStmt(tgt rbmTarget, ifs *ast.IfStmt, cur rbmState) (rbmState, bool) {
	st, ok := a.stepIfHeader(tgt, ifs, cur)
	if !ok {
		return rbmState{writtenAll: true}, false
	}
	wThen, okThen := a.stepSeqBlock(tgt, ifs.Body.List, st)
	if !okThen {
		return rbmState{writtenAll: true}, false
	}
	wElse := st
	if ifs.Else != nil {
		var okElse bool
		wElse, okElse = a.stepReadSafe(tgt, ifs.Else, st)
		if !okElse {
			return rbmState{writtenAll: true}, false
		}
	}
	return mergeRBMState(wThen, wElse), true
}

func (a rbmAnalyzer) stepIfHeader(tgt rbmTarget, ifs *ast.IfStmt, cur rbmState) (rbmState, bool) {
	st := cur
	if ifs.Init != nil {
		initTgt := tgt
		initTgt.allowLoop = false
		next, ok := a.stepReadSafe(initTgt, ifs.Init, st)
		if !ok {
			return rbmState{writtenAll: true}, false
		}
		st = next
	}
	if a.condReadsOverwritten(ifs.Cond, tgt.readObj, st) {
		return rbmState{writtenAll: true}, false
	}
	if a.nodeWritesVar(ifs.Cond, tgt.mutObj) {
		if exprReadsVar(a.pkg, ifs.Cond, tgt.readObj) {
			return rbmState{writtenAll: true}, false
		}
		return rbmState{writtenAll: true}, true
	}
	return st, true
}

func (a rbmAnalyzer) condReadsOverwritten(cond ast.Expr, readObj *types.Var, st rbmState) bool {
	if st.writtenAll && exprReadsVar(a.pkg, cond, readObj) {
		return true
	}
	return exprReadsWrittenIdx(a.pkg, cond, readObj, st.writtenIdx)
}

func (a rbmAnalyzer) constIdxSingleAssign(st ast.Stmt, mutObj, readObj *types.Var) (int64, bool) {
	if inc, okInc := st.(*ast.IncDecStmt); okInc {
		idx, ok := constIndexOfVar(a.pkg, inc.X, mutObj)
		return idx, ok && !exprReadsVar(a.pkg, inc.X, readObj)
	}
	as, ok := st.(*ast.AssignStmt)
	if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return 0, false
	}
	idx, okIdx := constIndexOfVar(a.pkg, as.Lhs[0], mutObj)
	if !okIdx || exprReadsVar(a.pkg, as.Lhs[0], readObj) {
		return 0, false
	}
	return idx, !a.nodeWritesVar(as.Rhs[0], mutObj)
}

func constIndexOfVar(pkg *packages.Package, expr ast.Expr, obj *types.Var) (int64, bool) {
	ix, isIx := unparen(expr).(*ast.IndexExpr)
	if !isIx {
		return 0, false
	}
	id, isID := unparen(ix.X).(*ast.Ident)
	if !isID || pkg.TypesInfo.Uses[id] != obj {
		return 0, false
	}
	return evalIntConst(pkg, ix.Index)
}

func exprReadsWrittenIdx(pkg *packages.Package, node ast.Node, readObj *types.Var, writtenIdx map[int64]bool) bool {
	if len(writtenIdx) == 0 {
		return false
	}
	bad := false
	ast.Inspect(node, func(n ast.Node) bool {
		if bad {
			return false
		}
		if ix, isIx := n.(*ast.IndexExpr); isIx {
			if id, isID := unparen(ix.X).(*ast.Ident); isID && pkg.TypesInfo.Uses[id] == readObj {
				c, okC := evalIntConst(pkg, ix.Index)
				if !okC || writtenIdx[c] {
					bad = true
				}
				return false
			}
		}
		if id, isID := n.(*ast.Ident); isID && pkg.TypesInfo.Uses[id] == readObj {
			bad = true
			return false
		}
		return true
	})
	return bad
}

func (a rbmAnalyzer) isPointwiseSameIdxLoop(tgt rbmTarget, st ast.Stmt) bool {
	info := lookupPointwiseLoopInfo(tgt.fn, st)
	if info == nil || !a.loopHeaderSafeForRBM(info, tgt.mutObj, tgt.readObj) {
		return false
	}
	if !allIndexReadsMatch(a.pkg, info.BodyStmts, tgt.readObj, info.VarName) {
		return false
	}
	if !a.allIndexWritesMatch(info.BodyStmts, tgt.mutObj, info.VarName) {
		return false
	}
	bodyTgt := tgt
	bodyTgt.allowLoop = false
	_, ok := a.stepSeqBlock(bodyTgt, info.BodyStmts, rbmState{})
	return ok
}

func lookupPointwiseLoopInfo(fn *ir.FuncDecl, st ast.Stmt) *ir.LoopInfo {
	if fn == nil || fn.Loops == nil {
		return nil
	}
	info := fn.Loops[st]
	if info == nil || info.Kind == ir.LoopFuel || info.VarName == "" || info.VarName == "_" {
		return nil
	}
	return info
}

func (a rbmAnalyzer) loopHeaderSafeForRBM(info *ir.LoopInfo, mutObj, readObj *types.Var) bool {
	for _, e := range []ast.Expr{info.LoExpr, info.HiExpr, info.AltHiExpr} {
		if e != nil && (a.nodeWritesVar(e, mutObj) || exprReadsElementsOfVar(a.pkg, e, readObj)) {
			return false
		}
	}
	return a.rangeExprSafeForRBM(info, mutObj, readObj)
}

func (a rbmAnalyzer) rangeExprSafeForRBM(info *ir.LoopInfo, mutObj, readObj *types.Var) bool {
	if info.RangeSliceExpr == nil {
		return true
	}
	if a.nodeWritesVar(info.RangeSliceExpr, mutObj) {
		return false
	}
	if info.ValName == "_" || info.ValName == "" {
		return !exprReadsElementsOfVar(a.pkg, info.RangeSliceExpr, readObj)
	}
	r, ind := RootVarOfExpr(a.pkg, info.RangeSliceExpr)
	return !exprReadsVar(a.pkg, info.RangeSliceExpr, readObj) || (r == readObj && !ind)
}

func exprReadsElementsOfVar(pkg *packages.Package, e ast.Expr, obj *types.Var) bool {
	if e == nil {
		return false
	}
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		if found {
			return false
		}
		if call, isCall := n.(*ast.CallExpr); isCall && isBuiltinCall(pkg, call, "len") && len(call.Args) == 1 {
			if id, isID := unparen(call.Args[0]).(*ast.Ident); isID && pkg.TypesInfo.Uses[id] == obj {
				return false
			}
		}
		if id, isID := n.(*ast.Ident); isID && pkg.TypesInfo.Uses[id] == obj {
			found = true
			return false
		}
		return true
	})
	return found
}

type idxReadCheck struct {
	pkg     *packages.Package
	obj     *types.Var
	idxName string
}

func allIndexReadsMatch(pkg *packages.Package, body []ast.Stmt, obj *types.Var, idxName string) bool {
	chk := idxReadCheck{pkg: pkg, obj: obj, idxName: idxName}
	ok := true
	for _, st := range body {
		ast.Inspect(st, func(n ast.Node) bool {
			if !ok {
				return false
			}
			return chk.visit(n, &ok)
		})
	}
	return ok
}

func (c idxReadCheck) visit(n ast.Node, ok *bool) bool {
	if ix, isIx := n.(*ast.IndexExpr); isIx {
		if id, isID := unparen(ix.X).(*ast.Ident); isID && c.pkg.TypesInfo.Uses[id] == c.obj {
			idxID, okIdx := indexIdent(ix)
			if !okIdx || idxID != c.idxName {
				*ok = false
			}
			return false
		}
	}
	if id, isID := n.(*ast.Ident); isID && c.pkg.TypesInfo.Uses[id] == c.obj {
		*ok = false
	}
	return true
}

func (a rbmAnalyzer) allIndexWritesMatch(body []ast.Stmt, obj *types.Var, idxName string) bool {
	ok := true
	for _, st := range body {
		ast.Inspect(st, func(n ast.Node) bool {
			if !ok {
				return false
			}
			if !a.checkWriteIndexNode(n, obj, idxName) {
				ok = false
				return false
			}
			return true
		})
	}
	return ok
}

func (a rbmAnalyzer) checkWriteIndexNode(n ast.Node, obj *types.Var, idxName string) bool {
	switch s := n.(type) {
	case *ast.AssignStmt:
		for _, lhs := range s.Lhs {
			if r, _ := RootVarOfExpr(a.pkg, lhs); r == obj && !isIndexedAtIdent(a.pkg, lhs, obj, idxName) {
				return false
			}
		}
	case *ast.IncDecStmt:
		if r, _ := RootVarOfExpr(a.pkg, s.X); r == obj && !isIndexedAtIdent(a.pkg, s.X, obj, idxName) {
			return false
		}
	case *ast.CallExpr:
		return a.checkCallWriteIndex(s, obj, idxName)
	}
	return true
}

func (a rbmAnalyzer) checkCallWriteIndex(call *ast.CallExpr, obj *types.Var, idxName string) bool {
	if isMutBuiltinWriteTarget(a.pkg, call, obj) {
		return false
	}
	callee, args := ResolveCallTarget(a.pkg, call)
	if callee == nil {
		return true
	}
	for pos := range lookupCalleeMut(callee, a.local, a.summaries) {
		if pos < len(args) {
			if r, _ := RootVarOfExpr(a.pkg, args[pos]); r == obj && !isAddrOfIndexedIdent(a.pkg, args[pos], obj, idxName) {
				return false
			}
		}
	}
	return true
}

func isAddrOfIndexedIdent(pkg *packages.Package, expr ast.Expr, obj *types.Var, idxName string) bool {
	if un, ok := unparen(expr).(*ast.UnaryExpr); ok && un.Op == token.AND {
		return isIndexedAtIdent(pkg, un.X, obj, idxName)
	}
	return false
}

func isIndexedAtIdent(pkg *packages.Package, expr ast.Expr, obj *types.Var, idxName string) bool {
	cur := unparen(expr)
	for {
		sel, ok := cur.(*ast.SelectorExpr)
		if !ok {
			break
		}
		cur = unparen(sel.X)
	}
	ix, isIx := cur.(*ast.IndexExpr)
	if !isIx {
		return false
	}
	id, isID := unparen(ix.X).(*ast.Ident)
	if !isID || pkg.TypesInfo.Uses[id] != obj {
		return false
	}
	idxID, okIdx := indexIdent(ix)
	return okIdx && idxID == idxName
}

func indexIdent(ix *ast.IndexExpr) (string, bool) {
	if ix == nil {
		return "", false
	}
	id, ok := unparen(ix.Index).(*ast.Ident)
	if !ok {
		return "", false
	}
	return id.Name, true
}

func (a rbmAnalyzer) isSimpleDelegateCall(st ast.Stmt, mutObj, readObj *types.Var) bool {
	call := extractDelegateCall(st)
	if call == nil {
		return false
	}
	callee, args := ResolveCallTarget(a.pkg, call)
	if callee == nil {
		return false
	}
	calleeMut := lookupCalleeMut(callee, a.local, a.summaries)
	rbm := lookupCalleeRBM(callee, a.local, a.summaries)
	mutPos, readPos, ok := collectArgPositions(a.pkg, args, calleeMut, [2]*types.Var{mutObj, readObj})
	if !ok || len(mutPos) == 0 || len(readPos) == 0 {
		return false
	}
	return allPairsInRBM(rbm, mutPos, readPos)
}

func allPairsInRBM(rbm map[[2]int]bool, mutPos, readPos []int) bool {
	for _, mp := range mutPos {
		for _, rp := range readPos {
			if !rbm[[2]int{mp, rp}] {
				return false
			}
		}
	}
	return true
}

func extractDelegateCall(st ast.Stmt) *ast.CallExpr {
	switch s := st.(type) {
	case *ast.ExprStmt:
		call, _ := unparen(s.X).(*ast.CallExpr)
		return call
	case *ast.ReturnStmt:
		if len(s.Results) == 1 {
			call, _ := unparen(s.Results[0]).(*ast.CallExpr)
			return call
		}
	}
	return nil
}

func collectArgPositions(pkg *packages.Package, args []ast.Expr, calleeMut map[int]bool, objs [2]*types.Var) (mutPos, readPos []int, ok bool) {
	mutObj, readObj := objs[0], objs[1]
	for i, arg := range args {
		if exprReadsVar(pkg, arg, readObj) {
			if !isDirectFullArg(pkg, arg, readObj) {
				return nil, nil, false
			}
			readPos = append(readPos, i)
		}
		if calleeMut[i] && argHasRoot(pkg, arg, mutObj) {
			if isSubSliceExpr(arg) {
				return nil, nil, false
			}
			mutPos = append(mutPos, i)
		}
	}
	return mutPos, readPos, true
}

func isDirectFullArg(pkg *packages.Package, arg ast.Expr, obj *types.Var) bool {
	r, _ := RootVarOfExpr(pkg, arg)
	return r == obj && !isSubSliceExpr(arg)
}

func argHasRoot(pkg *packages.Package, arg ast.Expr, obj *types.Var) bool {
	r, _ := RootVarOfExpr(pkg, arg)
	return r == obj
}

func isSubSliceExpr(e ast.Expr) bool {
	switch x := unparen(e).(type) {
	case *ast.SliceExpr:
		return true
	case *ast.CallExpr:
		return isSliceRangeHelper(x)
	}
	return false
}

func (a rbmAnalyzer) isSingleAssignReadingBeforeWrite(st ast.Stmt, mutObj, readObj *types.Var) bool {
	as, ok := st.(*ast.AssignStmt)
	if !ok || len(as.Lhs) != 1 || len(as.Rhs) != 1 {
		return false
	}
	root, _ := RootVarOfExpr(a.pkg, as.Lhs[0])
	if root != mutObj || exprReadsVar(a.pkg, as.Lhs[0], readObj) {
		return false
	}
	return !a.nodeWritesVar(as.Rhs[0], mutObj)
}

func exprReadsVar(pkg *packages.Package, n ast.Node, obj *types.Var) bool {
	found := false
	ast.Inspect(n, func(cur ast.Node) bool {
		if found {
			return false
		}
		if id, ok := cur.(*ast.Ident); ok && pkg.TypesInfo.Uses[id] == obj {
			found = true
			return false
		}
		return true
	})
	return found
}

func (a rbmAnalyzer) nodeWritesVar(node ast.Node, obj *types.Var) bool {
	found := false
	ast.Inspect(node, func(cur ast.Node) bool {
		if found {
			return false
		}
		if a.directNodeWritesVar(cur, obj) {
			found = true
			return false
		}
		return true
	})
	return found
}

func (a rbmAnalyzer) directNodeWritesVar(cur ast.Node, obj *types.Var) bool {
	switch s := cur.(type) {
	case *ast.AssignStmt:
		for _, lhs := range s.Lhs {
			if argHasRoot(a.pkg, lhs, obj) {
				return true
			}
		}
	case *ast.IncDecStmt:
		return argHasRoot(a.pkg, s.X, obj)
	case *ast.CallExpr:
		return a.callWritesVar(s, obj)
	}
	return false
}

func (a rbmAnalyzer) callWritesVar(call *ast.CallExpr, obj *types.Var) bool {
	if isMutBuiltinWriteTarget(a.pkg, call, obj) {
		return true
	}
	if isReadOnlyBuiltinOrBinary(a.pkg, call) {
		return false
	}
	callee, args := ResolveCallTarget(a.pkg, call)
	if callee == nil {
		return anyArgHasRoot(a.pkg, call.Args, obj)
	}
	if isPureStdHelper(callee) {
		return false
	}
	calleeMut, known := lookupCalleeMutKnown(callee, a.local, a.summaries)
	if !known {
		return anyArgHasRoot(a.pkg, args, obj)
	}
	return mutArgHasRoot(a.pkg, args, calleeMut, obj)
}

func isPureStdHelper(callee *types.Func) bool {
	if callee.Pkg() == nil {
		return false
	}
	p := callee.Pkg().Path()
	return p == "runtime" || p == "math/bits"
}

func anyArgHasRoot(pkg *packages.Package, args []ast.Expr, obj *types.Var) bool {
	for _, arg := range args {
		if argHasRoot(pkg, arg, obj) {
			return true
		}
	}
	return false
}

func mutArgHasRoot(pkg *packages.Package, args []ast.Expr, calleeMut map[int]bool, obj *types.Var) bool {
	for pos := range calleeMut {
		if pos < len(args) && argHasRoot(pkg, args[pos], obj) {
			return true
		}
	}
	return false
}
