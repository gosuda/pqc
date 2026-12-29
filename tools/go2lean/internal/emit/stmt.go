package emit

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"sort"
	"strings"

	"gosuda.org/pqc/tools/go2lean/internal/checker"
	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/sanitize"
)

type ctlMode int

const (
	ctlNone ctlMode = iota
	ctlLoop
	ctlIf
)

type blockCtx struct {
	fn      *ir.FuncDecl
	retType string
	ctlRetT string
	ctl     ctlMode
	ctlVars []*types.Var
	scope   map[*types.Var]bool
	indent  int
}

func (c blockCtx) cloneScope() map[*types.Var]bool {
	out := make(map[*types.Var]bool, len(c.scope))
	maps.Copy(out, c.scope)
	return out
}

func (c blockCtx) pad() string {
	return strings.Repeat("  ", c.indent)
}

func (c blockCtx) nested() blockCtx {
	c.indent++
	return c
}

func (e *emitter) emitFuncBody(fn *ir.FuncDecl) string {
	scope := make(map[*types.Var]bool)
	for _, p := range fn.Params {
		if p.Obj != nil {
			scope[p.Obj] = true
		}
	}
	var prefix strings.Builder
	for _, r := range fn.Returns {
		if r.Obj != nil && r.LeanName != "" {
			scope[r.Obj] = true
			fmt.Fprintf(&prefix, "  let %s : %s := %s\n", r.LeanName, e.leanType(r.Type), e.zeroVal(r.Type))
		}
	}
	rt := e.funcRetType(fn)
	ctx := blockCtx{
		fn:      fn,
		retType: rt,
		ctlRetT: rt,
		scope:   scope,
		indent:  1,
	}
	tail := e.emitDefaultReturn(fn)
	return prefix.String() + e.emitStmts(fn.Decl.Body.List, tail, ctx)
}

func (e *emitter) emitDefaultReturn(fn *ir.FuncDecl) string {
	var vals []string
	for _, idx := range fn.MutParamIdx {
		vals = append(vals, fn.Params[idx].LeanName)
	}
	for _, r := range fn.Returns {
		if r.LeanName != "" {
			vals = append(vals, r.LeanName)
		} else {
			vals = append(vals, e.zeroVal(r.Type))
		}
	}
	return joinTuple(vals)
}

func (e *emitter) emitStmts(stmts []ast.Stmt, tail string, ctx blockCtx) string {
	if len(stmts) == 0 {
		return ctx.pad() + tail
	}
	st := stmts[0]
	rest := stmts[1:]
	if out, ok := e.emitSimpleStmt(st, rest, tail, ctx); ok {
		return out
	}
	return e.emitControlStmt(st, rest, tail, ctx)
}

func (e *emitter) emitSimpleStmt(st ast.Stmt, rest []ast.Stmt, tail string, ctx blockCtx) (string, bool) {
	switch s := st.(type) {
	case *ast.EmptyStmt:
		return e.emitStmts(rest, tail, ctx), true
	case *ast.DeclStmt:
		return e.emitDeclStmt(s, rest, tail, ctx), true
	case *ast.AssignStmt:
		return e.emitAssignStmt(s, rest, tail, ctx), true
	case *ast.IncDecStmt:
		return e.emitIncDecStmt(s, rest, tail, ctx), true
	case *ast.ExprStmt:
		return e.emitExprStmt(s, rest, tail, ctx), true
	default:
		return "", false
	}
}

func (e *emitter) emitControlStmt(st ast.Stmt, rest []ast.Stmt, tail string, ctx blockCtx) string {
	switch s := st.(type) {
	case *ast.ReturnStmt:
		return e.emitReturnStmt(s, ctx)
	case *ast.BranchStmt:
		return e.emitBranchStmt(s, ctx)
	case *ast.IfStmt:
		return e.emitIfStmt(s, rest, tail, ctx)
	case *ast.SwitchStmt:
		return e.emitSwitchStmt(s, rest, tail, ctx)
	case *ast.BlockStmt:
		return e.emitNestedBlock(s.List, rest, tail, ctx)
	case *ast.ForStmt:
		return e.emitLoopStmt(s, rest, tail, ctx)
	case *ast.RangeStmt:
		return e.emitLoopStmt(s, rest, tail, ctx)
	default:
		e.setErr("go2lean: unit %s: unsupported control statement %T", e.unit.Spec.Name, st)
		return ctx.pad() + tail
	}
}

func (e *emitter) emitNestedBlock(inner, rest []ast.Stmt, tail string, ctx blockCtx) string {
	combined := make([]ast.Stmt, 0, len(inner)+len(rest))
	combined = append(combined, inner...)
	combined = append(combined, rest...)
	return e.emitStmts(combined, tail, ctx)
}

func (e *emitter) emitDeclStmt(ds *ast.DeclStmt, rest []ast.Stmt, tail string, ctx blockCtx) string {
	gd, ok := ds.Decl.(*ast.GenDecl)
	if !ok {
		return e.emitStmts(rest, tail, ctx)
	}
	nextScope := ctx.cloneScope()
	var b strings.Builder
	for _, spec := range gd.Specs {
		vs, okV := spec.(*ast.ValueSpec)
		if !okV {
			continue
		}
		e.emitLocalValueSpec(&b, vs, nextScope, ctx.pad())
	}
	ctx.scope = nextScope
	b.WriteString(e.emitStmts(rest, tail, ctx))
	return b.String()
}

func (e *emitter) emitLocalValueSpec(b *strings.Builder, vs *ast.ValueSpec, scope map[*types.Var]bool, pad string) {
	for i, id := range vs.Names {
		if id.Name == "_" {
			continue
		}
		if obj, ok := e.unit.Pkg.TypesInfo.Defs[id].(*types.Var); ok {
			scope[obj] = true
			lt := e.leanType(obj.Type())
			val := e.zeroVal(obj.Type())
			if i < len(vs.Values) {
				val = e.emitExpr(vs.Values[i], obj.Type())
			}
			fmt.Fprintf(b, "%slet %s : %s := %s\n", pad, sanitize.Ident(id.Name), lt, val)
		}
	}
}

func (e *emitter) emitAssignStmt(as *ast.AssignStmt, rest []ast.Stmt, tail string, ctx blockCtx) string {
	nextScope := ctx.cloneScope()
	registerAssignDefs(e.unit.Pkg.TypesInfo, as, nextScope)
	var b strings.Builder
	e.emitAssignCore(&b, as, ctx.pad())
	ctx.scope = nextScope
	b.WriteString(e.emitStmts(rest, tail, ctx))
	return b.String()
}

func (e *emitter) emitAssignCore(b *strings.Builder, as *ast.AssignStmt, pad string) {
	if as.Tok != token.ASSIGN && as.Tok != token.DEFINE {
		e.emitCompoundAssign(b, as, pad)
		return
	}
	if len(as.Rhs) == 1 && isCallNeedingUnpack(e, as.Rhs[0], len(as.Lhs)) {
		if call, ok := unparenExpr(as.Rhs[0]).(*ast.CallExpr); ok {
			e.emitCallAssign(b, as.Lhs, call, pad)
			return
		}
	}
	e.emitMultiAssign(b, as.Lhs, as.Rhs, pad)
}

func registerAssignDefs(info *types.Info, as *ast.AssignStmt, scope map[*types.Var]bool) {
	for _, lhs := range as.Lhs {
		if id, ok := lhs.(*ast.Ident); ok {
			if obj, okV := info.Defs[id].(*types.Var); okV {
				scope[obj] = true
			}
		}
	}
}

func isCallNeedingUnpack(e *emitter, rhs ast.Expr, lhsCount int) bool {
	call, ok := unparenExpr(rhs).(*ast.CallExpr)
	if !ok {
		return false
	}
	if lhsCount > 1 || isCopyCall(e, call) {
		return true
	}
	callee, _ := checker.ResolveCallTarget(e.unit.Pkg, call)
	return callee != nil && len(e.calleeMutIndices(callee)) > 0
}

func (e *emitter) emitCompoundAssign(b *strings.Builder, as *ast.AssignStmt, pad string) {
	lhs, rhs := as.Lhs[0], as.Rhs[0]
	op, ok := compoundToBinaryOp(as.Tok)
	if !ok {
		e.setErr("go2lean: unit %s: unsupported compound assign operator %s", e.unit.Spec.Name, as.Tok)
		return
	}
	lhsT := e.exprType(lhs)
	rhsVal := e.hoistCompoundCallRHS(b, rhs, pad)
	var val string
	if op == token.SHL || op == token.SHR {
		val = e.emitShiftParts(e.emitExpr(lhs, lhsT), rhs, lhsT, op)
	} else {
		if rhsVal == "" {
			rhsVal = e.emitExpr(rhs, lhsT)
		}
		val = e.emitArithOrBitParts(lhsT, op, e.emitExpr(lhs, lhsT), rhsVal)
	}
	e.emitLValueWrite(b, lhs, val, pad)
}

func (e *emitter) hoistCompoundCallRHS(b *strings.Builder, rhs ast.Expr, pad string) string {
	call, ok := unparenExpr(rhs).(*ast.CallExpr)
	if !ok || !isCallNeedingUnpack(e, rhs, 1) {
		return ""
	}
	callee, args := checker.ResolveCallTarget(e.unit.Pkg, call)
	if callee == nil {
		return ""
	}
	rhsVal := e.fresh("rhs")
	e.emitUserCallAssignToNames(b, callBindReq{
		retNames: []string{rhsVal},
		callee:   callee,
		args:     args,
		pad:      pad,
	})
	return rhsVal
}

func (e *emitter) emitShiftParts(lhsExpr string, rhs ast.Expr, lhsT types.Type, op token.Token) string {
	lt := leanBasicOrInt(lhsT)
	rhsNat := e.shiftCountNat(rhs)
	if lt == "Int" {
		h := "shlI64"
		if op == token.SHR {
			h = "sarI64"
		}
		return fmt.Sprintf("(%s (%s (%s %s) %s))", e.rt("i64ToInt"), e.rt(h), e.rt("i64"), lhsExpr, rhsNat)
	}
	return fmt.Sprintf("(%s %s %s)", e.rt(shiftHelper(lt, op)), lhsExpr, rhsNat)
}

func (e *emitter) emitArithOrBitParts(lhsT types.Type, op token.Token, lhsVal, rhsVal string) string {
	lt := leanBasicOrInt(lhsT)
	switch op {
	case token.ADD:
		return fmt.Sprintf("(%s + %s)", lhsVal, rhsVal)
	case token.SUB:
		return fmt.Sprintf("(%s - %s)", lhsVal, rhsVal)
	case token.MUL:
		return fmt.Sprintf("(%s * %s)", lhsVal, rhsVal)
	case token.QUO:
		return e.emitDivRem(lt, lhsVal, rhsVal, true)
	case token.REM:
		return e.emitDivRem(lt, lhsVal, rhsVal, false)
	default:
		return e.emitBitBin(lt, op, lhsVal, rhsVal)
	}
}

func (e *emitter) emitMultiAssign(b *strings.Builder, lhs, rhs []ast.Expr, pad string) {
	if len(lhs) == 1 {
		e.emitLValueWrite(b, lhs[0], e.emitExpr(rhs[0], e.exprType(lhs[0])), pad)
		return
	}
	tmps := make([]string, len(rhs))
	for i, r := range rhs {
		tName := e.fresh("a")
		tmps[i] = tName
		lt := e.leanType(pickConcrete(e.exprType(lhs[i]), e.exprType(r)))
		fmt.Fprintf(b, "%slet %s : %s := %s\n", pad, tName, lt, e.emitExpr(r, e.exprType(lhs[i])))
	}
	for i, l := range lhs {
		e.emitLValueWrite(b, l, tmps[i], pad)
	}
}

func (e *emitter) emitIncDecStmt(s *ast.IncDecStmt, rest []ast.Stmt, tail string, ctx blockCtx) string {
	t := e.exprType(s.X)
	lt := leanBasicOrInt(t)
	cur := e.emitExpr(s.X, t)
	op := "+"
	if s.Tok == token.DEC {
		op = "-"
	}
	nextVal := fmt.Sprintf("(%s %s (1 : %s))", cur, op, lt)
	var b strings.Builder
	e.emitLValueWrite(&b, s.X, nextVal, ctx.pad())
	b.WriteString(e.emitStmts(rest, tail, ctx))
	return b.String()
}

func (e *emitter) emitExprStmt(es *ast.ExprStmt, rest []ast.Stmt, tail string, ctx blockCtx) string {
	call, ok := unparenExpr(es.X).(*ast.CallExpr)
	if !ok {
		return e.emitStmts(rest, tail, ctx)
	}
	var b strings.Builder
	e.emitCallAssign(&b, nil, call, ctx.pad())
	b.WriteString(e.emitStmts(rest, tail, ctx))
	return b.String()
}

func (e *emitter) emitLValueWrite(b *strings.Builder, lhs ast.Expr, val, pad string) {
	switch x := unparenExpr(lhs).(type) {
	case *ast.Ident:
		if x.Name == "_" {
			return
		}
		fmt.Fprintf(b, "%slet %s : %s := %s\n", pad, sanitize.Ident(x.Name), e.leanType(e.exprType(x)), val)
	case *ast.StarExpr:
		e.emitLValueWrite(b, x.X, val, pad)
	case *ast.IndexExpr:
		e.emitIndexWrite(b, x, val, pad)
	case *ast.SelectorExpr:
		base := e.emitExpr(x.X, nil)
		updated := fmt.Sprintf("{ %s with %s := %s }", base, sanitize.Ident(x.Sel.Name), val)
		e.emitLValueWrite(b, x.X, updated, pad)
	default:
		e.setErr("go2lean: unit %s: unsupported lvalue write target %T", e.unit.Spec.Name, lhs)
	}
}

func (e *emitter) emitIndexWrite(b *strings.Builder, ix *ast.IndexExpr, val, pad string) {
	idx := e.toIntExpr(e.emitExpr(ix.Index, nil), e.exprType(ix.Index))
	base := e.emitExpr(ix.X, nil)
	setter := e.rt("setArr")
	if isSliceType(e.exprType(ix.X)) {
		setter = e.rt("sSet")
	}
	updated := fmt.Sprintf("(%s %s %s %s)", setter, base, idx, val)
	e.emitLValueWrite(b, ix.X, updated, pad)
}

func (e *emitter) calleeMutIndices(callee *types.Func) []int {
	if fd, ok := e.unit.FuncByObj[callee]; ok {
		return fd.MutParamIdx
	}
	if sum, ok := e.summaries[callee]; ok {
		return sum.MutParamIdx
	}
	return nil
}

func (e *emitter) collectModifiedOuterVars(stmts []ast.Stmt, scope map[*types.Var]bool) []*types.Var {
	seen := make(map[*types.Var]bool)
	for _, st := range stmts {
		ast.Inspect(st, func(n ast.Node) bool {
			e.markModifiedOuterNode(n, scope, seen)
			return true
		})
	}
	out := make([]*types.Var, 0, len(seen))
	for v := range seen {
		out = append(out, v)
	}
	sort.Slice(out, func(i, j int) bool {
		return sanitize.Ident(out[i].Name()) < sanitize.Ident(out[j].Name())
	})
	return out
}

func (e *emitter) markModifiedOuterNode(n ast.Node, scope, seen map[*types.Var]bool) {
	switch s := n.(type) {
	case *ast.AssignStmt:
		for _, lhs := range s.Lhs {
			e.markIfInScope(lhs, scope, seen)
		}
	case *ast.IncDecStmt:
		e.markIfInScope(s.X, scope, seen)
	case *ast.CallExpr:
		e.markModifiedOuterCall(s, scope, seen)
	}
}

func (e *emitter) markIfInScope(expr ast.Expr, scope, seen map[*types.Var]bool) {
	if r, _ := checker.RootVarOfExpr(e.unit.Pkg, expr); r != nil && scope[r] {
		seen[r] = true
	}
}

func (e *emitter) markModifiedOuterCall(call *ast.CallExpr, scope, seen map[*types.Var]bool) {
	if e.isMutBuiltinOrBinary(call) {
		e.markIfInScope(call.Args[0], scope, seen)
		return
	}
	callee, args := checker.ResolveCallTarget(e.unit.Pkg, call)
	if callee == nil {
		return
	}
	for _, pos := range e.calleeMutIndices(callee) {
		if pos < len(args) {
			e.markIfInScope(args[pos], scope, seen)
		}
	}
}

func (e *emitter) isMutBuiltinOrBinary(call *ast.CallExpr) bool {
	if isCopyCall(e, call) && len(call.Args) == 2 {
		return true
	}
	if isClearCall(e, call) && len(call.Args) == 1 {
		return true
	}
	return isBinaryPutExpr(e, call)
}

func isBinaryPutExpr(e *emitter, call *ast.CallExpr) bool {
	if len(call.Args) != 2 {
		return false
	}
	sel, ok := unparenExpr(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	pkgPath, _, ok := checker.BinaryOrderOf(e.unit.Pkg, sel.X)
	return ok && pkgPath == "encoding/binary" && strings.HasPrefix(sel.Sel.Name, "PutUint")
}

func varsTuple(vars []*types.Var) string {
	if len(vars) == 0 {
		return "()"
	}
	names := make([]string, len(vars))
	for i, v := range vars {
		names[i] = sanitize.Ident(v.Name())
	}
	return joinTuple(names)
}

func (e *emitter) varsProdType(vars []*types.Var) string {
	if len(vars) == 0 {
		return "Unit"
	}
	ts := make([]string, len(vars))
	for i, v := range vars {
		ts[i] = e.leanType(v.Type())
	}
	return joinProdType(ts)
}

var compoundOpMap = map[token.Token]token.Token{
	token.ADD_ASSIGN:     token.ADD,
	token.SUB_ASSIGN:     token.SUB,
	token.MUL_ASSIGN:     token.MUL,
	token.QUO_ASSIGN:     token.QUO,
	token.REM_ASSIGN:     token.REM,
	token.AND_ASSIGN:     token.AND,
	token.OR_ASSIGN:      token.OR,
	token.XOR_ASSIGN:     token.XOR,
	token.AND_NOT_ASSIGN: token.AND_NOT,
	token.SHL_ASSIGN:     token.SHL,
	token.SHR_ASSIGN:     token.SHR,
}

func compoundToBinaryOp(tok token.Token) (token.Token, bool) {
	op, ok := compoundOpMap[tok]
	return op, ok
}

func isCopyCall(e *emitter, call *ast.CallExpr) bool {
	return isBuiltinIdentCall(e, call, "copy")
}

func isClearCall(e *emitter, call *ast.CallExpr) bool {
	return isBuiltinIdentCall(e, call, "clear")
}

func isBuiltinIdentCall(e *emitter, call *ast.CallExpr, name string) bool {
	id, ok := unparenExpr(call.Fun).(*ast.Ident)
	if !ok || id.Name != name {
		return false
	}
	_, isB := e.unit.Pkg.TypesInfo.Uses[id].(*types.Builtin)
	return isB
}

func isSliceRangeCall(call *ast.CallExpr) bool {
	id, ok := unparenExpr(call.Fun).(*ast.Ident)
	return ok && id.Name == "sliceRange"
}

func isArrayExpr(e *emitter, expr ast.Expr) bool {
	ok, _ := arrayLenOf(e.exprType(expr))
	return ok
}
