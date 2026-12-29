package emit

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"gosuda.org/pqc/tools/go2lean/internal/checker"
)

type callBindReq struct {
	lhs      []ast.Expr
	retNames []string
	callee   *types.Func
	args     []ast.Expr
	pad      string
}

type subSliceCopyReq struct {
	baseExpr ast.Expr
	loExpr   ast.Expr
	subExpr  ast.Expr
	srcTmp   string
	pad      string
}

func (e *emitter) emitCallAssign(b *strings.Builder, lhs []ast.Expr, call *ast.CallExpr, pad string) {
	if isCopyCall(e, call) {
		e.emitCopyStmt(b, lhs, call, pad)
		return
	}
	if isClearCall(e, call) {
		e.emitClearStmt(b, call, pad)
		return
	}
	if e.emitBinaryPutStmt(b, call, pad) {
		return
	}
	callee, args := checker.ResolveCallTarget(e.unit.Pkg, call)
	if callee == nil || isKeepAlive(callee) {
		return
	}
	if callee.Pkg() != nil && callee.Pkg().Path() == "math/bits" {
		e.emitMultiReturnExpr(b, lhs, e.emitBitsCall(callee.Name(), args), pad)
		return
	}
	e.emitUserCallAssign(b, callBindReq{lhs: lhs, callee: callee, args: args, pad: pad})
}

func isKeepAlive(callee *types.Func) bool {
	return callee.Pkg() != nil && callee.Pkg().Path() == "runtime" && callee.Name() == "KeepAlive"
}

func (e *emitter) emitClearStmt(b *strings.Builder, call *ast.CallExpr, pad string) {
	if len(call.Args) != 1 {
		return
	}
	arg := unparenExpr(call.Args[0])
	slType, ok := e.exprType(arg).Underlying().(*types.Slice)
	if !ok {
		return
	}
	if sl, isSl := arg.(*ast.SliceExpr); isSl && sl.Low == nil && sl.High == nil {
		if isArr, n := arrayLenOf(e.exprType(sl.X)); isArr {
			zeroed := fmt.Sprintf("(%s %d %s)", e.rt("mkArr"), n, e.zeroVal(slType.Elem()))
			e.emitLValueWrite(b, sl.X, zeroed, pad)
			return
		}
	}
	sExpr := e.emitExpr(arg, nil)
	kVar := e.fresh("k")
	sVar := e.fresh("s")
	updated := fmt.Sprintf("(%s (0 : Int) (%s %s) %s (fun (%s : Int) %s => %s %s %s %s))",
		e.rt("forRange"), e.rt("sLen"), sExpr, sExpr, kVar, sVar, e.rt("sSet"), sVar, kVar, e.zeroVal(slType.Elem()))
	e.emitMutArgWriteback(b, arg, updated, pad)
}

func (e *emitter) emitMultiReturnExpr(b *strings.Builder, lhs []ast.Expr, expr, pad string) {
	if len(lhs) == 0 {
		return
	}
	if len(lhs) == 1 {
		e.emitLValueWrite(b, lhs[0], expr, pad)
		return
	}
	tmps := make([]string, len(lhs))
	for i := range lhs {
		tmps[i] = e.fresh("r")
	}
	fmt.Fprintf(b, "%slet %s := %s\n", pad, joinTuple(tmps), expr)
	for i, l := range lhs {
		e.emitLValueWrite(b, l, tmps[i], pad)
	}
}

func (e *emitter) emitUserCallAssign(b *strings.Builder, req callBindReq) {
	sig, ok := req.callee.Type().(*types.Signature)
	if !ok {
		return
	}
	numRets := sig.Results().Len()
	retTmps := make([]string, numRets)
	for i := range numRets {
		retTmps[i] = e.fresh("r")
	}
	req.retNames = retTmps
	e.emitUserCallAssignToNames(b, req)
	for i, l := range req.lhs {
		if i < len(retTmps) {
			e.emitLValueWrite(b, l, retTmps[i], req.pad)
		}
	}
}

func (e *emitter) emitUserCallAssignToNames(b *strings.Builder, req callBindReq) {
	sig, ok := req.callee.Type().(*types.Signature)
	if !ok {
		return
	}
	mutIdxs := e.calleeMutIndices(req.callee)
	numRets := sig.Results().Len()
	if len(mutIdxs)+numRets == 0 {
		return
	}
	mutTmps := make([]string, len(mutIdxs))
	for i := range mutIdxs {
		mutTmps[i] = e.fresh("m")
	}
	retTmps := make([]string, numRets)
	for i := range numRets {
		if i < len(req.retNames) {
			retTmps[i] = req.retNames[i]
		} else {
			retTmps[i] = e.fresh("r")
		}
	}
	allTmps := append(append([]string{}, mutTmps...), retTmps...)
	fmt.Fprintf(b, "%slet %s := %s\n", req.pad, joinTuple(allTmps), e.emitUserCallExpr(req.callee, req.args))
	for i, paramPos := range mutIdxs {
		if paramPos < len(req.args) {
			e.emitMutArgWriteback(b, req.args[paramPos], mutTmps[i], req.pad)
		}
	}
}

func (e *emitter) emitMutArgWriteback(b *strings.Builder, arg ast.Expr, val, pad string) {
	a := unparenExpr(arg)
	if e.emitCallArgWriteback(b, a, val, pad) {
		return
	}
	if sl, ok := a.(*ast.SliceExpr); ok {
		e.emitSliceExprWriteback(b, sl, val, pad)
		return
	}
	if un, ok := a.(*ast.UnaryExpr); ok && un.Op == token.AND {
		e.emitLValueWrite(b, un.X, val, pad)
		return
	}
	e.emitLValueWrite(b, a, val, pad)
}

func (e *emitter) emitCallArgWriteback(b *strings.Builder, a ast.Expr, val, pad string) bool {
	call, ok := a.(*ast.CallExpr)
	if !ok {
		return false
	}
	if tv, okT := e.unit.Pkg.TypesInfo.Types[call.Fun]; okT && tv.IsType() && len(call.Args) == 1 {
		e.emitMutArgWriteback(b, call.Args[0], val, pad)
		return true
	}
	if isSliceRangeCall(call) && len(call.Args) == 3 {
		e.emitSubSliceWriteback(b, subSliceCopyReq{baseExpr: call.Args[0], loExpr: call.Args[1], srcTmp: val, pad: pad})
		return true
	}
	return false
}

func (e *emitter) emitSliceExprWriteback(b *strings.Builder, sl *ast.SliceExpr, val, pad string) {
	isArr, _ := arrayLenOf(e.exprType(sl.X))
	if isArr && sl.Low == nil && sl.High == nil {
		base := e.emitExpr(sl.X, nil)
		updated := fmt.Sprintf("(%s %s %s.data (0 : Nat) %s.off (min %s.size %s.len))",
			e.rt("arrCopy"), base, val, val, base, val)
		e.emitLValueWrite(b, sl.X, updated, pad)
		return
	}
	e.emitSubSliceWriteback(b, subSliceCopyReq{baseExpr: sl.X, loExpr: sl.Low, srcTmp: val, pad: pad})
}

func (e *emitter) emitSubSliceWriteback(b *strings.Builder, req subSliceCopyReq) {
	base := e.emitExpr(req.baseExpr, nil)
	loStr := e.sliceLowExpr(req.loExpr)
	kVar := e.fresh("k")
	sVar := e.fresh("s")
	setter := e.rt("sSet")
	if isArrayExpr(e, req.baseExpr) {
		setter = e.rt("setArr")
	}
	updated := fmt.Sprintf("(%s (0 : Int) (%s %s) %s (fun (%s : Int) %s => %s %s (%s + %s) (%s %s %s)))",
		e.rt("forRange"), e.rt("sLen"), req.srcTmp, base, kVar, sVar,
		setter, sVar, loStr, kVar, e.rt("sGet"), req.srcTmp, kVar)
	e.emitLValueWrite(b, req.baseExpr, updated, req.pad)
}

func (e *emitter) emitCopyStmt(b *strings.Builder, lhs []ast.Expr, call *ast.CallExpr, pad string) {
	dst, src := call.Args[0], call.Args[1]
	srcTmp := e.fresh("src")
	fmt.Fprintf(b, "%slet %s := %s\n", pad, srcTmp, e.emitExpr(src, nil))
	e.emitCopyIntoDst(b, dst, srcTmp, pad)
	if len(lhs) == 1 {
		dLen := e.emitLenCall(dst)
		sLen := fmt.Sprintf("(%s %s)", e.rt("sLen"), srcTmp)
		cnt := fmt.Sprintf("(if decide (%s < %s) then %s else %s)", dLen, sLen, dLen, sLen)
		e.emitLValueWrite(b, lhs[0], cnt, pad)
	}
}

func (e *emitter) emitCopyIntoDst(b *strings.Builder, dst ast.Expr, srcTmp, pad string) {
	d := unparenExpr(dst)
	if call, ok := d.(*ast.CallExpr); ok && isSliceRangeCall(call) && len(call.Args) == 3 {
		e.emitCopyIntoSubSlice(b, subSliceCopyReq{baseExpr: call.Args[0], loExpr: call.Args[1], subExpr: d, srcTmp: srcTmp, pad: pad})
		return
	}
	if sl, ok := d.(*ast.SliceExpr); ok {
		e.emitCopyIntoSliceExpr(b, sl, subSliceCopyReq{subExpr: d, srcTmp: srcTmp, pad: pad})
		return
	}
	updated := fmt.Sprintf("(%s %s %s)", e.rt("sCopy"), e.emitExpr(d, nil), srcTmp)
	e.emitLValueWrite(b, d, updated, pad)
}

func (e *emitter) emitCopyIntoSliceExpr(b *strings.Builder, sl *ast.SliceExpr, req subSliceCopyReq) {
	isArr, _ := arrayLenOf(e.exprType(sl.X))
	if sl.Low == nil && sl.High == nil {
		base := e.emitExpr(sl.X, nil)
		if isArr {
			updated := fmt.Sprintf("(%s %s %s.data (0 : Nat) %s.off (min %s.size %s.len))",
				e.rt("arrCopy"), base, req.srcTmp, req.srcTmp, base, req.srcTmp)
			e.emitLValueWrite(b, sl.X, updated, req.pad)
			return
		}
		updated := fmt.Sprintf("(%s %s %s)", e.rt("sCopy"), base, req.srcTmp)
		e.emitLValueWrite(b, sl.X, updated, req.pad)
		return
	}
	req.baseExpr = sl.X
	req.loExpr = sl.Low
	e.emitCopyIntoSubSlice(b, req)
}

func (e *emitter) emitCopyIntoSubSlice(b *strings.Builder, req subSliceCopyReq) {
	base := e.emitExpr(req.baseExpr, nil)
	loStr := e.sliceLowExpr(req.loExpr)
	subLen := e.emitLenCall(req.subExpr)
	srcLen := fmt.Sprintf("(%s %s)", e.rt("sLen"), req.srcTmp)
	nVar := e.fresh("n")
	fmt.Fprintf(b, "%slet %s : Int := if decide (%s < %s) then %s else %s\n", req.pad, nVar, subLen, srcLen, subLen, srcLen)
	kVar := e.fresh("k")
	sVar := e.fresh("s")
	setter := e.rt("sSet")
	if isArrayExpr(e, req.baseExpr) {
		setter = e.rt("setArr")
	}
	updated := fmt.Sprintf("(%s (0 : Int) %s %s (fun (%s : Int) %s => %s %s (%s + %s) (%s %s %s)))",
		e.rt("forRange"), nVar, base, kVar, sVar,
		setter, sVar, loStr, kVar, e.rt("sGet"), req.srcTmp, kVar)
	e.emitLValueWrite(b, req.baseExpr, updated, req.pad)
}

type binaryPutReq struct {
	helper string
	dst    ast.Expr
	val    string
	pad    string
}

func (e *emitter) emitBinaryPutStmt(b *strings.Builder, call *ast.CallExpr, pad string) bool {
	sel, ok := unparenExpr(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	pkgPath, order, ok := checker.BinaryOrderOf(e.unit.Pkg, sel.X)
	if !ok || pkgPath != "encoding/binary" {
		return false
	}
	helper, okH := binarySlicePutHelper(order, sel.Sel.Name)
	if !okH || len(call.Args) != 2 {
		return false
	}
	e.emitBinaryPutWrite(b, binaryPutReq{
		helper: helper,
		dst:    unparenExpr(call.Args[0]),
		val:    e.emitExpr(call.Args[1], nil),
		pad:    pad,
	})
	return true
}

func (e *emitter) emitBinaryPutWrite(b *strings.Builder, req binaryPutReq) {
	if sl, isSl := req.dst.(*ast.SliceExpr); isSl {
		e.emitBinaryPutSliceExpr(b, sl, req)
		return
	}
	if call, isCall := req.dst.(*ast.CallExpr); isCall && isSliceRangeCall(call) {
		tmp := e.fresh("b")
		fmt.Fprintf(b, "%slet %s := (%s %s %s)\n", req.pad, tmp, e.rt(req.helper), e.emitExpr(req.dst, nil), req.val)
		e.emitMutArgWriteback(b, req.dst, tmp, req.pad)
		return
	}
	updated := fmt.Sprintf("(%s %s %s)", e.rt(req.helper), e.emitExpr(req.dst, nil), req.val)
	e.emitMutArgWriteback(b, req.dst, updated, req.pad)
}

func (e *emitter) emitBinaryPutSliceExpr(b *strings.Builder, sl *ast.SliceExpr, req binaryPutReq) {
	if isArrayExpr(e, sl.X) {
		tmp := e.fresh("b")
		fmt.Fprintf(b, "%slet %s := (%s %s %s)\n", req.pad, tmp, e.rt(req.helper), e.emitSlice(sl), req.val)
		e.emitLValueWrite(b, sl.X, tmp+".data", req.pad)
		return
	}
	if sl.Low == nil && sl.High == nil {
		updated := fmt.Sprintf("(%s %s %s)", e.rt(req.helper), e.emitExpr(sl.X, nil), req.val)
		e.emitLValueWrite(b, sl.X, updated, req.pad)
		return
	}
	tmp := e.fresh("b")
	base := e.emitExpr(sl.X, nil)
	fmt.Fprintf(b, "%slet %s := (%s %s %s)\n", req.pad, tmp, e.rt(req.helper), e.emitSlice(sl), req.val)
	updated := fmt.Sprintf("{ %s with data := %s.data }", base, tmp)
	e.emitLValueWrite(b, sl.X, updated, req.pad)
}

func (e *emitter) emitReturnStmt(rs *ast.ReturnStmt, ctx blockCtx) string {
	if len(rs.Results) == 1 {
		if out, ok := e.emitCallReturnStmt(rs.Results[0], ctx); ok {
			return out
		}
	}
	vals := e.collectReturnVals(rs, ctx)
	return formatReturnExpr(e, joinTuple(vals), ctx)
}

func (e *emitter) collectReturnVals(rs *ast.ReturnStmt, ctx blockCtx) []string {
	var vals []string
	for _, idx := range ctx.fn.MutParamIdx {
		vals = append(vals, ctx.fn.Params[idx].LeanName)
	}
	if len(rs.Results) == 0 {
		for _, r := range ctx.fn.Returns {
			vals = append(vals, r.LeanName)
		}
		return vals
	}
	for i, res := range rs.Results {
		var rt types.Type
		if i < len(ctx.fn.Returns) {
			rt = ctx.fn.Returns[i].Type
		}
		vals = append(vals, e.emitExpr(res, rt))
	}
	return vals
}

func (e *emitter) emitCallReturnStmt(expr ast.Expr, ctx blockCtx) (string, bool) {
	call, ok := unparenExpr(expr).(*ast.CallExpr)
	if !ok {
		return "", false
	}
	callee, args := checker.ResolveCallTarget(e.unit.Pkg, call)
	if callee == nil {
		return "", false
	}
	sig, okS := callee.Type().(*types.Signature)
	if !okS {
		return "", false
	}
	numRets := sig.Results().Len()
	if len(e.calleeMutIndices(callee)) == 0 && numRets <= 1 {
		return "", false
	}
	retNames := make([]string, numRets)
	for i := range numRets {
		retNames[i] = e.fresh("ret")
	}
	var b strings.Builder
	e.emitUserCallAssignToNames(&b, callBindReq{retNames: retNames, callee: callee, args: args, pad: ctx.pad()})
	var vals []string
	for _, idx := range ctx.fn.MutParamIdx {
		vals = append(vals, ctx.fn.Params[idx].LeanName)
	}
	vals = append(vals, retNames...)
	b.WriteString(formatReturnExpr(e, joinTuple(vals), ctx))
	return b.String(), true
}

func formatReturnExpr(e *emitter, tuple string, ctx blockCtx) string {
	switch ctx.ctl {
	case ctlLoop:
		return fmt.Sprintf("%s%s.ret %s", ctx.pad(), e.rt("LoopCtl"), tuple)
	case ctlIf:
		return fmt.Sprintf("%sSum.inr (%s.ret %s)", ctx.pad(), e.rt("LoopCtl"), tuple)
	default:
		return ctx.pad() + tuple
	}
}

func (e *emitter) emitBranchStmt(bs *ast.BranchStmt, ctx blockCtx) string {
	stExpr := varsTuple(ctx.ctlVars)
	ctlName := e.rt("LoopCtl")
	ctor := "cont"
	if bs.Tok == token.BREAK {
		ctor = "brk"
	}
	switch ctx.ctl {
	case ctlLoop:
		return fmt.Sprintf("%s%s.%s %s", ctx.pad(), ctlName, ctor, stExpr)
	case ctlIf:
		return fmt.Sprintf("%sSum.inr (%s.%s %s)", ctx.pad(), ctlName, ctor, stExpr)
	default:
		e.setErr("go2lean: unit %s: branch statement %s outside loop control context", e.unit.Spec.Name, bs.Tok)
		return ctx.pad() + "()"
	}
}
