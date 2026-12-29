package emit

import (
	"fmt"
	"go/ast"
	"go/types"
	"strings"

	"gosuda.org/pqc/tools/go2lean/internal/ir"
	"gosuda.org/pqc/tools/go2lean/internal/sanitize"
)

type loopRender struct {
	info       *ir.LoopInfo
	loExpr     string
	hiExpr     string
	idxLean    string
	stPat      string
	bodyPrefix string
	condStr    string
	bodyStmts  []ast.Stmt
	modVars    []*types.Var
	loopScope  map[*types.Var]bool
	rest       []ast.Stmt
	tail       string
	ctx        blockCtx
}

func (e *emitter) emitLoopStmt(loopNode ast.Stmt, rest []ast.Stmt, tail string, ctx blockCtx) string {
	info := ctx.fn.Loops[loopNode]
	if info == nil {
		e.setErr("go2lean: unit %s: missing LoopInfo for loop statement", e.unit.Spec.Name)
		return e.emitStmts(rest, tail, ctx)
	}
	base := loopRender{info: info, rest: rest, tail: tail, ctx: ctx}
	if info.Kind == ir.LoopFuel {
		return e.emitFuelLoop(loopNode, base)
	}
	return e.emitCountedLoop(base)
}

func (e *emitter) emitCountedLoop(lr loopRender) string {
	modVars := e.collectModifiedOuterVars(lr.info.BodyStmts, lr.ctx.scope)
	bodyScope := lr.ctx.cloneScope()
	if lr.info.VarObj != nil {
		bodyScope[lr.info.VarObj] = true
	}
	if lr.info.ValObj != nil {
		bodyScope[lr.info.ValObj] = true
	}
	lambdaIdx, varConv := e.countedIndexBinding(lr.info, lr.ctx.nested().pad())
	loExpr, hiExpr := e.loopBounds(lr.info)
	lr.loExpr = loExpr
	lr.hiExpr = hiExpr
	lr.idxLean = lambdaIdx
	lr.stPat = varsTuple(modVars)
	lr.bodyPrefix = varConv + e.rangeValueBinding(lr.info, lambdaIdx, lr.ctx.nested().pad())
	lr.bodyStmts = lr.info.BodyStmts
	lr.modVars = modVars
	lr.loopScope = bodyScope
	if !lr.info.NeedsCtl {
		return e.emitPureCountedLoop(lr)
	}
	return e.emitCtlCountedLoop(lr)
}

func (e *emitter) countedIndexBinding(info *ir.LoopInfo, pad string) (lambdaIdx, prefix string) {
	idxLean := sanitize.Ident(info.VarName)
	if idxLean == "_" {
		return e.fresh("i"), ""
	}
	if info.VarType == nil {
		return idxLean, ""
	}
	varLT := e.leanType(info.VarType)
	if varLT == "Int" {
		return idxLean, ""
	}
	rawIdx := e.fresh("idx")
	conv := fmt.Sprintf("%slet %s : %s := (%s %s)\n", pad, idxLean, varLT, e.rt(fromIntHelper(varLT)), rawIdx)
	return rawIdx, conv
}

func (e *emitter) emitPureCountedLoop(lr loopRender) string {
	var b strings.Builder
	callHead := e.countedLoopHead(lr, false)
	bodyCtx := lr.ctx.nested()
	bodyCtx.scope = lr.loopScope
	bodyCtx.ctl = ctlNone
	fmt.Fprintf(&b, "%slet %s := %s (fun (%s : Int) %s =>\n", lr.ctx.pad(), lr.stPat, callHead, lr.idxLean, lr.stPat)
	b.WriteString(lr.bodyPrefix)
	b.WriteString(e.emitStmts(lr.bodyStmts, lr.stPat, bodyCtx))
	b.WriteString(")\n")
	b.WriteString(e.emitStmts(lr.rest, lr.tail, lr.ctx))
	return b.String()
}

func (e *emitter) emitCtlCountedLoop(lr loopRender) string {
	var b strings.Builder
	ctl := e.rt("LoopCtl")
	callHead := e.countedLoopHead(lr, true)
	bodyCtx := lr.ctx.nested()
	bodyCtx.scope = lr.loopScope
	bodyCtx.ctl = ctlLoop
	bodyCtx.ctlVars = lr.modVars
	contTail := fmt.Sprintf("%s.cont %s", ctl, lr.stPat)
	fmt.Fprintf(&b, "%smatch (%s (fun (%s : Int) %s =>\n", lr.ctx.pad(), callHead, lr.idxLean, lr.stPat)
	b.WriteString(lr.bodyPrefix)
	b.WriteString(e.emitStmts(lr.bodyStmts, contTail, bodyCtx))
	fmt.Fprintf(&b, ") : %s (%s) (%s)) with\n", ctl, e.varsProdType(lr.modVars), lr.ctx.ctlRetT)
	e.writeCtlLoopMatchArms(&b, ctl, lr)
	return b.String()
}

func (e *emitter) writeCtlLoopMatchArms(b *strings.Builder, ctl string, lr loopRender) {
	pad := lr.ctx.pad()
	switch lr.ctx.ctl {
	case ctlLoop:
		fmt.Fprintf(b, "%s| %s.ret _r => %s.ret _r\n", pad, ctl, ctl)
	case ctlIf:
		fmt.Fprintf(b, "%s| %s.ret _r => Sum.inr (%s.ret _r)\n", pad, ctl, ctl)
	default:
		fmt.Fprintf(b, "%s| %s.ret _r => _r\n", pad, ctl)
	}
	fmt.Fprintf(b, "%s| %s.brk %s | %s.cont %s =>\n", pad, ctl, lr.stPat, ctl, lr.stPat)
	b.WriteString(e.emitStmts(lr.rest, lr.tail, lr.ctx.nested()))
}

func (e *emitter) countedLoopHead(lr loopRender, withCtl bool) string {
	switch lr.info.Kind {
	case ir.LoopRangeStep:
		h := "forRangeStep"
		if withCtl {
			h = "forRangeStepCtl"
		}
		return fmt.Sprintf("%s %s %s (%d : Int) %s", e.rt(h), lr.loExpr, lr.hiExpr, lr.info.Step, lr.stPat)
	case ir.LoopDown:
		h := "forDown"
		if withCtl {
			h = "forDownCtl"
		}
		return fmt.Sprintf("%s %s %s %s", e.rt(h), lr.hiExpr, lr.loExpr, lr.stPat)
	default:
		h := "forRange"
		if withCtl {
			h = "forRangeCtl"
		}
		return fmt.Sprintf("%s %s %s %s", e.rt(h), lr.loExpr, lr.hiExpr, lr.stPat)
	}
}

func (e *emitter) loopBounds(info *ir.LoopInfo) (string, string) {
	if info.RangeSliceExpr != nil {
		return "(0 : Int)", e.emitLenCall(info.RangeSliceExpr)
	}
	lo := e.toIntExpr(e.emitExpr(info.LoExpr, nil), e.exprType(info.LoExpr))
	if info.LoStrict {
		lo = fmt.Sprintf("(%s + (1 : Int))", lo)
	}
	hi := e.toIntExpr(e.emitExpr(info.HiExpr, nil), e.exprType(info.HiExpr))
	if info.HiInclusive {
		hi = fmt.Sprintf("(%s + (1 : Int))", hi)
	}
	if info.AltHiExpr != nil {
		hi2 := e.toIntExpr(e.emitExpr(info.AltHiExpr, nil), e.exprType(info.AltHiExpr))
		hi = fmt.Sprintf("(if decide (%s < %s) then %s else %s)", hi, hi2, hi, hi2)
	}
	return lo, hi
}

func (e *emitter) rangeValueBinding(info *ir.LoopInfo, idxLean, pad string) string {
	if info.RangeSliceExpr == nil || info.ValName == "_" || info.ValName == "" {
		return ""
	}
	base := e.emitExpr(info.RangeSliceExpr, nil)
	valLean := sanitize.Ident(info.ValName)
	getter, elemT := rangeElemInfo(e, info.RangeSliceType)
	if elemT == nil {
		return ""
	}
	return fmt.Sprintf("%slet %s : %s := %s %s %s\n", pad, valLean, e.leanType(elemT), getter, base, idxLean)
}

func rangeElemInfo(e *emitter, t types.Type) (string, types.Type) {
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return e.rt("sGet"), u.Elem()
	case *types.Array:
		return e.rt("getArr"), u.Elem()
	case *types.Pointer:
		if arr, ok := u.Elem().Underlying().(*types.Array); ok {
			return e.rt("getArr"), arr.Elem()
		}
	}
	return e.rt("getArr"), nil
}

func (e *emitter) emitFuelLoop(loopNode ast.Stmt, lr loopRender) string {
	var b strings.Builder
	loopScope := lr.ctx.cloneScope()
	e.emitFuelLoopInit(&b, loopNode, loopScope, lr.ctx.pad())
	allBody := fuelBodyWithPost(lr.info)
	modVars := e.collectModifiedOuterVars(allBody, loopScope)
	condStr := "true"
	if lr.info.CondExpr != nil {
		condStr = e.emitExpr(lr.info.CondExpr, nil)
	}
	lr.stPat = varsTuple(modVars)
	lr.condStr = condStr
	lr.bodyStmts = allBody
	lr.modVars = modVars
	lr.loopScope = loopScope
	if !lr.info.NeedsCtl {
		e.emitPureFuelLoop(&b, lr)
		return b.String()
	}
	e.emitCtlFuelLoop(&b, lr)
	return b.String()
}

func (e *emitter) emitFuelLoopInit(b *strings.Builder, loopNode ast.Stmt, scope map[*types.Var]bool, pad string) {
	fs, ok := loopNode.(*ast.ForStmt)
	if !ok || fs.Init == nil {
		return
	}
	if as, okA := fs.Init.(*ast.AssignStmt); okA {
		registerAssignDefs(e.unit.Pkg.TypesInfo, as, scope)
		e.emitAssignCore(b, as, pad)
		return
	}
	e.setErr("go2lean: unit %s: unsupported fuel loop init %T", e.unit.Spec.Name, fs.Init)
}

func fuelBodyWithPost(info *ir.LoopInfo) []ast.Stmt {
	allBody := make([]ast.Stmt, 0, len(info.BodyStmts)+1)
	allBody = append(allBody, info.BodyStmts...)
	if info.PostStmt != nil {
		allBody = append(allBody, info.PostStmt)
	}
	return allBody
}

func (e *emitter) emitPureFuelLoop(b *strings.Builder, lr loopRender) {
	bodyCtx := lr.ctx.nested().nested()
	bodyCtx.scope = lr.loopScope
	bodyCtx.ctl = ctlNone
	pad := lr.ctx.pad()
	fmt.Fprintf(b, "%slet %s := %s (%d : Nat) %s (fun %s =>\n",
		pad, lr.stPat, e.rt("forFuel"), lr.info.Fuel, lr.stPat, lr.stPat)
	fmt.Fprintf(b, "%s  if %s then\n", pad, lr.condStr)
	b.WriteString(e.emitStmts(lr.bodyStmts, "some "+lr.stPat, bodyCtx))
	fmt.Fprintf(b, "\n%s  else\n%s    none)\n", pad, pad)
	b.WriteString(e.emitStmts(lr.rest, lr.tail, lr.ctx))
}

func (e *emitter) emitCtlFuelLoop(b *strings.Builder, lr loopRender) {
	ctl := e.rt("LoopCtl")
	pad := lr.ctx.pad()
	stType := e.varsProdType(lr.modVars)
	contTail := fmt.Sprintf("%s.cont %s", ctl, lr.stPat)
	fmt.Fprintf(b, "%smatch (%s (%d : Nat) %s (fun %s =>\n",
		pad, e.rt("forFuelCtl"), lr.info.Fuel, lr.stPat, lr.stPat)
	fmt.Fprintf(b, "%s  if %s then\n", pad, lr.condStr)
	e.emitCtlFuelBody(b, stType, contTail, lr)
	fmt.Fprintf(b, "\n%s  else\n%s    %s.brk %s) : %s (%s) (%s)) with\n",
		pad, pad, ctl, lr.stPat, ctl, stType, lr.ctx.ctlRetT)
	e.writeCtlLoopMatchArms(b, ctl, lr)
}

func (e *emitter) emitCtlFuelBody(b *strings.Builder, stType, contTail string, lr loopRender) {
	ctl := e.rt("LoopCtl")
	bodyCtx := lr.ctx.nested().nested()
	bodyCtx.scope = lr.loopScope
	bodyCtx.ctl = ctlLoop
	bodyCtx.ctlVars = lr.modVars
	if lr.info.PostStmt == nil {
		b.WriteString(e.emitStmts(lr.info.BodyStmts, contTail, bodyCtx))
		return
	}
	postCtx := bodyCtx.nested()
	postCtx.ctl = ctlNone
	fmt.Fprintf(b, "%smatch (\n", bodyCtx.pad())
	b.WriteString(e.emitStmts(lr.info.BodyStmts, contTail, bodyCtx.nested()))
	fmt.Fprintf(b, "\n%s: %s (%s) (%s)) with\n", bodyCtx.pad(), ctl, stType, lr.ctx.ctlRetT)
	fmt.Fprintf(b, "%s| %s.ret _r => %s.ret _r\n", bodyCtx.pad(), ctl, ctl)
	fmt.Fprintf(b, "%s| %s.brk %s => %s.brk %s\n", bodyCtx.pad(), ctl, lr.stPat, ctl, lr.stPat)
	fmt.Fprintf(b, "%s| %s.cont %s =>\n", bodyCtx.pad(), ctl, lr.stPat)
	b.WriteString(e.emitStmts([]ast.Stmt{lr.info.PostStmt}, contTail, postCtx))
}
