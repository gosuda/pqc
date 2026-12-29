package emit

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"gosuda.org/pqc/tools/go2lean/internal/checker"
)

type ifRenderSpec struct {
	cond      string
	thenStmts []ast.Stmt
	elseStmts []ast.Stmt
	rest      []ast.Stmt
	tail      string
	modVars   []*types.Var
	ctx       blockCtx
}

func (e *emitter) emitIfStmt(is *ast.IfStmt, rest []ast.Stmt, tail string, ctx blockCtx) string {
	var b strings.Builder
	nextCtx := ctx
	if is.Init != nil {
		nextCtx = e.emitIfInit(&b, is.Init, ctx)
	}
	condExpr, hoistPrefix := e.hoistCondMutCall(is.Cond, nextCtx.pad())
	b.WriteString(hoistPrefix)
	spec := ifRenderSpec{
		cond:      condExpr,
		thenStmts: is.Body.List,
		elseStmts: extractElseStmts(is.Else),
		rest:      rest,
		tail:      tail,
		ctx:       nextCtx,
	}
	if len(rest) == 0 || alwaysTerminates(spec.thenStmts) {
		e.emitTerminalIf(&b, spec)
		return b.String()
	}
	e.emitNonTerminalIf(&b, spec)
	return b.String()
}

func (e *emitter) emitIfInit(b *strings.Builder, init ast.Stmt, ctx blockCtx) blockCtx {
	nextScope := ctx.cloneScope()
	if as, ok := init.(*ast.AssignStmt); ok {
		registerAssignDefs(e.unit.Pkg.TypesInfo, as, nextScope)
		e.emitAssignCore(b, as, ctx.pad())
	} else {
		e.setErr("go2lean: unit %s: unsupported init statement %T", e.unit.Spec.Name, init)
	}
	ctx.scope = nextScope
	return ctx
}

func (e *emitter) hoistCondMutCall(cond ast.Expr, pad string) (string, string) {
	c := unparenExpr(cond)
	neg := false
	if u, ok := c.(*ast.UnaryExpr); ok && u.Op == token.NOT {
		neg = true
		c = unparenExpr(u.X)
	}
	call, ok := c.(*ast.CallExpr)
	if !ok {
		return e.emitExpr(cond, nil), ""
	}
	callee, args := checker.ResolveCallTarget(e.unit.Pkg, call)
	if callee == nil || len(e.calleeMutIndices(callee)) == 0 {
		return e.emitExpr(cond, nil), ""
	}
	tmp := e.fresh("cond")
	var b strings.Builder
	e.emitUserCallAssignToNames(&b, callBindReq{retNames: []string{tmp}, callee: callee, args: args, pad: pad})
	if neg {
		return "(!" + tmp + ")", b.String()
	}
	return tmp, b.String()
}

func (e *emitter) emitTerminalIf(b *strings.Builder, spec ifRenderSpec) {
	combinedElse := make([]ast.Stmt, 0, len(spec.elseStmts)+len(spec.rest))
	combinedElse = append(combinedElse, spec.elseStmts...)
	combinedElse = append(combinedElse, spec.rest...)
	fmt.Fprintf(b, "%sif %s then\n", spec.ctx.pad(), spec.cond)
	b.WriteString(e.emitStmts(spec.thenStmts, spec.tail, spec.ctx.nested()))
	fmt.Fprintf(b, "\n%selse\n", spec.ctx.pad())
	b.WriteString(e.emitStmts(combinedElse, spec.tail, spec.ctx.nested()))
}

func (e *emitter) emitNonTerminalIf(b *strings.Builder, spec ifRenderSpec) {
	allBranch := append(append([]ast.Stmt{}, spec.thenStmts...), spec.elseStmts...)
	spec.modVars = e.collectModifiedOuterVars(allBranch, spec.ctx.scope)
	if !branchMayExit(spec.thenStmts, false) && !branchMayExit(spec.elseStmts, false) {
		e.emitPureStateIf(b, spec)
		return
	}
	e.emitCtlStateIf(b, spec)
}

func (e *emitter) emitPureStateIf(b *strings.Builder, spec ifRenderSpec) {
	if len(spec.modVars) == 0 {
		b.WriteString(e.emitStmts(spec.rest, spec.tail, spec.ctx))
		return
	}
	stPat := varsTuple(spec.modVars)
	stType := e.varsProdType(spec.modVars)
	branchCtx := spec.ctx.nested()
	branchCtx.ctl = ctlNone
	fmt.Fprintf(b, "%slet %s : %s :=\n", spec.ctx.pad(), stPat, stType)
	fmt.Fprintf(b, "%s  if %s then\n", spec.ctx.pad(), spec.cond)
	b.WriteString(e.emitStmts(spec.thenStmts, stPat, branchCtx.nested()))
	fmt.Fprintf(b, "\n%s  else\n", spec.ctx.pad())
	b.WriteString(e.emitStmts(spec.elseStmts, stPat, branchCtx.nested()))
	b.WriteString("\n")
	b.WriteString(e.emitStmts(spec.rest, spec.tail, spec.ctx))
}

func (e *emitter) emitCtlStateIf(b *strings.Builder, spec ifRenderSpec) {
	stPat := varsTuple(spec.modVars)
	stType := e.varsProdType(spec.modVars)
	ctl := e.rt("LoopCtl")
	sumType := fmt.Sprintf("(Sum (%s) (%s (%s) (%s)))", stType, ctl, stType, spec.ctx.ctlRetT)
	innerCtx := spec.ctx.nested()
	innerCtx.ctl = ctlIf
	innerCtx.ctlVars = spec.modVars
	fallTail := fmt.Sprintf("Sum.inl %s", stPat)
	fmt.Fprintf(b, "%smatch (if %s then\n", spec.ctx.pad(), spec.cond)
	b.WriteString(e.emitStmts(spec.thenStmts, fallTail, innerCtx.nested()))
	fmt.Fprintf(b, "\n%s  else\n", spec.ctx.pad())
	b.WriteString(e.emitStmts(spec.elseStmts, fallTail, innerCtx.nested()))
	fmt.Fprintf(b, " : %s) with\n", sumType)
	e.writeCtlIfMatchArms(b, ctl, stPat, spec)
}

func (e *emitter) writeCtlIfMatchArms(b *strings.Builder, ctl, stPat string, spec ifRenderSpec) {
	pad := spec.ctx.pad()
	outerVars := varsTuple(spec.ctx.ctlVars)
	switch spec.ctx.ctl {
	case ctlLoop:
		fmt.Fprintf(b, "%s| Sum.inr (%s.ret _r) => %s.ret _r\n", pad, ctl, ctl)
		fmt.Fprintf(b, "%s| Sum.inr (%s.brk %s) => %s.brk %s\n", pad, ctl, stPat, ctl, outerVars)
		fmt.Fprintf(b, "%s| Sum.inr (%s.cont %s) => %s.cont %s\n", pad, ctl, stPat, ctl, outerVars)
		fmt.Fprintf(b, "%s| Sum.inl %s =>\n", pad, stPat)
		b.WriteString(e.emitStmts(spec.rest, spec.tail, spec.ctx.nested()))
	case ctlIf:
		fmt.Fprintf(b, "%s| Sum.inr (%s.ret _r) => Sum.inr (%s.ret _r)\n", pad, ctl, ctl)
		fmt.Fprintf(b, "%s| Sum.inr (%s.brk %s) => Sum.inr (%s.brk %s)\n", pad, ctl, stPat, ctl, outerVars)
		fmt.Fprintf(b, "%s| Sum.inr (%s.cont %s) => Sum.inr (%s.cont %s)\n", pad, ctl, stPat, ctl, outerVars)
		fmt.Fprintf(b, "%s| Sum.inl %s =>\n", pad, stPat)
		b.WriteString(e.emitStmts(spec.rest, spec.tail, spec.ctx.nested()))
	default:
		fmt.Fprintf(b, "%s| Sum.inr (%s.ret _r) => _r\n", pad, ctl)
		fmt.Fprintf(b, "%s| Sum.inl %s | Sum.inr (%s.brk %s) | Sum.inr (%s.cont %s) =>\n", pad, stPat, ctl, stPat, ctl, stPat)
		b.WriteString(e.emitStmts(spec.rest, spec.tail, spec.ctx.nested()))
	}
}

func (e *emitter) emitSwitchStmt(sw *ast.SwitchStmt, rest []ast.Stmt, tail string, ctx blockCtx) string {
	var b strings.Builder
	nextCtx := ctx
	if sw.Init != nil {
		nextCtx = e.emitIfInit(&b, sw.Init, ctx)
	}
	desugared := desugarSwitchToIf(sw)
	if desugared == nil {
		b.WriteString(e.emitStmts(rest, tail, nextCtx))
		return b.String()
	}
	stmts := make([]ast.Stmt, 0, len(rest)+1)
	stmts = append(stmts, desugared)
	stmts = append(stmts, rest...)
	b.WriteString(e.emitStmts(stmts, tail, nextCtx))
	return b.String()
}

func desugarSwitchToIf(sw *ast.SwitchStmt) ast.Stmt {
	var defBody []ast.Stmt
	var cases []*ast.CaseClause
	for _, st := range sw.Body.List {
		cc, ok := st.(*ast.CaseClause)
		if !ok {
			continue
		}
		if len(cc.List) == 0 {
			defBody = cc.Body
		} else {
			cases = append(cases, cc)
		}
	}
	var cur ast.Stmt
	if len(defBody) > 0 {
		cur = &ast.BlockStmt{List: defBody}
	}
	for _, cc := range slices.Backward(cases) {
		cur = &ast.IfStmt{
			Cond: buildCaseCond(sw.Tag, cc.List),
			Body: &ast.BlockStmt{List: cc.Body},
			Else: cur,
		}
	}
	return cur
}

func buildCaseCond(tag ast.Expr, list []ast.Expr) ast.Expr {
	var cur ast.Expr
	for _, item := range list {
		part := item
		if tag != nil {
			part = &ast.BinaryExpr{X: tag, Op: token.EQL, Y: item}
		}
		if cur == nil {
			cur = part
		} else {
			cur = &ast.BinaryExpr{X: cur, Op: token.LOR, Y: part}
		}
	}
	return cur
}

func extractElseStmts(el ast.Stmt) []ast.Stmt {
	if el == nil {
		return nil
	}
	if blk, ok := el.(*ast.BlockStmt); ok {
		return blk.List
	}
	return []ast.Stmt{el}
}

func alwaysTerminates(stmts []ast.Stmt) bool {
	if len(stmts) == 0 {
		return false
	}
	last := stmts[len(stmts)-1]
	switch s := last.(type) {
	case *ast.ReturnStmt, *ast.BranchStmt:
		return true
	case *ast.IfStmt:
		return s.Else != nil && alwaysTerminates(s.Body.List) && alwaysTerminates(extractElseStmts(s.Else))
	case *ast.BlockStmt:
		return alwaysTerminates(s.List)
	default:
		return false
	}
}

func branchMayExit(stmts []ast.Stmt, inNestedLoop bool) bool {
	for _, st := range stmts {
		if stmtMayExit(st, inNestedLoop) {
			return true
		}
	}
	return false
}

func stmtMayExit(st ast.Stmt, inNestedLoop bool) bool {
	switch s := st.(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.BranchStmt:
		return !inNestedLoop
	case *ast.ForStmt:
		return branchMayExit(s.Body.List, true)
	case *ast.RangeStmt:
		return branchMayExit(s.Body.List, true)
	default:
		return nestedStmtMayExit(st, inNestedLoop)
	}
}

func nestedStmtMayExit(st ast.Stmt, inNestedLoop bool) bool {
	switch s := st.(type) {
	case *ast.BlockStmt:
		return branchMayExit(s.List, inNestedLoop)
	case *ast.IfStmt:
		return branchMayExit(s.Body.List, inNestedLoop) || branchMayExit(extractElseStmts(s.Else), inNestedLoop)
	case *ast.SwitchStmt:
		return branchMayExit(s.Body.List, inNestedLoop)
	case *ast.CaseClause:
		return branchMayExit(s.Body, inNestedLoop)
	default:
		return false
	}
}
