package extract

import (
	"fmt"
	"go/token"
	"go/types"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/ssa"

	"gosuda.org/pqc/tools/ctaudit/internal/go2pv/ir"
	"gosuda.org/pqc/tools/ctaudit/internal/ssagraph"
)

const maxClosureDepth = 6

type liftContext struct {
	absRoot       string
	graph         *ssagraph.Graph
	prog          *ssa.Program
	curPkgPath    string
	sourceFiles   map[string]bool
	moduleFiles   map[string]bool
	visitedPkgs   map[string]bool
	constStrings  map[string]bool
	copiedStrings map[ssa.Value]string
	primitives    []ir.PrimitiveBindingIR
	seenPrimitive map[string]bool
	freeVars      map[*ssa.FreeVar]ssa.Value
	freeVarWrites map[ssa.Value]ssa.Value
}

func newLiftContext(absRoot string, g *ssagraph.Graph) *liftContext {
	var prog *ssa.Program
	if g != nil {
		prog = g.Program
	}
	return &liftContext{
		absRoot:       absRoot,
		graph:         g,
		prog:          prog,
		sourceFiles:   make(map[string]bool),
		moduleFiles:   make(map[string]bool),
		visitedPkgs:   make(map[string]bool),
		constStrings:  make(map[string]bool),
		copiedStrings: make(map[ssa.Value]string),
		seenPrimitive: make(map[string]bool),
		freeVars:      make(map[*ssa.FreeVar]ssa.Value),
		freeVarWrites: make(map[ssa.Value]ssa.Value),
	}
}

func isModulePkg(pkgPath string) bool {
	return pkgPath == mod || strings.HasPrefix(pkgPath, mod+"/")
}

func (lc *liftContext) recordPos(pos token.Pos) string {
	if lc.prog == nil || !pos.IsValid() {
		return ""
	}
	p := lc.prog.Fset.Position(pos)
	if p.Filename == "" {
		return ""
	}
	lc.sourceFiles[p.Filename] = true
	if isModulePkg(lc.curPkgPath) {
		lc.moduleFiles[p.Filename] = true
	}
	if rel, ok := relativizeRepoFile(lc.absRoot, p.Filename); ok {
		return fmt.Sprintf("%s:%d", rel, p.Line)
	}
	return fmt.Sprintf("%s:%d", filepath.Base(p.Filename), p.Line)
}

func (lc *liftContext) recordFuncPkg(fn *ssa.Function) {
	if fn != nil && fn.Pkg != nil && fn.Pkg.Pkg != nil {
		lc.curPkgPath = fn.Pkg.Pkg.Path()
		lc.visitedPkgs[lc.curPkgPath] = true
	}
}

func (lc *liftContext) liftRole(roleName string, fn *ssa.Function) (ir.RoleIR, error) {
	if fn == nil {
		return ir.RoleIR{}, fmt.Errorf("role %s: nil SSA function", roleName)
	}
	prevPkg := lc.curPkgPath
	lc.recordFuncPkg(fn)
	defer func() { lc.curPkgPath = prevPkg }()
	lc.recordPos(fn.Pos())
	params := make([]string, 0, len(fn.Params))
	for _, p := range fn.Params {
		params = append(params, p.Name())
	}
	steps, err := lc.liftFunction(fn, 0)
	if err != nil {
		return ir.RoleIR{}, fmt.Errorf("lift %s (%s): %w", roleName, ssagraph.CanonicalSSAName(fn), err)
	}
	return ir.RoleIR{
		Name:       roleName,
		HelperFunc: ssagraph.CanonicalSSAName(fn),
		Params:     params,
		Steps:      steps,
	}, nil
}

func (lc *liftContext) liftFunction(fn *ssa.Function, depth int) ([]ir.Step, error) {
	if fn == nil {
		return nil, fmt.Errorf("nil SSA function at closure depth %d", depth)
	}
	if depth > maxClosureDepth {
		return nil, fmt.Errorf("closure nesting depth %d exceeds limit %d in %s",
			depth, maxClosureDepth, ssagraph.CanonicalSSAName(fn))
	}
	prevPkg := lc.curPkgPath
	lc.recordFuncPkg(fn)
	defer func() { lc.curPkgPath = prevPkg }()
	lc.recordPos(fn.Pos())
	canon := ssagraph.CanonicalSSAName(fn)
	if op, ok := preimageBuilderFuncs[canon]; ok {
		return lc.liftPreimageBuilder(fn, canon, op)
	}
	return lc.walkBlocks(fn, depth)
}

func (lc *liftContext) walkBlocks(fn *ssa.Function, depth int) ([]ir.Step, error) {
	var steps []ir.Step
	skipBlocks := make(map[*ssa.BasicBlock]bool)
	for _, blk := range fn.Blocks {
		if skipBlocks[blk] {
			continue
		}
		if fipsIf, negated := detectFIPSEnabledBranch(blk); fipsIf != nil {
			bSteps, consumed, err := lc.liftFIPSDualArm(fn, blk, negated, depth)
			if err != nil {
				return nil, err
			}
			steps = append(steps, bSteps...)
			for b := range consumed {
				skipBlocks[b] = true
			}
			continue
		}
		bSteps, err := lc.liftBlock(fn, blk, depth)
		if err != nil {
			return nil, err
		}
		steps = append(steps, bSteps...)
	}
	return steps, nil
}

func (lc *liftContext) liftBlock(fn *ssa.Function, blk *ssa.BasicBlock, depth int) ([]ir.Step, error) {
	var steps []ir.Step
	for _, instr := range blk.Instrs {
		s, err := lc.liftInstr(fn, instr, depth)
		if err != nil {
			return nil, err
		}
		steps = append(steps, s...)
	}
	return steps, nil
}

func (lc *liftContext) liftInstr(fn *ssa.Function, instr ssa.Instruction, depth int) ([]ir.Step, error) {
	switch ins := instr.(type) {
	case *ssa.Call:
		return lc.liftCall(fn, ins, depth)
	case *ssa.Defer:
		return lc.liftDefer(fn, ins)
	case *ssa.Go:
		return nil, fmt.Errorf("unsupported goroutine spawn in %s at %s",
			ssagraph.CanonicalSSAName(fn), lc.recordPos(ins.Pos()))
	case *ssa.Return:
		return lc.liftReturn(fn, ins), nil
	case *ssa.Store:
		return lc.liftStore(fn, ins), nil
	case *ssa.UnOp:
		return lc.liftSnapshot(ins), nil
	}
	return nil, nil
}

func (lc *liftContext) liftDefer(fn *ssa.Function, def *ssa.Defer) ([]ir.Step, error) {
	if def.Call.IsInvoke() {
		if isAllowedBoilerplateInvoke(def.Call.Method.Name()) {
			return nil, nil
		}
		return nil, fmt.Errorf("unclassified deferred invoke %s in %s at %s",
			def.Call.Method.Name(), ssagraph.CanonicalSSAName(fn), lc.recordPos(def.Pos()))
	}
	callee := def.Call.StaticCallee()
	if callee == nil {
		return nil, fmt.Errorf("unresolved indirect defer in %s at %s",
			ssagraph.CanonicalSSAName(fn), lc.recordPos(def.Pos()))
	}
	canon := canonicalCalleeName(callee)
	kind, _, _ := classifyCallee(canon)
	if kind == callBoilerplate || isIgnoredFIPSCleanup(canon) || isPureBoilerplateClosure(callee) {
		return nil, nil
	}
	return nil, fmt.Errorf("unclassified deferred call %s in %s at %s",
		canon, ssagraph.CanonicalSSAName(fn), lc.recordPos(def.Pos()))
}

func canonicalCalleeName(fn *ssa.Function) string {
	if fn == nil {
		return ""
	}
	if fn.Pkg == nil && fn.Origin() != nil {
		fn = fn.Origin()
	}
	return ssagraph.CanonicalSSAName(fn)
}

func (lc *liftContext) liftStore(fn *ssa.Function, st *ssa.Store) []ir.Step {
	if s, ok := lc.resolveString(st.Val); ok && s != "" {
		lc.constStrings[s] = true
	}
	if fv, ok := st.Addr.(*ssa.FreeVar); ok {
		if cell, exists := lc.freeVars[fv]; exists {
			lc.freeVarWrites[cell] = st.Val
		}
	}
	return lc.liftDomainFieldStore(fn, st)
}

func (lc *liftContext) liftDomainFieldStore(fn *ssa.Function, st *ssa.Store) []ir.Step {
	fa, ok := st.Addr.(*ssa.FieldAddr)
	if !ok {
		return nil
	}
	ptr, ok := fa.X.Type().Underlying().(*types.Pointer)
	if !ok {
		return nil
	}
	stType, ok := ptr.Elem().Underlying().(*types.Struct)
	if !ok || fa.Field < 0 || fa.Field >= stType.NumFields() {
		return nil
	}
	if stType.Field(fa.Field).Name() != "domain" {
		return nil
	}
	dom, _ := lc.resolveString(st.Val)
	return []ir.Step{{
		Op:          ir.OpAssign,
		Callee:      ssagraph.CanonicalSSAName(fn) + ".domain",
		DomainConst: dom,
		Label:       "field:domain",
		Inputs:      []string{lc.semanticValueSymbol(st.Val, 0)},
		Outputs:     []string{lc.semanticValueSymbol(fa.X, 0) + ".domain"},
		SourcePos:   lc.recordPos(st.Pos()),
	}}
}

func (lc *liftContext) liftReturn(fn *ssa.Function, ret *ssa.Return) []ir.Step {
	var steps []ir.Step
	canon := ssagraph.CanonicalSSAName(fn)
	for _, r := range ret.Results {
		if s, ok := lc.resolveString(r); ok && s != "" {
			lc.constStrings[s] = true
			if canon == mod+"/internal/boxaead.ctxDomain" {
				steps = append(steps, ir.Step{
					Op:          ir.OpAssign,
					Callee:      canon,
					DomainConst: s,
					Inputs:      []string{fmt.Sprintf("%q", s)},
					SourcePos:   lc.recordPos(ret.Pos()),
				})
			}
		}
	}
	if canon == mod+"/cascade.buildStreamAAD" || canon == mod+"/cascade.buildDatagramAAD" {
		steps = append(steps, ir.Step{
			Op:        ir.OpAssign,
			Callee:    canon,
			Label:     shortSymbol(canon),
			Inputs:    lc.argSymbolsResolved(ret.Results),
			SourcePos: lc.recordPos(ret.Pos()),
		})
	}
	return steps
}

func (lc *liftContext) liftSnapshot(un *ssa.UnOp) []ir.Step {
	if un.Op != token.MUL || un.Type() == nil {
		return nil
	}
	tname := un.Type().String()
	if strings.HasSuffix(tname, ".transcriptState") || tname == "[64]byte" {
		return []ir.Step{{
			Op:        ir.OpAssign,
			Callee:    "snapshot",
			Label:     tname,
			Inputs:    []string{lc.semanticValueSymbol(un.X, 0)},
			Outputs:   []string{un.Name()},
			SourcePos: lc.recordPos(un.Pos()),
		}}
	}
	return nil
}

func (lc *liftContext) liftCall(fn *ssa.Function, call *ssa.Call, depth int) ([]ir.Step, error) {
	if call.Call.IsInvoke() {
		return lc.liftInvoke(call)
	}
	if b, ok := call.Call.Value.(*ssa.Builtin); ok {
		lc.liftBuiltin(b, call.Call.Args)
		return nil, nil
	}
	if target, bindings := lc.resolveClosureCall(call.Call.Value); target != nil {
		return lc.inlineClosure(target, bindings, depth)
	}
	callee := call.Call.StaticCallee()
	if callee == nil {
		return lc.liftIndirectCall(fn, call)
	}
	if ssagraph.IsTransparentClosureWrapper(callee) {
		return lc.inlineTransparentWrapper(fn, call, callee, depth)
	}
	return lc.liftStaticCallee(call, callee)
}

func (lc *liftContext) liftBuiltin(b *ssa.Builtin, args []ssa.Value) {
	switch b.Name() {
	case "copy":
		lc.liftCopyBuiltin(args)
	case "append":
		lc.liftAppendBuiltin(args)
	}
}

func (lc *liftContext) liftCopyBuiltin(args []ssa.Value) {
	if len(args) != 2 {
		return
	}
	if s, ok := lc.resolveString(args[1]); ok && s != "" {
		lc.constStrings[s] = true
		lc.recordCopiedString(args[0], s)
	}
}

func (lc *liftContext) liftAppendBuiltin(args []ssa.Value) {
	if len(args) < 2 {
		return
	}
	for _, a := range args[1:] {
		if s, ok := lc.resolveString(a); ok && s != "" {
			lc.constStrings[s] = true
		}
	}
}

func (lc *liftContext) recordCopiedString(dst ssa.Value, s string) {
	lc.copiedStrings[dst] = s
	if sl, ok := dst.(*ssa.Slice); ok {
		lc.copiedStrings[sl.X] = s
	}
}

func (lc *liftContext) resolveClosureCall(v ssa.Value) (*ssa.Function, []ssa.Value) {
	if fv, ok := v.(*ssa.FreeVar); ok {
		if bound, exists := lc.freeVars[fv]; exists {
			v = bound
		}
	}
	if mc, ok := v.(*ssa.MakeClosure); ok {
		if f, ok := mc.Fn.(*ssa.Function); ok {
			return f, mc.Bindings
		}
	}
	return nil, nil
}

func (lc *liftContext) inlineTransparentWrapper(caller *ssa.Function, call *ssa.Call, wrapper *ssa.Function, depth int) ([]ir.Step, error) {
	if len(call.Call.Args) != 1 {
		return nil, fmt.Errorf("unexpected arity %d for %s in %s",
			len(call.Call.Args), ssagraph.CanonicalSSAName(wrapper), ssagraph.CanonicalSSAName(caller))
	}
	arg := call.Call.Args[0]
	if target, bindings := lc.resolveClosureCall(arg); target != nil {
		return lc.inlineClosure(target, bindings, depth)
	}
	if target, ok := arg.(*ssa.Function); ok {
		return lc.inlineClosure(target, nil, depth)
	}
	return nil, fmt.Errorf("unresolved indirect closure argument to %s in %s",
		ssagraph.CanonicalSSAName(wrapper), ssagraph.CanonicalSSAName(caller))
}

func (lc *liftContext) inlineClosure(target *ssa.Function, bindings []ssa.Value, depth int) ([]ir.Step, error) {
	saved := make(map[*ssa.FreeVar]ssa.Value, len(bindings))
	for i, fv := range target.FreeVars {
		if i < len(bindings) {
			if prev, exists := lc.freeVars[fv]; exists {
				saved[fv] = prev
			}
			lc.freeVars[fv] = bindings[i]
		}
	}
	steps, err := lc.liftFunction(target, depth+1)
	for _, fv := range target.FreeVars {
		if prev, exists := saved[fv]; exists {
			lc.freeVars[fv] = prev
		} else {
			delete(lc.freeVars, fv)
		}
	}
	return steps, err
}

func (lc *liftContext) liftStaticCallee(call *ssa.Call, callee *ssa.Function) ([]ir.Step, error) {
	canon := canonicalCalleeName(callee)
	kind, op, guard := classifyCallee(canon)
	switch kind {
	case callBoilerplate:
		return lc.liftBoilerplateGuards(call, canon), nil
	case callPreimageBuilder:
		return lc.liftPreimageBuilder(callee, canon, op)
	case callSecurityGuard:
		return []ir.Step{{
			Op:        ir.OpGuard,
			Callee:    canon,
			Guard:     guard,
			Inputs:    lc.argSymbolsResolved(call.Call.Args),
			Outputs:   []string{call.Name()},
			SourcePos: lc.recordPos(call.Pos()),
		}}, nil
	case callCrypto:
		return lc.liftCryptoCall(call, canon, op)
	default:
		return nil, fmt.Errorf("unclassified static callee %s at %s", canon, lc.recordPos(call.Pos()))
	}
}

func (lc *liftContext) liftBoilerplateGuards(call *ssa.Call, canon string) []ir.Step {
	if canon != "errors.Is" || len(call.Call.Args) != 2 {
		return nil
	}
	if strings.Contains(lc.semanticValueSymbol(call.Call.Args[1], 0), "ErrPSKNotFound") {
		return []ir.Step{{
			Op:        ir.OpGuard,
			Callee:    canon,
			Guard:     "ErrPSKNotFound",
			Inputs:    lc.argSymbolsResolved(call.Call.Args),
			Outputs:   []string{call.Name()},
			SourcePos: lc.recordPos(call.Pos()),
		}}
	}
	return nil
}

func (lc *liftContext) liftCryptoCall(call *ssa.Call, canon string, op ir.StepOp) ([]ir.Step, error) {
	pos := lc.recordPos(call.Pos())
	if canon == mod+"/cascade.hkdfExpandDomains" && len(call.Call.Args) == 3 {
		return lc.liftHKDFExpandDomains(call, canon, pos)
	}
	strs := lc.extractCallStrings(call.Call.Args)
	for _, s := range strs {
		lc.constStrings[s] = true
	}
	dom, lbl := pickDomainAndLabel(canon, strs)
	step := ir.Step{
		Op:          op,
		Callee:      canon,
		DomainConst: dom,
		Label:       lbl,
		Inputs:      lc.argSymbolsResolved(call.Call.Args),
		Outputs:     []string{call.Name()},
		SourcePos:   pos,
	}
	return []ir.Step{step}, nil
}

func (lc *liftContext) liftHKDFExpandDomains(call *ssa.Call, canon, pos string) ([]ir.Step, error) {
	domains, ok := ExtractHKDFOutputDomains(call.Call.Args[2])
	if !ok || len(domains) == 0 {
		return nil, fmt.Errorf("failed to unroll constant hkdfOutput slice in %s at %s", canon, pos)
	}
	steps := make([]ir.Step, 0, len(domains))
	for _, d := range domains {
		lc.constStrings[d] = true
		steps = append(steps, ir.Step{
			Op:          ir.OpHKDFExpand,
			Callee:      canon,
			DomainConst: d,
			Inputs:      []string{lc.semanticValueSymbol(call.Call.Args[0], 0), lc.semanticValueSymbol(call.Call.Args[1], 0)},
			SourcePos:   pos,
		})
	}
	return steps, nil
}

func (lc *liftContext) recordPrimitive(p ir.PrimitiveBindingIR) {
	key := p.HelperFunc + "|" + p.DomainValue + "|" + strings.Join(p.Inputs, ",")
	if lc.seenPrimitive[key] {
		return
	}
	lc.seenPrimitive[key] = true
	lc.primitives = append(lc.primitives, p)
}
