package audit

import (
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

type callSiteFacts struct {
	caller *ssa.Function
	st     *blockState
	args   []ssa.Value
}

func isInternalPkgFunc(fn *ssa.Function) bool {
	if fn == nil || fn.Pkg == nil || fn.Pkg.Pkg == nil {
		return false
	}
	p := fn.Pkg.Pkg.Path()
	return strings.Contains(p, "/internal/") || strings.HasSuffix(p, "/internal")
}

type directCallScan struct {
	hasCall       map[*ssa.Function]bool
	nonCallRef    map[*ssa.Function]bool
	invokedIfaces map[*types.Interface]map[string]bool
}

func findDirectOnlyUnexported(allFuncs []*ssa.Function) map[*ssa.Function]bool {
	cand := collectDirectOnlyCandidates(allFuncs)
	scan := &directCallScan{
		hasCall:       make(map[*ssa.Function]bool),
		nonCallRef:    make(map[*ssa.Function]bool),
		invokedIfaces: make(map[*types.Interface]map[string]bool),
	}
	for _, f := range allFuncs {
		scanFuncCallRefs(f, scan)
	}
	out := make(map[*ssa.Function]bool)
	for fn := range cand {
		if scan.hasCall[fn] && !scan.nonCallRef[fn] && !isMethodDynamicallyInvoked(fn, scan.invokedIfaces) {
			out[fn] = true
		}
	}
	return out
}

func collectDirectOnlyCandidates(allFuncs []*ssa.Function) map[*ssa.Function]bool {
	cand := make(map[*ssa.Function]bool)
	for _, fn := range allFuncs {
		if fn == nil || fn.Object() == nil || fn.Synthetic != "" || fn.Parent() != nil {
			continue
		}
		if !fn.Object().Exported() || isInternalPkgFunc(fn) {
			cand[fn] = true
		}
	}
	return cand
}

func scanFuncCallRefs(f *ssa.Function, scan *directCallScan) {
	var randsBuf [8]*ssa.Value
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			directCallee := recordCallTarget(inst, scan)
			recordNonCallFuncRefs(inst, directCallee, randsBuf[:0], scan.nonCallRef)
		}
	}
}

func recordCallTarget(inst ssa.Instruction, scan *directCallScan) *ssa.Function {
	ci, ok := inst.(ssa.CallInstruction)
	if !ok {
		return nil
	}
	cc := ci.Common()
	if cc.IsInvoke() && cc.Method != nil {
		recordInvokedIfaceMethod(cc, scan.invokedIfaces)
		return nil
	}
	if callee, okF := cc.Value.(*ssa.Function); okF {
		scan.hasCall[callee] = true
		return callee
	}
	return nil
}

func recordInvokedIfaceMethod(cc *ssa.CallCommon, invoked map[*types.Interface]map[string]bool) {
	iface, ok := cc.Value.Type().Underlying().(*types.Interface)
	if !ok {
		return
	}
	if invoked[iface] == nil {
		invoked[iface] = make(map[string]bool)
	}
	invoked[iface][cc.Method.Name()] = true
}

func recordNonCallFuncRefs(inst ssa.Instruction, directCallee *ssa.Function, buf []*ssa.Value, nonCallRef map[*ssa.Function]bool) {
	for i, rp := range inst.Operands(buf) {
		if rp == nil {
			continue
		}
		fnVal, ok := (*rp).(*ssa.Function)
		if !ok || (i == 0 && fnVal == directCallee) {
			continue
		}
		nonCallRef[fnVal] = true
	}
}

func isMethodDynamicallyInvoked(fn *ssa.Function, invokedIfaces map[*types.Interface]map[string]bool) bool {
	recv := fn.Signature.Recv()
	if recv == nil {
		return false
	}
	recvT := recv.Type()
	for iface, names := range invokedIfaces {
		if names[fn.Name()] && recvImplementsIface(recvT, iface) {
			return true
		}
	}
	return false
}

func recvImplementsIface(recvT types.Type, iface *types.Interface) bool {
	if types.Implements(recvT, iface) {
		return true
	}
	_, isPtr := recvT.(*types.Pointer)
	return !isPtr && types.Implements(types.NewPointer(recvT), iface)
}

func findCallersOfSet(allFuncs []*ssa.Function, target map[*ssa.Function]bool) []*ssa.Function {
	var out []*ssa.Function
	for _, fn := range allFuncs {
		if len(fn.Blocks) > 0 && fn.Parent() == nil && funcCallsAny(fn, target) {
			out = append(out, fn)
		}
	}
	return out
}

func funcCallsAny(fn *ssa.Function, target map[*ssa.Function]bool) bool {
	for _, b := range fn.Blocks {
		if blockCallsAny(b, target) {
			return true
		}
	}
	return false
}

func blockCallsAny(b *ssa.BasicBlock, target map[*ssa.Function]bool) bool {
	for _, inst := range b.Instrs {
		if instrCallsAny(inst, target) {
			return true
		}
	}
	return false
}

func instrCallsAny(inst ssa.Instruction, target map[*ssa.Function]bool) bool {
	if ci, ok := inst.(ssa.CallInstruction); ok {
		if callee := ci.Common().StaticCallee(); callee != nil && target[callee] {
			return true
		}
	}
	if mc, ok := inst.(*ssa.MakeClosure); ok {
		if anon, okF := mc.Fn.(*ssa.Function); okF && funcCallsAny(anon, target) {
			return true
		}
	}
	return false
}

type callerPropState struct {
	db            *summaryDB
	directOnly    map[*ssa.Function]bool
	callerSet     map[*ssa.Function]bool
	byCaller      map[*ssa.Function]map[*ssa.Function][]callSiteFacts
	calleeCallers map[*ssa.Function]map[*ssa.Function]bool
}

func propagateCallerSummariesFixpoint(
	db *summaryDB,
	callers []*ssa.Function,
	directOnly map[*ssa.Function]bool,
	maxPasses int,
) {
	ps := &callerPropState{
		db:            db,
		directOnly:    directOnly,
		callerSet:     make(map[*ssa.Function]bool, len(callers)),
		byCaller:      make(map[*ssa.Function]map[*ssa.Function][]callSiteFacts, len(callers)),
		calleeCallers: make(map[*ssa.Function]map[*ssa.Function]bool),
	}
	for _, c := range callers {
		ps.callerSet[c] = true
	}
	work := callers
	for range maxPasses {
		if len(work) == 0 {
			break
		}
		affected := ps.reanalyzeCallers(work)
		work = ps.mergeAffectedCallees(affected)
	}
}

func (ps *callerPropState) reanalyzeCallers(work []*ssa.Function) map[*ssa.Function]bool {
	affected := make(map[*ssa.Function]bool)
	for _, caller := range work {
		for prevCallee := range ps.byCaller[caller] {
			affected[prevCallee] = true
		}
		perCallee := make(map[*ssa.Function][]callSiteFacts)
		env := analyzeFunction(caller, ps.db, nil, nil)
		ps.collectDirectCallSites(caller, env, perCallee)
		ps.byCaller[caller] = perCallee
		ps.registerCalleeCallers(caller, perCallee, affected)
	}
	return affected
}

func (ps *callerPropState) registerCalleeCallers(
	caller *ssa.Function,
	perCallee map[*ssa.Function][]callSiteFacts,
	affected map[*ssa.Function]bool,
) {
	for callee := range perCallee {
		affected[callee] = true
		if ps.calleeCallers[callee] == nil {
			ps.calleeCallers[callee] = make(map[*ssa.Function]bool)
		}
		ps.calleeCallers[callee][caller] = true
	}
}

func (ps *callerPropState) mergeAffectedCallees(affected map[*ssa.Function]bool) []*ssa.Function {
	var nextWork []*ssa.Function
	for callee := range affected {
		combined := ps.combinedSitesFor(callee)
		if len(combined) == 0 {
			continue
		}
		sum := ps.ensureFuncSummary(callee)
		if mergeCallerSites(callee, combined, sum) && ps.callerSet[callee] {
			nextWork = append(nextWork, callee)
		}
	}
	return nextWork
}

func (ps *callerPropState) combinedSitesFor(callee *ssa.Function) []callSiteFacts {
	var combined []callSiteFacts
	for c := range ps.calleeCallers[callee] {
		combined = append(combined, ps.byCaller[c][callee]...)
	}
	return combined
}

func (ps *callerPropState) ensureFuncSummary(fn *ssa.Function) *funcSummary {
	sum := ps.db.funcs[fn]
	if sum == nil {
		sum = newFuncSummary()
		ps.db.funcs[fn] = sum
	}
	return sum
}

func (ps *callerPropState) collectDirectCallSites(caller *ssa.Function, env *funcEnv, sites map[*ssa.Function][]callSiteFacts) {
	for _, b := range caller.Blocks {
		inSt := env.blockIn[b]
		if inSt == nil || inSt.unreachable {
			continue
		}
		ps.collectBlockCallSites(caller, b, inSt.clone(), sites)
	}
}

func (ps *callerPropState) collectBlockCallSites(caller *ssa.Function, b *ssa.BasicBlock, st *blockState, sites map[*ssa.Function][]callSiteFacts) {
	for _, inst := range b.Instrs {
		ps.recordInstrCallSite(caller, inst, st, sites)
		st.transferInstr(inst, b)
	}
}

func (ps *callerPropState) recordInstrCallSite(caller *ssa.Function, inst ssa.Instruction, st *blockState, sites map[*ssa.Function][]callSiteFacts) {
	if ci, ok := inst.(ssa.CallInstruction); ok {
		if callee := ci.Common().StaticCallee(); callee != nil && ps.directOnly[callee] {
			sites[callee] = append(sites[callee], callSiteFacts{caller: caller, st: st.clone(), args: ci.Common().Args})
		}
	}
	if mc, ok := inst.(*ssa.MakeClosure); ok {
		if anon, okF := mc.Fn.(*ssa.Function); okF && len(anon.Blocks) > 0 {
			fvMap := buildClosureFreeVarMap(anon, mc.Bindings)
			anonEnv := analyzeFunction(anon, ps.db, st.clone(), fvMap)
			ps.collectDirectCallSites(anon, anonEnv, sites)
		}
	}
}

type callerParamSummary struct {
	nonNil    []bool
	elemNN    []bool
	nonZeroSt []bool
	fields    []map[string]fieldSummary
	scalar    []intDomain
	lens      []intDomain
	disjoint  [][2]int
	eqLen     [][2]int
}

func mergeCallerSites(fn *ssa.Function, list []callSiteFacts, sum *funcSummary) bool {
	next := computeCallerParamSummary(fn, list)
	changed := callerSummaryChanged(sum, &next)
	sum.callerParamNonNil = next.nonNil
	sum.callerParamElemNN = next.elemNN
	sum.callerParamNonZeroSt = next.nonZeroSt
	sum.callerParamFields = next.fields
	sum.callerParamScalar = next.scalar
	sum.callerParamLen = next.lens
	sum.callerParamDisjoint = next.disjoint
	sum.callerParamEqLen = next.eqLen
	sum.hasCallerSummary = true
	return changed
}

func computeCallerParamSummary(fn *ssa.Function, list []callSiteFacts) callerParamSummary {
	n := len(fn.Params)
	out := callerParamSummary{
		nonNil:    make([]bool, n),
		elemNN:    make([]bool, n),
		nonZeroSt: make([]bool, n),
		fields:    make([]map[string]fieldSummary, n),
		scalar:    make([]intDomain, n),
		lens:      make([]intDomain, n),
	}
	for i := range n {
		mergeUnaryCallerParam(fn, i, list, &out)
	}
	out.disjoint, out.eqLen = mergePairCallerParams(fn, list)
	return out
}

type unaryCallerFlags struct {
	hasNonSelf bool
	allENN     bool
	allNZS     bool
}

func mergeUnaryCallerParam(fn *ssa.Function, i int, list []callSiteFacts, out *callerParamSummary) {
	acc := valSummaryAccum{allNonNil: true, hasFields: true}
	flags := unaryCallerFlags{allENN: true, allNZS: true}
	for _, site := range list {
		if i >= len(site.args) {
			acc.allNonNil, flags.allENN, flags.allNZS, acc.hasFields = false, false, false, false
			continue
		}
		arg := site.args[i]
		if site.caller == fn && arg == fn.Params[i] {
			continue
		}
		flags.hasNonSelf = true
		if !site.st.elemNonNil[arg] {
			flags.allENN = false
		}
		if !site.st.nonZeroStructs[arg] {
			flags.allNZS = false
		}
		acc.mergeVal(site.st, arg, false)
	}
	assignUnaryCallerParam(i, flags, &acc, out)
}

func assignUnaryCallerParam(i int, flags unaryCallerFlags, acc *valSummaryAccum, out *callerParamSummary) {
	out.nonNil[i] = flags.hasNonSelf && acc.allNonNil
	out.elemNN[i] = flags.hasNonSelf && flags.allENN
	out.nonZeroSt[i] = flags.hasNonSelf && flags.allNZS
	if acc.scalar != nil {
		out.scalar[i] = *acc.scalar
	}
	if acc.lenDom != nil {
		out.lens[i] = *acc.lenDom
	}
	if flags.hasNonSelf && acc.hasFields && len(acc.fields) > 0 {
		out.fields[i] = acc.fields
	}
}

func mergePairCallerParams(fn *ssa.Function, list []callSiteFacts) (disjoint, eqLen [][2]int) {
	n := len(fn.Params)
	for i := range n {
		for j := i + 1; j < n; j++ {
			okDisj, okEq := checkCallerParamPair(fn, [2]int{i, j}, list)
			if okDisj {
				disjoint = append(disjoint, [2]int{i, j})
			}
			if okEq {
				eqLen = append(eqLen, [2]int{i, j})
			}
		}
	}
	return disjoint, eqLen
}

func checkCallerParamPair(fn *ssa.Function, pair [2]int, list []callSiteFacts) (okDisj, okEq bool) {
	allDisj := true
	allEqLen := isSliceOrString(fn.Params[pair[0]].Type()) && isSliceOrString(fn.Params[pair[1]].Type())
	hasNonSelf := false
	for _, site := range list {
		if !siteHasPairArgs(site, pair) {
			return false, false
		}
		if isSelfPairForward(fn, site, pair) {
			continue
		}
		hasNonSelf = true
		a, b := site.args[pair[0]], site.args[pair[1]]
		allDisj = allDisj && site.st.areDisjoint(a, b)
		allEqLen = allEqLen && site.st.proveLenEqual(a, b)
	}
	return hasNonSelf && allDisj, hasNonSelf && allEqLen
}

func siteHasPairArgs(site callSiteFacts, pair [2]int) bool {
	return pair[0] < len(site.args) && pair[1] < len(site.args)
}

func isSelfPairForward(fn *ssa.Function, site callSiteFacts, pair [2]int) bool {
	return site.caller == fn && site.args[pair[0]] == fn.Params[pair[0]] && site.args[pair[1]] == fn.Params[pair[1]]
}

func callerSummaryChanged(sum *funcSummary, next *callerParamSummary) bool {
	n := len(next.nonNil)
	if !sum.hasCallerSummary || len(sum.callerParamNonNil) != n ||
		len(sum.callerParamDisjoint) != len(next.disjoint) || len(sum.callerParamEqLen) != len(next.eqLen) {
		return true
	}
	for i := range n {
		if callerParamSlotChanged(sum, next, i) {
			return true
		}
	}
	return false
}

func callerParamSlotChanged(sum *funcSummary, next *callerParamSummary, i int) bool {
	if sum.callerParamNonNil[i] != next.nonNil[i] {
		return true
	}
	if i < len(sum.callerParamElemNN) && sum.callerParamElemNN[i] != next.elemNN[i] {
		return true
	}
	if i < len(sum.callerParamNonZeroSt) && sum.callerParamNonZeroSt[i] != next.nonZeroSt[i] {
		return true
	}
	return !sum.callerParamScalar[i].equal(next.scalar[i]) ||
		!sum.callerParamLen[i].equal(next.lens[i]) ||
		!fieldSummaryMapsEqual(sum.callerParamFields[i], next.fields[i])
}

func fieldSummaryMapsEqual(a, b map[string]fieldSummary) bool {
	if len(a) != len(b) {
		return false
	}
	for k, fa := range a {
		fb, ok := b[k]
		if !ok || fa.nonNil != fb.nonNil || fa.hasLen != fb.hasLen || !fa.scalar.equal(fb.scalar) || !fa.lenDom.equal(fb.lenDom) {
			return false
		}
	}
	return true
}

func (db *summaryDB) applyCallerParamFacts(fn *ssa.Function, st *blockState) {
	sum := db.get(fn)
	if sum == nil || !sum.hasCallerSummary {
		return
	}
	for i, p := range fn.Params {
		applyUnaryCallerParamToState(i, p, sum, st)
	}
	applyPairCallerParamsToState(fn, sum, st)
}

func applyUnaryCallerParamToState(i int, p *ssa.Parameter, sum *funcSummary, st *blockState) {
	applyCallerParamFlags(i, p, sum, st)
	applyCallerParamDomains(i, p, sum, st)
}

func applyCallerParamFlags(i int, p *ssa.Parameter, sum *funcSummary, st *blockState) {
	if i < len(sum.callerParamNonNil) && sum.callerParamNonNil[i] {
		st.nonNil[p] = true
	}
	if i < len(sum.callerParamElemNN) && sum.callerParamElemNN[i] {
		st.elemNonNil[p] = true
	}
	if i < len(sum.callerParamNonZeroSt) && sum.callerParamNonZeroSt[i] {
		st.markStructNonZero(p)
	}
}

func applyCallerParamDomains(i int, p *ssa.Parameter, sum *funcSummary, st *blockState) {
	if i < len(sum.callerParamScalar) && hasDomainConstraint(sum.callerParamScalar[i]) {
		st.scalars[p] = sum.callerParamScalar[i]
	}
	if i < len(sum.callerParamLen) && hasDomainConstraint(sum.callerParamLen[i]) {
		st.sliceLens[p] = sum.callerParamLen[i]
	}
	if i < len(sum.callerParamFields) {
		for fname, fs := range sum.callerParamFields[i] {
			applyFieldSummaryToState(p, fname, fs, st)
		}
	}
}

func applyPairCallerParamsToState(fn *ssa.Function, sum *funcSummary, st *blockState) {
	for _, pair := range sum.callerParamDisjoint {
		if pair[0] < len(fn.Params) && pair[1] < len(fn.Params) {
			st.disjointPairs[makeValPair(fn.Params[pair[0]], fn.Params[pair[1]])] = true
		}
	}
	for _, pair := range sum.callerParamEqLen {
		if pair[0] < len(fn.Params) && pair[1] < len(fn.Params) {
			st.rels.addEq(relKey{val: fn.Params[pair[0]], kind: relLen}, relKey{val: fn.Params[pair[1]], kind: relLen}, 0)
		}
	}
}

func buildClosureFreeVarMap(anon *ssa.Function, bindings []ssa.Value) map[ssa.Value]ssa.Value {
	m := make(map[ssa.Value]ssa.Value, len(anon.FreeVars))
	for i, fv := range anon.FreeVars {
		if i < len(bindings) {
			m[fv] = bindings[i]
		}
	}
	return m
}

func (st *blockState) proveLenEqual(a, b ssa.Value) bool {
	if a == nil || b == nil {
		return false
	}
	if a == b || st.exactLensEqual(a, b) {
		return true
	}
	d1, ok1 := st.rels.queryDiff(relKey{val: a, kind: relLen}, relKey{val: b, kind: relLen})
	d2, ok2 := st.rels.queryDiff(relKey{val: b, kind: relLen}, relKey{val: a, kind: relLen})
	return ok1 && ok2 && d1 <= 0 && d2 <= 0
}

func (st *blockState) exactLensEqual(a, b ssa.Value) bool {
	ca, okA := st.sliceLenDomain(a).exact()
	cb, okB := st.sliceLenDomain(b).exact()
	return okA && okB && ca == cb
}
