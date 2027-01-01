package audit

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

type fieldSummary struct {
	nonNil bool
	scalar intDomain
	hasLen bool
	lenDom intDomain
}

type paramGuard struct {
	paramIdx   int
	field      string
	nonNil     bool
	nonZeroStr bool
	scalar     intDomain
	hasLen     bool
	lenDom     intDomain
	fields     map[string]fieldSummary
	relKind    uint8 // 0=none, 1=len_eq_param, 2=disjoint, 3=len_ge_param
	otherIdx   int
}

type returnRelParam struct {
	retIdx   int
	paramIdx int
	diff     int64 // ret[retIdx] - len(param[paramIdx]) <= diff
}

type returnBucket struct {
	nonNil map[int]bool
	fresh  map[int]bool
	scalar map[int]intDomain
	lens   map[int]intDomain
	fields map[int]map[string]fieldSummary
}

func newReturnBucket(trackFresh bool) returnBucket {
	b := returnBucket{
		nonNil: make(map[int]bool),
		scalar: make(map[int]intDomain),
		lens:   make(map[int]intDomain),
		fields: make(map[int]map[string]fieldSummary),
	}
	if trackFresh {
		b.fresh = make(map[int]bool)
	}
	return b
}

type funcSummary struct {
	retAll               returnBucket
	retErrNil            returnBucket
	retOkTrue            returnBucket
	returnRelErrNil      []returnRelParam
	returnRelOkTrue      []returnRelParam
	returnTriOfParam     map[int]int // ret[i] == tri(param[p])
	returnTriBoundParam  map[int]int // 0 <= ret[i] < tri(param[p])
	okTrueParamGuards    []paramGuard
	nonNilOnFalse        []int
	errNilParamGuards    []paramGuard
	callerParamNonNil    []bool
	callerParamElemNN    []bool
	callerParamNonZeroSt []bool
	callerParamFields    []map[string]fieldSummary
	callerParamScalar    []intDomain
	callerParamLen       []intDomain
	callerParamDisjoint  [][2]int
	callerParamEqLen     [][2]int
	hasCallerSummary     bool
}

func newFuncSummary() *funcSummary {
	return &funcSummary{
		retAll:              newReturnBucket(true),
		retErrNil:           newReturnBucket(false),
		retOkTrue:           newReturnBucket(false),
		returnTriOfParam:    make(map[int]int),
		returnTriBoundParam: make(map[int]int),
	}
}

type summaryDB struct {
	funcs      map[*ssa.Function]*funcSummary
	globals    map[*ssa.Global]*globalTableInfo
	structInvs map[string]*structInvariant
}

func newSummaryDB() *summaryDB {
	return &summaryDB{
		funcs:      make(map[*ssa.Function]*funcSummary),
		globals:    make(map[*ssa.Global]*globalTableInfo),
		structInvs: make(map[string]*structInvariant),
	}
}

func (db *summaryDB) get(fn *ssa.Function) *funcSummary {
	if db == nil || fn == nil {
		return nil
	}
	return db.funcs[fn]
}

// buildSummaries computes bounded 4-fact inter-procedural summaries across all loaded functions.
func buildSummaries(prog *ssa.Program, loadedPkgs []*packages.Package, allFuncs []*ssa.Function) *summaryDB {
	db := newSummaryDB()
	indexGlobalTables(db, prog, loadedPkgs)
	for range 2 {
		runReturnSummaryPass(db, allFuncs)
	}
	for range 2 {
		db.structInvs = buildStructInvariants(db, allFuncs)
		runReturnSummaryPass(db, allFuncs)
	}
	directOnly := findDirectOnlyUnexported(allFuncs)
	callersOfDirect := findCallersOfSet(allFuncs, directOnly)
	propagateCallerSummariesFixpoint(db, callersOfDirect, directOnly, 12)
	runReturnSummaryPass(db, allFuncs)
	return db
}

func runReturnSummaryPass(db *summaryDB, allFuncs []*ssa.Function) {
	for _, fn := range allFuncs {
		if len(fn.Blocks) == 0 || fn.Signature.Results() == nil || fn.Signature.Results().Len() == 0 {
			continue
		}
		env := analyzeFunction(fn, db, nil, nil)
		sum := summarizeReturns(fn, env)
		if prev, ok := db.funcs[fn]; ok {
			copyCallerFields(prev, sum)
		}
		db.funcs[fn] = sum
	}
}

func copyCallerFields(src, dst *funcSummary) {
	dst.callerParamNonNil = src.callerParamNonNil
	dst.callerParamElemNN = src.callerParamElemNN
	dst.callerParamNonZeroSt = src.callerParamNonZeroSt
	dst.callerParamFields = src.callerParamFields
	dst.callerParamScalar = src.callerParamScalar
	dst.callerParamLen = src.callerParamLen
	dst.callerParamDisjoint = src.callerParamDisjoint
	dst.callerParamEqLen = src.callerParamEqLen
	dst.hasCallerSummary = src.hasCallerSummary
}

type returnSample struct {
	results []ssa.Value
	st      *blockState
}

func summarizeReturns(fn *ssa.Function, env *funcEnv) *funcSummary {
	sum := newFuncSummary()
	results := fn.Signature.Results()
	if results == nil || results.Len() == 0 {
		return sum
	}
	nRes := results.Len()
	allRets, errNilRets, okTrueRets := partitionReturnSamples(fn, env, results)
	if nRes == 1 && fn.Recover == nil {
		if _, ok := findErrAndBoolReturnIdx(results); ok == 0 {
			sum.nonNilOnFalse = falseNonNilParams(fn, allRets)
		}
	}
	fillReturnBucket(nRes, allRets, &sum.retAll)
	extractTriSummaries(fn, nRes, allRets, sum)
	if len(errNilRets) > 0 {
		fillReturnBucket(nRes, errNilRets, &sum.retErrNil)
		sum.errNilParamGuards = extractParamGuards(fn, errNilRets)
		sum.returnRelErrNil = extractReturnRelParams(fn, nRes, errNilRets)
	}
	if len(okTrueRets) > 0 {
		fillReturnBucket(nRes, okTrueRets, &sum.retOkTrue)
		sum.okTrueParamGuards = extractParamGuards(fn, okTrueRets)
		sum.returnRelOkTrue = extractReturnRelParams(fn, nRes, okTrueRets)
		extractTriSummaries(fn, nRes, okTrueRets, sum)
	}
	return sum
}

// An opaque boolean expression may return false. Exclude only literal true
// returns, and intersect the facts from every other reachable exit.
func falseNonNilParams(fn *ssa.Function, samples []*returnSample) []int {
	var result []int
	for i, p := range fn.Params {
		if _, ok := p.Type().Underlying().(*types.Interface); !ok {
			continue
		}
		if nonNilAtFalseReturns(samples, p) {
			result = append(result, i)
		}
	}
	return result
}

func nonNilAtFalseReturns(samples []*returnSample, p *ssa.Parameter) bool {
	seen := false
	for _, sample := range samples {
		if len(sample.results) != 1 {
			return false
		}
		if isTrueConst(sample.results[0]) {
			continue
		}
		if !sample.st.isNonNil(p) {
			return false
		}
		seen = true
	}
	return seen
}

func partitionReturnSamples(fn *ssa.Function, env *funcEnv, results *types.Tuple) (allRets, errNilRets, okTrueRets []*returnSample) {
	errIdx, okIdx := findErrAndBoolReturnIdx(results)
	for _, sample := range collectFuncReturnSamples(fn, env) {
		allRets = append(allRets, sample)
		if errIdx >= 0 && errIdx < len(sample.results) && isNilConst(sample.results[errIdx]) {
			errNilRets = append(errNilRets, sample)
		}
		if okIdx >= 0 && okIdx < len(sample.results) {
			okTrueRets = append(okTrueRets, extractTrueReturnSamples(sample.results, sample.results[okIdx], sample.st)...)
		}
	}
	return allRets, errNilRets, okTrueRets
}

func collectDeferCaptured(fn *ssa.Function) map[ssa.Value]bool {
	captured := make(map[ssa.Value]bool)
	for _, b := range fn.Blocks {
		collectBlockDeferCaptured(b, captured)
	}
	return captured
}

func collectBlockDeferCaptured(b *ssa.BasicBlock, captured map[ssa.Value]bool) {
	for _, inst := range b.Instrs {
		d, ok := inst.(*ssa.Defer)
		if !ok {
			continue
		}
		for _, arg := range d.Call.Args {
			captured[arg] = true
		}
		if mc, okMC := d.Call.Value.(*ssa.MakeClosure); okMC {
			for _, bind := range mc.Bindings {
				captured[bind] = true
			}
		}
	}
}

func collectFuncReturnSamples(fn *ssa.Function, env *funcEnv) []*returnSample {
	var samples []*returnSample
	var deferCaptured map[ssa.Value]bool
	for _, b := range fn.Blocks {
		ret, st, ok := reachableBlockReturn(b, env)
		if !ok {
			continue
		}
		if !hasRunDefers(b) {
			samples = append(samples, &returnSample{results: ret.Results, st: st})
			continue
		}
		if deferCaptured == nil {
			deferCaptured = collectDeferCaptured(fn)
		}
		samples = append(samples, resolveRunDefersSamples(b, ret, env, deferCaptured)...)
	}
	return samples
}

func reachableBlockReturn(b *ssa.BasicBlock, env *funcEnv) (*ssa.Return, *blockState, bool) {
	if len(b.Instrs) == 0 {
		return nil, nil, false
	}
	ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
	if !ok {
		return nil, nil, false
	}
	st := env.blockOut[b]
	if st == nil || st.unreachable {
		return nil, nil, false
	}
	return ret, st, true
}

func resolveRunDefersSamples(b *ssa.BasicBlock, ret *ssa.Return, env *funcEnv, deferCaptured map[ssa.Value]bool) []*returnSample {
	st := env.blockOut[b]
	if resolved, ok := resolveReturnSlotsInBlock(ret, st, deferCaptured); ok {
		return []*returnSample{{results: resolved, st: st}}
	}
	if expanded, ok := expandRunDefersSamples(b, ret, env, deferCaptured); ok {
		return expanded
	}
	return []*returnSample{{results: ret.Results, st: st}}
}

func resolveReturnSlotsInBlock(ret *ssa.Return, st *blockState, deferCaptured map[ssa.Value]bool) ([]ssa.Value, bool) {
	if len(ret.Results) == 0 {
		return nil, false
	}
	resolved := make([]ssa.Value, len(ret.Results))
	anyResolved := false
	for i, r := range ret.Results {
		resolved[i] = r
		if alloc, ok := uncapturedReturnSlot(r, deferCaptured); ok {
			if held := st.allocSlotVal[alloc]; held != nil {
				resolved[i] = held
				anyResolved = true
			}
		}
	}
	return resolved, anyResolved
}

func uncapturedReturnSlot(v ssa.Value, deferCaptured map[ssa.Value]bool) (*ssa.Alloc, bool) {
	un, okU := v.(*ssa.UnOp)
	if !okU || un.Op != token.MUL {
		return nil, false
	}
	alloc, okA := un.X.(*ssa.Alloc)
	return alloc, okA && !deferCaptured[alloc]
}

func hasRunDefers(b *ssa.BasicBlock) bool {
	for _, inst := range b.Instrs {
		if _, ok := inst.(*ssa.RunDefers); ok {
			return true
		}
	}
	return false
}

type deferRetDesc struct {
	slots []*ssa.Alloc
	phis  []*ssa.Phi
}

func classifyDeferReturnResults(b *ssa.BasicBlock, ret *ssa.Return, deferCaptured map[ssa.Value]bool) (deferRetDesc, bool) {
	desc := deferRetDesc{
		slots: make([]*ssa.Alloc, len(ret.Results)),
		phis:  make([]*ssa.Phi, len(ret.Results)),
	}
	for i, r := range ret.Results {
		if _, isConst := r.(*ssa.Const); isConst {
			continue
		}
		if phi, okP := r.(*ssa.Phi); okP && phi.Block() == b && len(phi.Edges) == len(b.Preds) {
			desc.phis[i] = phi
			continue
		}
		alloc, okA := uncapturedReturnSlot(r, deferCaptured)
		if !okA {
			return desc, false
		}
		desc.slots[i] = alloc
	}
	return desc, true
}

func expandRunDefersSamples(b *ssa.BasicBlock, ret *ssa.Return, env *funcEnv, deferCaptured map[ssa.Value]bool) ([]*returnSample, bool) {
	if len(b.Preds) == 0 || len(ret.Results) == 0 {
		return nil, false
	}
	desc, ok := classifyDeferReturnResults(b, ret, deferCaptured)
	if !ok {
		return nil, false
	}
	var out []*returnSample
	for predIdx, pred := range b.Preds {
		pOut := env.blockOut[pred]
		if pOut == nil || pOut.unreachable {
			continue
		}
		vals, okV := resolvePredReturnVals(ret.Results, desc, predIdx, pOut)
		if !okV {
			return nil, false
		}
		out = append(out, &returnSample{results: vals, st: pOut})
	}
	return out, len(out) > 0
}

func resolvePredReturnVals(results []ssa.Value, desc deferRetDesc, predIdx int, pOut *blockState) ([]ssa.Value, bool) {
	vals := make([]ssa.Value, len(results))
	for i, r := range results {
		if desc.phis[i] != nil {
			vals[i] = desc.phis[i].Edges[predIdx]
			continue
		}
		if desc.slots[i] == nil {
			vals[i] = r
			continue
		}
		held := pOut.allocSlotVal[desc.slots[i]]
		if held == nil {
			return nil, false
		}
		vals[i] = held
	}
	return vals, true
}

func extractTriSummaries(fn *ssa.Function, nRes int, samples []*returnSample, sum *funcSummary) {
	if len(samples) == 0 {
		return
	}
	for r := range nRes {
		extractTriForResult(fn, r, samples, sum)
	}
}

func extractTriForResult(fn *ssa.Function, r int, samples []*returnSample, sum *funcSummary) {
	for pIdx, p := range fn.Params {
		if !isIntType(p.Type()) {
			continue
		}
		allOf, allBound := checkTriParamOnSamples(r, p, samples)
		if allOf {
			sum.returnTriOfParam[r] = pIdx
		}
		if allBound {
			sum.returnTriBoundParam[r] = pIdx
		}
	}
}

func checkTriParamOnSamples(r int, p *ssa.Parameter, samples []*returnSample) (allOf, allBound bool) {
	allOf, allBound = true, true
	for _, s := range samples {
		if r >= len(s.results) {
			return false, false
		}
		rv := s.results[r]
		if s.st.triOf[rv] != p {
			allOf = false
		}
		if !isTriBoundOrZero(s.st, rv, p) {
			allBound = false
		}
	}
	return allOf, allBound
}

func isTriBoundOrZero(st *blockState, rv ssa.Value, p *ssa.Parameter) bool {
	if st.triBound[rv] == p {
		return true
	}
	c, ok := st.exactInt(rv)
	return ok && c == 0
}

func extractTrueReturnSamples(results []ssa.Value, okVal ssa.Value, st *blockState) []*returnSample {
	if isTrueConst(okVal) {
		return []*returnSample{{results: results, st: st}}
	}
	if isFalseConst(okVal) {
		return nil
	}
	stTrue := st.clone()
	stTrue.assumeCond(okVal, true)
	if stTrue.unreachable {
		return nil
	}
	return []*returnSample{{results: results, st: stTrue}}
}

func extractReturnRelParams(fn *ssa.Function, nRes int, samples []*returnSample) []returnRelParam {
	var out []returnRelParam
	for r := range nRes {
		out = append(out, extractReturnRelForResult(fn, r, samples)...)
	}
	return out
}

func extractReturnRelForResult(fn *ssa.Function, r int, samples []*returnSample) []returnRelParam {
	var out []returnRelParam
	for pIdx, p := range fn.Params {
		if !isSliceOrString(p.Type()) {
			continue
		}
		if maxD, ok := maxRetParamLenDiff(r, p, samples); ok {
			out = append(out, returnRelParam{retIdx: r, paramIdx: pIdx, diff: maxD})
		}
	}
	return out
}

func maxRetParamLenDiff(r int, p *ssa.Parameter, samples []*returnSample) (int64, bool) {
	var maxD int64
	first := true
	for _, s := range samples {
		if r >= len(s.results) || !isIntType(s.results[r].Type()) {
			return 0, false
		}
		d, ok := s.st.rels.queryDiff(relKey{val: s.results[r], kind: relVal}, relKey{val: p, kind: relLen})
		if !ok {
			return 0, false
		}
		if first || d > maxD {
			maxD = d
			first = false
		}
	}
	return maxD, !first
}

func findErrAndBoolReturnIdx(results *types.Tuple) (errIdx, okIdx int) {
	errIdx, okIdx = -1, -1
	last := results.Len() - 1
	if last < 0 {
		return -1, -1
	}
	lastType := results.At(last).Type()
	if isErrorType(lastType) {
		errIdx = last
	} else if b, ok := lastType.Underlying().(*types.Basic); ok && b.Kind() == types.Bool {
		okIdx = last
	}
	return errIdx, okIdx
}

type valSummaryAccum struct {
	allNonNil bool
	allFresh  bool
	scalar    *intDomain
	lenDom    *intDomain
	fields    map[string]fieldSummary
	hasFields bool
}

func (a *valSummaryAccum) mergeVal(st *blockState, v ssa.Value, trackFresh bool) {
	if !st.isNonNil(v) {
		a.allNonNil = false
	}
	if trackFresh && !st.traceMemOrigin(v).fresh {
		a.allFresh = false
	}
	if isIntType(v.Type()) {
		a.scalar = joinOptDomain(a.scalar, st.scalarDomain(v))
	}
	if isSliceOrString(v.Type()) {
		a.lenDom = joinOptDomain(a.lenDom, st.sliceLenDomain(v))
	}
	a.mergeFields(collectValueFields(st, v))
}

func (a *valSummaryAccum) mergeFields(fm map[string]fieldSummary) {
	if len(fm) == 0 {
		a.hasFields = false
		return
	}
	if a.fields == nil {
		a.fields = fm
		return
	}
	a.fields = joinFieldSummaryMap(a.fields, fm)
}

func fillReturnBucket(nRes int, samples []*returnSample, bucket *returnBucket) {
	if len(samples) == 0 {
		return
	}
	trackFresh := bucket.fresh != nil
	for i := range nRes {
		acc := summarizeReturnSlot(i, samples, trackFresh)
		storeReturnSlot(i, &acc, bucket)
	}
}

func summarizeReturnSlot(i int, samples []*returnSample, trackFresh bool) valSummaryAccum {
	acc := valSummaryAccum{allNonNil: true, allFresh: true, hasFields: true}
	for _, s := range samples {
		if i >= len(s.results) {
			acc.allNonNil = false
			acc.allFresh = false
			continue
		}
		acc.mergeVal(s.st, s.results[i], trackFresh)
	}
	return acc
}

func storeReturnSlot(i int, acc *valSummaryAccum, bucket *returnBucket) {
	if acc.allNonNil {
		bucket.nonNil[i] = true
	}
	if bucket.fresh != nil && acc.allFresh {
		bucket.fresh[i] = true
	}
	storeOptDomain(bucket.scalar, i, acc.scalar)
	storeOptDomain(bucket.lens, i, acc.lenDom)
	if acc.hasFields && len(acc.fields) > 0 {
		bucket.fields[i] = acc.fields
	}
}

func storeOptDomain(m map[int]intDomain, idx int, d *intDomain) {
	if d != nil && hasDomainConstraint(*d) {
		m[idx] = *d
	}
}

func hasDomainConstraint(d intDomain) bool {
	return d.hasMin || d.hasMax || d.hasEnum
}

func collectValueFields(st *blockState, v ssa.Value) map[string]fieldSummary {
	out := make(map[string]fieldSummary)
	collectNonNilFields(st.fieldNonNil, v, out)
	collectScalarFields(st.fieldScalars, v, out)
	collectLenFields(st.fieldLens, v, out)
	return out
}

func collectNonNilFields(m map[fieldKey]bool, v ssa.Value, out map[string]fieldSummary) {
	for fk, nn := range m {
		if fk.base == v && fk.field != "$slot" && nn {
			fs := out[fk.field]
			fs.nonNil = true
			out[fk.field] = fs
		}
	}
}

func collectScalarFields(m map[fieldKey]intDomain, v ssa.Value, out map[string]fieldSummary) {
	for fk, sc := range m {
		if fk.base == v && fk.field != "$slot" {
			fs := out[fk.field]
			fs.scalar = sc
			out[fk.field] = fs
		}
	}
}

func collectLenFields(m map[fieldKey]intDomain, v ssa.Value, out map[string]fieldSummary) {
	for fk, ld := range m {
		if fk.base == v && fk.field != "$slot" {
			fs := out[fk.field]
			fs.hasLen = true
			fs.lenDom = ld
			out[fk.field] = fs
		}
	}
}

func joinFieldSummaryMap(a, b map[string]fieldSummary) map[string]fieldSummary {
	out := make(map[string]fieldSummary)
	for k, fa := range a {
		fb, ok := b[k]
		if !ok {
			continue
		}
		if merged, nonEmpty := joinSingleFieldSummary(fa, fb); nonEmpty {
			out[k] = merged
		}
	}
	return out
}

func joinSingleFieldSummary(fa, fb fieldSummary) (fieldSummary, bool) {
	merged := fieldSummary{nonNil: fa.nonNil && fb.nonNil}
	if hasDomainConstraint(fa.scalar) && hasDomainConstraint(fb.scalar) {
		merged.scalar = fa.scalar.join(fb.scalar)
	}
	if fa.hasLen && fb.hasLen {
		merged.hasLen = true
		merged.lenDom = fa.lenDom.join(fb.lenDom)
	}
	nonEmpty := merged.nonNil || hasDomainConstraint(merged.scalar) || merged.hasLen
	return merged, nonEmpty
}

func extractParamGuards(fn *ssa.Function, samples []*returnSample) []paramGuard {
	if len(samples) == 0 {
		return nil
	}
	guards := extractUnaryParamGuards(fn, samples)
	guards = append(guards, extractPairParamGuards(fn, samples)...)
	guards = append(guards, extractSliceGeIntGuards(fn, samples)...)
	return guards
}

func extractUnaryParamGuards(fn *ssa.Function, samples []*returnSample) []paramGuard {
	var guards []paramGuard
	for i, p := range fn.Params {
		if g, ok := extractSingleParamGuard(i, p, samples); ok {
			guards = append(guards, g)
		}
	}
	return guards
}

func extractSingleParamGuard(i int, p *ssa.Parameter, samples []*returnSample) (paramGuard, bool) {
	acc := valSummaryAccum{allNonNil: true, hasFields: true}
	allNonZeroSt := true
	for _, s := range samples {
		if !s.st.nonZeroStructs[p] {
			allNonZeroSt = false
		}
		acc.mergeVal(s.st, p, false)
	}
	return buildParamGuardFromAccum(i, allNonZeroSt, &acc)
}

func buildParamGuardFromAccum(i int, nonZeroSt bool, acc *valSummaryAccum) (paramGuard, bool) {
	g := paramGuard{paramIdx: i, nonNil: acc.allNonNil, nonZeroStr: nonZeroSt}
	if acc.scalar != nil && hasDomainConstraint(*acc.scalar) {
		g.scalar = *acc.scalar
	}
	if acc.lenDom != nil && hasDomainConstraint(*acc.lenDom) {
		g.hasLen = true
		g.lenDom = *acc.lenDom
	}
	if acc.hasFields && len(acc.fields) > 0 {
		g.fields = acc.fields
	}
	return g, paramGuardNonEmpty(g)
}

func paramGuardNonEmpty(g paramGuard) bool {
	return g.nonNil || g.nonZeroStr || hasDomainConstraint(g.scalar) || g.hasLen || len(g.fields) > 0
}

func extractPairParamGuards(fn *ssa.Function, samples []*returnSample) []paramGuard {
	var guards []paramGuard
	for i := range len(fn.Params) {
		for j := i + 1; j < len(fn.Params); j++ {
			allDisj, allEqLen := checkParamPairOnSamples(fn.Params[i], fn.Params[j], samples)
			if allDisj {
				guards = append(guards, paramGuard{paramIdx: i, otherIdx: j, relKind: 2})
			}
			if allEqLen {
				guards = append(guards, paramGuard{paramIdx: i, otherIdx: j, relKind: 1})
			}
		}
	}
	return guards
}

func checkParamPairOnSamples(pi, pj *ssa.Parameter, samples []*returnSample) (allDisj, allEqLen bool) {
	allDisj = true
	allEqLen = isSliceOrString(pi.Type()) && isSliceOrString(pj.Type())
	for _, s := range samples {
		if !s.st.areDisjoint(pi, pj) {
			allDisj = false
		}
		if allEqLen && !s.st.proveLenEqual(pi, pj) {
			allEqLen = false
		}
	}
	return allDisj, allEqLen
}

func extractSliceGeIntGuards(fn *ssa.Function, samples []*returnSample) []paramGuard {
	var guards []paramGuard
	for i, pi := range fn.Params {
		if !isSliceOrString(pi.Type()) {
			continue
		}
		guards = append(guards, extractSliceGeIntForSlice(i, pi, fn.Params, samples)...)
	}
	return guards
}

func extractSliceGeIntForSlice(i int, pi *ssa.Parameter, params []*ssa.Parameter, samples []*returnSample) []paramGuard {
	var guards []paramGuard
	for j, pj := range params {
		if isIntType(pj.Type()) && allSamplesSliceGeInt(pi, pj, samples) {
			guards = append(guards, paramGuard{paramIdx: i, otherIdx: j, relKind: 3})
		}
	}
	return guards
}

func allSamplesSliceGeInt(pi, pj *ssa.Parameter, samples []*returnSample) bool {
	for _, s := range samples {
		if d, ok := s.st.rels.queryDiff(relKey{val: pj, kind: relVal}, relKey{val: pi, kind: relLen}); !ok || d > 0 {
			return false
		}
	}
	return true
}
