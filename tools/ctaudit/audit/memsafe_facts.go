package audit

import (
	"go/token"
	"maps"

	"golang.org/x/tools/go/ssa"
)

const maxBlockVisits = 6

type fieldKey struct {
	base  ssa.Value
	field string
}

type typeAssertKey struct {
	val ssa.Value
	typ string
}

type divFact struct {
	num   ssa.Value
	denom ssa.Value
}

type mulFact struct {
	a ssa.Value
	b ssa.Value
}

type tupleSource struct {
	call  *ssa.Call
	index int
}

type funcEnv struct {
	fn             *ssa.Function
	summaries      *summaryDB
	closureState   *blockState
	freeVarMap     map[ssa.Value]ssa.Value
	tupleSources   map[ssa.Value]tupleSource
	typeAssertVal0 map[*ssa.TypeAssert]ssa.Value
	blockOut       map[*ssa.BasicBlock]*blockState
	blockIn        map[*ssa.BasicBlock]*blockState
}

type blockState struct {
	env            *funcEnv
	freeVarMap     map[ssa.Value]ssa.Value
	nonNil         map[ssa.Value]bool
	elemNonNil     map[ssa.Value]bool
	elemSlotsSet   map[ssa.Value]map[int64]bool
	nonZeroStructs map[ssa.Value]bool
	fieldNonNil    map[fieldKey]bool
	fieldLastVal   map[fieldKey]ssa.Value
	allocSlotVal   map[ssa.Value]ssa.Value
	scalars        map[ssa.Value]intDomain
	fieldScalars   map[fieldKey]intDomain
	sliceLens      map[ssa.Value]intDomain
	sliceCaps      map[ssa.Value]intDomain
	fieldLens      map[fieldKey]intDomain
	rels           relTable
	disjointPairs  map[valPair]bool
	typeAsserted   map[typeAssertKey]bool
	divBounds      map[ssa.Value]divFact
	mulDefs        map[ssa.Value]mulFact
	triOf          map[ssa.Value]ssa.Value // v == dim*(dim+1)/2
	triBound       map[ssa.Value]ssa.Value // 0 <= v < dim*(dim+1)/2
	errIsNil       map[*ssa.Call]bool
	okIsTrue       map[*ssa.Call]bool
	unreachable    bool
}

func newBlockState(env *funcEnv) *blockState {
	var fvm map[ssa.Value]ssa.Value
	if env != nil {
		fvm = env.freeVarMap
	}
	return &blockState{
		env:            env,
		freeVarMap:     fvm,
		nonNil:         make(map[ssa.Value]bool),
		elemNonNil:     make(map[ssa.Value]bool),
		elemSlotsSet:   make(map[ssa.Value]map[int64]bool),
		nonZeroStructs: make(map[ssa.Value]bool),
		fieldNonNil:    make(map[fieldKey]bool),
		fieldLastVal:   make(map[fieldKey]ssa.Value),
		allocSlotVal:   make(map[ssa.Value]ssa.Value),
		scalars:        make(map[ssa.Value]intDomain),
		fieldScalars:   make(map[fieldKey]intDomain),
		sliceLens:      make(map[ssa.Value]intDomain),
		sliceCaps:      make(map[ssa.Value]intDomain),
		fieldLens:      make(map[fieldKey]intDomain),
		rels:           newRelTable(),
		disjointPairs:  make(map[valPair]bool),
		typeAsserted:   make(map[typeAssertKey]bool),
		divBounds:      make(map[ssa.Value]divFact),
		mulDefs:        make(map[ssa.Value]mulFact),
		triOf:          make(map[ssa.Value]ssa.Value),
		triBound:       make(map[ssa.Value]ssa.Value),
		errIsNil:       make(map[*ssa.Call]bool),
		okIsTrue:       make(map[*ssa.Call]bool),
	}
}

func (st *blockState) clone() *blockState {
	return &blockState{
		env:            st.env,
		freeVarMap:     st.freeVarMap,
		nonNil:         maps.Clone(st.nonNil),
		elemNonNil:     maps.Clone(st.elemNonNil),
		elemSlotsSet:   cloneSlotsMap(st.elemSlotsSet),
		nonZeroStructs: maps.Clone(st.nonZeroStructs),
		fieldNonNil:    maps.Clone(st.fieldNonNil),
		fieldLastVal:   maps.Clone(st.fieldLastVal),
		allocSlotVal:   maps.Clone(st.allocSlotVal),
		scalars:        maps.Clone(st.scalars),
		fieldScalars:   maps.Clone(st.fieldScalars),
		sliceLens:      maps.Clone(st.sliceLens),
		sliceCaps:      maps.Clone(st.sliceCaps),
		fieldLens:      maps.Clone(st.fieldLens),
		rels:           st.rels.clone(),
		disjointPairs:  maps.Clone(st.disjointPairs),
		typeAsserted:   maps.Clone(st.typeAsserted),
		divBounds:      maps.Clone(st.divBounds),
		mulDefs:        maps.Clone(st.mulDefs),
		triOf:          maps.Clone(st.triOf),
		triBound:       maps.Clone(st.triBound),
		errIsNil:       maps.Clone(st.errIsNil),
		okIsTrue:       maps.Clone(st.okIsTrue),
		unreachable:    st.unreachable,
	}
}

func joinStates(a, b *blockState, widen bool) *blockState {
	if a == nil || a.unreachable {
		if b == nil {
			return nil
		}
		return b.clone()
	}
	if b == nil || b.unreachable {
		return a.clone()
	}
	out := newBlockState(a.env)
	out.nonNil = intersectBoolMap(a.nonNil, b.nonNil)
	out.elemNonNil = intersectBoolMap(a.elemNonNil, b.elemNonNil)
	out.nonZeroStructs = intersectBoolMap(a.nonZeroStructs, b.nonZeroStructs)
	out.fieldNonNil = intersectBoolMap(a.fieldNonNil, b.fieldNonNil)
	out.fieldLastVal = intersectValMap(a.fieldLastVal, b.fieldLastVal)
	out.allocSlotVal = intersectValMap(a.allocSlotVal, b.allocSlotVal)
	out.disjointPairs = intersectBoolMap(a.disjointPairs, b.disjointPairs)
	out.typeAsserted = intersectBoolMap(a.typeAsserted, b.typeAsserted)
	out.errIsNil = intersectBoolMap(a.errIsNil, b.errIsNil)
	out.okIsTrue = intersectBoolMap(a.okIsTrue, b.okIsTrue)
	out.scalars = joinDomainMap(a.scalars, b.scalars, widen)
	out.fieldScalars = joinDomainMap(a.fieldScalars, b.fieldScalars, widen)
	out.sliceLens = joinDomainMap(a.sliceLens, b.sliceLens, widen)
	out.sliceCaps = joinDomainMap(a.sliceCaps, b.sliceCaps, widen)
	out.fieldLens = joinDomainMap(a.fieldLens, b.fieldLens, widen)
	out.rels = a.rels.join(b.rels)
	out.divBounds = intersectValMap(a.divBounds, b.divBounds)
	out.mulDefs = intersectValMap(a.mulDefs, b.mulDefs)
	out.triOf = intersectValMap(a.triOf, b.triOf)
	out.triBound = intersectValMap(a.triBound, b.triBound)
	return out
}

func cloneSlotsMap(m map[ssa.Value]map[int64]bool) map[ssa.Value]map[int64]bool {
	out := make(map[ssa.Value]map[int64]bool, len(m))
	for k, v := range m {
		out[k] = maps.Clone(v)
	}
	return out
}

func intersectBoolMap[K comparable](a, b map[K]bool) map[K]bool {
	out := make(map[K]bool)
	for k, v := range a {
		if v && b[k] {
			out[k] = true
		}
	}
	return out
}

func intersectValMap[K comparable, V comparable](a, b map[K]V) map[K]V {
	out := make(map[K]V)
	for k, v := range a {
		if bv, ok := b[k]; ok && bv == v {
			out[k] = v
		}
	}
	return out
}

func joinDomainMap[K comparable](a, b map[K]intDomain, widen bool) map[K]intDomain {
	out := make(map[K]intDomain)
	for k, da := range a {
		db, ok := b[k]
		if !ok {
			continue
		}
		if widen {
			out[k] = da.widen(db)
		} else {
			out[k] = da.join(db)
		}
	}
	return out
}

func (st *blockState) equal(o *blockState) bool {
	if o == nil || st.unreachable != o.unreachable {
		return false
	}
	return st.boolMapsEqual(o) && st.domainAndRelEqual(o)
}

func (st *blockState) boolMapsEqual(o *blockState) bool {
	return maps.Equal(st.nonNil, o.nonNil) &&
		maps.Equal(st.fieldNonNil, o.fieldNonNil) &&
		maps.Equal(st.disjointPairs, o.disjointPairs) &&
		maps.Equal(st.errIsNil, o.errIsNil) &&
		maps.Equal(st.okIsTrue, o.okIsTrue)
}

func (st *blockState) domainAndRelEqual(o *blockState) bool {
	return domainMapsEqual(st.scalars, o.scalars) &&
		domainMapsEqual(st.sliceLens, o.sliceLens) &&
		st.rels.equal(o.rels)
}

func domainMapsEqual[K comparable](a, b map[K]intDomain) bool {
	if len(a) != len(b) {
		return false
	}
	for k, va := range a {
		if vb, ok := b[k]; !ok || !va.equal(vb) {
			return false
		}
	}
	return true
}

func analyzeFunction(fn *ssa.Function, db *summaryDB, closureSt *blockState, fvMap map[ssa.Value]ssa.Value) *funcEnv {
	env := &funcEnv{
		fn:             fn,
		summaries:      db,
		closureState:   closureSt,
		freeVarMap:     fvMap,
		tupleSources:   make(map[ssa.Value]tupleSource),
		typeAssertVal0: make(map[*ssa.TypeAssert]ssa.Value),
		blockIn:        make(map[*ssa.BasicBlock]*blockState, len(fn.Blocks)),
		blockOut:       make(map[*ssa.BasicBlock]*blockState, len(fn.Blocks)),
	}
	if len(fn.Blocks) == 0 {
		return env
	}
	indexTupleSources(env)
	entry := initEntryState(env)
	env.runWorklist(entry)
	return env
}

func indexTupleSources(env *funcEnv) {
	for _, b := range env.fn.Blocks {
		for _, inst := range b.Instrs {
			ext, ok := inst.(*ssa.Extract)
			if !ok {
				continue
			}
			if call, ok := ext.Tuple.(*ssa.Call); ok {
				env.tupleSources[ext] = tupleSource{call: call, index: ext.Index}
			}
			if ta, ok := ext.Tuple.(*ssa.TypeAssert); ok && ext.Index == 0 {
				env.typeAssertVal0[ta] = ext
			}
		}
	}
}

func initEntryState(env *funcEnv) *blockState {
	var st *blockState
	if env.closureState != nil {
		st = env.closureState.clone()
		st.env = env
		st.freeVarMap = env.freeVarMap
		st.importFreeVarFacts()
	} else {
		st = newBlockState(env)
	}
	if env.summaries != nil {
		env.summaries.applyCallerParamFacts(env.fn, st)
	}
	for _, p := range env.fn.Params {
		initParamDomain(st, p)
	}
	return st
}

func initParamDomain(st *blockState, p *ssa.Parameter) {
	if arrLen, ok := arrayOrPtrLen(p.Type()); ok {
		st.sliceLens[p] = domainConst(arrLen)
		st.sliceCaps[p] = domainConst(arrLen)
		return
	}
	if isSliceOrString(p.Type()) {
		st.sliceLens[p] = meetOrSetValDomain(st.sliceLens, p, domainGe(0))
		st.sliceCaps[p] = meetOrSetValDomain(st.sliceCaps, p, domainGe(0))
		return
	}
	if td := domainFromType(p.Type()); td.hasMin || td.hasMax {
		st.scalars[p] = meetOrSetValDomain(st.scalars, p, td)
	}
}

func meetOrSetValDomain(m map[ssa.Value]intDomain, key ssa.Value, d intDomain) intDomain {
	return meetOrSetDomain(m, key, d)
}

func meetOrSetDomain[K comparable](m map[K]intDomain, key K, d intDomain) intDomain {
	if prev, ok := m[key]; ok {
		return prev.meet(d)
	}
	return d
}

func (st *blockState) importFreeVarFacts() {
	for fv, bound := range st.freeVarMap {
		if st.nonNil[bound] {
			st.nonNil[fv] = true
		}
		if d, ok := st.scalars[bound]; ok {
			st.scalars[fv] = d
		}
		if d, ok := st.sliceLens[bound]; ok {
			st.sliceLens[fv] = d
		}
		if d, ok := st.sliceCaps[bound]; ok {
			st.sliceCaps[fv] = d
		}
		st.copyFieldFacts(bound, fv)
		st.rels.addEq(relKey{val: fv, kind: relVal}, relKey{val: bound, kind: relVal}, 0)
		st.rels.addEq(relKey{val: fv, kind: relLen}, relKey{val: bound, kind: relLen}, 0)
		st.rels.addEq(relKey{val: fv, kind: relCap}, relKey{val: bound, kind: relCap}, 0)
	}
}

func (env *funcEnv) runWorklist(entry *blockState) {
	visits := make(map[*ssa.BasicBlock]int, len(env.fn.Blocks))
	queue := []*ssa.BasicBlock{env.fn.Blocks[0]}
	inQueue := map[*ssa.BasicBlock]bool{env.fn.Blocks[0]: true}
	env.blockIn[env.fn.Blocks[0]] = entry

	for len(queue) > 0 {
		b := queue[0]
		queue = queue[1:]
		inQueue[b] = false
		if !env.visitBlock(b, entry, visits) {
			continue
		}
		queue = enqueueSuccessors(b, queue, inQueue, visits)
	}
}

func (env *funcEnv) visitBlock(b *ssa.BasicBlock, entry *blockState, visits map[*ssa.BasicBlock]int) bool {
	visits[b]++
	if visits[b] > maxBlockVisits {
		return false
	}
	inSt := env.computeBlockIn(b, entry, visits[b] >= 2)
	if inSt == nil {
		return false
	}
	env.blockIn[b] = inSt
	outSt := inSt.clone()
	outSt.transferBlock(b)
	if prevOut := env.blockOut[b]; prevOut != nil && prevOut.equal(outSt) && visits[b] > 1 {
		return false
	}
	env.blockOut[b] = outSt
	return true
}

func enqueueSuccessors(b *ssa.BasicBlock, queue []*ssa.BasicBlock, inQueue map[*ssa.BasicBlock]bool, visits map[*ssa.BasicBlock]int) []*ssa.BasicBlock {
	for _, succ := range b.Succs {
		if !inQueue[succ] && visits[succ] < maxBlockVisits {
			queue = append(queue, succ)
			inQueue[succ] = true
		}
	}
	return queue
}

func (env *funcEnv) computeBlockIn(b *ssa.BasicBlock, entry *blockState, widen bool) *blockState {
	if b == env.fn.Blocks[0] {
		return entry.clone()
	}
	var merged *blockState
	for _, pred := range b.Preds {
		pOut, ok := env.blockOut[pred]
		if !ok || pOut == nil || pOut.unreachable {
			continue
		}
		edge := pOut.refineEdge(pred, b)
		if edge.unreachable {
			continue
		}
		if merged == nil {
			merged = edge
		} else {
			merged = joinStates(merged, edge, widen)
		}
	}
	return merged
}

func (st *blockState) transferBlock(b *ssa.BasicBlock) {
	for _, inst := range b.Instrs {
		st.transferInstr(inst, b)
	}
}

func (st *blockState) transferInstr(inst ssa.Instruction, b *ssa.BasicBlock) {
	if st.transferAllocAndMem(inst, b) {
		return
	}
	if st.transferValueAndOps(inst) {
		return
	}
	st.transferCallAndConvert(inst)
}

func (st *blockState) transferAllocAndMem(inst ssa.Instruction, b *ssa.BasicBlock) bool {
	switch x := inst.(type) {
	case *ssa.Phi:
		st.transferPhi(x, b)
	case *ssa.Alloc:
		st.transferArrayPtrVal(x)
	case *ssa.MakeSlice:
		st.transferMakeSlice(x)
	case *ssa.MakeMap, *ssa.MakeChan, *ssa.MakeClosure:
		if v, ok := inst.(ssa.Value); ok {
			st.nonNil[v] = true
		}
	case *ssa.MakeInterface:
		st.transferMakeInterface(x)
	case *ssa.FieldAddr:
		st.transferArrayPtrVal(x)
	case *ssa.IndexAddr:
		st.transferArrayPtrVal(x)
	default:
		return false
	}
	return true
}

func (st *blockState) transferArrayPtrVal(v ssa.Value) {
	st.nonNil[v] = true
	if arrLen, ok := arrayPtrLen(v.Type()); ok {
		st.sliceLens[v] = domainConst(arrLen)
		st.sliceCaps[v] = domainConst(arrLen)
	}
}

func (st *blockState) transferValueAndOps(inst ssa.Instruction) bool {
	switch x := inst.(type) {
	case *ssa.Field:
		st.transferField(x)
	case *ssa.Index:
		st.transferIndex(x)
	case *ssa.Slice:
		st.transferSlice(x)
	case *ssa.SliceToArrayPointer:
		st.transferSliceToArrayPtr(x)
	case *ssa.Store:
		st.transferStore(x)
	case *ssa.UnOp:
		st.transferUnOp(x)
	case *ssa.BinOp:
		st.transferBinOp(x)
	default:
		return false
	}
	return true
}

func (st *blockState) transferCallAndConvert(inst ssa.Instruction) {
	switch x := inst.(type) {
	case *ssa.Convert:
		st.transferConvert(x)
	case *ssa.ChangeType:
		st.copyValueFacts(x.X, x)
	case *ssa.ChangeInterface:
		st.copyValueFacts(x.X, x)
	case *ssa.TypeAssert:
		st.transferTypeAssert(x)
	case *ssa.Call:
		st.transferCall(x)
	case *ssa.Extract:
		st.transferExtract(x)
	default:
	}
}

type phiAccum struct {
	accScalar   *intDomain
	accLen      *intDomain
	accRels     map[relKey]int64
	allNonNil   bool
	hasEdge     bool
	hasBackEdge bool
}

func (st *blockState) transferPhi(phi *ssa.Phi, b *ssa.BasicBlock) {
	if len(phi.Edges) == 0 {
		return
	}
	acc := &phiAccum{allNonNil: true}
	for i, edgeVal := range phi.Edges {
		if i >= len(b.Preds) {
			break
		}
		st.accumulatePhiEdge(phi, b.Preds[i], edgeVal, acc)
	}
	if !acc.hasEdge {
		return
	}
	st.applyPhiAccum(phi, b, acc)
	st.transferPhiInduction(phi, b)
}

func (st *blockState) accumulatePhiEdge(phi *ssa.Phi, pred *ssa.BasicBlock, edgeVal ssa.Value, acc *phiAccum) {
	b := phi.Block()
	pOut := st.env.blockOut[pred]
	if pOut == nil || pOut.unreachable {
		return
	}
	edgeSt := pOut.refineEdge(pred, b)
	if edgeSt.unreachable {
		return
	}
	if b.Dominates(pred) {
		acc.hasBackEdge = true
	}
	if !edgeSt.isNonNil(edgeVal) {
		acc.allNonNil = false
	}
	acc.accScalar = joinOptDomain(acc.accScalar, edgeSt.scalarDomain(edgeVal))
	if isSliceOrString(phi.Type()) {
		acc.accLen = joinOptDomain(acc.accLen, edgeSt.sliceLenDomain(edgeVal))
	}
	if isIntType(phi.Type()) {
		acc.mergeEdgeUpperRels(edgeSt, edgeVal)
	}
	acc.hasEdge = true
}

func joinOptDomain(acc *intDomain, next intDomain) *intDomain {
	if acc == nil {
		return &next
	}
	joined := acc.join(next)
	return &joined
}

func (acc *phiAccum) mergeEdgeUpperRels(edgeSt *blockState, edgeVal ssa.Value) {
	edgeRels := collectUpperRels(edgeSt, edgeVal)
	if !acc.hasEdge {
		acc.accRels = edgeRels
		return
	}
	acc.accRels = intersectUpperRels(acc.accRels, edgeRels)
}

func (st *blockState) applyPhiAccum(phi *ssa.Phi, b *ssa.BasicBlock, acc *phiAccum) {
	if acc.allNonNil {
		st.nonNil[phi] = true
	}
	if acc.accScalar != nil {
		st.scalars[phi] = st.finalizePhiScalar(phi, b, *acc.accScalar, acc.hasBackEdge)
	}
	if acc.accLen != nil {
		st.sliceLens[phi] = *acc.accLen
	}
	for rhs, bound := range acc.accRels {
		st.rels.addDiff(relKey{val: phi, kind: relVal}, rhs, bound)
	}
}

func (st *blockState) finalizePhiScalar(phi *ssa.Phi, b *ssa.BasicBlock, d intDomain, hasBackEdge bool) intDomain {
	if hasBackEdge {
		if prevOut := st.env.blockOut[b]; prevOut != nil {
			if prevD, ok := prevOut.scalars[phi]; ok && !domainContainedIn(d, prevD) {
				d = prevD.widen(d)
			}
		}
	}
	return d.meet(domainFromType(phi.Type()))
}

func domainContainedIn(sub, sup intDomain) bool {
	if sup.hasMin && (!sub.hasMin || sub.minVal < sup.minVal) {
		return false
	}
	if sup.hasMax && (!sub.hasMax || sub.maxVal > sup.maxVal) {
		return false
	}
	return true
}

func collectUpperRels(st *blockState, v ssa.Value) map[relKey]int64 {
	out := make(map[relKey]int64)
	src := relKey{val: v, kind: relVal}
	for e, w := range st.rels.edges {
		if e.lhs == src {
			out[e.rhs] = w
		}
	}
	if c, ok := constInt64(v); ok && c == 0 {
		collectZeroUpperRels(st, out)
	}
	return out
}

func collectZeroUpperRels(st *blockState, out map[relKey]int64) {
	addNonNegUpperRels(st.scalars, relVal, out)
	addNonNegUpperRels(st.sliceLens, relLen, out)
}

func addNonNegUpperRels(m map[ssa.Value]intDomain, kind relKeyKind, out map[relKey]int64) {
	for val, d := range m {
		if !d.hasMin || d.minVal < 0 {
			continue
		}
		if d.minVal >= 1 {
			out[relKey{val: val, kind: kind}] = -1
		} else {
			out[relKey{val: val, kind: kind}] = 0
		}
	}
}

func intersectUpperRels(a, b map[relKey]int64) map[relKey]int64 {
	if len(a) == 0 || len(b) == 0 {
		return nil
	}
	out := make(map[relKey]int64)
	for k, va := range a {
		if vb, ok := b[k]; ok {
			out[k] = max(va, vb)
		}
	}
	return out
}

// transferPhiInduction recognizes standard monotone loop induction variables:
// i = phi(init, i + step) with step >= 0 => i >= init
// i = phi(init, i - step) with step >= 0 => i <= init
func (st *blockState) transferPhiInduction(phi *ssa.Phi, b *ssa.BasicBlock) {
	initVal, backVal, ok := splitLoopPhiEdges(phi, b)
	if !ok {
		return
	}
	op, step, okStep := matchInductionStep(phi, backVal)
	if !okStep {
		return
	}
	stepDom := st.scalarDomain(step)
	if !stepDom.hasMin || stepDom.minVal < 0 {
		return
	}
	st.applyInductionDirection(phi, initVal, op)
}

func splitLoopPhiEdges(phi *ssa.Phi, b *ssa.BasicBlock) (initVal, backVal ssa.Value, ok bool) {
	if len(phi.Edges) != 2 || len(b.Preds) != 2 {
		return nil, nil, false
	}
	if b.Dominates(b.Preds[0]) && !b.Dominates(b.Preds[1]) {
		return phi.Edges[1], phi.Edges[0], true
	}
	if b.Dominates(b.Preds[1]) {
		return phi.Edges[0], phi.Edges[1], true
	}
	return nil, nil, false
}

func matchInductionStep(phi *ssa.Phi, backVal ssa.Value) (token.Token, ssa.Value, bool) {
	bin, ok := backVal.(*ssa.BinOp)
	if !ok {
		return token.ILLEGAL, nil, false
	}
	if bin.Op == token.ADD && bin.X == phi {
		return token.ADD, bin.Y, true
	}
	if bin.Op == token.ADD && bin.Y == phi {
		return token.ADD, bin.X, true
	}
	if bin.Op == token.SUB && bin.X == phi {
		return token.SUB, bin.Y, true
	}
	return token.ILLEGAL, nil, false
}

func (st *blockState) applyInductionDirection(phi *ssa.Phi, initVal ssa.Value, op token.Token) {
	initDom := st.scalarDomain(initVal)
	if op == token.ADD {
		if initDom.hasMin {
			st.scalars[phi] = st.scalarDomain(phi).meet(domainGe(initDom.minVal))
		}
		st.rels.addDiff(relKey{val: initVal, kind: relVal}, relKey{val: phi, kind: relVal}, 0)
		return
	}
	if initDom.hasMax {
		st.scalars[phi] = st.scalarDomain(phi).meet(domainLe(initDom.maxVal))
	}
	st.rels.addDiff(relKey{val: phi, kind: relVal}, relKey{val: initVal, kind: relVal}, 0)
}
