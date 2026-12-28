package audit

import (
	"go/token"
	"go/types"
	"strings"
	"unicode"

	"golang.org/x/tools/go/ssa"
)

// structInvariant records sound package-scoped invariants on unexported fields
// of a named struct type T that hold inside T's defining package.
type structInvariant struct {
	fields        map[string]fieldSummary
	alwaysScalars map[string]intDomain
}

type structEvidence struct {
	constructions map[string][]map[string]fieldSummary
	invalidated   map[string]map[string]bool
	scalarWrites  map[string]map[string]intDomain
	scalarBad     map[string]map[string]bool
	unsafeTypes   map[string]bool
}

func buildStructInvariants(db *summaryDB, allFuncs []*ssa.Function) map[string]*structInvariant {
	ev := &structEvidence{
		constructions: make(map[string][]map[string]fieldSummary),
		invalidated:   make(map[string]map[string]bool),
		scalarWrites:  make(map[string]map[string]intDomain),
		scalarBad:     make(map[string]map[string]bool),
		unsafeTypes:   make(map[string]bool),
	}
	for _, fn := range allFuncs {
		if !funcHasStructEvidence(fn) {
			continue
		}
		env := analyzeFunction(fn, db, nil, nil)
		collectFuncStructEvidence(fn, env, ev)
	}
	out := make(map[string]*structInvariant)
	finalizeNonZeroInvariants(ev, out)
	finalizeAlwaysScalars(ev, out)
	return out
}

func finalizeNonZeroInvariants(ev *structEvidence, out map[string]*structInvariant) {
	for typeKey, samples := range ev.constructions {
		if len(samples) == 0 || ev.unsafeTypes[typeKey] {
			continue
		}
		joined := joinConstructionSamples(samples)
		filtered := filterValidUnexportedFields(joined, ev.invalidated[typeKey])
		if len(filtered) > 0 {
			out[typeKey] = &structInvariant{fields: filtered}
		}
	}
}

func joinConstructionSamples(samples []map[string]fieldSummary) map[string]fieldSummary {
	joined := samples[0]
	for _, s := range samples[1:] {
		joined = joinFieldSummaryMap(joined, s)
	}
	return joined
}

func filterValidUnexportedFields(joined map[string]fieldSummary, invFields map[string]bool) map[string]fieldSummary {
	filtered := make(map[string]fieldSummary)
	for fname, fs := range joined {
		if !isUnexportedFieldPath(fname) {
			continue
		}
		if invFields != nil && isPathInvalidated(fname, invFields) {
			continue
		}
		filtered[fname] = fs
	}
	return filtered
}

func finalizeAlwaysScalars(ev *structEvidence, out map[string]*structInvariant) {
	for typeKey, writes := range ev.scalarWrites {
		if ev.unsafeTypes[typeKey] {
			continue
		}
		always := collectAlwaysScalarMap(writes, ev.scalarBad[typeKey])
		if len(always) == 0 {
			continue
		}
		if out[typeKey] == nil {
			out[typeKey] = &structInvariant{}
		}
		out[typeKey].alwaysScalars = always
	}
}

func collectAlwaysScalarMap(writes map[string]intDomain, bad map[string]bool) map[string]intDomain {
	always := make(map[string]intDomain)
	for fname, dom := range writes {
		if bad != nil && bad[fname] {
			continue
		}
		// Zero-value struct has field == 0; join with 0 so the invariant holds unconditionally.
		joined := dom.join(domainConst(0))
		if joined.hasMin || joined.hasMax {
			always[fname] = joined
		}
	}
	return always
}

func (db *summaryDB) lookupAlwaysFieldScalar(t types.Type, fname string) (intDomain, bool) {
	if db == nil || !isUnexportedFieldPath(fname) {
		return domainTop(), false
	}
	typeKey, _ := namedStructTypeKey(t)
	if typeKey == "" {
		return domainTop(), false
	}
	inv := db.structInvs[typeKey]
	if inv == nil {
		return domainTop(), false
	}
	d, ok := inv.alwaysScalars[fname]
	return d, ok
}

func funcHasStructEvidence(fn *ssa.Function) bool {
	if len(fn.Blocks) == 0 || fn.Pkg == nil || fn.Pkg.Pkg == nil {
		return false
	}
	fnPkg := fn.Pkg.Pkg.Path()
	if funcReturnsOwnStruct(fn, fnPkg) {
		return true
	}
	for _, b := range fn.Blocks {
		if blockHasStructEvidence(b, fnPkg) {
			return true
		}
	}
	return false
}

func funcReturnsOwnStruct(fn *ssa.Function, fnPkg string) bool {
	res := fn.Signature.Results()
	if res == nil {
		return false
	}
	for v := range res.Variables() {
		if _, defPkg := namedStructTypeKey(v.Type()); defPkg == fnPkg {
			return true
		}
	}
	return false
}

func blockHasStructEvidence(b *ssa.BasicBlock, fnPkg string) bool {
	for _, inst := range b.Instrs {
		if instrHasStructEvidence(inst, fnPkg) {
			return true
		}
	}
	return false
}

func instrHasStructEvidence(inst ssa.Instruction, fnPkg string) bool {
	switch x := inst.(type) {
	case *ssa.Store:
		return storeTouchesOwnStruct(x, fnPkg)
	case *ssa.FieldAddr:
		_, defPkg := namedStructTypeKey(x.X.Type())
		return defPkg == fnPkg
	case *ssa.Convert:
		_, defPkg := namedStructTypeKey(x.Type())
		_, srcPkg := namedStructTypeKey(x.X.Type())
		return defPkg == fnPkg || srcPkg == fnPkg
	default:
		return false
	}
}

func storeTouchesOwnStruct(x *ssa.Store, fnPkg string) bool {
	fa, ok := x.Addr.(*ssa.FieldAddr)
	if !ok {
		return false
	}
	if _, defPkg := namedStructTypeKey(fa.X.Type()); defPkg == fnPkg {
		return true
	}
	base, _ := resolveFieldAddrPath(fa)
	_, defPkg := namedStructTypeKey(base.Type())
	return defPkg == fnPkg
}

func collectFuncStructEvidence(fn *ssa.Function, env *funcEnv, ev *structEvidence) {
	fnPkg := fn.Pkg.Pkg.Path()
	errIdx, okIdx := findErrAndBoolReturnIdx(fn.Signature.Results())
	for _, b := range fn.Blocks {
		inSt := env.blockIn[b]
		if inSt == nil || inSt.unreachable {
			continue
		}
		collectBlockStructEvidence(b, inSt.clone(), fnPkg, ev)
	}
	retCfg := structReturnCfg{fnPkg: fnPkg, errIdx: errIdx, okIdx: okIdx}
	for _, sample := range collectFuncReturnSamples(fn, env) {
		recordStructReturnConstructions(sample, retCfg, ev.constructions)
	}
}

func collectBlockStructEvidence(b *ssa.BasicBlock, st *blockState, fnPkg string, ev *structEvidence) {
	for _, inst := range b.Instrs {
		switch x := inst.(type) {
		case *ssa.Store:
			recordStructStoreInvalidation(x, st, fnPkg, ev.invalidated)
			recordDirectScalarFieldWrite(x, st, fnPkg, ev)
		case *ssa.FieldAddr:
			checkFieldAddrEscape(x, fnPkg, ev)
		case *ssa.Convert:
			recordUnsafeStructConvert(x, fnPkg, ev)
		default:
		}
		st.transferInstr(inst, b)
	}
}

func recordUnsafeStructConvert(x *ssa.Convert, fnPkg string, ev *structEvidence) {
	if isUnsafePtrType(x.X.Type()) {
		if typeKey, defPkg := namedStructTypeKey(x.Type()); typeKey != "" && defPkg == fnPkg {
			ev.unsafeTypes[typeKey] = true
		}
	}
	if isUnsafePtrType(x.Type()) {
		if typeKey, defPkg := namedStructTypeKey(x.X.Type()); typeKey != "" && defPkg == fnPkg {
			ev.unsafeTypes[typeKey] = true
		}
	}
}

func isUnsafePtrType(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.UnsafePointer
}

func recordDirectScalarFieldWrite(x *ssa.Store, st *blockState, fnPkg string, ev *structEvidence) {
	typeKey, fname, ok := ownUnexportedIntField(x, fnPkg)
	if !ok {
		return
	}
	d := st.scalarDomain(x.Val)
	if !d.hasMin && !d.hasMax {
		markInvalidated(ev.scalarBad, typeKey, fname)
		return
	}
	mergeScalarWrite(ev.scalarWrites, typeKey, fname, d)
}

func ownUnexportedIntField(x *ssa.Store, fnPkg string) (typeKey, fname string, ok bool) {
	fa, okF := x.Addr.(*ssa.FieldAddr)
	if !okF || !isIntType(x.Val.Type()) {
		return "", "", false
	}
	fname = structFieldName(fa.X.Type(), fa.Field)
	if !isUnexportedFieldPath(fname) {
		return "", "", false
	}
	typeKey, defPkg := namedStructTypeKey(fa.X.Type())
	if typeKey == "" || defPkg != fnPkg {
		return "", "", false
	}
	return typeKey, fname, true
}

func mergeScalarWrite(writes map[string]map[string]intDomain, typeKey, fname string, d intDomain) {
	if writes[typeKey] == nil {
		writes[typeKey] = make(map[string]intDomain)
	}
	if prev, exists := writes[typeKey][fname]; exists {
		writes[typeKey][fname] = prev.join(d)
	} else {
		writes[typeKey][fname] = d
	}
}

func checkFieldAddrEscape(fa *ssa.FieldAddr, fnPkg string, ev *structEvidence) {
	fname := structFieldName(fa.X.Type(), fa.Field)
	if !isUnexportedFieldPath(fname) {
		return
	}
	typeKey, defPkg := namedStructTypeKey(fa.X.Type())
	if typeKey == "" || defPkg != fnPkg {
		return
	}
	refs := fa.Referrers()
	if refs == nil {
		return
	}
	for _, ref := range *refs {
		if !isSafeFieldAddrUse(ref, fa) {
			markInvalidated(ev.scalarBad, typeKey, fname)
			return
		}
	}
}

func isSafeFieldAddrUse(ref ssa.Instruction, fa *ssa.FieldAddr) bool {
	switch r := ref.(type) {
	case *ssa.UnOp:
		return r.Op == token.MUL
	case *ssa.Store:
		return r.Addr == fa
	case *ssa.FieldAddr:
		return r.X == fa
	case *ssa.DebugRef:
		return true
	default:
		return false
	}
}

func recordStructStoreInvalidation(x *ssa.Store, st *blockState, fnPkg string, invalidated map[string]map[string]bool) {
	typeKey, path, ok := postConstructStoreTarget(x, fnPkg)
	if !ok {
		return
	}
	if storeValInvalidatesField(x.Val, st) {
		markInvalidated(invalidated, typeKey, path)
	}
}

func postConstructStoreTarget(x *ssa.Store, fnPkg string) (typeKey, path string, ok bool) {
	fa, okF := x.Addr.(*ssa.FieldAddr)
	if !okF {
		return "", "", false
	}
	base, path := resolveFieldAddrPath(fa)
	if path == "" || !isUnexportedFieldPath(path) {
		return "", "", false
	}
	if _, isLocalAlloc := base.(*ssa.Alloc); isLocalAlloc {
		return "", "", false
	}
	typeKey, defPkg := namedStructTypeKey(base.Type())
	if typeKey == "" || defPkg != fnPkg {
		return "", "", false
	}
	return typeKey, path, true
}

func storeValInvalidatesField(val ssa.Value, st *blockState) bool {
	if !st.isNonNil(val) && isNilableType(val.Type()) {
		return true
	}
	if isIntType(val.Type()) {
		d := st.scalarDomain(val)
		if !d.hasMin || d.minVal < 0 {
			return true
		}
	}
	if isSliceOrString(val.Type()) {
		d := st.sliceLenDomain(val)
		if !d.hasMin || d.minVal <= 0 {
			return true
		}
	}
	return false
}

func markInvalidated(m map[string]map[string]bool, typeKey, path string) {
	if m[typeKey] == nil {
		m[typeKey] = make(map[string]bool)
	}
	m[typeKey][path] = true
}

type structReturnCfg struct {
	fnPkg  string
	errIdx int
	okIdx  int
}

func recordStructReturnConstructions(
	sample *returnSample,
	cfg structReturnCfg,
	constructions map[string][]map[string]fieldSummary,
) {
	if isErrorOrFalseReturn(sample.results, cfg.errIdx, cfg.okIdx) {
		return
	}
	for _, res := range sample.results {
		typeKey, defPkg := namedStructTypeKey(res.Type())
		if typeKey == "" || defPkg != cfg.fnPkg || isZeroStructValue(res) || !isStructConstructionVal(res) {
			continue
		}
		if fm := collectValueFields(sample.st, res); len(fm) > 0 {
			constructions[typeKey] = append(constructions[typeKey], fm)
		}
	}
}

func isErrorOrFalseReturn(results []ssa.Value, errIdx, okIdx int) bool {
	if errIdx >= 0 && errIdx < len(results) && !isNilConst(results[errIdx]) {
		return true
	}
	return okIdx >= 0 && okIdx < len(results) && isFalseConst(results[okIdx])
}

func isStructConstructionVal(v ssa.Value) bool {
	switch x := v.(type) {
	case *ssa.Alloc:
		return true
	case *ssa.UnOp:
		return x.Op == token.MUL && isStructSourceAddr(x.X)
	default:
		return false
	}
}

func isStructSourceAddr(addr ssa.Value) bool {
	switch addr.(type) {
	case *ssa.Alloc, *ssa.Global, *ssa.IndexAddr:
		return true
	default:
		return false
	}
}

func isZeroStructValue(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value == nil
}

func namedStructTypeKey(t types.Type) (typeKey, pkgPath string) {
	if t == nil {
		return "", ""
	}
	if ptr, ok := t.(*types.Pointer); ok {
		t = ptr.Elem()
	}
	named, ok := t.(*types.Named)
	if !ok || named.Obj() == nil || named.Obj().Pkg() == nil {
		return "", ""
	}
	if _, isSt := named.Underlying().(*types.Struct); !isSt {
		return "", ""
	}
	pkgPath = named.Obj().Pkg().Path()
	return pkgPath + "." + named.Obj().Name(), pkgPath
}

func isUnexportedFieldPath(path string) bool {
	if path == "" || path == "$slot" {
		return false
	}
	first, _, _ := strings.Cut(path, ".")
	if first == "" {
		return false
	}
	r := rune(first[0])
	return unicode.IsLower(r) || r == '_'
}

func isPathInvalidated(path string, inv map[string]bool) bool {
	if inv[path] {
		return true
	}
	for bad := range inv {
		if strings.HasPrefix(path, bad+".") {
			return true
		}
	}
	return false
}

func isNilableType(t types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Interface, *types.Signature, *types.Map, *types.Chan, *types.Slice:
		return true
	default:
		return false
	}
}

func (st *blockState) markStructNonZero(base ssa.Value) {
	if !st.canMarkStructNonZero(base) {
		return
	}
	st.nonZeroStructs[base] = true
	if held, ok := st.allocSlotVal[base]; ok && held != nil && held != base {
		st.markStructNonZero(held)
	}
	st.applyStructInvariantFields(base)
}

func (st *blockState) canMarkStructNonZero(base ssa.Value) bool {
	return st != nil && base != nil && st.env != nil && st.env.summaries != nil && !st.nonZeroStructs[base]
}

func (st *blockState) applyStructInvariantFields(base ssa.Value) {
	typeKey, _ := namedStructTypeKey(base.Type())
	if typeKey == "" {
		return
	}
	inv := st.env.summaries.structInvs[typeKey]
	if inv == nil {
		return
	}
	for fname, fs := range inv.fields {
		applyFieldSummaryToState(base, fname, fs, st)
	}
}
