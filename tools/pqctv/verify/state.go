package verify

import (
	"errors"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

type ssaAnalyzer struct {
	tgt           ArchTarget
	sizes         types.Sizes
	wrapAllowed   map[string]bool
	tainted       map[ssa.Value]bool
	ptrObjSize    map[ssa.Value]int64
	ptrAlign      map[ssa.Value]int64
	ptrOffset     map[ssa.Value]int64
	ptrRoots      map[ssa.Value][]ssa.Value
	intervals     map[ssa.Value]bigInterval
	manifestSpecs map[string]KernelSpec
	sawUnsafe     bool
}

// VerifySSAFunction checks a single emitted Go SSA function with fail-closed instruction allowlisting.
func VerifySSAFunction(fn *ssa.Function, ks KernelSpec, tgt ArchTarget) error {
	return verifySSAWithManifest(fn, ks, tgt, nil)
}

func verifySSAWithManifest(fn *ssa.Function, ks KernelSpec, tgt ArchTarget, manifestSpecs map[string]KernelSpec) error {
	a, err := newSSAAnalyzer(fn, ks, tgt, manifestSpecs)
	if err != nil {
		return err
	}
	a.propagateTaintFixedPoint(fn)
	if err := a.verifyBlocks(fn); err != nil {
		return err
	}
	if ks.TierBUnsafe && !tgt.BigEndian && tgt.Tags == "" && !a.sawUnsafe {
		return fmt.Errorf("tier_b_unsafe kernel %s did not exercise unsafe.Add on %s", ks.Name, tgt.GOARCH)
	}
	return nil
}

func newSSAAnalyzer(fn *ssa.Function, ks KernelSpec, tgt ArchTarget, manifestSpecs map[string]KernelSpec) (*ssaAnalyzer, error) {
	sizes := types.SizesFor("gc", tgt.GOARCH)
	if sizes == nil {
		return nil, fmt.Errorf("unsupported GOARCH %q", tgt.GOARCH)
	}
	secretSet, err := classifyParams(fn, ks)
	if err != nil {
		return nil, err
	}
	wrapAllowed := make(map[string]bool, len(ks.WrapAllowedOps))
	for _, w := range ks.WrapAllowedOps {
		wrapAllowed[w] = true
	}
	a := &ssaAnalyzer{
		tgt:           tgt,
		sizes:         sizes,
		wrapAllowed:   wrapAllowed,
		tainted:       make(map[ssa.Value]bool),
		ptrObjSize:    make(map[ssa.Value]int64),
		ptrAlign:      make(map[ssa.Value]int64),
		ptrOffset:     make(map[ssa.Value]int64),
		ptrRoots:      make(map[ssa.Value][]ssa.Value),
		intervals:     make(map[ssa.Value]bigInterval),
		manifestSpecs: manifestSpecs,
	}
	if err := a.seedParams(fn, ks, secretSet); err != nil {
		return nil, err
	}
	return a, checkDisjointParamNames(fn, ks.DisjointPtrs)
}

func (a *ssaAnalyzer) seedParams(fn *ssa.Function, ks KernelSpec, secretSet map[string]bool) error {
	precondMap, err := validateAndParseAllPreconds(fn, ks, a.tgt.WordBits)
	if err != nil {
		return err
	}
	for _, p := range fn.Params {
		if isPlatformInt(p.Type()) {
			return fmt.Errorf("width portability violation: platform-width parameter %q (%s) in %s", p.Name(), p.Type(), ks.Name)
		}
		if secretSet[p.Name()] {
			a.tainted[p] = true
		}
		if elemBytes, count, align, ok := a.fixedArrayPtrInfo(p.Type()); ok {
			a.ptrObjSize[p] = elemBytes * count
			a.ptrAlign[p] = align
			a.ptrOffset[p] = 0
			a.ptrRoots[p] = []ssa.Value{p}
		}
		a.intervals[p] = precondMap[p]
	}
	return nil
}

func classifyParams(fn *ssa.Function, ks KernelSpec) (map[string]bool, error) {
	paramSet := make(map[string]bool, len(fn.Params))
	for _, p := range fn.Params {
		paramSet[p.Name()] = true
	}
	secretSet, err := buildParamSubset(paramSubsetReq{kName: ks.Name, role: "secret_arg", names: ks.SecretArgs, valid: paramSet})
	if err != nil {
		return nil, err
	}
	publicSet, err := buildParamSubset(paramSubsetReq{kName: ks.Name, role: "public_arg", names: ks.PublicArgs, valid: paramSet, conflict: secretSet})
	if err != nil {
		return nil, err
	}
	for _, p := range fn.Params {
		if !secretSet[p.Name()] && !publicSet[p.Name()] {
			return nil, fmt.Errorf("unclassified parameter %q in %s", p.Name(), ks.Name)
		}
	}
	return secretSet, nil
}

type paramSubsetReq struct {
	kName    string
	role     string
	names    []string
	valid    map[string]bool
	conflict map[string]bool
}

func buildParamSubset(req paramSubsetReq) (map[string]bool, error) {
	out := make(map[string]bool, len(req.names))
	for _, name := range req.names {
		if !req.valid[name] || req.conflict[name] {
			return nil, fmt.Errorf("invalid or conflicting %s %q in %s", req.role, name, req.kName)
		}
		out[name] = true
	}
	return out, nil
}

func checkDisjointParamNames(fn *ssa.Function, pairs [][2]string) error {
	params := make(map[string]*ssa.Parameter, len(fn.Params))
	for _, p := range fn.Params {
		params[p.Name()] = p
	}
	for _, pair := range pairs {
		p0, ok0 := params[pair[0]]
		p1, ok1 := params[pair[1]]
		if !ok0 || !ok1 || pair[0] == pair[1] {
			return fmt.Errorf("invalid disjoint_ptrs pair (%q, %q)", pair[0], pair[1])
		}
		if _, isPtr0 := p0.Type().Underlying().(*types.Pointer); !isPtr0 {
			return fmt.Errorf("disjoint_ptrs %q is not a pointer", pair[0])
		}
		if _, isPtr1 := p1.Type().Underlying().(*types.Pointer); !isPtr1 {
			return fmt.Errorf("disjoint_ptrs %q is not a pointer", pair[1])
		}
	}
	return nil
}

func (a *ssaAnalyzer) markTaint(v ssa.Value) bool {
	if v == nil || a.tainted[v] {
		return false
	}
	a.tainted[v] = true
	return true
}

func (a *ssaAnalyzer) addRoots(dst, src ssa.Value) bool {
	srcRoots := a.ptrRoots[src]
	if len(srcRoots) == 0 {
		srcRoots = []ssa.Value{src}
	}
	changed := false
	for _, r := range srcRoots {
		if !slices.Contains(a.ptrRoots[dst], r) {
			a.ptrRoots[dst] = append(a.ptrRoots[dst], r)
			changed = true
		}
	}
	return changed
}

func (a *ssaAnalyzer) propagateTaintFixedPoint(fn *ssa.Function) {
	for changed := true; changed; {
		changed = false
		for _, blk := range fn.Blocks {
			if a.propagateBlockTaint(blk) {
				changed = true
			}
		}
	}
}

func (a *ssaAnalyzer) propagateBlockTaint(blk *ssa.BasicBlock) bool {
	changed := false
	for _, instr := range blk.Instrs {
		if a.propagateInstrTaint(instr) {
			changed = true
		}
	}
	return changed
}

func (a *ssaAnalyzer) propagateInstrTaint(instr ssa.Instruction) bool {
	if handled, changed := a.propagatePtrLinkTaint(instr); handled {
		return changed
	}
	return a.propagateDataTaint(instr)
}

func (a *ssaAnalyzer) propagatePtrLinkTaint(instr ssa.Instruction) (bool, bool) {
	var dst, src ssa.Value
	switch ins := instr.(type) {
	case *ssa.IndexAddr:
		dst, src = ins, ins.X
	case *ssa.FieldAddr:
		dst, src = ins, ins.X
	case *ssa.Convert:
		dst, src = ins, ins.X
	default:
		return false, false
	}
	rChanged := a.addRoots(dst, src)
	tChanged := a.tainted[src] && a.markTaint(dst)
	return true, rChanged || tChanged
}

func (a *ssaAnalyzer) propagateDataTaint(instr ssa.Instruction) bool {
	if handled, changed := a.propagateExprTaint(instr); handled {
		return changed
	}
	return a.propagateEffectTaint(instr)
}

func (a *ssaAnalyzer) propagateExprTaint(instr ssa.Instruction) (bool, bool) {
	if handled, changed := a.propagateUnaryOrAccessTaint(instr); handled {
		return true, changed
	}
	switch ins := instr.(type) {
	case *ssa.BinOp:
		return true, (a.tainted[ins.X] || a.tainted[ins.Y]) && a.markTaint(ins)
	case *ssa.Index:
		return true, (a.tainted[ins.X] || a.tainted[ins.Index]) && a.markTaint(ins)
	default:
		return false, false
	}
}

func (a *ssaAnalyzer) propagateUnaryOrAccessTaint(instr ssa.Instruction) (bool, bool) {
	switch ins := instr.(type) {
	case *ssa.UnOp:
		return true, a.tainted[ins.X] && a.markTaint(ins)
	case *ssa.Field:
		return true, a.tainted[ins.X] && a.markTaint(ins)
	case *ssa.Extract:
		return true, a.tainted[ins.Tuple] && a.markTaint(ins)
	default:
		return false, false
	}
}

func (a *ssaAnalyzer) propagateEffectTaint(instr ssa.Instruction) bool {
	switch ins := instr.(type) {
	case *ssa.Store:
		return a.propagateStoreTaint(ins)
	case *ssa.Phi:
		return a.propagatePhiTaint(ins)
	case *ssa.Call:
		return a.propagateCallTaint(ins)
	default:
		return false
	}
}

func (a *ssaAnalyzer) propagateStoreTaint(ins *ssa.Store) bool {
	if !a.tainted[ins.Val] {
		return false
	}
	changed := a.markTaint(ins.Addr)
	for _, root := range a.ptrRoots[ins.Addr] {
		if a.markTaint(root) {
			changed = true
		}
	}
	return changed
}

func (a *ssaAnalyzer) propagatePhiTaint(ins *ssa.Phi) bool {
	changed := false
	for _, edge := range ins.Edges {
		if a.addRoots(ins, edge) {
			changed = true
		}
		if a.tainted[edge] && a.markTaint(ins) {
			changed = true
		}
	}
	return changed
}

func (a *ssaAnalyzer) propagateCallTaint(ins *ssa.Call) bool {
	if b, ok := ins.Call.Value.(*ssa.Builtin); ok && b.Name() == "Add" && len(ins.Call.Args) == 2 {
		c1 := a.addRoots(ins, ins.Call.Args[0])
		c2 := a.tainted[ins.Call.Args[0]] && a.markTaint(ins)
		return c1 || c2
	}
	if !a.anyArgTainted(ins.Call.Args) {
		return false
	}
	changed := a.markTaint(ins)
	return a.markPtrArgsTainted(ins.Call.Args) || changed
}

func (a *ssaAnalyzer) anyArgTainted(args []ssa.Value) bool {
	for _, arg := range args {
		if a.tainted[arg] {
			return true
		}
	}
	return false
}

func (a *ssaAnalyzer) markPtrArgsTainted(args []ssa.Value) bool {
	changed := false
	for _, arg := range args {
		if _, isPtr := arg.Type().Underlying().(*types.Pointer); isPtr && a.markTaint(arg) {
			changed = true
		}
	}
	return changed
}

func (a *ssaAnalyzer) verifyBlocks(fn *ssa.Function) error {
	for _, blk := range fn.Blocks {
		for _, instr := range blk.Instrs {
			if err := a.verifyInstr(instr); err != nil {
				return err
			}
		}
	}
	return nil
}

// verifyInstr enforces an explicit fail-closed allowlist of permitted SSA instructions.
func (a *ssaAnalyzer) verifyInstr(instr ssa.Instruction) error {
	if handled, err := a.verifyMemAndCtrlInstr(instr); handled {
		return err
	}
	return a.verifyOpAndCallInstr(instr)
}

func (a *ssaAnalyzer) verifyMemAndCtrlInstr(instr ssa.Instruction) (bool, error) {
	switch ins := instr.(type) {
	case *ssa.If:
		if a.tainted[ins.Cond] {
			return true, errors.New("2-hypersafety violation: secret-dependent conditional branch")
		}
		return true, nil
	case *ssa.Alloc:
		a.trackAlloc(ins)
		return true, nil
	case *ssa.IndexAddr:
		return true, a.verifyIndexAddr(ins)
	case *ssa.Index:
		if a.tainted[ins.Index] {
			return true, errors.New("2-hypersafety violation: secret-dependent array index")
		}
		return true, nil
	case *ssa.Store:
		return true, a.checkPtrAccess(ins.Addr, ins.Val.Type())
	case *ssa.Return, *ssa.Jump, *ssa.Phi, *ssa.FieldAddr, *ssa.Field, *ssa.Extract, *ssa.DebugRef:
		return true, nil
	default:
		return false, nil
	}
}

func (a *ssaAnalyzer) verifyOpAndCallInstr(instr ssa.Instruction) error {
	switch ins := instr.(type) {
	case *ssa.UnOp:
		return a.verifyUnOp(ins)
	case *ssa.Convert:
		return a.verifyConvert(ins)
	case *ssa.BinOp:
		return a.verifyBinOp(ins)
	case *ssa.Call:
		return a.verifyCall(ins)
	default:
		return fmt.Errorf("unsupported SSA instruction %T forbidden inside verified kernel", instr)
	}
}

func (a *ssaAnalyzer) trackAlloc(ins *ssa.Alloc) {
	if elemBytes, count, align, ok := a.fixedArrayPtrInfo(ins.Type()); ok {
		a.ptrObjSize[ins] = elemBytes * count
		a.ptrAlign[ins] = align
		a.ptrOffset[ins] = 0
		a.ptrRoots[ins] = []ssa.Value{ins}
		return
	}
	if pt, ok := ins.Type().Underlying().(*types.Pointer); ok {
		sz := a.sizes.Sizeof(pt.Elem())
		al := a.sizes.Alignof(pt.Elem())
		if sz > 0 {
			a.ptrObjSize[ins] = sz
			a.ptrAlign[ins] = al
			a.ptrOffset[ins] = 0
			a.ptrRoots[ins] = []ssa.Value{ins}
		}
	}
}

func (a *ssaAnalyzer) verifyIndexAddr(ins *ssa.IndexAddr) error {
	if a.tainted[ins.Index] {
		return errors.New("2-hypersafety violation: secret-dependent memory index")
	}
	sz, tracked := a.ptrObjSize[ins.X]
	if !tracked {
		return fmt.Errorf("memory safety violation: IndexAddr on untracked pointer %s", ins.X.Name())
	}
	arr, ok := derefArray(ins.X.Type())
	if !ok {
		return errors.New("IndexAddr on non-fixed-array type")
	}
	c, ok := constInt64(ins.Index)
	if !ok || c < 0 || c >= arr.Len() {
		return fmt.Errorf("memory bounds violation: non-constant or OOB index on [%d]", arr.Len())
	}
	elemSize := a.sizes.Sizeof(arr.Elem())
	align := a.sizes.Alignof(arr.Elem())
	newOff := a.ptrOffset[ins.X] + c*elemSize
	if newOff < 0 || newOff+elemSize > sz {
		return fmt.Errorf("memory bounds violation: nested offset %d exceeds object size %d", newOff, sz)
	}
	a.ptrObjSize[ins] = sz
	a.ptrAlign[ins] = align
	a.ptrOffset[ins] = newOff
	return nil
}

func (a *ssaAnalyzer) verifyUnOp(ins *ssa.UnOp) error {
	if isPlatformInt(ins.Type()) {
		return fmt.Errorf("width portability violation: unary op in platform-width %s", ins.Type())
	}
	if ins.Op == token.MUL {
		if err := a.checkPtrAccess(ins.X, ins.Type()); err != nil {
			return err
		}
		a.intervals[ins] = typeDefaultBigInterval(ins.Type(), a.tgt.WordBits)
		return nil
	}
	if ins.Op == token.SUB {
		iv, err := evalUnaryNegInterval(ins, a.intervals, a.wrapAllowed, a.tgt.WordBits)
		if err != nil {
			return err
		}
		a.intervals[ins] = iv
	}
	return nil
}

func (a *ssaAnalyzer) verifyConvert(ins *ssa.Convert) error {
	if isPlatformInt(ins.Type()) && a.tainted[ins.X] {
		return fmt.Errorf("width portability violation: secret cast to platform-width %s on %d-bit target", ins.Type(), a.tgt.WordBits)
	}
	if sz, ok := a.ptrObjSize[ins.X]; ok {
		a.ptrObjSize[ins] = sz
		a.ptrAlign[ins] = a.ptrAlign[ins.X]
		a.ptrOffset[ins] = a.ptrOffset[ins.X]
		if pt, isPtr := ins.Type().Underlying().(*types.Pointer); isPtr {
			wantAlign := a.sizes.Alignof(pt.Elem())
			if wantAlign > 1 && (a.ptrAlign[ins]%wantAlign != 0 || a.ptrOffset[ins]%wantAlign != 0) {
				return fmt.Errorf("alignment violation: offset %d base align %d incompatible with alignof(%s)=%d",
					a.ptrOffset[ins], a.ptrAlign[ins], pt.Elem(), wantAlign)
			}
		}
	}
	a.intervals[ins] = convertBigInterval(ins.X, ins.Type(), a.intervals, a.tgt.WordBits)
	return nil
}

func (a *ssaAnalyzer) verifyBinOp(ins *ssa.BinOp) error {
	if err := a.checkBinOpTaintAndWidth(ins); err != nil {
		return err
	}
	iv, err := evalBinOpBigInterval(ins, a.intervals, a.wrapAllowed, a.tgt.WordBits)
	if err != nil {
		return err
	}
	a.intervals[ins] = iv
	return nil
}

func (a *ssaAnalyzer) checkBinOpTaintAndWidth(ins *ssa.BinOp) error {
	if err := a.checkSecretDivOrShift(ins); err != nil {
		return err
	}
	if isPlatformInt(ins.Type()) && a.tainted[ins] {
		return fmt.Errorf("width portability violation: secret arithmetic in platform-width %s", ins.Type())
	}
	return nil
}

func (a *ssaAnalyzer) checkSecretDivOrShift(ins *ssa.BinOp) error {
	isDiv := ins.Op == token.QUO || ins.Op == token.REM
	if isDiv && (a.tainted[ins.X] || a.tainted[ins.Y]) {
		return fmt.Errorf("2-hypersafety violation: secret operand in %s", ins.Op)
	}
	isShift := ins.Op == token.SHL || ins.Op == token.SHR
	if isShift && a.tainted[ins.Y] {
		return errors.New("2-hypersafety violation: secret-dependent shift count")
	}
	return nil
}

func (a *ssaAnalyzer) verifyCall(ins *ssa.Call) error {
	if b, ok := ins.Call.Value.(*ssa.Builtin); ok {
		return a.verifyBuiltinCall(ins, b)
	}
	fn, ok := ins.Call.Value.(*ssa.Function)
	if !ok {
		return errors.New("indirect/interface call forbidden inside verified kernel")
	}
	if fn.Pkg != nil && fn.Pkg.Pkg != nil && fn.Pkg.Pkg.Path() == "math/bits" {
		return a.verifyMathBitsCall(ins, fn.Name())
	}
	return a.verifyDelegateCall(ins, fn)
}

func (a *ssaAnalyzer) verifyDelegateCall(ins *ssa.Call, callee *ssa.Function) error {
	if callee.Pkg != ins.Parent().Pkg || a.manifestSpecs == nil {
		return fmt.Errorf("unverified callee %s forbidden inside verified kernel", callee.String())
	}
	spec, ok := a.manifestSpecs[callee.Pkg.Pkg.Path()+"."+callee.Name()]
	if !ok {
		return fmt.Errorf("callee %s is not a verified manifest kernel", callee.String())
	}
	if len(ins.Call.Args) != len(callee.Params) {
		return fmt.Errorf("delegate call %s arg count mismatch", callee.Name())
	}
	pubSet := make(map[string]bool, len(spec.PublicArgs))
	for _, p := range spec.PublicArgs {
		pubSet[p] = true
	}
	for i, arg := range ins.Call.Args {
		if pubSet[callee.Params[i].Name()] && a.tainted[arg] {
			return fmt.Errorf("2-hypersafety violation: passing secret arg to public param %q of %s", callee.Params[i].Name(), callee.Name())
		}
	}
	return nil
}

func (a *ssaAnalyzer) verifyBuiltinCall(ins *ssa.Call, b *ssa.Builtin) error {
	if b.Name() != "Add" {
		return fmt.Errorf("unsupported builtin %s in verified kernel", b.Name())
	}
	if len(ins.Call.Args) != 2 {
		return errors.New("malformed unsafe.Add call")
	}
	base, delta := ins.Call.Args[0], ins.Call.Args[1]
	if a.tainted[delta] {
		return errors.New("2-hypersafety violation: secret offset in unsafe.Add")
	}
	d, ok := constInt64(delta)
	if !ok {
		return errors.New("unsafe.Add requires statically proven constant offset")
	}
	sz, ok := a.ptrObjSize[base]
	if !ok {
		return errors.New("unsafe.Add on untracked base object")
	}
	newOff := a.ptrOffset[base] + d
	if newOff < 0 || newOff >= sz {
		return fmt.Errorf("memory bounds / end-pointer violation: unsafe.Add offset %d outside [0, %d)", newOff, sz)
	}
	a.ptrObjSize[ins] = sz
	a.ptrAlign[ins] = a.ptrAlign[base]
	a.ptrOffset[ins] = newOff
	a.sawUnsafe = true
	return nil
}

func (a *ssaAnalyzer) verifyMathBitsCall(ins *ssa.Call, name string) error {
	switch name {
	case "RotateLeft32", "RotateLeft64":
		if len(ins.Call.Args) != 2 || a.tainted[ins.Call.Args[1]] {
			return fmt.Errorf("2-hypersafety violation: secret rotate count in math/bits.%s", name)
		}
		a.intervals[ins] = typeDefaultBigInterval(ins.Type(), a.tgt.WordBits)
		return nil
	case "ReverseBytes32", "ReverseBytes64":
		a.intervals[ins] = typeDefaultBigInterval(ins.Type(), a.tgt.WordBits)
		return nil
	default:
		return fmt.Errorf("unapproved math/bits.%s call in verified kernel", name)
	}
}

func (a *ssaAnalyzer) checkPtrAccess(ptr ssa.Value, elemType types.Type) error {
	sz, ok := a.ptrObjSize[ptr]
	if !ok {
		return fmt.Errorf("memory safety violation: dereference of untracked pointer %s", ptr.Name())
	}
	off := a.ptrOffset[ptr]
	elemSize := a.sizes.Sizeof(elemType)
	align := a.sizes.Alignof(elemType)
	if elemSize <= 0 || off < 0 || off+elemSize > sz {
		return fmt.Errorf("memory bounds violation: access [%d, %d) exceeds object size %d", off, off+elemSize, sz)
	}
	if align > 1 && (a.ptrAlign[ptr]%align != 0 || off%align != 0) {
		return fmt.Errorf("alignment violation: access at offset %d (base align %d) requires align %d", off, a.ptrAlign[ptr], align)
	}
	return nil
}

func (a *ssaAnalyzer) fixedArrayPtrInfo(t types.Type) (elemBytes, count, align int64, ok bool) {
	pt, isPtr := t.Underlying().(*types.Pointer)
	if !isPtr {
		return 0, 0, 0, false
	}
	arr, isArr := pt.Elem().Underlying().(*types.Array)
	if !isArr {
		return 0, 0, 0, false
	}
	es := a.sizes.Sizeof(arr.Elem())
	al := a.sizes.Alignof(arr.Elem())
	if es <= 0 {
		return 0, 0, 0, false
	}
	return es, arr.Len(), al, true
}

func derefArray(t types.Type) (*types.Array, bool) {
	if pt, ok := t.Underlying().(*types.Pointer); ok {
		if arr, ok := pt.Elem().Underlying().(*types.Array); ok {
			return arr, true
		}
	}
	arr, ok := t.Underlying().(*types.Array)
	return arr, ok
}

func isPlatformInt(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return false
	}
	return b.Kind() == types.Int || b.Kind() == types.Uint || b.Kind() == types.Uintptr
}

func constInt64(v ssa.Value) (int64, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil {
		return 0, false
	}
	return constant.Int64Val(c.Value)
}
