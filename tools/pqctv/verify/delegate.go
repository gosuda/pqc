package verify

import (
	"fmt"
	"go/types"
	"math/big"
	"slices"

	"golang.org/x/tools/go/ssa"
)

func (a *ssaAnalyzer) verifyAggregateAndCtrlInstr(instr ssa.Instruction) (bool, error) {
	switch ins := instr.(type) {
	case *ssa.Phi:
		return true, a.verifyPhi(ins)
	case *ssa.FieldAddr:
		return true, a.verifyFieldAddr(ins)
	case *ssa.Field:
		return true, a.verifyAggregateExtract(ins, ins.Type())
	case *ssa.Extract:
		return true, a.verifyExtract(ins)
	case *ssa.Return, *ssa.Jump, *ssa.DebugRef:
		return true, nil
	default:
		return false, nil
	}
}

func (a *ssaAnalyzer) verifyPhi(ins *ssa.Phi) error {
	if isPlatformInt(ins.Type()) && a.tainted[ins] {
		return fmt.Errorf("width portability violation: secret phi in platform-width %s", ins.Type())
	}
	var joined bigInterval
	hasIV := false
	for _, edge := range ins.Edges {
		iv := a.valueInterval(edge)
		if !hasIV {
			joined = iv
			hasIV = true
		} else {
			joined = joinBigIntervals(joined, iv)
		}
	}
	if hasIV {
		a.intervals[ins] = joined
	} else {
		a.intervals[ins] = typeDefaultBigInterval(ins.Type(), a.tgt.WordBits)
	}
	return nil
}

func (a *ssaAnalyzer) verifyFieldAddr(ins *ssa.FieldAddr) error {
	sz, tracked := a.ptrObjSize[ins.X]
	if !tracked {
		return fmt.Errorf("memory safety violation: FieldAddr on untracked pointer %s", ins.X.Name())
	}
	pt, ok := ins.X.Type().Underlying().(*types.Pointer)
	if !ok {
		return fmt.Errorf("FieldAddr on non-pointer %s", ins.X.Type())
	}
	st, ok := pt.Elem().Underlying().(*types.Struct)
	if !ok || ins.Field < 0 || ins.Field >= st.NumFields() {
		return fmt.Errorf("FieldAddr invalid struct field %d", ins.Field)
	}
	fields := make([]*types.Var, st.NumFields())
	for i := range st.NumFields() {
		fields[i] = st.Field(i)
	}
	offs := a.sizes.Offsetsof(fields)
	fType := fields[ins.Field].Type()
	fSize := a.sizes.Sizeof(fType)
	newOff := a.ptrOffset[ins.X] + offs[ins.Field]
	if newOff < 0 || newOff+fSize > sz {
		return fmt.Errorf("memory bounds violation: FieldAddr offset %d+%d exceeds %d", newOff, fSize, sz)
	}
	a.ptrObjSize[ins] = sz
	a.ptrAlign[ins] = a.sizes.Alignof(fType)
	a.ptrOffset[ins] = newOff
	return nil
}

func (a *ssaAnalyzer) verifyExtract(ins *ssa.Extract) error {
	if !isMathBitsMul64Call(ins.Tuple) {
		return fmt.Errorf("unsupported tuple extract from %s (only math/bits.Mul64 allowed)", ins.Tuple.Name())
	}
	if ins.Index != 0 && ins.Index != 1 {
		return fmt.Errorf("invalid math/bits.Mul64 extract index %d", ins.Index)
	}
	if !isUint64Type(ins.Type()) {
		return fmt.Errorf("unexpected math/bits.Mul64 extract type %s", ins.Type())
	}
	return a.verifyAggregateExtract(ins, ins.Type())
}

func (a *ssaAnalyzer) verifyAggregateExtract(ins ssa.Value, t types.Type) error {
	if isPlatformInt(t) && a.tainted[ins] {
		return fmt.Errorf("width portability violation: secret aggregate extract in platform-width %s", t)
	}
	a.intervals[ins] = typeDefaultBigInterval(t, a.tgt.WordBits)
	return nil
}

func (a *ssaAnalyzer) valueInterval(v ssa.Value) bigInterval {
	if iv, ok := a.intervals[v]; ok && iv.lo != nil && iv.hi != nil {
		return iv
	}
	if c, ok := constBigInt(v); ok {
		return bigInterval{lo: c, hi: c}
	}
	return typeDefaultBigInterval(v.Type(), a.tgt.WordBits)
}

func joinBigIntervals(a, b bigInterval) bigInterval {
	lo := a.lo
	if b.lo.Cmp(lo) < 0 {
		lo = b.lo
	}
	hi := a.hi
	if b.hi.Cmp(hi) > 0 {
		hi = b.hi
	}
	return bigInterval{lo: new(big.Int).Set(lo), hi: new(big.Int).Set(hi)}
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
	if err := a.checkDelegateTaintAndPreconds(ins, callee, spec); err != nil {
		return err
	}
	if err := a.checkDelegateDisjoint(ins, callee, spec); err != nil {
		return err
	}
	if ins.Type() != nil {
		a.intervals[ins] = typeDefaultBigInterval(ins.Type(), a.tgt.WordBits)
	}
	return nil
}

func (a *ssaAnalyzer) checkDelegateTaintAndPreconds(ins *ssa.Call, callee *ssa.Function, spec KernelSpec) error {
	pubSet := make(map[string]bool, len(spec.PublicArgs))
	for _, p := range spec.PublicArgs {
		pubSet[p] = true
	}
	preconds, err := validateAndParseAllPreconds(callee, spec, a.tgt.WordBits)
	if err != nil {
		return err
	}
	for i, arg := range ins.Call.Args {
		param := callee.Params[i]
		if pubSet[param.Name()] && a.tainted[arg] {
			return fmt.Errorf("2-hypersafety violation: passing secret arg to public param %q of %s", param.Name(), callee.Name())
		}
		req := preconds[param]
		got := a.valueInterval(arg)
		if got.lo.Cmp(req.lo) < 0 || got.hi.Cmp(req.hi) > 0 {
			return fmt.Errorf("delegate call %s param %q interval [%s, %s] violates precondition [%s, %s]",
				callee.Name(), param.Name(), got.lo, got.hi, req.lo, req.hi)
		}
	}
	return nil
}

func (a *ssaAnalyzer) checkDelegateDisjoint(ins *ssa.Call, callee *ssa.Function, spec KernelSpec) error {
	idxByName := make(map[string]int, len(callee.Params))
	for i, p := range callee.Params {
		idxByName[p.Name()] = i
	}
	for _, pair := range spec.DisjointPtrs {
		i0, ok0 := idxByName[pair[0]]
		i1, ok1 := idxByName[pair[1]]
		if !ok0 || !ok1 {
			continue
		}
		if ptrRootsOverlap(a.ptrRoots[ins.Call.Args[i0]], a.ptrRoots[ins.Call.Args[i1]]) {
			return fmt.Errorf("delegate call %s violates disjoint_ptrs (%q, %q)", callee.Name(), pair[0], pair[1])
		}
	}
	return nil
}

func ptrRootsOverlap(r0, r1 []ssa.Value) bool {
	if len(r0) == 0 || len(r1) == 0 {
		return true
	}
	for _, x := range r0 {
		if slices.Contains(r1, x) {
			return true
		}
	}
	return false
}
