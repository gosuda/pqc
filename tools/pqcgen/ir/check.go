package ir

import "fmt"

// CheckPreconditions runs structural, type, signedness, arity, shift, and bounds checks on k.
// Authoritative soundness is always discharged post-emission by Layer 2 tools/pqctv.
func CheckPreconditions(k Kernel) error {
	if k.Name == "" || k.Package == "" {
		return fmt.Errorf("pqcgen: kernel missing name or package")
	}
	defined, err := checkParams(k)
	if err != nil {
		return err
	}
	if err := checkDisjointPairs(k, defined); err != nil {
		return err
	}
	for i, inst := range k.Body {
		if err := checkInst(k.Name, i, inst, defined); err != nil {
			return err
		}
		if err := registerInstDefs(k.Name, i, inst, defined); err != nil {
			return err
		}
	}
	return checkReturn(k, defined)
}

func registerInstDefs(kName string, i int, inst Inst, defined map[string]Type) error {
	if inst.Dst != "" {
		if _, dup := defined[inst.Dst]; dup {
			return fmt.Errorf("pqcgen: kernel %s inst %d redefines SSA value %q", kName, i, inst.Dst)
		}
		defined[inst.Dst] = inst.Type
	}
	if inst.Dst2 != "" {
		if _, dup := defined[inst.Dst2]; dup {
			return fmt.Errorf("pqcgen: kernel %s inst %d redefines SSA value %q", kName, i, inst.Dst2)
		}
		defined[inst.Dst2] = inst.Type
	}
	return nil
}

func checkParams(k Kernel) (map[string]Type, error) {
	defined := make(map[string]Type, len(k.Params)+len(k.Body))
	for _, p := range k.Params {
		if p.Name == "" || p.Name == "_" {
			return nil, fmt.Errorf("pqcgen: kernel %s has invalid parameter name %q", k.Name, p.Name)
		}
		if _, dup := defined[p.Name]; dup {
			return nil, fmt.Errorf("pqcgen: kernel %s duplicate parameter %q", k.Name, p.Name)
		}
		if p.Range.MaxU64 > 0 {
			if p.Range.Min < 0 {
				return nil, fmt.Errorf("pqcgen: kernel %s param %q unsigned range has negative min %d", k.Name, p.Name, p.Range.Min)
			}
		} else if p.Range.Min > p.Range.Max {
			return nil, fmt.Errorf("pqcgen: kernel %s param %q invalid range [%d, %d]", k.Name, p.Name, p.Range.Min, p.Range.Max)
		}
		defined[p.Name] = p.Type
	}
	return defined, nil
}

func checkDisjointPairs(k Kernel, defined map[string]Type) error {
	for _, pair := range k.Disjoint {
		t0, ok0 := defined[pair[0]]
		t1, ok1 := defined[pair[1]]
		if !ok0 || !ok1 || pair[0] == pair[1] {
			return fmt.Errorf("pqcgen: kernel %s invalid disjoint pair (%q, %q)", k.Name, pair[0], pair[1])
		}
		if maxIndexForPtr(t0) == 0 || maxIndexForPtr(t1) == 0 {
			return fmt.Errorf("pqcgen: kernel %s disjoint pair (%q, %q) must be pointers", k.Name, pair[0], pair[1])
		}
	}
	return nil
}

func checkInst(kName string, i int, inst Inst, defined map[string]Type) error {
	for _, arg := range inst.Args {
		if _, ok := defined[arg]; !ok {
			return fmt.Errorf("pqcgen: kernel %s inst %d references undefined SSA value %q", kName, i, arg)
		}
	}
	if err := checkInstArity(kName, i, inst); err != nil {
		return err
	}
	if inst.Op == OpLoad || inst.Op == OpStore {
		return checkMemInst(kName, i, inst, defined)
	}
	if inst.Op == OpMul64 {
		return checkMul64Inst(kName, i, inst, defined)
	}
	return checkShiftAndSignedness(kName, i, inst, defined)
}

func checkInstArity(kName string, i int, inst Inst) error {
	want := expectedArity(inst.Op)
	if want < 0 {
		return fmt.Errorf("pqcgen: kernel %s inst %d unsupported op %q", kName, i, inst.Op)
	}
	if len(inst.Args) != want {
		return fmt.Errorf("pqcgen: kernel %s inst %d op %s expects %d args, got %d", kName, i, inst.Op, want, len(inst.Args))
	}
	if inst.Op != OpStore && (inst.Dst == "" || inst.Dst == "_") {
		return fmt.Errorf("pqcgen: kernel %s inst %d op %s invalid destination %q", kName, i, inst.Op, inst.Dst)
	}
	if inst.Op != OpMul64 && inst.Dst2 != "" {
		return fmt.Errorf("pqcgen: kernel %s inst %d op %s does not support dst2", kName, i, inst.Op)
	}
	if inst.Dst2 == "_" {
		return fmt.Errorf("pqcgen: kernel %s inst %d op %s invalid dst2 %q", kName, i, inst.Op, inst.Dst2)
	}
	return nil
}

func expectedArity(op OpKind) int {
	switch op {
	case OpConst:
		return 0
	case OpCast, OpNot, OpShl, OpAShr, OpLShr, OpRotL64, OpLoad:
		return 1
	case OpAdd, OpSub, OpMul, OpMul64, OpAnd, OpOr, OpXor, OpStore:
		return 2
	default:
		return -1
	}
}

func checkMemInst(kName string, i int, inst Inst, defined map[string]Type) error {
	if inst.Idx < 0 {
		return fmt.Errorf("pqcgen: kernel %s inst %d negative index %d", kName, i, inst.Idx)
	}
	baseTy := defined[inst.Args[0]]
	maxIdx := maxIndexForPtr(baseTy)
	if maxIdx == 0 || inst.Idx >= maxIdx {
		return fmt.Errorf("pqcgen: kernel %s inst %d index %d out of bounds for %s", kName, i, inst.Idx, baseTy)
	}
	if inst.Op == OpStore && defined[inst.Args[1]] != inst.Type {
		return fmt.Errorf("pqcgen: kernel %s inst %d store value type mismatch", kName, i)
	}
	return nil
}

func checkShiftAndSignedness(kName string, i int, inst Inst, defined map[string]Type) error {
	switch inst.Op {
	case OpAShr:
		return checkAShrInst(kName, i, inst, defined)
	case OpLShr:
		return checkLShrInst(kName, i, inst, defined)
	case OpShl:
		return checkShiftImm(kName, i, inst.Type, inst.Imm)
	case OpRotL64:
		if inst.Type != TypeU64 || inst.Imm < 0 || inst.Imm >= 64 {
			return fmt.Errorf("pqcgen: kernel %s inst %d invalid rotl64 imm %d", kName, i, inst.Imm)
		}
		return nil
	case OpConst, OpAdd, OpSub, OpMul, OpAnd, OpOr, OpXor, OpCast, OpLoad, OpStore, OpNot:
		return nil
	default:
		return fmt.Errorf("pqcgen: kernel %s inst %d unsupported op %q", kName, i, inst.Op)
	}
}

func checkMul64Inst(kName string, i int, inst Inst, defined map[string]Type) error {
	if inst.Type != TypeU64 {
		return fmt.Errorf("pqcgen: kernel %s inst %d mul64 requires uint64 type, got %s", kName, i, inst.Type)
	}
	if defined[inst.Args[0]] != TypeU64 || defined[inst.Args[1]] != TypeU64 {
		return fmt.Errorf("pqcgen: kernel %s inst %d mul64 requires uint64 operands", kName, i)
	}
	if inst.Dst2 != "" && inst.Dst2 == inst.Dst {
		return fmt.Errorf("pqcgen: kernel %s inst %d mul64 dst2 duplicates dst %q", kName, i, inst.Dst)
	}
	return nil
}

func checkAShrInst(kName string, i int, inst Inst, defined map[string]Type) error {
	if !isSignedType(defined[inst.Args[0]]) {
		return fmt.Errorf("pqcgen: kernel %s inst %d ashr requires signed operand", kName, i)
	}
	return checkShiftImm(kName, i, inst.Type, inst.Imm)
}

func checkLShrInst(kName string, i int, inst Inst, defined map[string]Type) error {
	if !isUnsignedType(defined[inst.Args[0]]) {
		return fmt.Errorf("pqcgen: kernel %s inst %d lshr requires unsigned operand", kName, i)
	}
	return checkShiftImm(kName, i, inst.Type, inst.Imm)
}

func checkShiftImm(kName string, i int, t Type, imm int64) error {
	bits := bitWidth(t)
	if bits == 0 || imm < 0 || imm >= bits {
		return fmt.Errorf("pqcgen: kernel %s inst %d shift %d out of range for %s", kName, i, imm, t)
	}
	return nil
}

func checkReturn(k Kernel, defined map[string]Type) error {
	if k.ReturnType == "" {
		return nil
	}
	ty, ok := defined[k.ReturnExpr]
	if !ok {
		return fmt.Errorf("pqcgen: kernel %s return value %q undefined", k.Name, k.ReturnExpr)
	}
	if ty != k.ReturnType {
		return fmt.Errorf("pqcgen: kernel %s return type %s does not match %q (%s)", k.Name, k.ReturnType, k.ReturnExpr, ty)
	}
	return nil
}

func isSignedType(t Type) bool {
	return t == TypeI16 || t == TypeI32 || t == TypeI64
}

func isUnsignedType(t Type) bool {
	return t == TypeU8 || t == TypeU16 || t == TypeU32 || t == TypeU64
}

func bitWidth(t Type) int64 {
	switch t {
	case TypeU8:
		return 8
	case TypeI16, TypeU16:
		return 16
	case TypeI32, TypeU32:
		return 32
	case TypeI64, TypeU64:
		return 64
	default:
		return 0
	}
}

func maxIndexForPtr(t Type) int {
	switch t {
	case TypePtr8U64:
		return 8
	case TypePtr25U64:
		return 25
	default:
		return 0
	}
}
