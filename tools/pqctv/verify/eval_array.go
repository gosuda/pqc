package verify

import (
	"fmt"
	"go/constant"
	"go/token"
	"maps"
	"math/bits"

	"golang.org/x/tools/go/ssa"
)

type ptrLoc struct {
	arr []uint64
	idx int
}

type u64ArrayExec struct {
	ptrs map[ssa.Value]ptrLoc
	vals map[ssa.Value]uint64
}

func execU64ArraySSA(fn *ssa.Function, arrs map[ssa.Value][]uint64, scalars map[ssa.Value]uint64) error {
	if len(fn.Blocks) != 1 {
		return fmt.Errorf("expected single-block SSA for %s", fn.Name())
	}
	ex := &u64ArrayExec{
		ptrs: make(map[ssa.Value]ptrLoc, len(arrs)),
		vals: make(map[ssa.Value]uint64, len(scalars)),
	}
	for k, v := range arrs {
		ex.ptrs[k] = ptrLoc{arr: v, idx: 0}
	}
	maps.Copy(ex.vals, scalars)
	for _, instr := range fn.Blocks[0].Instrs {
		if err := ex.stepInstr(instr); err != nil {
			return err
		}
	}
	return nil
}

func (ex *u64ArrayExec) stepInstr(instr ssa.Instruction) error {
	if handled, err := ex.stepMemInstr(instr); handled {
		return err
	}
	return ex.stepOpInstr(instr)
}

func (ex *u64ArrayExec) stepMemInstr(instr ssa.Instruction) (bool, error) {
	switch ins := instr.(type) {
	case *ssa.IndexAddr:
		return true, ex.stepIndexAddr(ins)
	case *ssa.Convert:
		return true, ex.stepConvert(ins)
	case *ssa.Store:
		return true, ex.stepStore(ins)
	case *ssa.Return, *ssa.DebugRef:
		return true, nil
	default:
		return false, nil
	}
}

func (ex *u64ArrayExec) stepIndexAddr(ins *ssa.IndexAddr) error {
	c, ok := constInt64(ins.Index)
	if !ok {
		return fmt.Errorf("non-constant IndexAddr")
	}
	loc, ok := ex.ptrs[ins.X]
	if !ok {
		return fmt.Errorf("untracked pointer %s in IndexAddr", ins.X.Name())
	}
	nextIdx := loc.idx + int(c)
	if nextIdx < 0 || nextIdx >= len(loc.arr) {
		return fmt.Errorf("IndexAddr out of bounds %d (len %d)", nextIdx, len(loc.arr))
	}
	ex.ptrs[ins] = ptrLoc{arr: loc.arr, idx: nextIdx}
	return nil
}

func (ex *u64ArrayExec) stepStore(ins *ssa.Store) error {
	v, err := ex.valOf(ins.Val)
	if err != nil {
		return err
	}
	loc, ok := ex.ptrs[ins.Addr]
	if !ok {
		return fmt.Errorf("untracked pointer %s in Store", ins.Addr.Name())
	}
	if loc.idx < 0 || loc.idx >= len(loc.arr) {
		return fmt.Errorf("Store out of bounds %d (len %d)", loc.idx, len(loc.arr))
	}
	loc.arr[loc.idx] = v
	return nil
}

func (ex *u64ArrayExec) stepOpInstr(instr ssa.Instruction) error {
	switch ins := instr.(type) {
	case *ssa.Call:
		return ex.stepCall(ins)
	case *ssa.UnOp:
		return ex.stepUnOp(ins)
	case *ssa.BinOp:
		return ex.stepBinOp(ins)
	default:
		return fmt.Errorf("unsupported u64 array SSA instruction %T", instr)
	}
}

func (ex *u64ArrayExec) valOf(v ssa.Value) (uint64, error) {
	if c, ok := v.(*ssa.Const); ok && c.Value != nil {
		if u, exact := constant.Uint64Val(c.Value); exact {
			return u, nil
		}
	}
	if val, ok := ex.vals[v]; ok {
		return val, nil
	}
	return 0, fmt.Errorf("unbound u64 SSA value %s", v.Name())
}

func (ex *u64ArrayExec) stepConvert(ins *ssa.Convert) error {
	if loc, ok := ex.ptrs[ins.X]; ok {
		ex.ptrs[ins] = loc
		return nil
	}
	v, err := ex.valOf(ins.X)
	if err != nil {
		return err
	}
	ex.vals[ins] = v
	return nil
}

func (ex *u64ArrayExec) stepBinOp(ins *ssa.BinOp) error {
	x, err1 := ex.valOf(ins.X)
	y, err2 := ex.valOf(ins.Y)
	if err1 != nil || err2 != nil {
		return fmt.Errorf("unbound u64 operand in %s", ins.Op)
	}
	r, err := evalU64BinOp(ins.Op, x, y)
	if err != nil {
		return err
	}
	ex.vals[ins] = r
	return nil
}

func (ex *u64ArrayExec) stepUnOp(ins *ssa.UnOp) error {
	switch ins.Op {
	case token.MUL:
		loc, ok := ex.ptrs[ins.X]
		if !ok {
			return fmt.Errorf("untracked pointer %s in load", ins.X.Name())
		}
		if loc.idx < 0 || loc.idx >= len(loc.arr) {
			return fmt.Errorf("load out of bounds %d (len %d)", loc.idx, len(loc.arr))
		}
		ex.vals[ins] = loc.arr[loc.idx]
		return nil
	case token.XOR:
		v, err := ex.valOf(ins.X)
		if err != nil {
			return err
		}
		ex.vals[ins] = ^v
		return nil
	default:
		return fmt.Errorf("unsupported u64 unop %s", ins.Op)
	}
}

func (ex *u64ArrayExec) stepCall(ins *ssa.Call) error {
	if b, ok := ins.Call.Value.(*ssa.Builtin); ok && b.Name() == "Add" {
		return ex.stepUnsafeAdd(ins)
	}
	if fn, ok := ins.Call.Value.(*ssa.Function); ok && isMathBitsFunc(fn, "RotateLeft64") {
		return ex.stepRotl64(ins)
	}
	return fmt.Errorf("unsupported u64 array call %v", ins.Call.Value)
}

func isMathBitsFunc(fn *ssa.Function, name string) bool {
	return fn.Name() == name && fn.Pkg != nil && fn.Pkg.Pkg != nil && fn.Pkg.Pkg.Path() == "math/bits"
}

func (ex *u64ArrayExec) stepUnsafeAdd(ins *ssa.Call) error {
	if len(ins.Call.Args) != 2 {
		return fmt.Errorf("invalid unsafe.Add arity")
	}
	d, ok := constInt64(ins.Call.Args[1])
	if !ok || d%8 != 0 {
		return fmt.Errorf("unsupported unsafe.Add offset")
	}
	loc, ok := ex.ptrs[ins.Call.Args[0]]
	if !ok {
		return fmt.Errorf("untracked pointer %s in unsafe.Add", ins.Call.Args[0].Name())
	}
	nextIdx := loc.idx + int(d/8)
	if nextIdx < 0 || nextIdx >= len(loc.arr) {
		return fmt.Errorf("unsafe.Add out of bounds %d (len %d)", nextIdx, len(loc.arr))
	}
	ex.ptrs[ins] = ptrLoc{arr: loc.arr, idx: nextIdx}
	return nil
}

func (ex *u64ArrayExec) stepRotl64(ins *ssa.Call) error {
	v, err := ex.valOf(ins.Call.Args[0])
	if err != nil {
		return err
	}
	rot, ok := constInt64(ins.Call.Args[1])
	if !ok {
		return fmt.Errorf("non-constant RotateLeft64")
	}
	ex.vals[ins] = bits.RotateLeft64(v, int(rot))
	return nil
}

func evalU64BinOp(op token.Token, x, y uint64) (uint64, error) {
	switch op {
	case token.XOR:
		return x ^ y, nil
	case token.AND:
		return x & y, nil
	case token.OR:
		return x | y, nil
	default:
		return 0, fmt.Errorf("unsupported u64 binop %s", op)
	}
}
