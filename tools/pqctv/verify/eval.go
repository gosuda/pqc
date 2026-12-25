package verify

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math/bits"
	"strings"

	"golang.org/x/tools/go/ssa"
)

var keccakRoundConstants = [24]uint64{
	0x0000000000000001, 0x0000000000008082,
	0x800000000000808A, 0x8000000080008000,
	0x000000000000808B, 0x0000000080000001,
	0x8000000080008081, 0x8000000000008009,
	0x000000000000008A, 0x0000000000000088,
	0x0000000080008009, 0x000000008000000A,
	0x000000008000808B, 0x800000000000008B,
	0x8000000000008089, 0x8000000000008003,
	0x8000000000008002, 0x8000000000000080,
	0x000000000000800A, 0x800000008000000A,
	0x8000000080008081, 0x8000000000008080,
	0x0000000080000001, 0x8000000080008008,
}

// VerifyGoSSAFunctionalSemantics evaluates emitted Go SSA kernels in-process against Layer 0 specs,
// failing closed on unknown kernels or unsupported SSA instructions.
func VerifyGoSSAFunctionalSemantics(fn *ssa.Function, ks KernelSpec) error {
	switch ks.Name {
	case "MontgomeryReduce":
		return evalMontgomerySSA(fn)
	case "BarrettReduce":
		return evalBarrettSSA(fn)
	case "Compress4":
		return evalCompress4SSA(fn)
	case "GF2XorBlock8PureGo", "GF2XorBlock8":
		return evalGF2Xor8SSA(fn)
	case "KeccakF1600Round":
		return evalKeccakRoundSSA(fn)
	default:
		return fmt.Errorf("no functional semantics oracle registered for kernel %q", ks.Name)
	}
}

func evalScalarSSA(fn *ssa.Function, argVal int64) (int64, error) {
	if len(fn.Blocks) != 1 || len(fn.Params) != 1 {
		return 0, fmt.Errorf("expected single-block single-param SSA for %s", fn.Name())
	}
	vals := map[ssa.Value]int64{fn.Params[0]: argVal}
	for _, instr := range fn.Blocks[0].Instrs {
		ret, done, err := stepScalarSSAInstr(instr, vals)
		if err != nil || done {
			return ret, err
		}
	}
	return 0, fmt.Errorf("no return in %s", fn.Name())
}

func stepScalarSSAInstr(instr ssa.Instruction, vals map[ssa.Value]int64) (int64, bool, error) {
	switch ins := instr.(type) {
	case *ssa.Convert:
		return 0, false, evalScalarConvert(ins, vals)
	case *ssa.BinOp:
		return 0, false, evalScalarBinOp(ins, vals)
	case *ssa.Return:
		if len(ins.Results) != 1 {
			return 0, false, fmt.Errorf("expected 1 return result")
		}
		v, err := concreteVal(ins.Results[0], vals)
		return v, true, err
	case *ssa.DebugRef:
		return 0, false, nil
	default:
		return 0, false, fmt.Errorf("unsupported scalar SSA instruction %T", instr)
	}
}

func evalScalarConvert(ins *ssa.Convert, vals map[ssa.Value]int64) error {
	v, err := concreteVal(ins.X, vals)
	if err != nil {
		return err
	}
	vals[ins] = evalConvertConcrete(v, ins.Type())
	return nil
}

func evalScalarBinOp(ins *ssa.BinOp, vals map[ssa.Value]int64) error {
	x, err1 := concreteVal(ins.X, vals)
	y, err2 := concreteVal(ins.Y, vals)
	if err1 != nil || err2 != nil {
		return fmt.Errorf("unknown operand in %s", ins.Op)
	}
	r, err := evalBinOpConcrete(ins.Op, x, y, ins.Type())
	if err != nil {
		return err
	}
	vals[ins] = r
	return nil
}

func concreteVal(v ssa.Value, vals map[ssa.Value]int64) (int64, error) {
	if c, ok := constInt64(v); ok {
		return c, nil
	}
	if val, ok := vals[v]; ok {
		return val, nil
	}
	return 0, fmt.Errorf("unbound SSA value %s", v.Name())
}

func evalConvertConcrete(v int64, dst types.Type) int64 {
	b, ok := dst.Underlying().(*types.Basic)
	if !ok {
		return v
	}
	switch b.Kind() {
	case types.Int16:
		return int64(int16(v)) //nolint:gosec // exact Go SSA cast semantics
	case types.Int32:
		return int64(int32(v)) //nolint:gosec // exact Go SSA cast semantics
	case types.Uint8:
		return int64(uint8(v)) //nolint:gosec // exact Go SSA cast semantics
	case types.Uint16:
		return int64(uint16(v)) //nolint:gosec // exact Go SSA cast semantics
	case types.Uint32:
		return int64(uint32(v)) //nolint:gosec // exact Go SSA cast semantics
	default:
		return v
	}
}

func evalBinOpRaw(op token.Token, x, y int64, signed bool) (int64, error) {
	switch op {
	case token.ADD:
		return x + y, nil
	case token.SUB:
		return x - y, nil
	case token.MUL:
		return x * y, nil
	case token.AND:
		return x & y, nil
	case token.XOR:
		return x ^ y, nil
	case token.SHL:
		return x << uint(y), nil //nolint:gosec // validated shift count
	case token.SHR:
		if signed {
			return x >> uint(y), nil //nolint:gosec // validated shift count
		}
		return int64(uint64(x) >> uint(y)), nil //nolint:gosec // unsigned logical shift
	default:
		return 0, fmt.Errorf("unsupported scalar binop %s", op)
	}
}

func evalBinOpConcrete(op token.Token, x, y int64, t types.Type) (int64, error) {
	r, err := evalBinOpRaw(op, x, y, isSignedBasic(t))
	if err != nil {
		return 0, err
	}
	return evalConvertConcrete(r, t), nil
}

func evalMontgomerySSA(fn *ssa.Function) error {
	samples := []int64{-109084672, -109084671, -3329 * 3329, -65536, -3329, -1, 0, 1, 3329, 65536, 123456, 109084671}
	for _, a := range samples {
		r, err := evalScalarSSA(fn, a)
		if err != nil {
			return err
		}
		if r <= -3329 || r >= 3329 || ((r*65536-a)%3329) != 0 {
			return fmt.Errorf("MontgomeryReduce(%d) = %d violates Layer-0 spec", a, r)
		}
	}
	return nil
}

func evalBarrettSSA(fn *ssa.Function) error {
	for a := int64(-32768); a <= 32767; a++ {
		r, err := evalScalarSSA(fn, a)
		if err != nil {
			return err
		}
		if r < -1664 || r > 1664 || ((a-r)%3329) != 0 {
			return fmt.Errorf("BarrettReduce(%d) = %d violates Layer-0 spec", a, r)
		}
	}
	return nil
}

func evalCompress4SSA(fn *ssa.Function) error {
	for x := range int64(3329) {
		got, err := evalScalarSSA(fn, x)
		if err != nil {
			return err
		}
		want := ((x*32 + 3329) / 6658) & 15
		if got != want {
			return fmt.Errorf("Compress4(%d) = %d, want %d", x, got, want)
		}
	}
	return nil
}

func evalGF2Xor8SSA(fn *ssa.Function) error {
	target := unwrapDelegate(fn)
	dst := [8]uint64{1, 2, 3, 4, 5, 6, 7, 8}
	src := [8]uint64{0xF0, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87}
	if err := execU64ArraySSA(target, map[ssa.Value][]uint64{target.Params[0]: dst[:], target.Params[1]: src[:]}, nil); err != nil {
		return err
	}
	for i := range 8 {
		want := uint64(i+1) ^ src[i]
		if dst[i] != want {
			return fmt.Errorf("GF2XorBlock8 lane %d = %#x, want %#x", i, dst[i], want)
		}
	}
	return nil
}

// evalKeccakRoundSSA runs full 24-round Keccak-f[1600] over FIPS 202 SHA3-256("") padded input.
func evalKeccakRoundSSA(fn *ssa.Function) error {
	var state [25]uint64
	state[0] = 0x06
	state[16] = 0x8000000000000000
	for _, rc := range keccakRoundConstants {
		if err := execU64ArraySSA(fn, map[ssa.Value][]uint64{fn.Params[0]: state[:]}, map[ssa.Value]uint64{fn.Params[1]: rc}); err != nil {
			return err
		}
	}
	wantLanes := [4]uint64{
		0x66d71ebff8c6ffa7,
		0x62d661a05647c151,
		0xfa493be44dff80f5,
		0x4a43f8804b0ad882,
	}
	for i, want := range wantLanes {
		if state[i] != want {
			return fmt.Errorf("KeccakF1600Round 24-round SHA3-256(\"\") lane %d = %#016x, want %#016x", i, state[i], want)
		}
	}
	return nil
}

func unwrapDelegate(fn *ssa.Function) *ssa.Function {
	if len(fn.Blocks) != 1 {
		return fn
	}
	for _, instr := range fn.Blocks[0].Instrs {
		if call, ok := instr.(*ssa.Call); ok {
			if sub, ok := call.Call.Value.(*ssa.Function); ok && strings.HasSuffix(sub.Name(), "PureGo") {
				return sub
			}
		}
	}
	return fn
}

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
		c, ok := constInt64(ins.Index)
		if !ok {
			return true, fmt.Errorf("non-constant IndexAddr")
		}
		loc := ex.ptrs[ins.X]
		ex.ptrs[ins] = ptrLoc{arr: loc.arr, idx: loc.idx + int(c)}
		return true, nil
	case *ssa.Convert:
		return true, ex.stepConvert(ins)
	case *ssa.Store:
		v, err := ex.valOf(ins.Val)
		if err != nil {
			return true, err
		}
		loc := ex.ptrs[ins.Addr]
		loc.arr[loc.idx] = v
		return true, nil
	case *ssa.Return, *ssa.DebugRef:
		return true, nil
	default:
		return false, nil
	}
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
		loc := ex.ptrs[ins.X]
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
		d, ok := constInt64(ins.Call.Args[1])
		if !ok || d%8 != 0 {
			return fmt.Errorf("unsupported unsafe.Add offset")
		}
		loc := ex.ptrs[ins.Call.Args[0]]
		ex.ptrs[ins] = ptrLoc{arr: loc.arr, idx: loc.idx + int(d/8)}
		return nil
	}
	if fn, ok := ins.Call.Value.(*ssa.Function); ok && fn.Name() == "RotateLeft64" {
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
	return fmt.Errorf("unsupported u64 array call %v", ins.Call.Value)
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
