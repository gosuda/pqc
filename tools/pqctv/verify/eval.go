package verify

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math/big"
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

type scalarEvalFunc func(args ...int64) (int64, error)

// VerifyGoSSAFunctionalSemantics evaluates emitted Go SSA kernels in-process against Layer 0 specs,
// failing closed on unknown kernels or unsupported SSA instructions.
func VerifyGoSSAFunctionalSemantics(fn *ssa.Function, ks KernelSpec) error {
	if handled, err := evalScalarOracleByName(ks.Name, func(args ...int64) (int64, error) {
		return evalScalarSSA(fn, args...)
	}); handled {
		return err
	}
	switch ks.Name {
	case "GF2XorBlock8PureGo", "GF2XorBlock8":
		return evalGF2Xor8SSA(fn)
	case "KeccakF1600Round":
		return evalKeccakRoundSSA(fn)
	default:
		return fmt.Errorf("no functional semantics oracle registered for kernel %q", ks.Name)
	}
}

// VerifyLLVMScalarSemantics runs the exact same Layer 0 functional oracles over a lifted C23 LLVM IR function,
// verifying both C-LLVM UB-freedom (nsw/nuw/exact/disjoint/shifts) and bit-for-bit Layer 0 equivalence.
func VerifyLLVMScalarSemantics(fn *LLVMFunc, ks KernelSpec) error {
	handled, err := evalScalarOracleByName(ks.Name, func(args ...int64) (int64, error) {
		v, evalErr := EvalLLVMScalar(fn, args...)
		if evalErr != nil {
			return 0, evalErr
		}
		return llvmBigToGoInt64(v, fn.RetBits, isSignedScalarKernel(ks.Name)), nil
	})
	if !handled {
		return fmt.Errorf("no scalar LLVM oracle registered for %q", ks.Name)
	}
	return err
}

func isSignedScalarKernel(name string) bool {
	return name == "MontgomeryReduce" || name == "BarrettReduce" ||
		name == "MLDSAMontgomeryReduce" || name == "MLDSAReduce32" ||
		name == "F3Freeze" || name == "FqFreeze4591" || name == "FqFreeze7177" || name == "FqFreeze7879"
}

func llvmBigToGoInt64(u *big.Int, bits int64, signed bool) int64 {
	if signed {
		return toSignedBig(u, bits).Int64()
	}
	return int64(u.Uint64()) //nolint:gosec // bit-exact unsigned-to-int64 transport for oracle checks
}

func evalScalarOracleByName(name string, eval scalarEvalFunc) (bool, error) {
	if handled, err := evalMLKEMScalarOracle(name, eval); handled {
		return true, err
	}
	if handled, err := evalMLDSAScalarOracle(name, eval); handled {
		return true, err
	}
	return evalPhase2ScalarOracle(name, eval)
}

var mlkemScalarOracles = map[string]func(scalarEvalFunc) error{
	"MontgomeryReduce":  checkMontgomeryOracle,
	"BarrettReduce":     checkBarrettOracle,
	"MLKEMCanonicalize": checkMLKEMCanonOracle,
	"MLKEMPack12Pair":   checkMLKEMPack12PairOracle,
	"Compress1":         func(e scalarEvalFunc) error { return checkCompressOracle(e, 1) },
	"Decompress1":       func(e scalarEvalFunc) error { return checkDecompressOracle(e, 1) },
	"Compress4":         func(e scalarEvalFunc) error { return checkCompressOracle(e, 4) },
	"Decompress4":       func(e scalarEvalFunc) error { return checkDecompressOracle(e, 4) },
	"Compress5":         func(e scalarEvalFunc) error { return checkCompressOracle(e, 5) },
	"Decompress5":       func(e scalarEvalFunc) error { return checkDecompressOracle(e, 5) },
	"Compress10":        func(e scalarEvalFunc) error { return checkCompressOracle(e, 10) },
	"Decompress10":      func(e scalarEvalFunc) error { return checkDecompressOracle(e, 10) },
	"Compress11":        func(e scalarEvalFunc) error { return checkCompressOracle(e, 11) },
	"Decompress11":      func(e scalarEvalFunc) error { return checkDecompressOracle(e, 11) },
}

func evalMLKEMScalarOracle(name string, eval scalarEvalFunc) (bool, error) {
	fn, ok := mlkemScalarOracles[name]
	if !ok {
		return false, nil
	}
	return true, fn(eval)
}

func checkMLKEMPack12PairOracle(eval scalarEvalFunc) error {
	samples := [][2]int64{
		{0, 0}, {1, 0}, {0, 1}, {255, 256}, {1664, 1665}, {3328, 3328}, {3328, 0}, {0, 3328}, {1234, 2345},
	}
	for _, s := range samples {
		got, err := eval(s[0], s[1])
		if err != nil {
			return err
		}
		want := (s[0] & 0xFFF) | ((s[1] & 0xFFF) << 12)
		if got != want {
			return fmt.Errorf("MLKEMPack12Pair(%d,%d) = %#x, want %#x", s[0], s[1], got, want)
		}
	}
	return nil
}

func evalMLDSAScalarOracle(name string, eval scalarEvalFunc) (bool, error) {
	switch name {
	case "MLDSAMontgomeryReduce":
		return true, checkMLDSAMontgomeryOracle(eval)
	case "MLDSAReduce32":
		return true, checkMLDSAReduce32Oracle(eval)
	case "MLDSAFreeze":
		return true, checkMLDSAFreezeOracle(eval)
	case "MLDSAPower2RoundPacked":
		return true, checkMLDSAPower2RoundOracle(eval)
	case "MLDSADecompose95232Packed":
		return true, checkMLDSADecomposeOracle(eval, 95232)
	case "MLDSADecompose261888Packed":
		return true, checkMLDSADecomposeOracle(eval, 261888)
	case "MLDSAUseHint95232":
		return true, checkMLDSAUseHintOracle(eval, 95232)
	case "MLDSAUseHint261888":
		return true, checkMLDSAUseHintOracle(eval, 261888)
	default:
		return false, nil
	}
}

func evalScalarSSA(fn *ssa.Function, args ...int64) (int64, error) {
	if len(fn.Blocks) != 1 || len(fn.Params) != len(args) {
		return 0, fmt.Errorf("expected single-block %d-param SSA for %s", len(args), fn.Name())
	}
	vals := make(map[ssa.Value]int64, len(args)+32)
	for i, p := range fn.Params {
		vals[p] = args[i]
	}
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
	case *ssa.UnOp:
		return 0, false, evalScalarUnOp(ins, vals)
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

func evalScalarUnOp(ins *ssa.UnOp, vals map[ssa.Value]int64) error {
	x, err := concreteVal(ins.X, vals)
	if err != nil {
		return err
	}
	if ins.Op != token.XOR {
		return fmt.Errorf("unsupported scalar UnOp %s", ins.Op)
	}
	vals[ins] = evalConvertConcrete(^x, ins.Type())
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
	case types.Int8:
		return int64(int8(v)) //nolint:gosec // exact Go SSA cast semantics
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
	case token.OR:
		return x | y, nil
	case token.XOR:
		return x ^ y, nil
	default:
		return evalShiftOpRaw(op, x, y, signed)
	}
}

func evalShiftOpRaw(op token.Token, x, y int64, signed bool) (int64, error) {
	switch op {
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

func checkMontgomeryOracle(eval scalarEvalFunc) error {
	samples := []int64{-109084672, -109084671, -3329 * 3329, -65536, -3329, -1, 0, 1, 3329, 65536, 123456, 109084671}
	for _, a := range samples {
		r, err := eval(a)
		if err != nil {
			return err
		}
		if r <= -3329 || r >= 3329 || ((r*65536-a)%3329) != 0 {
			return fmt.Errorf("MontgomeryReduce(%d) = %d violates Layer-0 spec", a, r)
		}
	}
	return nil
}

func checkBarrettOracle(eval scalarEvalFunc) error {
	for a := int64(-32768); a <= 32767; a++ {
		r, err := eval(a)
		if err != nil {
			return err
		}
		if r < -1664 || r > 1664 || ((a-r)%3329) != 0 {
			return fmt.Errorf("BarrettReduce(%d) = %d violates Layer-0 spec", a, r)
		}
	}
	return nil
}

func checkMLKEMCanonOracle(eval scalarEvalFunc) error {
	for a := int64(-32768); a <= 32767; a++ {
		r, err := eval(a)
		if err != nil {
			return err
		}
		if r < 0 || r >= 3329 || ((a-r)%3329) != 0 {
			return fmt.Errorf("MLKEMCanonicalize(%d) = %d violates Layer-0 spec", a, r)
		}
	}
	return nil
}

func checkCompressOracle(eval scalarEvalFunc, d uint) error {
	mask := (int64(1) << d) - 1
	scale := int64(1) << (d + 1)
	for x := range int64(3329) {
		got, err := eval(x)
		if err != nil {
			return err
		}
		want := ((x*scale + 3329) / 6658) & mask
		if got != want {
			return fmt.Errorf("Compress%d(%d) = %d, want %d", d, x, got, want)
		}
	}
	return nil
}

func checkDecompressOracle(eval scalarEvalFunc, d uint) error {
	limit := int64(1) << d
	bias := int64(1) << (d - 1)
	for y := range limit {
		got, err := eval(y)
		if err != nil {
			return err
		}
		want := (y*3329 + bias) >> d
		if got != want {
			return fmt.Errorf("Decompress%d(%d) = %d, want %d", d, y, got, want)
		}
	}
	return nil
}

func checkMLDSAMontgomeryOracle(eval scalarEvalFunc) error {
	samples := []int64{
		-17996808470921216, -17996808470921215, -17996804184334337,
		-8380417 * 8380417, -4294967296, -8380417, -1, 0, 1,
		8380417, 4294967296, 1234567890123, 17996804175953920, 17996808470921215,
	}
	for _, a := range samples {
		r, err := eval(a)
		if err != nil {
			return err
		}
		const rModQ = 4193792 // 2^32 mod 8380417
		rem := (r*rModQ - (a % 8380417)) % 8380417
		if r <= -8380417 || r >= 8380417 || rem != 0 {
			return fmt.Errorf("MLDSAMontgomeryReduce(%d) = %d violates Layer-0 spec", a, r)
		}
	}
	return nil
}

func checkMLDSAReduce32Oracle(eval scalarEvalFunc) error {
	samples := []int64{
		-2147483648, -2147483647, -2143289345, -2143289344, -2143289343,
		-100000000, -8380417, -4190209, -4190208, -1, 0, 1,
		4190208, 4190209, 8380417, 100000000, 2143289343,
	}
	for _, a := range samples {
		r, err := eval(a)
		if err != nil {
			return err
		}
		if r < -6283009 || r > 6283008 || ((a-r)%8380417) != 0 {
			return fmt.Errorf("MLDSAReduce32(%d) = %d violates Layer-0 spec", a, r)
		}
	}
	return nil
}

func checkMLDSAFreezeOracle(eval scalarEvalFunc) error {
	samples := []int64{
		-2147483648, -2143289344, -8380417, -1, 0, 1, 8380416, 8380417, 2143289343,
	}
	for _, a := range samples {
		r, err := eval(a)
		if err != nil {
			return err
		}
		if r < 0 || r >= 8380417 || ((a-r)%8380417) != 0 {
			return fmt.Errorf("MLDSAFreeze(%d) = %d violates Layer-0 spec", a, r)
		}
	}
	return nil
}

func checkMLDSAPower2RoundOracle(eval scalarEvalFunc) error {
	samples := []int64{0, 1, 4095, 4096, 4097, 8191, 8192, 4190208, 8380415, 8380416}
	for _, a := range samples {
		packed, err := eval(a)
		if err != nil {
			return err
		}
		u := uint64(packed) //nolint:gosec // packed (a1, a0) bit-pattern
		a1 := int64(u >> 32)
		a0 := int64(int32(uint32(u))) //nolint:gosec // signed 32-bit low half
		if (a1<<13)+a0 != a || a1 < 0 || a1 >= 1024 || a0 < -4095 || a0 > 4096 {
			return fmt.Errorf("MLDSAPower2RoundPacked(%d) = (%d, %d) violates FIPS 204", a, a1, a0)
		}
	}
	return nil
}

func refDecompose(r, gamma2 int64) (int64, int64) {
	const q = 8380417
	r0 := r % (2 * gamma2)
	if r0 > gamma2 {
		r0 -= 2 * gamma2
	}
	if r-r0 == q-1 {
		return 0, r0 - 1
	}
	return (r - r0) / (2 * gamma2), r0
}

func mldsaDecomposeSamples(gamma2 int64) []int64 {
	return []int64{
		0, 1, gamma2 - 1, gamma2, gamma2 + 1, 2 * gamma2,
		2*gamma2 + 1, 4190208, 4190209,
		8380416 - gamma2 - 1, 8380416 - gamma2, 8380416 - gamma2 + 1,
		8380415, 8380416,
	}
}

func checkMLDSADecomposeOracle(eval scalarEvalFunc, gamma2 int64) error {
	for _, r := range mldsaDecomposeSamples(gamma2) {
		packed, err := eval(r)
		if err != nil {
			return err
		}
		u := uint64(packed) //nolint:gosec // packed (r1, r0)
		got1 := int64(u >> 32)
		got0 := int64(int32(uint32(u))) //nolint:gosec // signed 32-bit low half
		want1, want0 := refDecompose(r, gamma2)
		if got1 != want1 || got0 != want0 {
			return fmt.Errorf("MLDSADecompose%d(%d) = (%d,%d), want (%d,%d)", gamma2, r, got1, got0, want1, want0)
		}
	}
	return nil
}

func refUseHint(hint, r1, r0, m int64) int64 {
	if hint == 0 {
		return r1
	}
	if r0 > 0 {
		return (r1 + 1) % m
	}
	return (r1 + m - 1) % m
}

func checkMLDSAUseHintOracle(eval scalarEvalFunc, gamma2 int64) error {
	m := int64(8380416) / (2 * gamma2)
	for _, r := range mldsaDecomposeSamples(gamma2) {
		r1, r0 := refDecompose(r, gamma2)
		for _, hint := range []int64{0, 1} {
			got, err := eval(hint, r)
			if err != nil {
				return err
			}
			want := refUseHint(hint, r1, r0, m)
			if got != want {
				return fmt.Errorf("MLDSAUseHint%d(%d, %d) = %d, want %d", gamma2, hint, r, got, want)
			}
		}
	}
	return nil
}

func evalGF2Xor8SSA(fn *ssa.Function) error {
	target, err := strictForwardingCallee(fn)
	if err != nil {
		return err
	}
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

// strictForwardingCallee returns sub if fn is strictly a 1-to-1 parameter forwarding wrapper
// (single Call to a PureGo callee with identical argument order followed immediately by Return),
// returns fn unchanged if fn contains no PureGo delegate call, and fails closed otherwise.
func strictForwardingCallee(fn *ssa.Function) (*ssa.Function, error) {
	if len(fn.Blocks) != 1 {
		return fn, nil
	}
	var nonDebug []ssa.Instruction
	var call *ssa.Call
	for _, instr := range fn.Blocks[0].Instrs {
		if _, ok := instr.(*ssa.DebugRef); ok {
			continue
		}
		nonDebug = append(nonDebug, instr)
		if c, ok := instr.(*ssa.Call); ok {
			if sub, ok := c.Call.Value.(*ssa.Function); ok && strings.HasSuffix(sub.Name(), "PureGo") {
				call = c
			}
		}
	}
	if call == nil {
		return fn, nil
	}
	return validateForwardingWrapper(fn, nonDebug, call)
}

func validateForwardingWrapper(fn *ssa.Function, nonDebug []ssa.Instruction, call *ssa.Call) (*ssa.Function, error) {
	if len(nonDebug) != 2 || nonDebug[0] != call {
		return nil, fmt.Errorf("delegate wrapper %s has extra instructions besides forwarding call", fn.Name())
	}
	ret, ok := nonDebug[1].(*ssa.Return)
	if !ok {
		return nil, fmt.Errorf("delegate wrapper %s does not immediately return", fn.Name())
	}
	sub, ok := call.Call.Value.(*ssa.Function)
	if !ok {
		return nil, fmt.Errorf("delegate wrapper %s non-function callee", fn.Name())
	}
	if err := checkForwardedArgsAndRet(fn, sub, call, ret); err != nil {
		return nil, err
	}
	return sub, nil
}

func checkForwardedArgsAndRet(fn, sub *ssa.Function, call *ssa.Call, ret *ssa.Return) error {
	if len(call.Call.Args) != len(fn.Params) || len(sub.Params) != len(fn.Params) {
		return fmt.Errorf("delegate wrapper %s parameter arity mismatch", fn.Name())
	}
	for i, arg := range call.Call.Args {
		if arg != fn.Params[i] {
			return fmt.Errorf("delegate wrapper %s arg %d does not forward param %d in order", fn.Name(), i, i)
		}
	}
	if len(ret.Results) > 0 && (len(ret.Results) != 1 || ret.Results[0] != call) {
		return fmt.Errorf("delegate wrapper %s alters return value", fn.Name())
	}
	return nil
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
	d, ok := constInt64(ins.Call.Args[1])
	if !ok || d%8 != 0 {
		return fmt.Errorf("unsupported unsafe.Add offset")
	}
	loc := ex.ptrs[ins.Call.Args[0]]
	ex.ptrs[ins] = ptrLoc{arr: loc.arr, idx: loc.idx + int(d/8)}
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
