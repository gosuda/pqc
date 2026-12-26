package verify

import (
	"fmt"
	"math/big"
	"slices"
)

// EvalLLVMScalar executes a parsed LLVM IR scalar function concretely on args,
// enforcing every LLVM poison/UB flag (nsw, nuw, exact, disjoint, nneg, samesign, shift bounds).
func EvalLLVMScalar(fn *LLVMFunc, args ...int64) (*big.Int, error) {
	promoted, err := promoteLocalAllocas(fn)
	if err != nil {
		return nil, fmt.Errorf("@%s mem2reg: %w", fn.Name, err)
	}
	fn = promoted
	if len(args) != len(fn.Params) {
		return nil, fmt.Errorf("@%s arg count mismatch: got %d, want %d", fn.Name, len(args), len(fn.Params))
	}
	vals := make(map[string]*big.Int, len(fn.Params)+len(fn.Insts))
	for i, p := range fn.Params {
		vals[p.Name] = maskToBits(big.NewInt(args[i]), p.Bits)
	}
	for _, inst := range fn.Insts {
		v, err := evalLLVMInstConcrete(inst, vals)
		if err != nil {
			return nil, fmt.Errorf("@%s %s: %w", fn.Name, inst.Dst, err)
		}
		vals[inst.Dst] = v
	}
	return llvmOperandBig(fn.RetVal, fn.RetBits, vals)
}

func maskToBits(v *big.Int, bits int64) *big.Int {
	mod := new(big.Int).Lsh(big.NewInt(1), uint(bits)) //nolint:gosec // bits in [1, 128]
	return new(big.Int).Mod(v, mod)
}

func toSignedBig(u *big.Int, bits int64) *big.Int {
	half := new(big.Int).Lsh(big.NewInt(1), uint(bits-1)) //nolint:gosec // bits >= 1
	if u.Cmp(half) >= 0 {
		mod := new(big.Int).Lsh(big.NewInt(1), uint(bits)) //nolint:gosec // bits in [1, 128]
		return new(big.Int).Sub(u, mod)
	}
	return new(big.Int).Set(u)
}

func llvmOperandBig(tok string, bits int64, vals map[string]*big.Int) (*big.Int, error) {
	if v, ok := vals[tok]; ok {
		return v, nil
	}
	if tok == "true" {
		return big.NewInt(1), nil
	}
	if tok == "false" {
		return big.NewInt(0), nil
	}
	v, ok := new(big.Int).SetString(tok, 10)
	if !ok {
		return nil, fmt.Errorf("unbound LLVM value %q", tok)
	}
	return maskToBits(v, bits), nil
}

func evalLLVMInstConcrete(inst LLVMInst, vals map[string]*big.Int) (*big.Int, error) {
	switch inst.Op {
	case "add", "sub", "mul", "shl", "lshr", "ashr", "and", "or", "xor":
		return evalLLVMBinOpConcrete(inst, vals)
	case "trunc", "sext", "zext":
		return evalLLVMCastConcrete(inst, vals)
	case "icmp":
		return evalLLVMICmpConcrete(inst, vals)
	case "select":
		return evalLLVMSelectConcrete(inst, vals)
	default:
		return nil, fmt.Errorf("unsupported op %s", inst.Op)
	}
}

func evalLLVMBinOpConcrete(inst LLVMInst, vals map[string]*big.Int) (*big.Int, error) {
	a, err1 := llvmOperandBig(inst.Args[0], inst.Bits, vals)
	b, err2 := llvmOperandBig(inst.Args[1], inst.Bits, vals)
	if err1 != nil || err2 != nil {
		return nil, fmt.Errorf("unresolved operand in %s", inst.Op)
	}
	raw, err := computeLLVMBinOpRaw(inst, a, b)
	if err != nil {
		return nil, err
	}
	res := maskToBits(raw, inst.Bits)
	if err := checkLLVMBinOpUB(inst, a, b, res); err != nil {
		return nil, err
	}
	return res, nil
}

func computeLLVMBinOpRaw(inst LLVMInst, a, b *big.Int) (*big.Int, error) {
	switch inst.Op {
	case "add":
		return new(big.Int).Add(a, b), nil
	case "sub":
		return new(big.Int).Sub(a, b), nil
	case "mul":
		return new(big.Int).Mul(a, b), nil
	case "and":
		return new(big.Int).And(a, b), nil
	case "or":
		return new(big.Int).Or(a, b), nil
	case "xor":
		return new(big.Int).Xor(a, b), nil
	case "shl", "lshr", "ashr":
		return computeLLVMShiftRaw(inst, a, b)
	default:
		return nil, fmt.Errorf("unknown binop %s", inst.Op)
	}
}

func computeLLVMShiftRaw(inst LLVMInst, a, b *big.Int) (*big.Int, error) {
	if b.Sign() < 0 || b.Cmp(big.NewInt(inst.Bits)) >= 0 {
		return nil, fmt.Errorf("LLVM shift UB: shift %s >= width %d", b, inst.Bits)
	}
	sh := uint(b.Uint64())
	switch inst.Op {
	case "shl":
		return new(big.Int).Lsh(a, sh), nil
	case "lshr":
		return new(big.Int).Rsh(a, sh), nil
	case "ashr":
		return new(big.Int).Rsh(toSignedBig(a, inst.Bits), sh), nil
	default:
		return nil, fmt.Errorf("unknown shift %s", inst.Op)
	}
}

func checkLLVMBinOpUB(inst LLVMInst, a, b, res *big.Int) error {
	if inst.Op == "or" && slices.Contains(inst.Flags, "disjoint") && new(big.Int).And(a, b).Sign() != 0 {
		return fmt.Errorf("LLVM or disjoint UB violation")
	}
	if (inst.Op == "lshr" || inst.Op == "ashr") && slices.Contains(inst.Flags, "exact") {
		sh := uint(b.Uint64())
		if maskToBits(new(big.Int).Lsh(res, sh), inst.Bits).Cmp(a) != 0 {
			return fmt.Errorf("LLVM %s exact UB violation", inst.Op)
		}
	}
	return checkLLVMArithUB(inst, a, b, res)
}

func checkLLVMArithUB(inst LLVMInst, a, b, res *big.Int) error {
	if inst.Op == "shl" {
		return checkLLVMShiftLeftUB(inst, a, b, res)
	}
	if inst.Op != "add" && inst.Op != "sub" && inst.Op != "mul" {
		return nil
	}
	if slices.Contains(inst.Flags, "nsw") {
		sa, sb := toSignedBig(a, inst.Bits), toSignedBig(b, inst.Bits)
		exact := applyExactArith(inst.Op, sa, sb)
		if exact.Cmp(toSignedBig(res, inst.Bits)) != 0 {
			return fmt.Errorf("LLVM %s nsw signed overflow UB: exact=%s, res=%s", inst.Op, exact, toSignedBig(res, inst.Bits))
		}
	}
	if slices.Contains(inst.Flags, "nuw") {
		exact := applyExactArith(inst.Op, a, b)
		if exact.Cmp(res) != 0 {
			return fmt.Errorf("LLVM %s nuw unsigned overflow UB: exact=%s, res=%s", inst.Op, exact, res)
		}
	}
	return nil
}

func checkLLVMShiftLeftUB(inst LLVMInst, a, b, res *big.Int) error {
	sh := uint(b.Uint64())
	if slices.Contains(inst.Flags, "nsw") {
		back := new(big.Int).Rsh(toSignedBig(res, inst.Bits), sh)
		if back.Cmp(toSignedBig(a, inst.Bits)) != 0 {
			return fmt.Errorf("LLVM shl nsw signed shift overflow UB")
		}
	}
	if slices.Contains(inst.Flags, "nuw") {
		back := new(big.Int).Rsh(res, sh)
		if back.Cmp(a) != 0 {
			return fmt.Errorf("LLVM shl nuw unsigned shift overflow UB")
		}
	}
	return nil
}

func applyExactArith(op string, a, b *big.Int) *big.Int {
	switch op {
	case "add":
		return new(big.Int).Add(a, b)
	case "sub":
		return new(big.Int).Sub(a, b)
	default:
		return new(big.Int).Mul(a, b)
	}
}

func evalLLVMCastConcrete(inst LLVMInst, vals map[string]*big.Int) (*big.Int, error) {
	a, err := llvmOperandBig(inst.Args[0], inst.SrcBits, vals)
	if err != nil {
		return nil, err
	}
	switch inst.Op {
	case "trunc":
		return evalLLVMTruncConcrete(inst, a)
	case "sext":
		return maskToBits(toSignedBig(a, inst.SrcBits), inst.Bits), nil
	case "zext":
		if slices.Contains(inst.Flags, "nneg") && toSignedBig(a, inst.SrcBits).Sign() < 0 {
			return nil, fmt.Errorf("LLVM zext nneg UB")
		}
		return maskToBits(a, inst.Bits), nil
	default:
		return nil, fmt.Errorf("unknown cast %s", inst.Op)
	}
}

func evalLLVMTruncConcrete(inst LLVMInst, a *big.Int) (*big.Int, error) {
	res := maskToBits(a, inst.Bits)
	if slices.Contains(inst.Flags, "nuw") && res.Cmp(a) != 0 {
		return nil, fmt.Errorf("LLVM trunc nuw UB")
	}
	if slices.Contains(inst.Flags, "nsw") && toSignedBig(res, inst.Bits).Cmp(toSignedBig(a, inst.SrcBits)) != 0 {
		return nil, fmt.Errorf("LLVM trunc nsw UB")
	}
	return res, nil
}

func evalLLVMICmpConcrete(inst LLVMInst, vals map[string]*big.Int) (*big.Int, error) {
	a, err1 := llvmOperandBig(inst.Args[0], inst.SrcBits, vals)
	b, err2 := llvmOperandBig(inst.Args[1], inst.SrcBits, vals)
	if err1 != nil || err2 != nil {
		return nil, fmt.Errorf("unresolved icmp operands")
	}
	if slices.Contains(inst.Flags, "samesign") && (toSignedBig(a, inst.SrcBits).Sign() < 0) != (toSignedBig(b, inst.SrcBits).Sign() < 0) {
		return nil, fmt.Errorf("LLVM icmp samesign UB violation")
	}
	ok, err := evalLLVMICmpPred(inst.Pred, a, b, inst.SrcBits)
	if err != nil {
		return nil, err
	}
	if ok {
		return big.NewInt(1), nil
	}
	return big.NewInt(0), nil
}

func evalLLVMICmpPred(pred string, a, b *big.Int, bits int64) (bool, error) {
	switch pred {
	case "eq":
		return a.Cmp(b) == 0, nil
	case "ne":
		return a.Cmp(b) != 0, nil
	case "ult":
		return a.Cmp(b) < 0, nil
	case "ule":
		return a.Cmp(b) <= 0, nil
	case "ugt":
		return a.Cmp(b) > 0, nil
	case "uge":
		return a.Cmp(b) >= 0, nil
	default:
		return evalLLVMSignedICmp(pred, toSignedBig(a, bits), toSignedBig(b, bits))
	}
}

func evalLLVMSignedICmp(pred string, sa, sb *big.Int) (bool, error) {
	switch pred {
	case "slt":
		return sa.Cmp(sb) < 0, nil
	case "sle":
		return sa.Cmp(sb) <= 0, nil
	case "sgt":
		return sa.Cmp(sb) > 0, nil
	case "sge":
		return sa.Cmp(sb) >= 0, nil
	default:
		return false, fmt.Errorf("unsupported icmp pred %q", pred)
	}
}

func evalLLVMSelectConcrete(inst LLVMInst, vals map[string]*big.Int) (*big.Int, error) {
	c, err0 := llvmOperandBig(inst.Args[0], 1, vals)
	t, err1 := llvmOperandBig(inst.Args[1], inst.Bits, vals)
	f, err2 := llvmOperandBig(inst.Args[2], inst.Bits, vals)
	if err0 != nil || err1 != nil || err2 != nil {
		return nil, fmt.Errorf("unresolved select operands")
	}
	if c.Sign() != 0 {
		return t, nil
	}
	return f, nil
}
