package verify

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math/big"
	"strings"

	"golang.org/x/tools/go/ssa"
)

type bigInterval struct {
	lo *big.Int
	hi *big.Int
}

func newBigInterval(lo, hi int64) bigInterval {
	return bigInterval{lo: big.NewInt(lo), hi: big.NewInt(hi)}
}

func typeDefaultBigInterval(t types.Type, wordBits int) bigInterval {
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return bigInterval{lo: new(big.Int).Lsh(big.NewInt(-1), 64), hi: new(big.Int).Lsh(big.NewInt(1), 64)}
	}
	if iv, ok := signedDefaultInterval(b.Kind(), wordBits); ok {
		return iv
	}
	return unsignedDefaultInterval(b.Kind(), wordBits)
}

func signedDefaultInterval(k types.BasicKind, wordBits int) (bigInterval, bool) {
	switch k {
	case types.Int8:
		return newBigInterval(-128, 127), true
	case types.Int16:
		return newBigInterval(-32768, 32767), true
	case types.Int32:
		return newBigInterval(-2147483648, 2147483647), true
	case types.Int64:
		return newBigInterval(-1<<63, 1<<63-1), true
	case types.Int:
		if wordBits == 32 {
			return newBigInterval(-2147483648, 2147483647), true
		}
		return newBigInterval(-1<<63, 1<<63-1), true
	default:
		return bigInterval{}, false
	}
}

func unsignedDefaultInterval(k types.BasicKind, wordBits int) bigInterval {
	switch k {
	case types.Uint8:
		return newBigInterval(0, 255)
	case types.Uint16:
		return newBigInterval(0, 65535)
	case types.Uint32:
		return newBigInterval(0, 4294967295)
	case types.Uint64:
		hi := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 64), big.NewInt(1))
		return bigInterval{lo: big.NewInt(0), hi: hi}
	case types.Uint, types.Uintptr:
		if wordBits == 32 {
			return newBigInterval(0, 4294967295)
		}
		hi := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 64), big.NewInt(1))
		return bigInterval{lo: big.NewInt(0), hi: hi}
	default:
		return newBigInterval(-1<<62, 1<<62)
	}
}

func typeBitWidth(t types.Type) int64 {
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return 0
	}
	switch b.Kind() {
	case types.Int8, types.Uint8:
		return 8
	case types.Int16, types.Uint16:
		return 16
	case types.Int32, types.Uint32:
		return 32
	case types.Int64, types.Uint64:
		return 64
	default:
		return 0
	}
}

// validateAndParseAllPreconds strictly parses every precondition in ks.Preconds,
// rejects malformed strings or unknown parameter names, intersects multiple bounds,
// and ensures every bound fits inside the parameter's Go type range.
func validateAndParseAllPreconds(fn *ssa.Function, ks KernelSpec, wordBits int) (map[*ssa.Parameter]bigInterval, error) {
	byName := make(map[string]*ssa.Parameter, len(fn.Params))
	out := make(map[*ssa.Parameter]bigInterval, len(fn.Params))
	for _, p := range fn.Params {
		byName[p.Name()] = p
		out[p] = typeDefaultBigInterval(p.Type(), wordBits)
	}
	for _, raw := range ks.Preconds {
		name, iv, err := parseOnePrecond(raw)
		if err != nil {
			return nil, err
		}
		p, ok := byName[name]
		if !ok {
			return nil, fmt.Errorf("precondition %q references unknown parameter %q in %s", raw, name, ks.Name)
		}
		typeBounds := typeDefaultBigInterval(p.Type(), wordBits)
		if iv.lo.Cmp(typeBounds.lo) < 0 || iv.hi.Cmp(typeBounds.hi) > 0 {
			return nil, fmt.Errorf("precondition %q exceeds Go type bounds of %s", raw, p.Type())
		}
		merged, err := intersectBigIntervals(out[p], iv)
		if err != nil {
			return nil, fmt.Errorf("conflicting preconditions on %q: %w", name, err)
		}
		out[p] = merged
	}
	return out, nil
}

func parseOnePrecond(raw string) (string, bigInterval, error) {
	fields := strings.Fields(raw)
	if len(fields) != 5 {
		return "", bigInterval{}, fmt.Errorf("malformed precondition %q (expected 'lo op param op hi')", raw)
	}
	loVal, ok1 := new(big.Int).SetString(fields[0], 10)
	hiVal, ok2 := new(big.Int).SetString(fields[4], 10)
	if !ok1 || !ok2 {
		return "", bigInterval{}, fmt.Errorf("invalid integer bounds in precondition %q", raw)
	}
	loAdj, okLo := adjustLowerBoundBig(loVal, fields[1])
	hiAdj, okHi := adjustUpperBoundBig(hiVal, fields[3])
	if !okLo || !okHi || loAdj.Cmp(hiAdj) > 0 {
		return "", bigInterval{}, fmt.Errorf("invalid or empty precondition %q", raw)
	}
	return fields[2], bigInterval{lo: loAdj, hi: hiAdj}, nil
}

func intersectBigIntervals(a, b bigInterval) (bigInterval, error) {
	lo := a.lo
	if b.lo.Cmp(lo) > 0 {
		lo = b.lo
	}
	hi := a.hi
	if b.hi.Cmp(hi) < 0 {
		hi = b.hi
	}
	if lo.Cmp(hi) > 0 {
		return bigInterval{}, fmt.Errorf("empty intersection [%s, %s]", lo, hi)
	}
	return bigInterval{lo: new(big.Int).Set(lo), hi: new(big.Int).Set(hi)}, nil
}

func adjustLowerBoundBig(val *big.Int, op string) (*big.Int, bool) {
	switch op {
	case "<=":
		return new(big.Int).Set(val), true
	case "<":
		return new(big.Int).Add(val, big.NewInt(1)), true
	default:
		return nil, false
	}
}

func adjustUpperBoundBig(val *big.Int, op string) (*big.Int, bool) {
	switch op {
	case "<=":
		return new(big.Int).Set(val), true
	case "<":
		return new(big.Int).Sub(val, big.NewInt(1)), true
	default:
		return nil, false
	}
}

func constBigInt(v ssa.Value) (*big.Int, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil || c.Value.Kind() != constant.Int {
		return nil, false
	}
	if n, exact := constant.Int64Val(c.Value); exact {
		return big.NewInt(n), true
	}
	if u, exact := constant.Uint64Val(c.Value); exact {
		return new(big.Int).SetUint64(u), true
	}
	return nil, false
}

func lookupBigInterval(v ssa.Value, intervals map[ssa.Value]bigInterval, wordBits int) bigInterval {
	if c, ok := constBigInt(v); ok {
		return bigInterval{lo: c, hi: c}
	}
	if iv, ok := intervals[v]; ok {
		return iv
	}
	return typeDefaultBigInterval(v.Type(), wordBits)
}

func convertBigInterval(src ssa.Value, dst types.Type, intervals map[ssa.Value]bigInterval, wordBits int) bigInterval {
	srcIV := lookupBigInterval(src, intervals, wordBits)
	dstBounds := typeDefaultBigInterval(dst, wordBits)
	if srcIV.lo.Cmp(dstBounds.lo) >= 0 && srcIV.hi.Cmp(dstBounds.hi) <= 0 {
		return srcIV
	}
	return dstBounds
}

func evalUnaryNegInterval(ins *ssa.UnOp, intervals map[ssa.Value]bigInterval, wrapAllowed map[string]bool, wordBits int) (bigInterval, error) {
	b, ok := ins.Type().Underlying().(*types.Basic)
	if !ok {
		return typeDefaultBigInterval(ins.Type(), wordBits), nil
	}
	x := lookupBigInterval(ins.X, intervals, wordBits)
	bounds := typeDefaultBigInterval(ins.Type(), wordBits)
	res := bigInterval{lo: new(big.Int).Neg(x.hi), hi: new(big.Int).Neg(x.lo)}
	return finalizeInterval("neg:"+b.Name(), res, bounds, wrapAllowed)
}

func evalAndBigInterval(x, y, bounds bigInterval) bigInterval {
	if y.lo.Cmp(y.hi) == 0 && y.lo.Sign() >= 0 {
		return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(y.lo)}
	}
	if x.lo.Sign() >= 0 && y.lo.Sign() >= 0 {
		hi := x.hi
		if y.hi.Cmp(hi) < 0 {
			hi = y.hi
		}
		return bigInterval{lo: big.NewInt(0), hi: new(big.Int).Set(hi)}
	}
	return bounds
}

func evalBinOpBigInterval(ins *ssa.BinOp, intervals map[ssa.Value]bigInterval, wrapAllowed map[string]bool, wordBits int) (bigInterval, error) {
	b, ok := ins.Type().Underlying().(*types.Basic)
	if !ok {
		return typeDefaultBigInterval(ins.Type(), wordBits), nil
	}
	x := lookupBigInterval(ins.X, intervals, wordBits)
	y := lookupBigInterval(ins.Y, intervals, wordBits)
	bounds := typeDefaultBigInterval(ins.Type(), wordBits)

	switch ins.Op {
	case token.ADD:
		res := bigInterval{lo: new(big.Int).Add(x.lo, y.lo), hi: new(big.Int).Add(x.hi, y.hi)}
		return finalizeInterval("add:"+b.Name(), res, bounds, wrapAllowed)
	case token.SUB:
		res := bigInterval{lo: new(big.Int).Sub(x.lo, y.hi), hi: new(big.Int).Sub(x.hi, y.lo)}
		return finalizeInterval("sub:"+b.Name(), res, bounds, wrapAllowed)
	case token.MUL:
		return finalizeInterval("mul:"+b.Name(), mulBigIntervals(x, y), bounds, wrapAllowed)
	case token.SHL, token.SHR:
		return evalShiftBigInterval(ins, x, y, wrapAllowed)
	case token.AND:
		return evalAndBigInterval(x, y, bounds), nil
	case token.XOR:
		return evalXorBigInterval(x, y, bounds, isSignedBasic(ins.Type())), nil
	default:
		return bounds, nil
	}
}

func evalXorBigInterval(x, y, bounds bigInterval, signed bool) bigInterval {
	if !signed {
		return bounds
	}
	if x.lo.Cmp(bounds.lo) < 0 || x.hi.Cmp(bounds.hi) > 0 || y.lo.Cmp(bounds.lo) < 0 || y.hi.Cmp(bounds.hi) > 0 {
		return bounds
	}
	if iv, ok := xorSignedSignMask(x, y); ok {
		return iv
	}
	if iv, ok := xorSignedSignMask(y, x); ok {
		return iv
	}
	return bounds
}

func xorSignedSignMask(val, mask bigInterval) (bigInterval, bool) {
	negOne := big.NewInt(-1)
	zero := big.NewInt(0)
	if mask.lo.Cmp(negOne) < 0 || mask.hi.Cmp(zero) > 0 {
		return bigInterval{}, false
	}
	lo := new(big.Int).Set(val.lo)
	hi := new(big.Int).Set(val.hi)
	if mask.lo.Cmp(negOne) == 0 {
		invLo := new(big.Int).Sub(new(big.Int).Neg(val.hi), big.NewInt(1))
		invHi := new(big.Int).Sub(new(big.Int).Neg(val.lo), big.NewInt(1))
		if mask.hi.Cmp(negOne) == 0 {
			return bigInterval{lo: invLo, hi: invHi}, true
		}
		if invLo.Cmp(lo) < 0 {
			lo = invLo
		}
		if invHi.Cmp(hi) > 0 {
			hi = invHi
		}
	}
	return bigInterval{lo: lo, hi: hi}, true
}

func mulBigIntervals(x, y bigInterval) bigInterval {
	prods := [4]*big.Int{
		new(big.Int).Mul(x.lo, y.lo),
		new(big.Int).Mul(x.lo, y.hi),
		new(big.Int).Mul(x.hi, y.lo),
		new(big.Int).Mul(x.hi, y.hi),
	}
	lo, hi := prods[0], prods[0]
	for _, p := range prods[1:] {
		if p.Cmp(lo) < 0 {
			lo = p
		}
		if p.Cmp(hi) > 0 {
			hi = p
		}
	}
	return bigInterval{lo: lo, hi: hi}
}

func evalShiftBigInterval(ins *ssa.BinOp, x, y bigInterval, wrapAllowed map[string]bool) (bigInterval, error) {
	b, ok := ins.Type().Underlying().(*types.Basic)
	if !ok {
		return typeDefaultBigInterval(ins.Type(), 64), fmt.Errorf("non-basic shift type %s", ins.Type())
	}
	bounds := typeDefaultBigInterval(ins.Type(), 64)
	width := typeBitWidth(ins.Type())
	if width == 0 || y.lo.Cmp(y.hi) != 0 {
		return bounds, fmt.Errorf("non-constant shift count on %s", b.Name())
	}
	shift := y.lo.Int64()
	if shift < 0 || shift >= width {
		return bounds, fmt.Errorf("shift count %d outside [0, %d) for %s", shift, width, b.Name())
	}
	shiftU := uint(shift)
	if ins.Op == token.SHR {
		return bigInterval{
			lo: new(big.Int).Rsh(x.lo, shiftU),
			hi: new(big.Int).Rsh(x.hi, shiftU),
		}, nil
	}
	res := bigInterval{
		lo: new(big.Int).Lsh(x.lo, shiftU),
		hi: new(big.Int).Lsh(x.hi, shiftU),
	}
	return finalizeInterval("shl:"+b.Name(), res, bounds, wrapAllowed)
}

func finalizeInterval(opKey string, res, bounds bigInterval, wrapAllowed map[string]bool) (bigInterval, error) {
	outOfRange := res.lo.Cmp(bounds.lo) < 0 || res.hi.Cmp(bounds.hi) > 0
	if !outOfRange {
		return res, nil
	}
	if wrapAllowed[opKey] {
		return bounds, nil
	}
	return bounds, fmt.Errorf("arithmetic overflow in %s: [%s, %s] outside [%s, %s]",
		opKey, res.lo.String(), res.hi.String(), bounds.lo.String(), bounds.hi.String())
}
