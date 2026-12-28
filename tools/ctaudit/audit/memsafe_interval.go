package audit

import (
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"

	"golang.org/x/tools/go/ssa"
)

const maxEnumSize = 16

// intDomain represents a sound over-approximation of an integer value:
// an interval [minVal, maxVal], disequality flags (!=0, !=-1), and an optional small exact enum.
type intDomain struct {
	hasMin    bool
	hasMax    bool
	minVal    int64
	maxVal    int64
	notZero   bool
	notNegOne bool
	hasEnum   bool
	enum      []int64
}

func domainTop() intDomain {
	return intDomain{}
}

func domainConst(v int64) intDomain {
	return intDomain{
		hasMin:    true,
		hasMax:    true,
		minVal:    v,
		maxVal:    v,
		notZero:   v != 0,
		notNegOne: v != -1,
		hasEnum:   true,
		enum:      []int64{v},
	}
}

func domainRange(lo, hi int64) intDomain {
	if lo > hi {
		return domainTop()
	}
	d := intDomain{
		hasMin:    true,
		hasMax:    true,
		minVal:    lo,
		maxVal:    hi,
		notZero:   lo > 0 || hi < 0,
		notNegOne: lo > -1 || hi < -1,
	}
	if lo == hi {
		d.hasEnum = true
		d.enum = []int64{lo}
	}
	return d
}

func domainGe(lo int64) intDomain {
	return intDomain{
		hasMin:    true,
		minVal:    lo,
		notZero:   lo > 0,
		notNegOne: lo > -1,
	}
}

func domainLe(hi int64) intDomain {
	return intDomain{
		hasMax:    true,
		maxVal:    hi,
		notZero:   hi < 0,
		notNegOne: hi < -1,
	}
}

func domainEnum(vals []int64) intDomain {
	if len(vals) == 0 || len(vals) > maxEnumSize {
		return domainTop()
	}
	cp := slices.Clone(vals)
	slices.Sort(cp)
	cp = slices.Compact(cp)
	return intDomain{
		hasMin:    true,
		hasMax:    true,
		minVal:    cp[0],
		maxVal:    cp[len(cp)-1],
		notZero:   !slices.Contains(cp, 0),
		notNegOne: !slices.Contains(cp, -1),
		hasEnum:   true,
		enum:      cp,
	}
}

var basicTypeDomains = map[types.BasicKind]intDomain{
	types.Uint8:   domainRange(0, math.MaxUint8),
	types.Uint16:  domainRange(0, math.MaxUint16),
	types.Uint32:  domainRange(0, math.MaxUint32),
	types.Uint:    domainGe(0),
	types.Uint64:  domainGe(0),
	types.Uintptr: domainGe(0),
	types.Int8:    domainRange(math.MinInt8, math.MaxInt8),
	types.Int16:   domainRange(math.MinInt16, math.MaxInt16),
	types.Int32:   domainRange(math.MinInt32, math.MaxInt32),
	types.Int:     domainRange(math.MinInt64, math.MaxInt64),
	types.Int64:   domainRange(math.MinInt64, math.MaxInt64),
}

func domainFromType(t types.Type) intDomain {
	if t == nil {
		return domainTop()
	}
	basic, ok := t.Underlying().(*types.Basic)
	if !ok {
		return domainTop()
	}
	if d, exists := basicTypeDomains[basic.Kind()]; exists {
		return d
	}
	return domainTop()
}

func isUnsignedIntType(t types.Type) bool {
	if t == nil {
		return false
	}
	basic, ok := t.Underlying().(*types.Basic)
	return ok && basic.Info()&types.IsUnsigned != 0
}

func isSignedIntType(t types.Type) bool {
	if t == nil {
		return false
	}
	basic, ok := t.Underlying().(*types.Basic)
	return ok && basic.Info()&types.IsInteger != 0 && basic.Info()&types.IsUnsigned == 0
}

func signedTypeMinInt(t types.Type) (int64, bool) {
	if t == nil {
		return 0, false
	}
	basic, ok := t.Underlying().(*types.Basic)
	if !ok {
		return 0, false
	}
	switch basic.Kind() {
	case types.Int8:
		return math.MinInt8, true
	case types.Int16:
		return math.MinInt16, true
	case types.Int32:
		return math.MinInt32, true
	case types.Int, types.Int64:
		return math.MinInt64, true
	default:
		return 0, false
	}
}

func (d intDomain) exact() (int64, bool) {
	if d.hasMin && d.hasMax && d.minVal == d.maxVal {
		return d.minVal, true
	}
	return 0, false
}

func (d intDomain) isZeroPossible() bool {
	if d.notZero || (d.hasMin && d.minVal > 0) || (d.hasMax && d.maxVal < 0) {
		return false
	}
	if d.hasEnum {
		return slices.Contains(d.enum, 0)
	}
	return true
}

func (d intDomain) isNegOnePossible() bool {
	if d.notNegOne || (d.hasMin && d.minVal > -1) || (d.hasMax && d.maxVal < -1) {
		return false
	}
	if d.hasEnum {
		return slices.Contains(d.enum, -1)
	}
	return true
}

func (d intDomain) isMinIntPossible(t types.Type) bool {
	minV, ok := signedTypeMinInt(t)
	if !ok {
		return false
	}
	if d.hasMin && d.minVal > minV {
		return false
	}
	if d.hasEnum {
		return slices.Contains(d.enum, minV)
	}
	return true
}

func (d intDomain) inRange(lo, hi int64) bool {
	return d.hasMin && d.hasMax && d.minVal >= lo && d.maxVal <= hi
}

func (d intDomain) inEnum(allowed []int64) bool {
	if len(allowed) == 0 {
		return false
	}
	if d.hasEnum && len(d.enum) > 0 {
		return allInSlice(d.enum, allowed)
	}
	if v, ok := d.exact(); ok {
		return slices.Contains(allowed, v)
	}
	return rangeInEnum(d, allowed)
}

func allInSlice(vals, allowed []int64) bool {
	for _, v := range vals {
		if !slices.Contains(allowed, v) {
			return false
		}
	}
	return true
}

func rangeInEnum(d intDomain, allowed []int64) bool {
	if !d.hasMin || !d.hasMax || d.maxVal-d.minVal >= int64(maxEnumSize) {
		return false
	}
	for x := d.minVal; x <= d.maxVal; x++ {
		if !slices.Contains(allowed, x) {
			return false
		}
	}
	return true
}

func (d intDomain) equal(o intDomain) bool {
	return d.hasMin == o.hasMin &&
		d.hasMax == o.hasMax &&
		d.minVal == o.minVal &&
		d.maxVal == o.maxVal &&
		d.notZero == o.notZero &&
		d.notNegOne == o.notNegOne &&
		d.hasEnum == o.hasEnum &&
		slices.Equal(d.enum, o.enum)
}

func (d intDomain) join(o intDomain) intDomain {
	res := intDomain{
		notZero:   d.notZero && o.notZero,
		notNegOne: d.notNegOne && o.notNegOne,
	}
	if d.hasMin && o.hasMin {
		res.hasMin = true
		res.minVal = min(d.minVal, o.minVal)
	}
	if d.hasMax && o.hasMax {
		res.hasMax = true
		res.maxVal = max(d.maxVal, o.maxVal)
	}
	res.joinEnum(d, o)
	res.normalize()
	return res
}

func (d *intDomain) joinEnum(a, b intDomain) {
	if !a.hasEnum || !b.hasEnum {
		return
	}
	merged := make([]int64, 0, len(a.enum)+len(b.enum))
	merged = append(merged, a.enum...)
	merged = append(merged, b.enum...)
	slices.Sort(merged)
	merged = slices.Compact(merged)
	if len(merged) <= maxEnumSize {
		d.hasEnum = true
		d.enum = merged
	}
}

func (d intDomain) widen(next intDomain) intDomain {
	res := d.join(next)
	widenLower(&res, d, next)
	if res.hasMax && d.hasMax && next.hasMax && next.maxVal > d.maxVal {
		res.hasMax = false
		res.maxVal = 0
	}
	if res.hasEnum && (!d.hasEnum || !slices.Equal(d.enum, res.enum)) {
		res.hasEnum = false
		res.enum = nil
	}
	res.normalize()
	return res
}

func widenLower(res *intDomain, d, next intDomain) {
	if !res.hasMin || !d.hasMin || !next.hasMin || next.minVal >= d.minVal {
		return
	}
	if next.minVal >= 0 && d.minVal >= 0 {
		res.minVal = 0
		return
	}
	res.hasMin = false
	res.minVal = 0
}

func (d intDomain) meet(o intDomain) intDomain {
	res := intDomain{
		notZero:   d.notZero || o.notZero,
		notNegOne: d.notNegOne || o.notNegOne,
	}
	res.hasMin, res.minVal = meetMinBound(d, o)
	res.hasMax, res.maxVal = meetMaxBound(d, o)
	res.meetEnum(d, o)
	res.normalize()
	return res
}

func meetMinBound(a, b intDomain) (bool, int64) {
	if a.hasMin && b.hasMin {
		return true, max(a.minVal, b.minVal)
	}
	if a.hasMin {
		return true, a.minVal
	}
	return b.hasMin, b.minVal
}

func meetMaxBound(a, b intDomain) (bool, int64) {
	if a.hasMax && b.hasMax {
		return true, min(a.maxVal, b.maxVal)
	}
	if a.hasMax {
		return true, a.maxVal
	}
	return b.hasMax, b.maxVal
}

func (d *intDomain) meetEnum(a, b intDomain) {
	cand := intersectEnumCandidates(a, b)
	if len(cand) == 0 {
		return
	}
	filtered := make([]int64, 0, len(cand))
	for _, v := range cand {
		if d.acceptsValue(v) {
			filtered = append(filtered, v)
		}
	}
	if len(filtered) > 0 && len(filtered) <= maxEnumSize {
		d.hasEnum = true
		d.enum = filtered
		d.hasMin = true
		d.minVal = filtered[0]
		d.hasMax = true
		d.maxVal = filtered[len(filtered)-1]
	}
}

func intersectEnumCandidates(a, b intDomain) []int64 {
	if a.hasEnum && b.hasEnum {
		var out []int64
		for _, v := range a.enum {
			if slices.Contains(b.enum, v) {
				out = append(out, v)
			}
		}
		return out
	}
	if a.hasEnum {
		return a.enum
	}
	if b.hasEnum {
		return b.enum
	}
	return nil
}

func (d *intDomain) acceptsValue(v int64) bool {
	if d.hasMin && v < d.minVal {
		return false
	}
	if d.hasMax && v > d.maxVal {
		return false
	}
	if d.notZero && v == 0 {
		return false
	}
	return !d.notNegOne || v != -1
}

func (d *intDomain) normalize() {
	if d.hasMin && d.hasMax && d.minVal > d.maxVal {
		return
	}
	d.normalizeBounds()
	d.normalizeFlags()
}

func (d *intDomain) normalizeBounds() {
	if d.notZero {
		if d.hasMin && d.minVal == 0 {
			d.minVal = 1
		}
		if d.hasMax && d.maxVal == 0 {
			d.maxVal = -1
		}
	}
	if v, ok := d.exact(); ok && !d.hasEnum {
		d.hasEnum = true
		d.enum = []int64{v}
	}
}

func (d *intDomain) normalizeFlags() {
	if d.hasMin && d.minVal > 0 {
		d.notZero = true
		d.notNegOne = true
	}
	if d.hasMax && d.maxVal < 0 {
		d.notZero = true
	}
	if d.hasMax && d.maxVal < -1 {
		d.notNegOne = true
	}
}

func constInt64(v ssa.Value) (int64, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil || c.Value.Kind() != constant.Int {
		return 0, false
	}
	if n, exact := constant.Int64Val(c.Value); exact {
		return n, true
	}
	if u, exact := constant.Uint64Val(c.Value); exact && u <= math.MaxInt64 {
		return int64(u), true
	}
	return 0, false
}

func safeAddInt64(a, b int64) (int64, bool) {
	if (b > 0 && a > math.MaxInt64-b) || (b < 0 && a < math.MinInt64-b) {
		return 0, false
	}
	return a + b, true
}

func safeSubInt64(a, b int64) (int64, bool) {
	if (b < 0 && a > math.MaxInt64+b) || (b > 0 && a < math.MinInt64+b) {
		return 0, false
	}
	return a - b, true
}

func safeMulInt64(a, b int64) (int64, bool) {
	if a == 0 || b == 0 {
		return 0, true
	}
	if a == math.MinInt64 && b == -1 || b == math.MinInt64 && a == -1 {
		return 0, false
	}
	prod := a * b
	if prod/a != b {
		return 0, false
	}
	return prod, true
}

func evalBinOpDomain(op token.Token, a, b intDomain, resType types.Type) intDomain {
	if d, ok := evalExactBinOp(op, a, b, resType); ok {
		return d
	}
	base := domainFromType(resType)
	out, ok := evalAbstractBinOp(op, a, b)
	if !ok {
		return base
	}
	return out.meet(base)
}

func evalExactBinOp(op token.Token, a, b intDomain, resType types.Type) (intDomain, bool) {
	av, okA := a.exact()
	bv, okB := b.exact()
	if !okA || !okB {
		return domainTop(), false
	}
	d, ok := evalConstBinOp(op, av, bv)
	if !ok {
		return domainTop(), false
	}
	return d.meet(domainFromType(resType)), true
}

func evalAbstractBinOp(op token.Token, a, b intDomain) (intDomain, bool) {
	switch op {
	case token.ADD:
		return domainAdd(a, b), true
	case token.SUB:
		return domainSub(a, b), true
	case token.MUL:
		return domainMul(a, b), true
	case token.QUO:
		return domainQuo(a, b), true
	case token.REM:
		return domainRem(a, b), true
	case token.AND:
		return domainBitAnd(a, b), true
	case token.SHR:
		return domainRShift(a, b), true
	case token.SHL:
		return domainLShift(a, b), true
	default:
		return domainTop(), false
	}
}

func evalConstBinOp(op token.Token, a, b int64) (intDomain, bool) {
	if d, ok := evalConstArith(op, a, b); ok {
		return d, true
	}
	return evalConstBitwise(op, a, b)
}

func evalConstArith(op token.Token, a, b int64) (intDomain, bool) {
	if op == token.QUO || op == token.REM {
		return evalConstDivRem(op, a, b)
	}
	var v int64
	var ok bool
	switch op {
	case token.ADD:
		v, ok = safeAddInt64(a, b)
	case token.SUB:
		v, ok = safeSubInt64(a, b)
	case token.MUL:
		v, ok = safeMulInt64(a, b)
	default:
		return domainTop(), false
	}
	if !ok {
		return domainTop(), false
	}
	return domainConst(v), true
}

func evalConstDivRem(op token.Token, a, b int64) (intDomain, bool) {
	if b == 0 || (a == math.MinInt64 && b == -1) {
		return domainTop(), false
	}
	if op == token.QUO {
		return domainConst(a / b), true
	}
	return domainConst(a % b), true
}

func evalConstBitwise(op token.Token, a, b int64) (intDomain, bool) {
	if op == token.SHL || op == token.SHR {
		return evalConstShift(op, a, b)
	}
	switch op {
	case token.AND:
		return domainConst(a & b), true
	case token.OR:
		return domainConst(a | b), true
	case token.XOR:
		return domainConst(a ^ b), true
	default:
		return domainTop(), false
	}
}

func evalConstShift(op token.Token, a, b int64) (intDomain, bool) {
	if b < 0 || b >= 63 {
		return domainTop(), false
	}
	if op == token.SHR {
		return domainConst(a >> b), true
	}
	if a >= 0 && a <= math.MaxInt64>>b {
		return domainConst(a << b), true
	}
	return domainTop(), false
}

func domainAdd(a, b intDomain) intDomain {
	var res intDomain
	if a.hasMin && b.hasMin {
		if lo, ok := safeAddInt64(a.minVal, b.minVal); ok {
			res.hasMin = true
			res.minVal = lo
		}
	}
	if a.hasMax && b.hasMax {
		if hi, ok := safeAddInt64(a.maxVal, b.maxVal); ok {
			res.hasMax = true
			res.maxVal = hi
		}
	}
	res.normalize()
	return res
}

func domainSub(a, b intDomain) intDomain {
	var res intDomain
	if a.hasMin && b.hasMax {
		if lo, ok := safeSubInt64(a.minVal, b.maxVal); ok {
			res.hasMin = true
			res.minVal = lo
		}
	}
	if a.hasMax && b.hasMin {
		if hi, ok := safeSubInt64(a.maxVal, b.minVal); ok {
			res.hasMax = true
			res.maxVal = hi
		}
	}
	res.normalize()
	return res
}

func domainMul(a, b intDomain) intDomain {
	if !a.hasMin || !b.hasMin {
		return domainTop()
	}
	if a.minVal >= 0 && b.minVal >= 0 {
		return domainMulNonNeg(a, b)
	}
	if !a.hasMax || !b.hasMax {
		return domainTop()
	}
	return domainMulSigned(a, b)
}

func domainMulNonNeg(a, b intDomain) intDomain {
	if !a.hasMax || !b.hasMax {
		return domainGe(0)
	}
	hi, okHi := safeMulInt64(a.maxVal, b.maxVal)
	lo, okLo := safeMulInt64(a.minVal, b.minVal)
	if !okHi || !okLo {
		return domainGe(0)
	}
	return domainRange(lo, hi)
}

func domainMulSigned(a, b intDomain) intDomain {
	cands := [4][2]int64{
		{a.minVal, b.minVal},
		{a.minVal, b.maxVal},
		{a.maxVal, b.minVal},
		{a.maxVal, b.maxVal},
	}
	lo, hi := int64(math.MaxInt64), int64(math.MinInt64)
	for _, pair := range cands {
		p, ok := safeMulInt64(pair[0], pair[1])
		if !ok {
			return domainTop()
		}
		lo = min(lo, p)
		hi = max(hi, p)
	}
	return domainRange(lo, hi)
}

func domainQuo(a, b intDomain) intDomain {
	if !b.hasMin || b.minVal <= 0 {
		return domainTop()
	}
	if a.hasMin && a.minVal >= 0 {
		lo := int64(0)
		if b.hasMax && b.maxVal > 0 {
			lo = a.minVal / b.maxVal
		}
		if a.hasMax {
			return domainRange(lo, a.maxVal/b.minVal)
		}
		return domainGe(lo)
	}
	return domainTop()
}

func domainRem(a, b intDomain) intDomain {
	if !b.hasMin || b.minVal <= 0 || !b.hasMax {
		return domainTop()
	}
	if a.hasMin && a.minVal >= 0 {
		hi := b.maxVal - 1
		if a.hasMax && a.maxVal < hi {
			hi = a.maxVal
		}
		return domainRange(0, hi)
	}
	return domainRange(-(b.maxVal - 1), b.maxVal-1)
}

func domainBitAnd(a, b intDomain) intDomain {
	hiA, okA := nonNegMax(a)
	hiB, okB := nonNegMax(b)
	if okA && okB {
		return domainRange(0, min(hiA, hiB))
	}
	if okB {
		return domainRange(0, hiB)
	}
	if okA {
		return domainRange(0, hiA)
	}
	return domainTop()
}

func nonNegMax(d intDomain) (int64, bool) {
	if d.hasMin && d.minVal >= 0 && d.hasMax {
		return d.maxVal, true
	}
	return 0, false
}

func domainRShift(a, b intDomain) intDomain {
	if !a.hasMin || a.minVal < 0 || !b.hasMin || b.minVal < 0 {
		return domainTop()
	}
	res := domainGe(0)
	if a.hasMax && b.minVal < 63 {
		res = domainRange(0, a.maxVal>>b.minVal)
		if b.hasMax && b.maxVal < 63 {
			res.minVal = a.minVal >> b.maxVal
			res.normalize()
		}
	}
	return res
}

func domainLShift(a, b intDomain) intDomain {
	if !a.hasMin || a.minVal < 0 || !b.hasMin || b.minVal < 0 {
		return domainTop()
	}
	if a.hasMax && b.hasMax && b.maxVal < 63 && a.maxVal <= math.MaxInt64>>b.maxVal {
		return domainRange(a.minVal<<b.minVal, a.maxVal<<b.maxVal)
	}
	return domainTop()
}
