package verify

import (
	"bytes"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

func parseLLVMAlloca(dst string, tokens []string) (LLVMInst, error) {
	if len(tokens) == 0 {
		return LLVMInst{}, fmt.Errorf("malformed alloca")
	}
	ty := strings.TrimSuffix(tokens[0], ",")
	if ty == "ptr" {
		return LLVMInst{Dst: dst, Op: "alloca", IsPtr: true}, nil
	}
	w, ok := parseLLVMIntWidth(ty)
	if !ok {
		return LLVMInst{}, fmt.Errorf("unsupported alloca type %q", ty)
	}
	return LLVMInst{Dst: dst, Op: "alloca", Bits: w}, nil
}

func parseLLVMStore(tokens []string) (LLVMInst, error) {
	// Expected: <ty> <val>, ptr <addr>[, align N]
	if len(tokens) < 4 {
		return LLVMInst{}, fmt.Errorf("malformed store: %v", tokens)
	}
	ty := tokens[0]
	val := strings.TrimSuffix(tokens[1], ",")
	if tokens[2] != "ptr" {
		return LLVMInst{}, fmt.Errorf("expected ptr in store, got %q", tokens[2])
	}
	addr := strings.TrimSuffix(tokens[3], ",")
	if ty == "ptr" {
		return LLVMInst{Op: "store", IsPtr: true, Args: []string{val, addr}}, nil
	}
	w, ok := parseLLVMIntWidth(ty)
	if !ok {
		return LLVMInst{}, fmt.Errorf("unsupported store type %q", ty)
	}
	return LLVMInst{Op: "store", Bits: w, Args: []string{val, addr}}, nil
}

func parseLLVMLoad(dst string, tokens []string) (LLVMInst, error) {
	// Expected: <ty>, ptr <addr>[, align N]
	if len(tokens) < 3 {
		return LLVMInst{}, fmt.Errorf("malformed load: %v", tokens)
	}
	ty := strings.TrimSuffix(tokens[0], ",")
	if tokens[1] != "ptr" {
		return LLVMInst{}, fmt.Errorf("expected ptr in load, got %q", tokens[1])
	}
	addr := strings.TrimSuffix(tokens[2], ",")
	if ty == "ptr" {
		return LLVMInst{Dst: dst, Op: "load", IsPtr: true, Args: []string{addr}}, nil
	}
	w, ok := parseLLVMIntWidth(ty)
	if !ok {
		return LLVMInst{}, fmt.Errorf("unsupported load type %q", ty)
	}
	return LLVMInst{Dst: dst, Op: "load", Bits: w, Args: []string{addr}}, nil
}

func parseLLVMGEP(dst string, tokens []string) (LLVMInst, error) {
	// Expected: [inbounds] [nuw] i64, ptr <base>, i64 <idx>
	rest := tokens
	for len(rest) > 0 && (rest[0] == "inbounds" || rest[0] == "nuw" || rest[0] == "nusw") {
		rest = rest[1:]
	}
	if len(rest) < 5 || strings.TrimSuffix(rest[0], ",") != "i64" || rest[1] != "ptr" {
		return LLVMInst{}, fmt.Errorf("unsupported getelementptr: %v", tokens)
	}
	base := strings.TrimSuffix(rest[2], ",")
	idx := strings.TrimSuffix(rest[4], ",")
	return LLVMInst{Dst: dst, Op: "gep", Bits: 64, IsPtr: true, Args: []string{base, idx}}, nil
}

// promoteLocalAllocas runs straight-line mem2reg over local scalar/ptr alloca slots so
// -O0 -Xclang -disable-O0-optnone LLVM IR lifts cleanly without UB-exploiting optimization passes.
func promoteLocalAllocas(fn *LLVMFunc) (*LLVMFunc, error) {
	slots := make(map[string]string)
	aliases := make(map[string]string)
	out := &LLVMFunc{
		Name:    fn.Name,
		Params:  fn.Params,
		RetBits: fn.RetBits,
		IsVoid:  fn.IsVoid,
		RetVal:  fn.RetVal,
	}
	for _, inst := range fn.Insts {
		if err := stepPromoteInst(&out.Insts, inst, slots, aliases); err != nil {
			return nil, err
		}
	}
	if out.RetVal != "" {
		out.RetVal = resolveAlias(out.RetVal, aliases)
	}
	return out, nil
}

func stepPromoteInst(dst *[]LLVMInst, inst LLVMInst, slots, aliases map[string]string) error {
	switch inst.Op {
	case "alloca":
		slots[inst.Dst] = ""
		return nil
	case "store":
		val := resolveAlias(inst.Args[0], aliases)
		addr := resolveAlias(inst.Args[1], aliases)
		if _, isSlot := slots[addr]; isSlot {
			slots[addr] = val
			return nil
		}
		inst.Args = []string{val, addr}
		*dst = append(*dst, inst)
		return nil
	case "load":
		addr := resolveAlias(inst.Args[0], aliases)
		if cur, isSlot := slots[addr]; isSlot {
			if cur == "" {
				return fmt.Errorf("load from uninitialized alloca slot %s", addr)
			}
			aliases[inst.Dst] = cur
			return nil
		}
		inst.Args = []string{addr}
		*dst = append(*dst, inst)
		return nil
	default:
		rewritten := make([]string, len(inst.Args))
		for i, a := range inst.Args {
			rewritten[i] = resolveAlias(a, aliases)
		}
		inst.Args = rewritten
		*dst = append(*dst, inst)
		return nil
	}
}

func resolveAlias(tok string, aliases map[string]string) string {
	for {
		next, ok := aliases[tok]
		if !ok || next == tok {
			return tok
		}
		tok = next
	}
}

type llvmArrPtr struct {
	paramIdx int
	offset   int
}

type llvmArrSMTCtx struct {
	exprs  map[string]string
	ptrs   map[string]llvmArrPtr
	state  map[int][]string
	defs   []string
	ubs    []string
	nextID int
}

// EmitLLVMArrayKernelSMT lifts a straight-line -O0 C array kernel (gf2_c_xor_block8 or keccak_c_f1600_round)
// into a QF_BV SMT-LIB2 equivalence + UB-absence verification condition.
func EmitLLVMArrayKernelSMT(fn *LLVMFunc, ks KernelSpec, specSMTRaw []byte) (string, error) {
	promoted, err := promoteLocalAllocas(fn)
	if err != nil {
		return "", fmt.Errorf("@%s mem2reg: %w", fn.Name, err)
	}
	sizes, err := arrayParamSizesForKernel(ks)
	if err != nil {
		return "", err
	}
	ctx, buf, err := initLLVMArraySMT(promoted, sizes, specSMTRaw)
	if err != nil {
		return "", err
	}
	for _, inst := range promoted.Insts {
		if err := ctx.lowerInst(inst); err != nil {
			return "", fmt.Errorf("@%s: %w", promoted.Name, err)
		}
	}
	return finishLLVMArraySMT(&buf, ks, ctx)
}

func arrayParamSizesForKernel(ks KernelSpec) (map[int]int, error) {
	switch ks.ResolvedArrayKind() {
	case "gf2_xor8":
		return map[int]int{0: 8, 1: 8}, nil
	case "keccak_round":
		return map[int]int{0: 25}, nil
	default:
		return nil, fmt.Errorf("no LLVM array SMT shape for %s", ks.Name)
	}
}

func initLLVMArraySMT(fn *LLVMFunc, sizes map[int]int, specSMTRaw []byte) (*llvmArrSMTCtx, bytes.Buffer, error) {
	var buf bytes.Buffer
	buf.WriteString("(set-logic QF_BV)\n")
	buf.Write(specSMTRaw)
	buf.WriteByte('\n')
	ctx := &llvmArrSMTCtx{
		exprs: make(map[string]string),
		ptrs:  make(map[string]llvmArrPtr),
		state: make(map[int][]string),
	}
	for i, p := range fn.Params {
		if p.IsPtr {
			n, ok := sizes[i]
			if !ok {
				return nil, buf, fmt.Errorf("unexpected ptr param %d in @%s", i, fn.Name)
			}
			slots := make([]string, n)
			for j := range n {
				slots[j] = fmt.Sprintf("cp%d_%d", i, j)
				fmt.Fprintf(&buf, "(declare-const %s (_ BitVec 64))\n", slots[j])
			}
			ctx.state[i] = slots
			ctx.ptrs[p.Name] = llvmArrPtr{paramIdx: i, offset: 0}
			continue
		}
		name := fmt.Sprintf("cp_%d", i)
		fmt.Fprintf(&buf, "(declare-const %s (_ BitVec %d))\n", name, p.Bits)
		ctx.exprs[p.Name] = name
	}
	return ctx, buf, nil
}

func (c *llvmArrSMTCtx) lowerInst(inst LLVMInst) error {
	switch inst.Op {
	case "gep":
		return c.lowerGEP(inst)
	case "load":
		return c.lowerLoad(inst)
	case "store":
		return c.lowerStore(inst)
	default:
		rhs, ubs, err := lowerLLVMInstSMT(inst, c.exprs)
		if err != nil {
			return err
		}
		vName := fmt.Sprintf("cv_%d", c.nextID)
		c.nextID++
		c.defs = append(c.defs, fmt.Sprintf("(define-fun %s () (_ BitVec %d) %s)", vName, inst.Bits, rhs))
		c.exprs[inst.Dst] = vName
		c.ubs = append(c.ubs, ubs...)
		return nil
	}
}

func (c *llvmArrSMTCtx) lowerGEP(inst LLVMInst) error {
	base, ok := c.ptrs[inst.Args[0]]
	if !ok {
		return fmt.Errorf("untracked GEP base %s", inst.Args[0])
	}
	delta, err := strconv.Atoi(inst.Args[1])
	if err != nil {
		return fmt.Errorf("non-constant GEP index %q", inst.Args[1])
	}
	nextOff := base.offset + delta
	if nextOff < 0 || nextOff >= len(c.state[base.paramIdx]) {
		return fmt.Errorf("OOB GEP offset %d", nextOff)
	}
	c.ptrs[inst.Dst] = llvmArrPtr{paramIdx: base.paramIdx, offset: nextOff}
	return nil
}

func (c *llvmArrSMTCtx) lowerLoad(inst LLVMInst) error {
	loc, ok := c.ptrs[inst.Args[0]]
	if !ok {
		return fmt.Errorf("untracked load ptr %s", inst.Args[0])
	}
	slots, ok := c.state[loc.paramIdx]
	if !ok || loc.offset < 0 || loc.offset >= len(slots) {
		return fmt.Errorf("OOB load ptr %s[%d]", inst.Args[0], loc.offset)
	}
	c.exprs[inst.Dst] = slots[loc.offset]
	return nil
}

func (c *llvmArrSMTCtx) lowerStore(inst LLVMInst) error {
	loc, ok := c.ptrs[inst.Args[1]]
	if !ok {
		return fmt.Errorf("untracked store ptr %s", inst.Args[1])
	}
	slots, ok := c.state[loc.paramIdx]
	if !ok || loc.offset < 0 || loc.offset >= len(slots) {
		return fmt.Errorf("OOB store ptr %s[%d]", inst.Args[1], loc.offset)
	}
	val, err := llvmArgSMT(inst.Args[0], inst.Bits, c.exprs)
	if err != nil {
		return err
	}
	slots[loc.offset] = val
	return nil
}

func finishLLVMArraySMT(buf *bytes.Buffer, ks KernelSpec, ctx *llvmArrSMTCtx) (string, error) {
	for _, d := range ctx.defs {
		buf.WriteString(d)
		buf.WriteByte('\n')
	}
	failConds, err := llvmArrayFailConds(ks, ctx)
	if err != nil {
		return "", err
	}
	failConds = append(failConds, ctx.ubs...)
	if len(failConds) == 1 {
		fmt.Fprintf(buf, "(assert %s)\n(check-sat)\n", failConds[0])
	} else {
		fmt.Fprintf(buf, "(assert (or %s))\n(check-sat)\n", strings.Join(failConds, " "))
	}
	return buf.String(), nil
}

func llvmArrayFailConds(ks KernelSpec, ctx *llvmArrSMTCtx) ([]string, error) {
	switch ks.ResolvedArrayKind() {
	case "gf2_xor8":
		return llvmGF2FailConds(ks, ctx)
	case "keccak_round":
		return llvmKeccakFailConds(ks, ctx), nil
	default:
		return nil, fmt.Errorf("no LLVM array SMT obligation for %s", ks.Name)
	}
}

func llvmGF2FailConds(ks KernelSpec, ctx *llvmArrSMTCtx) ([]string, error) {
	if len(ctx.state[0]) != 8 || len(ctx.state[1]) != 8 {
		return nil, fmt.Errorf("LLVM gf2_xor8 requires 8-lane dst and src parameters in %s", ks.Name)
	}
	failConds := make([]string, 0, 16)
	for i, expr := range ctx.state[0] {
		failConds = append(failConds, fmt.Sprintf("(not (= %s (%s cp0_%d cp1_%d)))", expr, ks.SMTSpec, i, i))
	}
	for i, expr := range ctx.state[1] {
		failConds = append(failConds, fmt.Sprintf("(not (= %s cp1_%d))", expr, i))
	}
	return failConds, nil
}

func llvmKeccakFailConds(ks KernelSpec, ctx *llvmArrSMTCtx) []string {
	args := make([]string, 0, 51)
	for i := range 25 {
		args = append(args, fmt.Sprintf("cp0_%d", i))
	}
	args = append(args, "cp_1")
	args = append(args, ctx.state[0]...)
	return []string{fmt.Sprintf("(not (%s %s))", ks.SMTSpec, strings.Join(args, " "))}
}

// VerifyLLVMArraySemantics concretely executes lifted -O0 LLVM IR for gf2_c_xor_block8
// and keccak_c_f1600_round while checking all LLVM UB flags.
func VerifyLLVMArraySemantics(fn *LLVMFunc, ks KernelSpec) error {
	promoted, err := promoteLocalAllocas(fn)
	if err != nil {
		return err
	}
	switch ks.ResolvedArrayKind() {
	case "gf2_xor8":
		return evalLLVMGF2Xor8(promoted)
	case "keccak_round":
		return evalLLVMKeccak24(promoted)
	default:
		return fmt.Errorf("no concrete LLVM array oracle for %s", ks.Name)
	}
}

func evalLLVMGF2Xor8(fn *LLVMFunc) error {
	dst := [8]uint64{1, 2, 3, 4, 5, 6, 7, 8}
	src := [8]uint64{0xF0, 0xE1, 0xD2, 0xC3, 0xB4, 0xA5, 0x96, 0x87}
	srcOrig := src
	if err := execLLVMArrayConcrete(fn, map[int][]uint64{0: dst[:], 1: src[:]}, nil); err != nil {
		return err
	}
	for i := range 8 {
		if dst[i] != uint64(i+1)^srcOrig[i] || src[i] != srcOrig[i] {
			return fmt.Errorf("LLVM @%s lane %d mismatch", fn.Name, i)
		}
	}
	return nil
}

func evalLLVMKeccak24(fn *LLVMFunc) error {
	var st [25]uint64
	st[0] = 0x06
	st[16] = 0x8000000000000000
	for _, rc := range keccakRoundConstants {
		if err := execLLVMArrayConcrete(fn, map[int][]uint64{0: st[:]}, map[int]uint64{1: rc}); err != nil {
			return err
		}
	}
	want := [4]uint64{0x66d71ebff8c6ffa7, 0x62d661a05647c151, 0xfa493be44dff80f5, 0x4a43f8804b0ad882}
	for i, w := range want {
		if st[i] != w {
			return fmt.Errorf("LLVM @%s SHA3-256(\"\") lane %d = %#016x, want %#016x", fn.Name, i, st[i], w)
		}
	}
	return nil
}

func execLLVMArrayConcrete(fn *LLVMFunc, arrs map[int][]uint64, scalars map[int]uint64) error {
	vals := make(map[string]*big.Int)
	ptrs := make(map[string]llvmArrPtr)
	for i, p := range fn.Params {
		if p.IsPtr {
			if _, ok := arrs[i]; !ok {
				return fmt.Errorf("unexpected ptr param %d in @%s", i, fn.Name)
			}
			ptrs[p.Name] = llvmArrPtr{paramIdx: i}
		} else {
			sc, ok := scalars[i]
			if !ok {
				return fmt.Errorf("unexpected scalar param %d in @%s", i, fn.Name)
			}
			vals[p.Name] = new(big.Int).SetUint64(sc)
		}
	}
	for _, inst := range fn.Insts {
		if err := stepLLVMArrayConcrete(inst, arrs, vals, ptrs); err != nil {
			return err
		}
	}
	return nil
}

func stepLLVMArrayConcrete(inst LLVMInst, arrs map[int][]uint64, vals map[string]*big.Int, ptrs map[string]llvmArrPtr) error {
	switch inst.Op {
	case "gep":
		return stepLLVMGEPConcrete(inst, arrs, ptrs)
	case "load":
		return stepLLVMLoadConcrete(inst, arrs, vals, ptrs)
	case "store":
		return stepLLVMStoreConcrete(inst, arrs, vals, ptrs)
	default:
		v, err := evalLLVMInstConcrete(inst, vals)
		if err != nil {
			return err
		}
		vals[inst.Dst] = v
		return nil
	}
}

func stepLLVMLoadConcrete(inst LLVMInst, arrs map[int][]uint64, vals map[string]*big.Int, ptrs map[string]llvmArrPtr) error {
	loc, ok := ptrs[inst.Args[0]]
	if !ok {
		return fmt.Errorf("untracked load ptr %s", inst.Args[0])
	}
	arr, ok := arrs[loc.paramIdx]
	if !ok || loc.offset < 0 || loc.offset >= len(arr) {
		return fmt.Errorf("OOB load %s[%d]", inst.Args[0], loc.offset)
	}
	vals[inst.Dst] = new(big.Int).SetUint64(arr[loc.offset])
	return nil
}

func stepLLVMStoreConcrete(inst LLVMInst, arrs map[int][]uint64, vals map[string]*big.Int, ptrs map[string]llvmArrPtr) error {
	loc, ok := ptrs[inst.Args[1]]
	if !ok {
		return fmt.Errorf("untracked store ptr %s", inst.Args[1])
	}
	arr, ok := arrs[loc.paramIdx]
	if !ok || loc.offset < 0 || loc.offset >= len(arr) {
		return fmt.Errorf("OOB store %s[%d]", inst.Args[1], loc.offset)
	}
	v, err := llvmOperandBig(inst.Args[0], inst.Bits, vals)
	if err != nil {
		return err
	}
	arr[loc.offset] = v.Uint64()
	return nil
}

func stepLLVMGEPConcrete(inst LLVMInst, arrs map[int][]uint64, ptrs map[string]llvmArrPtr) error {
	base, ok := ptrs[inst.Args[0]]
	if !ok {
		return fmt.Errorf("untracked GEP %s", inst.Args[0])
	}
	arr, ok := arrs[base.paramIdx]
	if !ok {
		return fmt.Errorf("unknown array param %d in GEP", base.paramIdx)
	}
	delta, err := strconv.Atoi(inst.Args[1])
	if err != nil {
		return err
	}
	off := base.offset + delta
	if off < 0 || off >= len(arr) {
		return fmt.Errorf("OOB GEP %d", off)
	}
	ptrs[inst.Dst] = llvmArrPtr{paramIdx: base.paramIdx, offset: off}
	return nil
}

func extractSextMulArgs(args []string, absSextBits map[string]int64) (int64, *big.Int, bool) {
	if len(args) != 2 {
		return 0, nil, false
	}
	for _, pair := range [2][2]string{{args[0], args[1]}, {args[1], args[0]}} {
		if k, found := absSextBits[pair[0]]; found {
			if v, isConst := new(big.Int).SetString(pair[1], 10); isConst && v.Sign() != 0 {
				return k, v, true
			}
		}
	}
	return 0, nil, false
}

// soundSextMulInterval checks whether inst is a signed `mul nsw` of a sign-extended
// abstracted value (known to lie in [-2^(k-1), 2^(k-1)-1]) by a non-zero constant c
// whose entire image [loProd, hiProd] fits within signed inst.Bits range.
func soundSextMulInterval(inst LLVMInst, absSextBits map[string]int64) (loProd, hiProd *big.Int, ok bool) {
	if inst.Op != "mul" || !slices.Contains(inst.Flags, "nsw") {
		return nil, nil, false
	}
	srcBits, cVal, ok := extractSextMulArgs(inst.Args, absSextBits)
	if !ok {
		return nil, nil, false
	}
	inHalf := new(big.Int).Lsh(big.NewInt(1), uint(srcBits-1)) //nolint:gosec // LLVM bit width is 1..128
	p1 := new(big.Int).Mul(new(big.Int).Neg(inHalf), cVal)
	p2 := new(big.Int).Mul(new(big.Int).Sub(inHalf, big.NewInt(1)), cVal)
	loProd, hiProd = p1, p2
	if loProd.Cmp(hiProd) > 0 {
		loProd, hiProd = hiProd, loProd
	}
	outHalf := new(big.Int).Lsh(big.NewInt(1), uint(inst.Bits-1)) //nolint:gosec // LLVM bit width is 1..128
	if loProd.Cmp(new(big.Int).Neg(outHalf)) < 0 || hiProd.Cmp(new(big.Int).Sub(outHalf, big.NewInt(1))) > 0 {
		return nil, nil, false
	}
	return loProd, hiProd, true
}

// soundZextMulNoOverflow returns true when inst is an unsigned `mul nuw` whose two operands
// are zero-extended from bit widths w1, w2 with w1 + w2 <= inst.Bits, making unsigned
// overflow in inst.Bits mathematically impossible.
func soundZextMulNoOverflow(inst LLVMInst, zextSrcBits map[string]int64) bool {
	if inst.Op != "mul" || !slices.Contains(inst.Flags, "nuw") || len(inst.Args) != 2 {
		return false
	}
	w1, ok1 := zextSrcBits[inst.Args[0]]
	w2, ok2 := zextSrcBits[inst.Args[1]]
	return ok1 && ok2 && w1+w2 <= inst.Bits
}

func stripLLVMFlag(flags []string, drop string) []string {
	out := make([]string, 0, len(flags))
	for _, f := range flags {
		if f != drop {
			out = append(out, f)
		}
	}
	return out
}

type llvmBodyLowerer struct {
	fnName          string
	exprs           map[string]string
	abstractWrapMul bool
	absWrap         map[string]bool
	absSextBits     map[string]int64
	zextSrcBits     map[string]int64
	defs            []string
	ubConds         []string
}

func lowerLLVMScalarBody(fn *LLVMFunc, exprs map[string]string, abstractWrapMul bool) (defs, ubConds []string, err error) {
	l := &llvmBodyLowerer{
		fnName:          fn.Name,
		exprs:           exprs,
		abstractWrapMul: abstractWrapMul,
		absWrap:         make(map[string]bool),
		absSextBits:     make(map[string]int64),
		zextSrcBits:     make(map[string]int64),
	}
	for i, inst := range fn.Insts {
		if err := l.stepInst(i, inst); err != nil {
			return nil, nil, err
		}
	}
	return l.defs, l.ubConds, nil
}

func (l *llvmBodyLowerer) stepInst(i int, inst LLVMInst) error {
	vName := fmt.Sprintf("cv_%d", i)
	if l.abstractWrapMul && isUnflaggedWrapMul(inst) {
		l.defs = append(l.defs, fmt.Sprintf("(declare-const %s (_ BitVec %d))", vName, inst.Bits))
		l.exprs[inst.Dst] = vName
		l.absWrap[inst.Dst] = true
		return nil
	}
	if inst.Op == "zext" {
		l.zextSrcBits[inst.Dst] = inst.SrcBits
	}
	effInst := inst
	if soundZextMulNoOverflow(inst, l.zextSrcBits) {
		effInst.Flags = stripLLVMFlag(inst.Flags, "nuw")
	}
	rhs, ubs, err := lowerLLVMInstSMT(effInst, l.exprs)
	if err != nil {
		return fmt.Errorf("@%s inst %d: %w", l.fnName, i, err)
	}
	l.ubConds = append(l.ubConds, ubs...)
	if l.tryAbstractSextMul(vName, inst) {
		return nil
	}
	l.defs = append(l.defs, fmt.Sprintf("(define-fun %s () (_ BitVec %d) %s)", vName, inst.Bits, rhs))
	l.exprs[inst.Dst] = vName
	return nil
}

func (l *llvmBodyLowerer) tryAbstractSextMul(vName string, inst LLVMInst) bool {
	if !l.abstractWrapMul {
		return false
	}
	if inst.Op == "sext" && l.absWrap[inst.Args[0]] {
		l.absSextBits[inst.Dst] = inst.SrcBits
	}
	loProd, hiProd, ok := soundSextMulInterval(inst, l.absSextBits)
	if !ok {
		return false
	}
	l.defs = append(l.defs,
		fmt.Sprintf("(declare-const %s (_ BitVec %d))", vName, inst.Bits),
		fmt.Sprintf("(assert (bvsle %s %s))", formatBVConstBig(loProd, inst.Bits), vName),
		fmt.Sprintf("(assert (bvsle %s %s))", vName, formatBVConstBig(hiProd, inst.Bits)),
	)
	l.exprs[inst.Dst] = vName
	return true
}
