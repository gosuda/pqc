package verify

import (
	"bytes"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

// LLVMParam describes one scalar integer or pointer parameter of a parsed LLVM IR function.
type LLVMParam struct {
	Name  string
	Bits  int64
	IsPtr bool
}

// LLVMInst represents one parsed straight-line LLVM SSA instruction.
type LLVMInst struct {
	Dst     string
	Op      string
	Pred    string
	Bits    int64
	SrcBits int64
	IsPtr   bool
	Args    []string
	Flags   []string
}

// LLVMFunc holds a parsed straight-line LLVM IR function for SMT lifting and evaluation.
type LLVMFunc struct {
	Name    string
	Params  []LLVMParam
	RetBits int64
	IsVoid  bool
	Insts   []LLVMInst
	RetVal  string
}

// ParseLLVMScalarFunctions parses all straight-line scalar integer functions from LLVM IR text
// (promoting -O0 local alloca/store/load slots to SSA via mem2reg).
func ParseLLVMScalarFunctions(irText string) (map[string]*LLVMFunc, error) {
	all, err := ParseLLVMFunctions(irText)
	if err != nil {
		return nil, err
	}
	out := make(map[string]*LLVMFunc, len(all))
	for name, fn := range all {
		if !fn.IsVoid && allLLVMParamsScalar(fn) {
			out[name] = fn
		}
	}
	return out, nil
}

func allLLVMParamsScalar(fn *LLVMFunc) bool {
	for _, p := range fn.Params {
		if p.IsPtr {
			return false
		}
	}
	return true
}

// ParseLLVMFunctions parses every straight-line function (both scalar and pointer-array) in irText.
// Fails closed if any function contains control-flow branches or unsupported instructions.
func ParseLLVMFunctions(irText string) (map[string]*LLVMFunc, error) {
	out := make(map[string]*LLVMFunc)
	lines := strings.Split(irText, "\n")
	for i := 0; i < len(lines); i++ {
		line := strings.TrimSpace(lines[i])
		if !strings.HasPrefix(line, "define ") || !strings.Contains(line, "@") {
			continue
		}
		fn, endIdx, err := parseOneLLVMFunc(lines, i)
		if err != nil {
			return nil, err
		}
		i = endIdx
		out[fn.Name] = fn
	}
	return out, nil
}

func parseOneLLVMFunc(lines []string, start int) (*LLVMFunc, int, error) {
	end := findFuncEnd(lines, start)
	if end < 0 {
		return nil, start, fmt.Errorf("unterminated LLVM function at line %d", start+1)
	}
	fn, err := parseLLVMHeader(strings.TrimSpace(lines[start]))
	if err != nil {
		return nil, end, err
	}
	if err := parseLLVMBodyLines(fn, lines[start+1:end], start+2); err != nil {
		return nil, end, err
	}
	if !fn.IsVoid && fn.RetVal == "" {
		return nil, end, fmt.Errorf("@%s missing ret instruction", fn.Name)
	}
	return fn, end, nil
}

func parseLLVMBodyLines(fn *LLVMFunc, body []string, firstLine int) error {
	for idx, raw := range body {
		line := strings.TrimSpace(raw)
		if line == "" || strings.HasPrefix(line, ";") {
			continue
		}
		if strings.HasPrefix(line, "br ") || strings.HasSuffix(line, ":") {
			return fmt.Errorf("@%s line %d: non-straight-line control flow %q", fn.Name, firstLine+idx, line)
		}
		if err := parseLLVMBodyLine(fn, line); err != nil {
			return fmt.Errorf("@%s line %d: %w", fn.Name, firstLine+idx, err)
		}
	}
	return nil
}

func findFuncEnd(lines []string, start int) int {
	for j := start + 1; j < len(lines); j++ {
		if strings.TrimSpace(lines[j]) == "}" {
			return j
		}
	}
	return -1
}

func parseLLVMHeader(header string) (*LLVMFunc, error) {
	at := strings.IndexByte(header, '@')
	lp := strings.IndexByte(header[at:], '(')
	rp := strings.IndexByte(header[at:], ')')
	if at < 0 || lp < 0 || rp < lp {
		return nil, fmt.Errorf("malformed LLVM define header: %s", header)
	}
	name := header[at+1 : at+lp]
	retPrefix := strings.TrimSpace(header[:at])
	retBits, isInt := extractLastIntTypeWidth(retPrefix)
	isVoid := !isInt && slices.Contains(strings.Fields(retPrefix), "void")
	if !isInt && !isVoid {
		return nil, fmt.Errorf("unsupported LLVM return type in %s", header)
	}
	paramList := strings.TrimSpace(header[at+lp+1 : at+rp])
	params, err := parseLLVMParams(paramList)
	if err != nil {
		return nil, err
	}
	return &LLVMFunc{Name: name, Params: params, RetBits: retBits, IsVoid: isVoid}, nil
}

func extractLastIntTypeWidth(prefix string) (int64, bool) {
	fields := strings.Fields(prefix)
	for _, f := range slices.Backward(fields) {
		if w, ok := parseLLVMIntWidth(f); ok {
			return w, true
		}
	}
	return 0, false
}

func parseLLVMParams(raw string) ([]LLVMParam, error) {
	if raw == "" {
		return nil, nil
	}
	parts := strings.Split(raw, ",")
	params := make([]LLVMParam, 0, len(parts))
	for _, part := range parts {
		fields := strings.Fields(strings.TrimSpace(part))
		if len(fields) < 2 {
			return nil, fmt.Errorf("malformed LLVM param %q", part)
		}
		pName := fields[len(fields)-1]
		if !strings.HasPrefix(pName, "%") {
			return nil, fmt.Errorf("expected SSA param name, got %q", pName)
		}
		if fields[0] == "ptr" {
			params = append(params, LLVMParam{Name: pName, IsPtr: true})
			continue
		}
		w, ok := parseLLVMIntWidth(fields[0])
		if !ok {
			return nil, fmt.Errorf("unsupported LLVM param type %q", fields[0])
		}
		params = append(params, LLVMParam{Name: pName, Bits: w})
	}
	return params, nil
}

func parseLLVMIntWidth(tok string) (int64, bool) {
	if !strings.HasPrefix(tok, "i") || len(tok) < 2 {
		return 0, false
	}
	w, err := strconv.ParseInt(tok[1:], 10, 64)
	if err != nil || w <= 0 || w > 128 {
		return 0, false
	}
	return w, true
}

func parseLLVMBodyLine(fn *LLVMFunc, line string) error {
	if rest, ok := strings.CutPrefix(line, "ret "); ok {
		fields := strings.Fields(rest)
		if len(fields) == 1 && fields[0] == "void" {
			return nil
		}
		if len(fields) < 2 {
			return fmt.Errorf("malformed ret: %s", line)
		}
		fn.RetVal = fields[len(fields)-1]
		return nil
	}
	if strings.HasPrefix(line, "store ") {
		inst, err := parseLLVMStore(strings.Fields(line)[1:])
		if err != nil {
			return err
		}
		fn.Insts = append(fn.Insts, inst)
		return nil
	}
	lhs, rhs, ok := strings.Cut(line, "=")
	if !ok {
		return fmt.Errorf("expected assignment: %s", line)
	}
	dst := strings.TrimSpace(lhs)
	inst, err := parseLLVMExpr(dst, strings.TrimSpace(rhs))
	if err != nil {
		return err
	}
	fn.Insts = append(fn.Insts, inst)
	return nil
}

func parseLLVMExpr(dst, rhs string) (LLVMInst, error) {
	fields := strings.Fields(rhs)
	if len(fields) < 2 {
		return LLVMInst{}, fmt.Errorf("short LLVM expr: %s", rhs)
	}
	op := fields[0]
	switch op {
	case "alloca":
		return parseLLVMAlloca(dst, fields[1:])
	case "load":
		return parseLLVMLoad(dst, fields[1:])
	case "getelementptr":
		return parseLLVMGEP(dst, fields[1:])
	case "add", "sub", "mul", "shl", "lshr", "ashr", "and", "or", "xor":
		return parseLLVMBinOp(dst, op, fields[1:])
	case "trunc", "sext", "zext":
		return parseLLVMCast(dst, op, fields[1:])
	case "icmp":
		return parseLLVMICmp(dst, fields[1:])
	case "select":
		return parseLLVMSelect(dst, fields[1:])
	default:
		return LLVMInst{}, fmt.Errorf("unsupported LLVM opcode %q in %s", op, rhs)
	}
}

func stripLLVMFlags(tokens []string) (flags, rest []string) {
	i := 0
	for i < len(tokens) && isLLVMFlag(tokens[i]) {
		flags = append(flags, tokens[i])
		i++
	}
	return flags, tokens[i:]
}

func isLLVMFlag(tok string) bool {
	return tok == "nsw" || tok == "nuw" || tok == "exact" || tok == "disjoint" || tok == "nneg" || tok == "samesign"
}

func parseLLVMBinOp(dst, op string, tokens []string) (LLVMInst, error) {
	flags, rest := stripLLVMFlags(tokens)
	if len(rest) < 3 {
		return LLVMInst{}, fmt.Errorf("malformed %s operands", op)
	}
	w, ok := parseLLVMIntWidth(rest[0])
	if !ok {
		return LLVMInst{}, fmt.Errorf("unsupported %s type %q", op, rest[0])
	}
	a0 := strings.TrimSuffix(rest[1], ",")
	a1 := strings.TrimSuffix(rest[2], ",")
	return LLVMInst{Dst: dst, Op: op, Bits: w, Args: []string{a0, a1}, Flags: flags}, nil
}

func parseLLVMCast(dst, op string, tokens []string) (LLVMInst, error) {
	flags, rest := stripLLVMFlags(tokens)
	// Expected: <srcTy> <val> to <dstTy>
	if len(rest) < 4 || rest[2] != "to" {
		return LLVMInst{}, fmt.Errorf("malformed %s operands: %v", op, rest)
	}
	srcW, ok1 := parseLLVMIntWidth(rest[0])
	dstW, ok2 := parseLLVMIntWidth(rest[3])
	if !ok1 || !ok2 {
		return LLVMInst{}, fmt.Errorf("unsupported cast widths %s -> %s", rest[0], rest[3])
	}
	return LLVMInst{Dst: dst, Op: op, SrcBits: srcW, Bits: dstW, Args: []string{rest[1]}, Flags: flags}, nil
}

func parseLLVMICmp(dst string, tokens []string) (LLVMInst, error) {
	flags, rest := stripLLVMFlags(tokens)
	if len(rest) < 4 {
		return LLVMInst{}, fmt.Errorf("malformed icmp operands: %v", rest)
	}
	pred := rest[0]
	w, ok := parseLLVMIntWidth(rest[1])
	if !ok {
		return LLVMInst{}, fmt.Errorf("unsupported icmp type %q", rest[1])
	}
	a0 := strings.TrimSuffix(rest[2], ",")
	a1 := strings.TrimSuffix(rest[3], ",")
	return LLVMInst{Dst: dst, Op: "icmp", Pred: pred, SrcBits: w, Bits: 1, Args: []string{a0, a1}, Flags: flags}, nil
}

func parseLLVMSelect(dst string, tokens []string) (LLVMInst, error) {
	// Expected: i1 <cond>, <ty> <tVal>, <ty> <fVal>
	if len(tokens) < 6 || tokens[0] != "i1" {
		return LLVMInst{}, fmt.Errorf("malformed select operands: %v", tokens)
	}
	cond := strings.TrimSuffix(tokens[1], ",")
	w, ok := parseLLVMIntWidth(tokens[2])
	if !ok {
		return LLVMInst{}, fmt.Errorf("unsupported select type %q", tokens[2])
	}
	tVal := strings.TrimSuffix(tokens[3], ",")
	fVal := strings.TrimSuffix(tokens[5], ",")
	return LLVMInst{Dst: dst, Op: "select", Bits: w, Args: []string{cond, tVal, fVal}}, nil
}

// EmitLLVMKernelSMT lowers a parsed C23 LLVM IR scalar function into a QF_BV SMT-LIB2
// functional equivalence VC proving c_func == ks.SMTSpec under preconds.
func EmitLLVMKernelSMT(fn *LLVMFunc, ks KernelSpec, preconds []bigInterval, specSMTRaw []byte) (string, error) {
	if len(fn.Params) != len(preconds) || ks.SMTSpec == "" {
		return "", fmt.Errorf("LLVM SMT param/spec mismatch for %s", ks.Name)
	}
	promoted, err := promoteLocalAllocas(fn)
	if err != nil {
		return "", fmt.Errorf("@%s mem2reg: %w", fn.Name, err)
	}
	var buf bytes.Buffer
	buf.WriteString("(set-logic QF_BV)\n")
	buf.Write(specSMTRaw)
	buf.WriteByte('\n')

	exprs, argNames := declareLLVMScalarParams(&buf, promoted.Params, preconds)
	defs, _, err := lowerLLVMScalarBody(promoted, exprs, false)
	if err != nil {
		return "", err
	}
	for _, d := range defs {
		buf.WriteString(d)
		buf.WriteByte('\n')
	}
	return finishLLVMScalarSMT(&buf, llvmScalarSMTOut{fn: promoted, specName: ks.SMTSpec, argNames: argNames, exprs: exprs})
}

// EmitLLVMKernelUBSMT lowers a parsed C23 LLVM IR scalar function into a QF_BV SMT-LIB2
// VC proving absence of LLVM poison/UB (nsw/nuw/exact/disjoint/shift-amount) under preconds.
// Unflagged modular wraparound multiplications (no nsw/nuw) are soundly over-approximated
// as unconstrained BitVec constants so universal UB-absence entails concrete UB-absence
// without cascading 64-bit SAT bit-blasting.
func EmitLLVMKernelUBSMT(fn *LLVMFunc, ks KernelSpec, preconds []bigInterval) (string, error) {
	if len(fn.Params) != len(preconds) {
		return "", fmt.Errorf("LLVM UB SMT param mismatch for %s", ks.Name)
	}
	promoted, err := promoteLocalAllocas(fn)
	if err != nil {
		return "", fmt.Errorf("@%s mem2reg: %w", fn.Name, err)
	}
	var buf bytes.Buffer
	buf.WriteString("(set-logic QF_BV)\n")

	exprs, _ := declareLLVMScalarParams(&buf, promoted.Params, preconds)
	defs, ubConds, err := lowerLLVMScalarBody(promoted, exprs, true)
	if err != nil {
		return "", err
	}
	if len(ubConds) == 0 {
		return "", nil
	}
	for _, d := range defs {
		buf.WriteString(d)
		buf.WriteByte('\n')
	}
	if len(ubConds) == 1 {
		fmt.Fprintf(&buf, "(assert %s)\n(check-sat)\n", ubConds[0])
	} else {
		fmt.Fprintf(&buf, "(assert (or %s))\n(check-sat)\n", strings.Join(ubConds, " "))
	}
	return buf.String(), nil
}

type llvmScalarSMTOut struct {
	fn       *LLVMFunc
	specName string
	argNames []string
	exprs    map[string]string
}

func declareLLVMScalarParams(buf *bytes.Buffer, params []LLVMParam, preconds []bigInterval) (map[string]string, []string) {
	exprs := make(map[string]string, len(params))
	argNames := make([]string, 0, len(params))
	for i, p := range params {
		sName := fmt.Sprintf("cp_%d", i)
		fmt.Fprintf(buf, "(declare-const %s (_ BitVec %d))\n", sName, p.Bits)
		writeLLVMPrecond(buf, sName, p.Bits, preconds[i])
		exprs[p.Name] = sName
		argNames = append(argNames, sName)
	}
	return exprs, argNames
}

func isUnflaggedWrapMul(inst LLVMInst) bool {
	return inst.Op == "mul" && !slices.Contains(inst.Flags, "nsw") && !slices.Contains(inst.Flags, "nuw")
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

func lowerLLVMScalarBody(fn *LLVMFunc, exprs map[string]string, abstractWrapMul bool) (defs, ubConds []string, err error) {
	absWrap := make(map[string]bool)
	absSextBits := make(map[string]int64)
	for i, inst := range fn.Insts {
		vName := fmt.Sprintf("cv_%d", i)
		if abstractWrapMul && isUnflaggedWrapMul(inst) {
			defs = append(defs, fmt.Sprintf("(declare-const %s (_ BitVec %d))", vName, inst.Bits))
			exprs[inst.Dst] = vName
			absWrap[inst.Dst] = true
			continue
		}
		rhs, ubs, err := lowerLLVMInstSMT(inst, exprs)
		if err != nil {
			return nil, nil, fmt.Errorf("@%s inst %d: %w", fn.Name, i, err)
		}
		ubConds = append(ubConds, ubs...)
		if abstractWrapMul {
			if inst.Op == "sext" && absWrap[inst.Args[0]] {
				absSextBits[inst.Dst] = inst.SrcBits
			}
			if loProd, hiProd, ok := soundSextMulInterval(inst, absSextBits); ok {
				defs = append(defs,
					fmt.Sprintf("(declare-const %s (_ BitVec %d))", vName, inst.Bits),
					fmt.Sprintf("(assert (bvsle %s %s))", formatBVConstBig(loProd, inst.Bits), vName),
					fmt.Sprintf("(assert (bvsle %s %s))", vName, formatBVConstBig(hiProd, inst.Bits)),
				)
				exprs[inst.Dst] = vName
				continue
			}
		}
		defs = append(defs, fmt.Sprintf("(define-fun %s () (_ BitVec %d) %s)", vName, inst.Bits, rhs))
		exprs[inst.Dst] = vName
	}
	return defs, ubConds, nil
}

func finishLLVMScalarSMT(buf *bytes.Buffer, o llvmScalarSMTOut) (string, error) {
	retExpr, err := llvmArgSMT(o.fn.RetVal, o.fn.RetBits, o.exprs)
	if err != nil {
		return "", err
	}
	specCall := fmt.Sprintf("(%s %s)", o.specName, strings.Join(o.argNames, " "))
	fmt.Fprintf(buf, "(assert (not (= %s %s)))\n(check-sat)\n", retExpr, specCall)
	return buf.String(), nil
}

func writeLLVMPrecond(buf *bytes.Buffer, name string, bits int64, iv bigInterval) {
	if iv.lo.Sign() < 0 {
		fmt.Fprintf(buf, "(assert (bvsle %s %s))\n", formatBVConstBig(iv.lo, bits), name)
		fmt.Fprintf(buf, "(assert (bvsle %s %s))\n", name, formatBVConstBig(iv.hi, bits))
		return
	}
	fmt.Fprintf(buf, "(assert (bvule %s %s))\n", formatBVConstBig(iv.lo, bits), name)
	fmt.Fprintf(buf, "(assert (bvule %s %s))\n", name, formatBVConstBig(iv.hi, bits))
}

func llvmArgSMT(tok string, bits int64, exprs map[string]string) (string, error) {
	if e, ok := exprs[tok]; ok {
		return e, nil
	}
	if tok == "true" {
		return "(_ bv1 1)", nil
	}
	if tok == "false" {
		return "(_ bv0 1)", nil
	}
	val, ok := new(big.Int).SetString(tok, 10)
	if !ok {
		return "", fmt.Errorf("unbound LLVM operand %q", tok)
	}
	return formatBVConstBig(val, bits), nil
}

func lowerLLVMInstSMT(inst LLVMInst, exprs map[string]string) (string, []string, error) {
	switch inst.Op {
	case "add", "sub", "mul", "shl", "lshr", "ashr", "and", "or", "xor":
		return lowerLLVMBinOpSMT(inst, exprs)
	case "trunc", "sext", "zext":
		return lowerLLVMCastSMT(inst, exprs)
	case "icmp":
		return lowerLLVMICmpSMT(inst, exprs)
	case "select":
		return lowerLLVMSelectSMT(inst, exprs)
	default:
		return "", nil, fmt.Errorf("unsupported LLVM op %q", inst.Op)
	}
}

var llvmBinOpSMT = map[string]string{
	"add": "bvadd", "sub": "bvsub", "mul": "bvmul",
	"shl": "bvshl", "lshr": "bvlshr", "ashr": "bvashr",
	"and": "bvand", "or": "bvor", "xor": "bvxor",
}

func lowerLLVMBinOpSMT(inst LLVMInst, exprs map[string]string) (string, []string, error) {
	a, err1 := llvmArgSMT(inst.Args[0], inst.Bits, exprs)
	b, err2 := llvmArgSMT(inst.Args[1], inst.Bits, exprs)
	if err1 != nil || err2 != nil {
		return "", nil, fmt.Errorf("unresolved operands in %s", inst.Op)
	}
	ubs := llvmSpecialUBPreds(inst, a, b)
	ubs = append(ubs, llvmOverflowUBPreds(inst, a, b)...)
	return fmt.Sprintf("(%s %s %s)", llvmBinOpSMT[inst.Op], a, b), ubs, nil
}

func llvmSpecialUBPreds(inst LLVMInst, a, b string) []string {
	var ubs []string
	if inst.Op == "shl" || inst.Op == "lshr" || inst.Op == "ashr" {
		ubs = append(ubs, fmt.Sprintf("(bvuge %s (_ bv%d %d))", b, inst.Bits, inst.Bits))
	}
	if inst.Op == "or" && slices.Contains(inst.Flags, "disjoint") {
		ubs = append(ubs, fmt.Sprintf("(not (= (bvand %s %s) (_ bv0 %d)))", a, b, inst.Bits))
	}
	if (inst.Op == "lshr" || inst.Op == "ashr") && slices.Contains(inst.Flags, "exact") {
		ubs = append(ubs, fmt.Sprintf("(not (= (bvshl (%s %s %s) %s) %s))", llvmBinOpSMT[inst.Op], a, b, b, a))
	}
	return ubs
}

func llvmOverflowUBPreds(inst LLVMInst, a, b string) []string {
	if inst.Op == "shl" {
		return llvmShlOverflowUBPreds(inst, a, b)
	}
	if inst.Op != "add" && inst.Op != "sub" && inst.Op != "mul" {
		return nil
	}
	var ubs []string
	for _, flag := range []struct {
		name   string
		signed bool
	}{{"nsw", true}, {"nuw", false}} {
		if slices.Contains(inst.Flags, flag.name) {
			if p := llvmOverflowPred(inst, a, b, flag.signed); p != "" {
				ubs = append(ubs, p)
			}
		}
	}
	return ubs
}

func llvmShlOverflowUBPreds(inst LLVMInst, a, b string) []string {
	var ubs []string
	if slices.Contains(inst.Flags, "nsw") {
		ubs = append(ubs, fmt.Sprintf("(not (= (bvashr (bvshl %s %s) %s) %s))", a, b, b, a))
	}
	if slices.Contains(inst.Flags, "nuw") {
		ubs = append(ubs, fmt.Sprintf("(not (= (bvlshr (bvshl %s %s) %s) %s))", a, b, b, a))
	}
	return ubs
}

func llvmOverflowPred(inst LLVMInst, a, b string, signed bool) string {
	w := inst.Bits
	if inst.Op == "mul" {
		if pred, ok := llvmConstMulOverflowPred(inst, a, b, signed); ok {
			return pred
		}
	}
	extW := w
	if inst.Op == "add" || inst.Op == "sub" {
		extW = 1
	}
	op := llvmBinOpSMT[inst.Op]
	ext := "zero_extend"
	if signed {
		ext = "sign_extend"
	}
	sa := fmt.Sprintf("((_ %s %d) %s)", ext, extW, a)
	sb := fmt.Sprintf("((_ %s %d) %s)", ext, extW, b)
	wide := fmt.Sprintf("(%s %s %s)", op, sa, sb)
	narrow := fmt.Sprintf("((_ %s %d) (%s %s %s))", ext, extW, op, a, b)
	return fmt.Sprintf("(not (= %s %s))", wide, narrow)
}

func llvmConstMulOverflowPred(inst LLVMInst, a, b string, signed bool) (string, bool) {
	varExpr, cVal, ok := splitConstMulArgs(inst.Args[0], inst.Args[1], a, b)
	if !ok {
		return "", false
	}
	w := inst.Bits
	if !signed {
		mod := new(big.Int).Lsh(big.NewInt(1), uint(w)) //nolint:gosec // LLVM bit width is 1..128
		cU := new(big.Int).Mod(cVal, mod)
		if cU.Sign() == 0 {
			return "", true
		}
		maxU := new(big.Int).Sub(mod, big.NewInt(1))
		hi := new(big.Int).Quo(maxU, cU)
		return fmt.Sprintf("(bvugt %s %s)", varExpr, formatBVConstBig(hi, w)), true
	}
	lo, hi, neverOverflows := signedMulNoOverflowBounds(cVal, w)
	if neverOverflows {
		return "", true
	}
	return fmt.Sprintf("(or (bvslt %s %s) (bvsgt %s %s))",
		varExpr, formatBVConstBig(lo, w), varExpr, formatBVConstBig(hi, w)), true
}

func splitConstMulArgs(rawA, rawB, smtA, smtB string) (varExpr string, cVal *big.Int, ok bool) {
	if v, isConst := new(big.Int).SetString(rawB, 10); isConst {
		return smtA, v, true
	}
	if v, isConst := new(big.Int).SetString(rawA, 10); isConst {
		return smtB, v, true
	}
	return "", nil, false
}

// signedMulNoOverflowBounds returns exact inclusive [lo, hi] bounds for a signed w-bit integer v
// such that v * c fits in [-2^(w-1), 2^(w-1)-1]. Returns neverOverflows=true when c == 0.
func signedMulNoOverflowBounds(cRaw *big.Int, w int64) (lo, hi *big.Int, neverOverflows bool) {
	half := new(big.Int).Lsh(big.NewInt(1), uint(w-1)) //nolint:gosec // LLVM bit width is 1..128
	mod := new(big.Int).Lsh(big.NewInt(1), uint(w))    //nolint:gosec // LLVM bit width is 1..128
	c := new(big.Int).Mod(cRaw, mod)
	if c.Cmp(half) >= 0 {
		c.Sub(c, mod)
	}
	if c.Sign() == 0 {
		return nil, nil, true
	}
	maxPos := new(big.Int).Sub(half, big.NewInt(1))
	if c.Sign() > 0 {
		lo = new(big.Int).Neg(new(big.Int).Quo(half, c))
		hi = new(big.Int).Quo(maxPos, c)
		return lo, hi, false
	}
	absC := new(big.Int).Neg(c)
	lo = new(big.Int).Neg(new(big.Int).Quo(maxPos, absC))
	hi = new(big.Int).Quo(half, absC)
	if hi.Cmp(maxPos) > 0 {
		hi.Set(maxPos)
	}
	return lo, hi, false
}

func lowerLLVMCastSMT(inst LLVMInst, exprs map[string]string) (string, []string, error) {
	a, err := llvmArgSMT(inst.Args[0], inst.SrcBits, exprs)
	if err != nil {
		return "", nil, err
	}
	var ubs []string
	switch inst.Op {
	case "trunc":
		expr := fmt.Sprintf("((_ extract %d 0) %s)", inst.Bits-1, a)
		if slices.Contains(inst.Flags, "nuw") {
			ubs = append(ubs, fmt.Sprintf("(not (= ((_ zero_extend %d) %s) %s))", inst.SrcBits-inst.Bits, expr, a))
		}
		if slices.Contains(inst.Flags, "nsw") {
			ubs = append(ubs, fmt.Sprintf("(not (= ((_ sign_extend %d) %s) %s))", inst.SrcBits-inst.Bits, expr, a))
		}
		return expr, ubs, nil
	case "sext":
		return fmt.Sprintf("((_ sign_extend %d) %s)", inst.Bits-inst.SrcBits, a), nil, nil
	case "zext":
		if slices.Contains(inst.Flags, "nneg") {
			ubs = append(ubs, fmt.Sprintf("(bvslt %s (_ bv0 %d))", a, inst.SrcBits))
		}
		return fmt.Sprintf("((_ zero_extend %d) %s)", inst.Bits-inst.SrcBits, a), ubs, nil
	default:
		return "", nil, fmt.Errorf("unknown cast %s", inst.Op)
	}
}

var llvmICmpSMT = map[string]string{
	"eq": "=", "slt": "bvslt", "sle": "bvsle", "sgt": "bvsgt", "sge": "bvsge",
	"ult": "bvult", "ule": "bvule", "ugt": "bvugt", "uge": "bvuge",
}

func lowerLLVMICmpSMT(inst LLVMInst, exprs map[string]string) (string, []string, error) {
	a, err1 := llvmArgSMT(inst.Args[0], inst.SrcBits, exprs)
	b, err2 := llvmArgSMT(inst.Args[1], inst.SrcBits, exprs)
	if err1 != nil || err2 != nil {
		return "", nil, fmt.Errorf("unresolved icmp operands")
	}
	var ubs []string
	if slices.Contains(inst.Flags, "samesign") {
		ubs = append(ubs, fmt.Sprintf("(bvslt (bvxor %s %s) (_ bv0 %d))", a, b, inst.SrcBits))
	}
	var cond string
	if inst.Pred == "ne" {
		cond = fmt.Sprintf("(not (= %s %s))", a, b)
	} else if smtOp, ok := llvmICmpSMT[inst.Pred]; ok {
		cond = fmt.Sprintf("(%s %s %s)", smtOp, a, b)
	} else {
		return "", nil, fmt.Errorf("unsupported icmp pred %q", inst.Pred)
	}
	return fmt.Sprintf("(ite %s (_ bv1 1) (_ bv0 1))", cond), ubs, nil
}

func lowerLLVMSelectSMT(inst LLVMInst, exprs map[string]string) (string, []string, error) {
	c, err0 := llvmArgSMT(inst.Args[0], 1, exprs)
	t, err1 := llvmArgSMT(inst.Args[1], inst.Bits, exprs)
	f, err2 := llvmArgSMT(inst.Args[2], inst.Bits, exprs)
	if err0 != nil || err1 != nil || err2 != nil {
		return "", nil, fmt.Errorf("unresolved select operands")
	}
	return fmt.Sprintf("(ite (= %s (_ bv1 1)) %s %s)", c, t, f), nil, nil
}
