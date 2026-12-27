package verify_test

import (
	"fmt"
	"maps"
	"math/big"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"gosuda.org/pqc/tools/pqctv/verify"
)

type smtNode struct {
	atom string
	list []smtNode
}

type smtBV struct {
	val   *big.Int
	width int
}

type smtFuncDef struct {
	params []string
	widths []int
	body   smtNode
}

func tokenizeSMTLine(ln string, toks []string) []string {
	if idx := strings.IndexByte(ln, ';'); idx >= 0 {
		ln = ln[:idx]
	}
	ln = strings.ReplaceAll(ln, "(", " ( ")
	ln = strings.ReplaceAll(ln, ")", " ) ")
	return append(toks, strings.Fields(ln)...)
}

func tokenizeSMT(src string) []string {
	var toks []string
	for ln := range strings.SplitSeq(src, "\n") {
		toks = tokenizeSMTLine(ln, toks)
	}
	return toks
}

func parseSMTNodes(toks []string) ([]smtNode, error) {
	var out []smtNode
	pos := 0
	for pos < len(toks) {
		n, next, err := parseOneSMT(toks, pos)
		if err != nil {
			return nil, err
		}
		out = append(out, n)
		pos = next
	}
	return out, nil
}

func parseOneSMT(toks []string, pos int) (smtNode, int, error) {
	if toks[pos] != "(" {
		return smtNode{atom: toks[pos]}, pos + 1, nil
	}
	pos++
	var items []smtNode
	for pos < len(toks) && toks[pos] != ")" {
		n, next, err := parseOneSMT(toks, pos)
		if err != nil {
			return smtNode{}, 0, err
		}
		items = append(items, n)
		pos = next
	}
	if pos >= len(toks) || toks[pos] != ")" {
		return smtNode{}, 0, fmt.Errorf("unterminated SMT s-expression")
	}
	return smtNode{list: items}, pos + 1, nil
}

func parseSMTDefs(src string) (map[string]smtFuncDef, error) {
	nodes, err := parseSMTNodes(tokenizeSMT(src))
	if err != nil {
		return nil, err
	}
	defs := make(map[string]smtFuncDef)
	for _, n := range nodes {
		if len(n.list) != 5 || n.list[0].atom != "define-fun" {
			continue
		}
		name := n.list[1].atom
		var params []string
		var widths []int
		for _, p := range n.list[2].list {
			if len(p.list) != 2 || len(p.list[1].list) != 3 {
				return nil, fmt.Errorf("unsupported param in %s", name)
			}
			w, err := strconv.Atoi(p.list[1].list[2].atom)
			if err != nil {
				return nil, err
			}
			params = append(params, p.list[0].atom)
			widths = append(widths, w)
		}
		defs[name] = smtFuncDef{params: params, widths: widths, body: n.list[4]}
	}
	return defs, nil
}

func bvMask(w int) *big.Int {
	return new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(w)), big.NewInt(1))
}

func bvNorm(v *big.Int, w int) smtBV {
	m := new(big.Int).Lsh(big.NewInt(1), uint(w))
	r := new(big.Int).Mod(v, m)
	return smtBV{val: r, width: w}
}

func bvSigned(b smtBV) *big.Int {
	half := new(big.Int).Lsh(big.NewInt(1), uint(b.width-1))
	if b.val.Cmp(half) >= 0 {
		full := new(big.Int).Lsh(big.NewInt(1), uint(b.width))
		return new(big.Int).Sub(b.val, full)
	}
	return new(big.Int).Set(b.val)
}

func evalSMTNode(n smtNode, env map[string]smtBV, defs map[string]smtFuncDef) (smtBV, error) {
	if len(n.list) == 0 {
		return evalSMTAtom(n.atom, env)
	}
	head := n.list[0]
	if head.atom == "let" {
		return evalSMTLet(n.list, env, defs)
	}
	if len(head.list) > 0 && head.list[0].atom == "_" {
		return evalSMTIndexed(head.list, n.list[1:], env, defs)
	}
	if def, ok := defs[head.atom]; ok {
		return evalSMTCall(def, n.list[1:], env, defs)
	}
	return evalSMTOp(head.atom, n.list[1:], env, defs)
}

func evalSMTAtom(atom string, env map[string]smtBV) (smtBV, error) {
	if v, ok := env[atom]; ok {
		return v, nil
	}
	if strings.HasPrefix(atom, "#x") {
		hexStr := atom[2:]
		val, ok := new(big.Int).SetString(hexStr, 16)
		if !ok {
			return smtBV{}, fmt.Errorf("bad hex literal %s", atom)
		}
		return bvNorm(val, len(hexStr)*4), nil
	}
	return smtBV{}, fmt.Errorf("unknown SMT symbol %q", atom)
}

func evalSMTLet(list []smtNode, env map[string]smtBV, defs map[string]smtFuncDef) (smtBV, error) {
	child := make(map[string]smtBV, len(env)+len(list[1].list))
	maps.Copy(child, env)
	for _, bind := range list[1].list {
		v, err := evalSMTNode(bind.list[1], env, defs)
		if err != nil {
			return smtBV{}, err
		}
		child[bind.list[0].atom] = v
	}
	return evalSMTNode(list[2], child, defs)
}

func evalSMTExtract(opList []smtNode, arg smtBV) (smtBV, error) {
	hi, err1 := strconv.Atoi(opList[2].atom)
	lo, err2 := strconv.Atoi(opList[3].atom)
	if err1 != nil || err2 != nil {
		return smtBV{}, fmt.Errorf("bad extract bounds")
	}
	shifted := new(big.Int).Rsh(arg.val, uint(lo))
	return bvNorm(shifted, hi-lo+1), nil
}

func evalSMTExtend(op string, extStr string, arg smtBV) (smtBV, error) {
	ext, err := strconv.Atoi(extStr)
	if err != nil {
		return smtBV{}, err
	}
	if op == "sign_extend" {
		return bvNorm(bvSigned(arg), arg.width+ext), nil
	}
	return bvNorm(arg.val, arg.width+ext), nil
}

func evalSMTIndexed(opList, args []smtNode, env map[string]smtBV, defs map[string]smtFuncDef) (smtBV, error) {
	op := opList[1].atom
	arg, err := evalSMTNode(args[0], env, defs)
	if err != nil {
		return smtBV{}, err
	}
	switch op {
	case "zero_extend", "sign_extend":
		return evalSMTExtend(op, opList[2].atom, arg)
	case "extract":
		return evalSMTExtract(opList, arg)
	default:
		return smtBV{}, fmt.Errorf("unsupported indexed SMT op %q", op)
	}
}

func evalSMTCall(def smtFuncDef, args []smtNode, env map[string]smtBV, defs map[string]smtFuncDef) (smtBV, error) {
	if len(args) != len(def.params) {
		return smtBV{}, fmt.Errorf("arity mismatch")
	}
	child := make(map[string]smtBV, len(def.params))
	for i, a := range args {
		v, err := evalSMTNode(a, env, defs)
		if err != nil {
			return smtBV{}, err
		}
		child[def.params[i]] = bvNorm(v.val, def.widths[i])
	}
	return evalSMTNode(def.body, child, defs)
}

func evalSMTOp(op string, args []smtNode, env map[string]smtBV, defs map[string]smtFuncDef) (smtBV, error) {
	if op == "_" && len(args) == 2 && strings.HasPrefix(args[0].atom, "bv") {
		val, ok := new(big.Int).SetString(args[0].atom[2:], 10)
		w, err := strconv.Atoi(args[1].atom)
		if !ok || err != nil {
			return smtBV{}, fmt.Errorf("bad (_ bvN W)")
		}
		return bvNorm(val, w), nil
	}
	vals := make([]smtBV, len(args))
	for i, a := range args {
		v, err := evalSMTNode(a, env, defs)
		if err != nil {
			return smtBV{}, err
		}
		vals[i] = v
	}
	return applySMTBVOp(op, vals)
}

func applySMTBitOp(op string, a, b smtBV) (smtBV, bool) {
	w := a.width
	switch op {
	case "bvand":
		return smtBV{val: new(big.Int).And(a.val, b.val), width: w}, true
	case "bvor":
		return smtBV{val: new(big.Int).Or(a.val, b.val), width: w}, true
	case "bvxor":
		return smtBV{val: new(big.Int).Xor(a.val, b.val), width: w}, true
	case "bvshl":
		return bvNorm(new(big.Int).Lsh(a.val, uint(b.val.Uint64())), w), true
	case "bvlshr":
		return bvNorm(new(big.Int).Rsh(a.val, uint(b.val.Uint64())), w), true
	case "bvashr":
		return bvNorm(new(big.Int).Rsh(bvSigned(a), uint(b.val.Uint64())), w), true
	default:
		return smtBV{}, false
	}
}

func applySMTBVOp(op string, vals []smtBV) (smtBV, error) {
	w := vals[0].width
	switch op {
	case "bvnot":
		return smtBV{val: new(big.Int).Xor(vals[0].val, bvMask(w)), width: w}, nil
	case "bvadd":
		return bvNorm(new(big.Int).Add(vals[0].val, vals[1].val), w), nil
	case "bvsub":
		return bvNorm(new(big.Int).Sub(vals[0].val, vals[1].val), w), nil
	case "bvmul":
		return bvNorm(new(big.Int).Mul(vals[0].val, vals[1].val), w), nil
	default:
		if res, ok := applySMTBitOp(op, vals[0], vals[1]); ok {
			return res, nil
		}
		return smtBV{}, fmt.Errorf("unsupported SMT op %q", op)
	}
}

func invokeSMTSpec(defs map[string]smtFuncDef, name string, args ...*big.Int) (smtBV, error) {
	def, ok := defs[name]
	if !ok {
		return smtBV{}, fmt.Errorf("missing SMT spec %q", name)
	}
	if len(args) != len(def.params) {
		return smtBV{}, fmt.Errorf("%s expects %d args, got %d", name, len(def.params), len(args))
	}
	env := make(map[string]smtBV, len(args))
	for i, p := range def.params {
		env[p] = bvNorm(args[i], def.widths[i])
	}
	return evalSMTNode(def.body, env, defs)
}

func checkPhase2SMTSpecs(t *testing.T, smtSrc string) error {
	t.Helper()
	defs, err := parseSMTDefs(smtSrc)
	if err != nil {
		return err
	}
	if err := checkSMTFqFreezeSpecs(defs); err != nil {
		return err
	}
	if err := checkSMTHQCBarrettSpecs(defs); err != nil {
		return err
	}
	return checkSMTOtherPhase2Specs(defs)
}

func checkSMTFqFreezeSpecs(defs map[string]smtFuncDef) error {
	for _, tc := range []struct {
		name string
		q    int64
	}{
		{"spec_fq_freeze_4591", 4591},
		{"spec_fq_freeze_7177", 7177},
		{"spec_fq_freeze_7879", 7879},
	} {
		half := (tc.q - 1) / 2
		samples := []int64{-33554432, -22957296, -tc.q * 1000, -tc.q, -half - 1, -half, -1, 0, 1, half, half + 1, tc.q, 22957296, 33554432}
		for _, a := range samples {
			gotBV, err := invokeSMTSpec(defs, tc.name, big.NewInt(a))
			if err != nil {
				return err
			}
			got := bvSigned(gotBV).Int64()
			if got < -half || got > half || (a-got)%tc.q != 0 {
				return fmt.Errorf("%s(%d) = %d outside [-%d, %d] or mod %d mismatch", tc.name, a, got, half, half, tc.q)
			}
		}
	}
	return nil
}

func checkSMTHQCBarrettSpecs(defs map[string]smtFuncDef) error {
	for _, tc := range []struct {
		name string
		n    int64
	}{
		{"spec_hqc_barrett_17669", 17669},
		{"spec_hqc_barrett_35851", 35851},
		{"spec_hqc_barrett_57637", 57637},
	} {
		for _, x := range []int64{0, 1, tc.n - 1, tc.n, tc.n + 1, 2 * tc.n, 16714729, 16777214, 16777215} {
			gotBV, err := invokeSMTSpec(defs, tc.name, big.NewInt(x))
			if err != nil {
				return err
			}
			if got := gotBV.val.Int64(); got != x%tc.n {
				return fmt.Errorf("%s(%d) = %d, want %d", tc.name, x, got, x%tc.n)
			}
		}
	}
	return nil
}

func checkSMTOtherPhase2Specs(defs map[string]smtFuncDef) error {
	for _, x := range []int64{-32768, -4, -3, -2, -1, 0, 1, 2, 3, 4, 32767} {
		gotBV, err := invokeSMTSpec(defs, "spec_f3_freeze", big.NewInt(x))
		if err != nil {
			return err
		}
		got := bvSigned(gotBV).Int64()
		if got < -1 || got > 1 || (x-got)%3 != 0 {
			return fmt.Errorf("spec_f3_freeze(%d) = %d", x, got)
		}
	}
	if err := checkSMTDivStepSpec(defs); err != nil {
		return err
	}
	if err := checkSMTHQCHelpers(defs); err != nil {
		return err
	}
	return checkSMTFrodoX448GF2(defs)
}

func checkSMTDivStepSpec(defs map[string]smtFuncDef) error {
	for _, d := range []int64{-4096, -1, 0, 1, 4096} {
		for _, g0 := range []int64{-4096, -1, 0, 1, 4096} {
			gotBV, err := invokeSMTSpec(defs, "spec_divstep_inner", big.NewInt(d), big.NewInt(g0))
			if err != nil {
				return err
			}
			swap := uint64(0)
			dNew := d + 1
			if d > 0 && g0 != 0 {
				swap = 1
				dNew = 1 - d
			}
			want := (swap << 31) | uint64(uint16(dNew&0xFFFF))
			if gotBV.val.Uint64() != want {
				return fmt.Errorf("spec_divstep_inner(%d,%d) = %#x, want %#x", d, g0, gotBV.val.Uint64(), want)
			}
		}
	}
	return nil
}

func checkSMTHQCHelpers(defs map[string]smtFuncDef) error {
	gfBV, err := invokeSMTSpec(defs, "spec_hqc_gf_mul", big.NewInt(0x80), big.NewInt(0x02))
	if err != nil {
		return fmt.Errorf("spec_hqc_gf_mul eval: %w", err)
	}
	if gfBV.val.Uint64() != 0x1b {
		return fmt.Errorf("spec_hqc_gf_mul(0x80, 0x02) = %v, want 0x1b", gfBV.val)
	}
	rmBV, err := invokeSMTSpec(defs, "spec_hqc_rm_hadamard_step", big.NewInt(10), big.NewInt(3))
	if err != nil {
		return fmt.Errorf("spec_hqc_rm_hadamard_step eval: %w", err)
	}
	if rmBV.val.Uint64() != ((13 << 16) | 7) {
		return fmt.Errorf("spec_hqc_rm_hadamard_step mismatch: %v", rmBV.val)
	}
	dupBV, err := invokeSMTSpec(defs, "spec_hqc_ct_dup_check_step", big.NewInt(42), big.NewInt(42), big.NewInt(0))
	if err != nil {
		return fmt.Errorf("spec_hqc_ct_dup_check_step eval: %w", err)
	}
	if dupBV.val.Uint64() != 1 {
		return fmt.Errorf("spec_hqc_ct_dup_check_step mismatch: %v", dupBV.val)
	}
	return nil
}

func checkSMTFrodoX448GF2(defs map[string]smtFuncDef) error {
	macBV, err := invokeSMTSpec(defs, "spec_frodo_mac_4x8_lane",
		big.NewInt(1), big.NewInt(2), big.NewInt(3), big.NewInt(4), big.NewInt(5),
		big.NewInt(6), big.NewInt(7), big.NewInt(8), big.NewInt(9))
	if err != nil {
		return fmt.Errorf("spec_frodo_mac_4x8_lane eval: %w", err)
	}
	if macBV.val.Uint64() != 141 {
		return fmt.Errorf("spec_frodo_mac_4x8_lane = %v, want 141", macBV.val)
	}
	for _, tc := range [][3]uint64{
		{0, 1, 0},
		{0xFFFFFFFFFFFFFFFF, 0, 1},
		{0x8000000000000000, 36028797018963967, 4611686018427387903},
		{0xFFFFFFFFFFFFFFFF, 36028797018963967, 4611686018427387903},
	} {
		loB := new(big.Int).SetUint64(tc[0])
		hiB := new(big.Int).SetUint64(tc[1])
		cinB := new(big.Int).SetUint64(tc[2])
		gotBV, err := invokeSMTSpec(defs, "spec_x448_carry_step", loB, hiB, cinB)
		if err != nil {
			return err
		}
		sumLo := tc[0] + tc[2]
		var c64 uint64
		if sumLo < tc[0] {
			c64 = 1
		}
		want := (sumLo >> 56) | ((tc[1] + c64) << 8)
		if gotBV.val.Uint64() != want {
			return fmt.Errorf("spec_x448_carry_step(%#x,%#x,%#x) = %#x, want %#x", tc[0], tc[1], tc[2], gotBV.val.Uint64(), want)
		}
	}
	gf2BV, err := invokeSMTSpec(defs, "spec_gf2_xor_lane", new(big.Int).SetUint64(0xF0F0), new(big.Int).SetUint64(0x0FF0))
	if err != nil {
		return fmt.Errorf("spec_gf2_xor_lane eval: %w", err)
	}
	if gf2BV.val.Uint64() != 0xFF00 {
		return fmt.Errorf("spec_gf2_xor_lane mismatch: %v", gf2BV.val)
	}
	return nil
}

func TestPhase2SMTEvaluatorAndNegativeTamperDetection(t *testing.T) {
	smtPath := filepath.Join("..", "..", "..", "spec", "generated", "phase2_scalar.smt2")
	raw, err := os.ReadFile(smtPath)
	if err != nil {
		t.Fatalf("read %s: %v", smtPath, err)
	}
	smtText := string(raw)
	if err := checkPhase2SMTSpecs(t, smtText); err != nil {
		t.Fatalf("phase2_scalar.smt2 semantic check failed: %v", err)
	}

	tampered4591 := strings.Replace(smtText, "#x000000000e465ee8", "#x000000000e465ea8", 1)
	if err := checkPhase2SMTSpecs(t, tampered4591); err == nil {
		t.Fatal("tampered spec_fq_freeze_4591 multiplier unexpectedly passed SMT evaluator")
	}
	tampered57637 := strings.Replace(smtText, "#x0000000001231589", "#x0000000001231609", 1)
	if err := checkPhase2SMTSpecs(t, tampered57637); err == nil {
		t.Fatal("tampered spec_hqc_barrett_57637 multiplier unexpectedly passed SMT evaluator")
	}
}

type smtSpecCase struct {
	name string
	args []*big.Int
	want uint64
}

func runSMTSpecCases(defs map[string]smtFuncDef, cases []smtSpecCase) error {
	for _, tc := range cases {
		v, err := invokeSMTSpec(defs, tc.name, tc.args...)
		if err != nil {
			return fmt.Errorf("%s eval: %w", tc.name, err)
		}
		if v.val.Uint64() != tc.want {
			return fmt.Errorf("%s = %#x, want %#x", tc.name, v.val.Uint64(), tc.want)
		}
	}
	return nil
}

func checkPhase3SMTSpecs(smtSrc string) error {
	defs, err := parseSMTDefs(smtSrc)
	if err != nil {
		return err
	}
	a := new(big.Int).SetUint64(0x1122334455667788)
	b := new(big.Int).SetUint64(0x99aabbccddeeff00)
	z := big.NewInt(0)
	cases := []smtSpecCase{
		{name: "spec_x448_cswap_limb", args: []*big.Int{a, b, z}, want: 0x1122334455667788},
		{name: "spec_x448_cswap_limb", args: []*big.Int{a, b, big.NewInt(1)}, want: 0x99aabbccddeeff00},
		{name: "spec_x448_clamp_low", args: []*big.Int{big.NewInt(0xFF)}, want: 0xFC},
		{name: "spec_x448_clamp_high", args: []*big.Int{big.NewInt(0x05)}, want: 0x85},
		{name: "spec_ed448_fe_cmov_limb", args: []*big.Int{a, b, big.NewInt(1)}, want: 0x99aabbccddeeff00},
		{name: "spec_ed448_window_select_mask", args: []*big.Int{big.NewInt(7), big.NewInt(7)}, want: ^uint64(0)},
		{name: "spec_ed448_window_select_mask", args: []*big.Int{big.NewInt(7), big.NewInt(8)}, want: 0},
		{name: "spec_aegis_xtime", args: []*big.Int{big.NewInt(0x80)}, want: 0x1B},
		{name: "spec_aegis_xtime", args: []*big.Int{big.NewInt(0x57)}, want: 0xAE},
		{name: "spec_polyval_mul_step_lo", args: []*big.Int{big.NewInt(1), z, z, z, z}, want: 0},
		{name: "spec_polyval_mul_step_hi", args: []*big.Int{big.NewInt(1), z, z, z, z}, want: 0xE100000000000000},
		{name: "spec_mceliece_gf_mul12", args: []*big.Int{big.NewInt(0x0800), big.NewInt(0x0002)}, want: 0x0009},
		{name: "spec_mceliece_gf_mul13", args: []*big.Int{big.NewInt(0x1000), big.NewInt(0x0002)}, want: 0x001B},
		{name: "spec_mceliece_benes_swap_step", args: []*big.Int{big.NewInt(0x1234), big.NewInt(0x5678), big.NewInt(1)}, want: 0x5678},
		{name: "spec_mceliece_bm_select_mask", args: []*big.Int{big.NewInt(5), big.NewInt(4), big.NewInt(4)}, want: 0xFFFFFFFF},
		{name: "spec_mceliece_bm_select_mask", args: []*big.Int{big.NewInt(5), big.NewInt(6), big.NewInt(4)}, want: 0},
	}
	return runSMTSpecCases(defs, cases)
}

func TestPhase3SMTEvaluatorAndNegativeTamperDetection(t *testing.T) {
	smtPath := filepath.Join("..", "..", "..", "spec", "generated", "phase3_scalar.smt2")
	raw, err := os.ReadFile(smtPath)
	if err != nil {
		t.Fatalf("read %s: %v", smtPath, err)
	}
	smtText := string(raw)
	if err := checkPhase3SMTSpecs(smtText); err != nil {
		t.Fatalf("phase3_scalar.smt2 semantic check failed: %v", err)
	}

	tamperedGF12 := strings.Replace(smtText, "#x00001009", "#x0000100b", 11)
	if err := checkPhase3SMTSpecs(tamperedGF12); err == nil {
		t.Fatal("tampered spec_mceliece_gf_mul12 unexpectedly passed SMT evaluator")
	}
	tamperedPolyval := strings.Replace(smtText, "#xe100000000000000", "#xe200000000000000", 1)
	if err := checkPhase3SMTSpecs(tamperedPolyval); err == nil {
		t.Fatal("tampered spec_polyval_mul_step_hi unexpectedly passed SMT evaluator")
	}
}

func TestMul64EmittedSMTEvaluatesBitExact(t *testing.T) {
	const src = `package negfix
import "math/bits"
func SNTRUPNTTMontMul(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	pInv := uint64(0xc000001200000001)
	m := lo * pInv
	p := uint64(0x3fffffee00000001)
	mHi, _ := bits.Mul64(m, p)
	diff := hi - mHi
	res := diff + p
	return res
}`
	_, fn := loadFixturePkgAndFunc(t, src, "SNTRUPNTTMontMul", "amd64")
	ks := verify.KernelSpec{
		Name:       "SNTRUPNTTMontMul",
		SMTSpec:    "spec_sntrup_ntt_mont_mul",
		SecretArgs: []string{"a", "b"},
		Preconds:   []string{"0 <= a <= 18446744073709551615", "0 <= b <= 18446744073709551615"},
	}
	specStub := []byte("(define-fun spec_sntrup_ntt_mont_mul ((a (_ BitVec 64)) (b (_ BitVec 64))) (_ BitVec 64) a)\n")
	q, err := verify.EmitKernelSMT(fn, ks, specStub)
	if err != nil {
		t.Fatalf("EmitKernelSMT(SNTRUPNTTMontMul): %v", err)
	}
	defs, err := parseSMTDefs(q)
	if err != nil {
		t.Fatalf("parseSMTDefs(go_SNTRUPNTTMontMul): %v", err)
	}
	const nttP uint64 = 0x3fffffee00000001
	const nttR2 uint64 = 0x0005afbfffffaf10
	for _, x := range []uint64{0, 1, 4591, 7879, nttP - 1} {
		mx, err := invokeSMTSpec(defs, "go_SNTRUPNTTMontMul", new(big.Int).SetUint64(x), new(big.Int).SetUint64(nttR2))
		if err != nil {
			t.Fatalf("invokeSMTSpec(mx): %v", err)
		}
		back, err := invokeSMTSpec(defs, "go_SNTRUPNTTMontMul", mx.val, big.NewInt(1))
		if err != nil {
			t.Fatalf("invokeSMTSpec(back): %v", err)
		}
		if got := back.val.Uint64() % nttP; got != x%nttP {
			t.Fatalf("SMT go_SNTRUPNTTMontMul R^2 roundtrip(%d) = %d, want %d", x, got, x%nttP)
		}
	}
}
