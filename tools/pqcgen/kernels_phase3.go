package main

import (
	"fmt"

	"gosuda.org/pqc/tools/pqcgen/ir"
)

func buildPhase3RootKernels() []ir.Kernel {
	return []ir.Kernel{
		buildX448CSwapLimb(),
		buildX448ClampLow(),
		buildX448ClampHigh(),
		buildEd448FeCMovLimb(),
		buildEd448WindowSelectMask(),
		buildAEGISXTime(),
		buildPolyvalMulStepLo(),
		buildPolyvalMulStepHi(),
	}
}

const (
	sntrupNTTP     uint64 = 0x3fffffee00000001
	sntrupNTTTwoP  uint64 = 0x7fffffdc00000002
	sntrupNTTFourP uint64 = 0xffffffb800000004
	sntrupNTTHalfP uint64 = 0x1ffffff700000001
	sntrupNTTPInv  uint64 = 0xc000001200000001
)

func buildPhase3ConservativeKernels() []ir.Kernel {
	return []ir.Kernel{
		buildMcElieceGFMul("McElieceGFMul12", 12, 0x1009),
		buildMcElieceGFMul("McElieceGFMul13", 13, 0x201B),
		buildMcElieceBenesSwapStep(),
		buildMcElieceBMSelectMask(),
		buildSNTRUPFqReduce64("SNTRUPFqReduce64_4591", 4591, 239492840, 38000000000),
		buildSNTRUPFqReduce64("SNTRUPFqReduce64_7177", 7177, 153199335, 55000000000),
		buildSNTRUPFqReduce64("SNTRUPFqReduce64_7879", 7879, 139549642, 60000000000),
		buildSNTRUPNTTMontMul(),
		buildSNTRUPNTTReduce2P(),
		buildSNTRUPNTTSub2P(),
		buildSNTRUPNTTCanon(),
		buildSNTRUPNTTFromI16(),
		buildSNTRUPNTTToI64(),
		buildSNTRUPR3LinComb("SNTRUPR3LinCombPos", false),
		buildSNTRUPR3LinComb("SNTRUPR3LinCombNeg", true),
	}
}

func buildX448CSwapLimb() ir.Kernel {
	return buildU64SwapKernel("X448CSwapLimb", "swap")
}

func buildMcElieceBenesSwapStep() ir.Kernel {
	return buildU64SwapKernel("McElieceBenesSwapStep", "cond")
}

func buildU64SwapKernel(name, condParam string) ir.Kernel {
	return ir.Kernel{
		Name:    name,
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
			{Name: "b", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
			{Name: condParam, Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 1}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "z64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 0},
			{Dst: "one64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 1},
			{Dst: "bit", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{condParam, "one64"}},
			{Dst: "mask", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "bit"}},
			{Dst: "xr", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"a", "b"}},
			{Dst: "diff", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"xr", "mask"}},
			{Dst: "res", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"a", "diff"}},
		},
	}
}

func buildX448ClampLow() ir.Kernel {
	return ir.Kernel{
		Name:    "X448ClampLow",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "b0", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 255}},
		},
		ReturnType: ir.TypeU8,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "mask", Op: ir.OpConst, Type: ir.TypeU8, Imm: 0xFC},
			{Dst: "res", Op: ir.OpAnd, Type: ir.TypeU8, Args: []string{"b0", "mask"}},
		},
	}
}

func buildX448ClampHigh() ir.Kernel {
	return ir.Kernel{
		Name:    "X448ClampHigh",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "b55", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 255}},
		},
		ReturnType: ir.TypeU8,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "hi", Op: ir.OpConst, Type: ir.TypeU8, Imm: 0x80},
			{Dst: "res", Op: ir.OpOr, Type: ir.TypeU8, Args: []string{"b55", "hi"}},
		},
	}
}

func buildEd448FeCMovLimb() ir.Kernel {
	return ir.Kernel{
		Name:    "Ed448FeCMovLimb",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "dst", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
			{Name: "src", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
			{Name: "cond", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 1}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "z64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 0},
			{Dst: "one64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 1},
			{Dst: "bit", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"cond", "one64"}},
			{Dst: "mask", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "bit"}},
			{Dst: "inv", Op: ir.OpNot, Type: ir.TypeU64, Args: []string{"mask"}},
			{Dst: "sPart", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"src", "mask"}},
			{Dst: "dPart", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"dst", "inv"}},
			{Dst: "res", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"sPart", "dPart"}},
		},
	}
}

func buildEd448WindowSelectMask() ir.Kernel {
	return ir.Kernel{
		Name:    "Ed448WindowSelectMask",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "nibble", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 15}},
			{Name: "idx", Type: ir.TypeU8, Label: ir.LabelPublic, Range: ir.Interval{Min: 0, Max: 15}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "n64", Op: ir.OpCast, Type: ir.TypeU64, Args: []string{"nibble"}},
			{Dst: "i64", Op: ir.OpCast, Type: ir.TypeU64, Args: []string{"idx"}},
			{Dst: "diff", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"n64", "i64"}},
			{Dst: "z64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 0},
			{Dst: "negDiff", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "diff"}},
			{Dst: "orVal", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"diff", "negDiff"}},
			{Dst: "nz", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"orVal"}, Imm: 63},
			{Dst: "one64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 1},
			{Dst: "eq", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"one64", "nz"}},
			{Dst: "res", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "eq"}},
		},
	}
}

func buildAEGISXTime() ir.Kernel {
	return ir.Kernel{
		Name:    "AEGISXTime",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "b", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 255}},
		},
		ReturnType: ir.TypeU8,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "b16", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"b"}},
			{Dst: "hi", Op: ir.OpLShr, Type: ir.TypeU16, Args: []string{"b16"}, Imm: 7},
			{Dst: "z16", Op: ir.OpConst, Type: ir.TypeU16, Imm: 0},
			{Dst: "mask", Op: ir.OpSub, Type: ir.TypeU16, Args: []string{"z16", "hi"}},
			{Dst: "sh", Op: ir.OpShl, Type: ir.TypeU16, Args: []string{"b16"}, Imm: 1},
			{Dst: "poly", Op: ir.OpConst, Type: ir.TypeU16, Imm: 0x1B},
			{Dst: "red", Op: ir.OpAnd, Type: ir.TypeU16, Args: []string{"poly", "mask"}},
			{Dst: "out16", Op: ir.OpXor, Type: ir.TypeU16, Args: []string{"sh", "red"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeU8, Args: []string{"out16"}},
		},
	}
}

func polyvalStepParams() []ir.Param {
	return []ir.Param{
		{Name: "zlo", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
		{Name: "zhi", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
		{Name: "alo", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
		{Name: "ahi", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
		{Name: "bit", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 1}},
	}
}

func polyvalStepPrefixInsts() []ir.Inst {
	return []ir.Inst{
		{Dst: "z64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 0},
		{Dst: "one64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 1},
		{Dst: "b0", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"bit", "one64"}},
		{Dst: "bitMask", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "b0"}},
		{Dst: "aLoM", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"alo", "bitMask"}},
		{Dst: "aHiM", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"ahi", "bitMask"}},
		{Dst: "tlo", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"zlo", "aLoM"}},
		{Dst: "thi", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"zhi", "aHiM"}},
	}
}

func buildPolyvalMulStepLo() ir.Kernel {
	body := polyvalStepPrefixInsts()
	body = append(body,
		ir.Inst{Dst: "tloSh", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"tlo"}, Imm: 1},
		ir.Inst{Dst: "thiSh", Op: ir.OpShl, Type: ir.TypeU64, Args: []string{"thi"}, Imm: 63},
		ir.Inst{Dst: "res", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"tloSh", "thiSh"}},
	)
	return ir.Kernel{
		Name:       "PolyvalMulStepLo",
		Package:    "kernels",
		Params:     polyvalStepParams(),
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body:       body,
	}
}

func buildPolyvalMulStepHi() ir.Kernel {
	body := polyvalStepPrefixInsts()
	body = append(body,
		ir.Inst{Dst: "lsb", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"tlo", "one64"}},
		ir.Inst{Dst: "redMask", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "lsb"}},
		ir.Inst{Dst: "invXHi", Op: ir.OpConst, Type: ir.TypeU64, ImmU64: 0xE100000000000000},
		ir.Inst{Dst: "red", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"invXHi", "redMask"}},
		ir.Inst{Dst: "thiSh", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"thi"}, Imm: 1},
		ir.Inst{Dst: "res", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"thiSh", "red"}},
	)
	return ir.Kernel{
		Name:       "PolyvalMulStepHi",
		Package:    "kernels",
		Params:     polyvalStepParams(),
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body:       body,
	}
}

// buildMcElieceGFMul builds an unrolled straight-line GF(2^m) multiplier modulo poly (m in {12, 13}).
func buildMcElieceGFMul(name string, m int, poly int64) ir.Kernel {
	maxVal := (int64(1) << m) - 1
	body := []ir.Inst{
		{Dst: "a32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"a"}},
		{Dst: "b32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"b"}},
		{Dst: "zero32", Op: ir.OpConst, Type: ir.TypeU32, Imm: 0},
		{Dst: "one32", Op: ir.OpConst, Type: ir.TypeU32, Imm: 1},
		{Dst: "poly", Op: ir.OpConst, Type: ir.TypeU32, Imm: poly},
		{Dst: "p0", Op: ir.OpConst, Type: ir.TypeU32, Imm: 0},
	}
	body, prevP := appendMcGFMulProducts(body, "p0", m)
	body, cur := appendMcGFReduce(body, prevP, m)
	body = append(body, ir.Inst{Dst: "res", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{cur}})
	return ir.Kernel{
		Name:    name,
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: maxVal}},
			{Name: "b", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: maxVal}},
		},
		ReturnType: ir.TypeU16,
		ReturnExpr: "res",
		Body:       body,
	}
}

func appendMcGFMulProducts(body []ir.Inst, prevP string, m int) ([]ir.Inst, string) {
	for bit := range m {
		nextP := fmt.Sprintf("p%d", bit+1)
		body = appendMcGFMulBitStep(body, prevP, nextP, bit)
		prevP = nextP
	}
	return body, prevP
}

func appendMcGFMulBitStep(body []ir.Inst, prevP, nextP string, bit int) []ir.Inst {
	bt := fmt.Sprintf("bt%d", bit)
	mk := fmt.Sprintf("mk%d", bit)
	tm := fmt.Sprintf("tm%d", bit)
	aSrc, bSrc := "a32", "b32"
	if bit > 0 {
		bSrc = fmt.Sprintf("bsh%d", bit)
		aSrc = fmt.Sprintf("ash%d", bit)
		body = append(body,
			ir.Inst{Dst: bSrc, Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"b32"}, Imm: int64(bit)},
			ir.Inst{Dst: aSrc, Op: ir.OpShl, Type: ir.TypeU32, Args: []string{"a32"}, Imm: int64(bit)},
		)
	}
	return append(body,
		ir.Inst{Dst: bt, Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{bSrc, "one32"}},
		ir.Inst{Dst: mk, Op: ir.OpSub, Type: ir.TypeU32, Args: []string{"zero32", bt}},
		ir.Inst{Dst: tm, Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{aSrc, mk}},
		ir.Inst{Dst: nextP, Op: ir.OpXor, Type: ir.TypeU32, Args: []string{prevP, tm}},
	)
}

func appendMcGFReduce(body []ir.Inst, cur string, m int) ([]ir.Inst, string) {
	for bit := 2*m - 2; bit >= m; bit-- {
		hb := fmt.Sprintf("hb%d", bit)
		rm := fmt.Sprintf("rm%d", bit)
		pm := fmt.Sprintf("pm%d", bit)
		nxt := fmt.Sprintf("r%d", bit)
		shiftAmt := int64(bit - m)
		body = append(body,
			ir.Inst{Dst: hb, Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{cur}, Imm: int64(bit)},
			ir.Inst{Dst: rm, Op: ir.OpSub, Type: ir.TypeU32, Args: []string{"zero32", hb}},
		)
		if shiftAmt == 0 {
			body = append(body,
				ir.Inst{Dst: pm, Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{"poly", rm}},
				ir.Inst{Dst: nxt, Op: ir.OpXor, Type: ir.TypeU32, Args: []string{cur, pm}},
			)
		} else {
			psh := fmt.Sprintf("psh%d", bit)
			body = append(body,
				ir.Inst{Dst: psh, Op: ir.OpShl, Type: ir.TypeU32, Args: []string{"poly"}, Imm: shiftAmt},
				ir.Inst{Dst: pm, Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{psh, rm}},
				ir.Inst{Dst: nxt, Op: ir.OpXor, Type: ir.TypeU32, Args: []string{cur, pm}},
			)
		}
		cur = nxt
	}
	return body, cur
}

func buildMcElieceBMSelectMask() ir.Kernel {
	return ir.Kernel{
		Name:    "McElieceBMSelectMask",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "discrepancy", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "twoL", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "n", Type: ir.TypeU32, Label: ir.LabelPublic, Range: ir.Interval{Min: 0, Max: 65535}},
		},
		ReturnType: ir.TypeU32,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "z32", Op: ir.OpConst, Type: ir.TypeU32, Imm: 0},
			{Dst: "one32", Op: ir.OpConst, Type: ir.TypeU32, Imm: 1},
			{Dst: "negD", Op: ir.OpSub, Type: ir.TypeU32, Args: []string{"z32", "discrepancy"}},
			{Dst: "orD", Op: ir.OpOr, Type: ir.TypeU32, Args: []string{"discrepancy", "negD"}},
			{Dst: "dNZ", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"orD"}, Imm: 31},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeU32, Args: []string{"n", "twoL"}},
			{Dst: "borrow", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"diff"}, Imm: 31},
			{Dst: "le", Op: ir.OpXor, Type: ir.TypeU32, Args: []string{"one32", "borrow"}},
			{Dst: "both", Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{"dNZ", "le"}},
			{Dst: "res", Op: ir.OpSub, Type: ir.TypeU32, Args: []string{"z32", "both"}},
		},
	}
}

func buildSNTRUPFqReduce64(name string, q, m, maxAbs int64) ir.Kernel {
	return ir.Kernel{
		Name:    name,
		Package: "kernels",
		Params: []ir.Param{
			{Name: "v", Type: ir.TypeI64, Label: ir.LabelSecret, Range: ir.Interval{Min: -maxAbs, Max: maxAbs}},
		},
		ReturnType: ir.TypeI16,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "m", Op: ir.OpConst, Type: ir.TypeI64, Imm: m},
			{Dst: "q", Op: ir.OpConst, Type: ir.TypeI64, Imm: q},
			{Dst: "bias", Op: ir.OpConst, Type: ir.TypeI64, Imm: 1 << 39},
			{Dst: "p1", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"v", "m"}},
			{Dst: "s1", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"p1", "bias"}},
			{Dst: "qh1", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"s1"}, Imm: 40},
			{Dst: "t1", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"qh1", "q"}},
			{Dst: "v1", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"v", "t1"}},
			{Dst: "p2", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"v1", "m"}},
			{Dst: "s2", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"p2", "bias"}},
			{Dst: "qh2", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"s2"}, Imm: 40},
			{Dst: "t2", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"qh2", "q"}},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"v1", "t2"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeI16, Args: []string{"diff"}},
		},
	}
}

func buildSNTRUPNTTMontMul() ir.Kernel {
	return ir.Kernel{
		Name:    "SNTRUPNTTMontMul",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
			{Name: "b", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "hi", Dst2: "lo", Op: ir.OpMul64, Type: ir.TypeU64, Args: []string{"a", "b"}},
			{Dst: "pInv", Op: ir.OpConst, Type: ir.TypeU64, ImmU64: sntrupNTTPInv},
			{Dst: "m", Op: ir.OpMul, Type: ir.TypeU64, Args: []string{"lo", "pInv"}},
			{Dst: "p", Op: ir.OpConst, Type: ir.TypeU64, ImmU64: sntrupNTTP},
			{Dst: "mHi", Op: ir.OpMul64, Type: ir.TypeU64, Args: []string{"m", "p"}},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"hi", "mHi"}},
			{Dst: "res", Op: ir.OpAdd, Type: ir.TypeU64, Args: []string{"diff", "p"}},
		},
	}
}

type sntrupNTTReduceSpec struct {
	name    string
	param   string
	modName string
	mod     uint64
	maxIn   uint64
}

func buildSNTRUPNTTReduceKernel(sp sntrupNTTReduceSpec) ir.Kernel {
	return ir.Kernel{
		Name:    sp.name,
		Package: "kernels",
		Params: []ir.Param{
			{Name: sp.param, Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: sp.maxIn}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: sp.modName, Op: ir.OpConst, Type: ir.TypeU64, ImmU64: sp.mod},
			{Dst: "z64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 0},
			{Dst: "d", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{sp.param, sp.modName}},
			{Dst: "bor", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"d"}, Imm: 63},
			{Dst: "mask", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "bor"}},
			{Dst: "adj", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{sp.modName, "mask"}},
			{Dst: "res", Op: ir.OpAdd, Type: ir.TypeU64, Args: []string{"d", "adj"}},
		},
	}
}

func buildSNTRUPNTTReduce2P() ir.Kernel {
	return buildSNTRUPNTTReduceKernel(sntrupNTTReduceSpec{
		name: "SNTRUPNTTReduce2P", param: "s", modName: "twoP",
		mod: sntrupNTTTwoP, maxIn: sntrupNTTFourP - 1,
	})
}

func buildSNTRUPNTTSub2P() ir.Kernel {
	return ir.Kernel{
		Name:    "SNTRUPNTTSub2P",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "u", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: sntrupNTTTwoP - 1}},
			{Name: "v", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: sntrupNTTTwoP - 1}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "twoP", Op: ir.OpConst, Type: ir.TypeU64, ImmU64: sntrupNTTTwoP},
			{Dst: "z64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 0},
			{Dst: "d", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"u", "v"}},
			{Dst: "bor", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"d"}, Imm: 63},
			{Dst: "mask", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "bor"}},
			{Dst: "adj", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"twoP", "mask"}},
			{Dst: "res", Op: ir.OpAdd, Type: ir.TypeU64, Args: []string{"d", "adj"}},
		},
	}
}

func buildSNTRUPNTTCanon() ir.Kernel {
	return buildSNTRUPNTTReduceKernel(sntrupNTTReduceSpec{
		name: "SNTRUPNTTCanon", param: "v", modName: "p",
		mod: sntrupNTTP, maxIn: sntrupNTTTwoP - 1,
	})
}

func buildSNTRUPNTTFromI16() ir.Kernel {
	return ir.Kernel{
		Name:    "SNTRUPNTTFromI16",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "v", Type: ir.TypeI16, Label: ir.LabelSecret, Range: ir.Interval{Min: -32768, Max: 32767}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "v32", Op: ir.OpCast, Type: ir.TypeI32, Args: []string{"v"}},
			{Dst: "sign", Op: ir.OpAShr, Type: ir.TypeI32, Args: []string{"v32"}, Imm: 31},
			{Dst: "vx", Op: ir.OpXor, Type: ir.TypeI32, Args: []string{"v32", "sign"}},
			{Dst: "abs32", Op: ir.OpSub, Type: ir.TypeI32, Args: []string{"vx", "sign"}},
			{Dst: "absU", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"abs32"}},
			{Dst: "abs", Op: ir.OpCast, Type: ir.TypeU64, Args: []string{"absU"}},
			{Dst: "signU", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"sign"}},
			{Dst: "one32", Op: ir.OpConst, Type: ir.TypeU32, Imm: 1},
			{Dst: "sbit32", Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{"signU", "one32"}},
			{Dst: "sbit", Op: ir.OpCast, Type: ir.TypeU64, Args: []string{"sbit32"}},
			{Dst: "z64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 0},
			{Dst: "mask", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "sbit"}},
			{Dst: "invMask", Op: ir.OpNot, Type: ir.TypeU64, Args: []string{"mask"}},
			{Dst: "posPart", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"abs", "invMask"}},
			{Dst: "p", Op: ir.OpConst, Type: ir.TypeU64, ImmU64: sntrupNTTP},
			{Dst: "pMinusAbs", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"p", "abs"}},
			{Dst: "negPart", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"pMinusAbs", "mask"}},
			{Dst: "res", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"posPart", "negPart"}},
		},
	}
}

func buildSNTRUPNTTToI64() ir.Kernel {
	return ir.Kernel{
		Name:    "SNTRUPNTTToI64",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "x", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: sntrupNTTTwoP - 1}},
		},
		ReturnType: ir.TypeI64,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "p", Op: ir.OpConst, Type: ir.TypeU64, ImmU64: sntrupNTTP},
			{Dst: "halfP", Op: ir.OpConst, Type: ir.TypeU64, ImmU64: sntrupNTTHalfP},
			{Dst: "z64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 0},
			{Dst: "one64", Op: ir.OpConst, Type: ir.TypeU64, Imm: 1},
			{Dst: "d", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"x", "p"}},
			{Dst: "dHi", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"d"}, Imm: 63},
			{Dst: "cm", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "dHi"}},
			{Dst: "pMask", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"p", "cm"}},
			{Dst: "xc", Op: ir.OpAdd, Type: ir.TypeU64, Args: []string{"d", "pMask"}},
			{Dst: "diffHalf", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"xc", "halfP"}},
			{Dst: "sh", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"diffHalf"}, Imm: 63},
			{Dst: "neg", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"one64", "sh"}},
			{Dst: "mask", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"z64", "neg"}},
			{Dst: "subP", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"p", "mask"}},
			{Dst: "u", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"xc", "subP"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"u"}},
		},
	}
}

func sntrupR3LinCombParams() []ir.Param {
	fullU64 := ir.Interval{Min: 0, MaxU64: ^uint64(0)}
	return []ir.Param{
		{Name: "gp", Type: ir.TypeU64, Label: ir.LabelSecret, Range: fullU64},
		{Name: "gm", Type: ir.TypeU64, Label: ir.LabelSecret, Range: fullU64},
		{Name: "fp", Type: ir.TypeU64, Label: ir.LabelSecret, Range: fullU64},
		{Name: "fm", Type: ir.TypeU64, Label: ir.LabelSecret, Range: fullU64},
		{Name: "fp0", Type: ir.TypeU64, Label: ir.LabelSecret, Range: fullU64},
		{Name: "fm0", Type: ir.TypeU64, Label: ir.LabelSecret, Range: fullU64},
		{Name: "gp0", Type: ir.TypeU64, Label: ir.LabelSecret, Range: fullU64},
		{Name: "gm0", Type: ir.TypeU64, Label: ir.LabelSecret, Range: fullU64},
	}
}

func buildSNTRUPR3LinComb(name string, neg bool) ir.Kernel {
	body := []ir.Inst{
		{Dst: "ap1", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"gp", "fp0"}},
		{Dst: "ap2", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"gm", "fm0"}},
		{Dst: "ap", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"ap1", "ap2"}},
		{Dst: "am1", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"gm", "fp0"}},
		{Dst: "am2", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"gp", "fm0"}},
		{Dst: "am", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"am1", "am2"}},
		{Dst: "bp1", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"fp", "gm0"}},
		{Dst: "bp2", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"fm", "gp0"}},
		{Dst: "bp", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"bp1", "bp2"}},
		{Dst: "bm1", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"fm", "gm0"}},
		{Dst: "bm2", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"fp", "gp0"}},
		{Dst: "bm", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"bm1", "bm2"}},
		{Dst: "s0", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"ap", "bp"}},
		{Dst: "s1", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{"am", "bm"}},
	}
	if neg {
		body = append(body,
			ir.Inst{Dst: "ns0", Op: ir.OpNot, Type: ir.TypeU64, Args: []string{"s0"}},
			ir.Inst{Dst: "n1", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"s1", "ns0"}},
			ir.Inst{Dst: "n2", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"ap", "bp"}},
			ir.Inst{Dst: "res", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"n1", "n2"}},
		)
	} else {
		body = append(body,
			ir.Inst{Dst: "ns1", Op: ir.OpNot, Type: ir.TypeU64, Args: []string{"s1"}},
			ir.Inst{Dst: "p1", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"s0", "ns1"}},
			ir.Inst{Dst: "p2", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"am", "bm"}},
			ir.Inst{Dst: "res", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"p1", "p2"}},
		)
	}
	return ir.Kernel{
		Name:       name,
		Package:    "kernels",
		Params:     sntrupR3LinCombParams(),
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body:       body,
	}
}
