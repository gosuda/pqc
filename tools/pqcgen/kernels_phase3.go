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

func buildPhase3ConservativeKernels() []ir.Kernel {
	return []ir.Kernel{
		buildMcElieceGFMul("McElieceGFMul12", 12, 0x1009),
		buildMcElieceGFMul("McElieceGFMul13", 13, 0x201B),
		buildMcElieceBenesSwapStep(),
		buildMcElieceBMSelectMask(),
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
