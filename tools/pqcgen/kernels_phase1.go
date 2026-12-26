package main

import "gosuda.org/pqc/tools/pqcgen/ir"

type decompressSpec struct {
	name  string
	inTy  ir.Type
	inMax int64
	bias  int64
	shift int64
}

func buildDecompressKernel(ds decompressSpec) ir.Kernel {
	return ir.Kernel{
		Name:    ds.name,
		Package: "kernels",
		Params: []ir.Param{
			{Name: "y", Type: ds.inTy, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: ds.inMax}},
		},
		ReturnType: ir.TypeU16,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "y32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"y"}},
			{Dst: "q32", Op: ir.OpConst, Type: ir.TypeU32, Imm: 3329},
			{Dst: "p", Op: ir.OpMul, Type: ir.TypeU32, Args: []string{"y32", "q32"}},
			{Dst: "bias", Op: ir.OpConst, Type: ir.TypeU32, Imm: ds.bias},
			{Dst: "s", Op: ir.OpAdd, Type: ir.TypeU32, Args: []string{"p", "bias"}},
			{Dst: "r", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"s"}, Imm: ds.shift},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"r"}},
		},
	}
}

func buildCompress1() ir.Kernel {
	return buildCompressKernel(compressSpec{
		name: "Compress1", wideTy: ir.TypeU32, retTy: ir.TypeU8,
		bits: 1, mulc: 40317, shift: 27, outMask: 1,
	})
}

func buildDecompress1() ir.Kernel {
	return ir.Kernel{
		Name:    "Decompress1",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "y", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 1}},
		},
		ReturnType: ir.TypeU16,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "y16", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"y"}},
			{Dst: "one", Op: ir.OpConst, Type: ir.TypeU16, Imm: 1},
			{Dst: "bit", Op: ir.OpAnd, Type: ir.TypeU16, Args: []string{"y16", "one"}},
			{Dst: "halfq", Op: ir.OpConst, Type: ir.TypeU16, Imm: 1665},
			{Dst: "res", Op: ir.OpMul, Type: ir.TypeU16, Args: []string{"bit", "halfq"}},
		},
	}
}

func buildMLKEMPack12Pair() ir.Kernel {
	return ir.Kernel{
		Name:    "MLKEMPack12Pair",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "t0", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 3328}},
			{Name: "t1", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 3328}},
		},
		ReturnType: ir.TypeU32,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "a0", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"t0"}},
			{Dst: "a1", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"t1"}},
			{Dst: "mask12", Op: ir.OpConst, Type: ir.TypeU32, Imm: 4095},
			{Dst: "m0", Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{"a0", "mask12"}},
			{Dst: "m1", Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{"a1", "mask12"}},
			{Dst: "hi", Op: ir.OpShl, Type: ir.TypeU32, Args: []string{"m1"}, Imm: 12},
			{Dst: "res", Op: ir.OpOr, Type: ir.TypeU32, Args: []string{"m0", "hi"}},
		},
	}
}

func buildCompress5() ir.Kernel {
	return buildCompressKernel(compressSpec{
		name: "Compress5", wideTy: ir.TypeU64, retTy: ir.TypeU8,
		bits: 5, mulc: 80635, shift: 28, outMask: 31,
	})
}

func buildDecompress5() ir.Kernel {
	return buildDecompressKernel(decompressSpec{
		name: "Decompress5", inTy: ir.TypeU8, inMax: 31, bias: 16, shift: 5,
	})
}

func buildDecompress10() ir.Kernel {
	return buildDecompressKernel(decompressSpec{
		name: "Decompress10", inTy: ir.TypeU16, inMax: 1023, bias: 512, shift: 10,
	})
}

func buildCompress11() ir.Kernel {
	return buildCompressKernel(compressSpec{
		name: "Compress11", wideTy: ir.TypeU64, retTy: ir.TypeU16,
		bits: 11, mulc: 5160669, shift: 34, outMask: 2047,
	})
}

func buildDecompress11() ir.Kernel {
	return buildDecompressKernel(decompressSpec{
		name: "Decompress11", inTy: ir.TypeU16, inMax: 2047, bias: 1024, shift: 11,
	})
}

func buildMLKEMCanonicalize() ir.Kernel {
	return ir.Kernel{
		Name:    "MLKEMCanonicalize",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeI16, Label: ir.LabelSecret, Range: ir.Interval{Min: -32768, Max: 32767}},
		},
		ReturnType: ir.TypeU16,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "v", Op: ir.OpConst, Type: ir.TypeI32, Imm: 20159},
			{Dst: "a32", Op: ir.OpCast, Type: ir.TypeI32, Args: []string{"a"}},
			{Dst: "va", Op: ir.OpMul, Type: ir.TypeI32, Args: []string{"v", "a32"}},
			{Dst: "bias", Op: ir.OpConst, Type: ir.TypeI32, Imm: 1 << 25},
			{Dst: "sum", Op: ir.OpAdd, Type: ir.TypeI32, Args: []string{"va", "bias"}},
			{Dst: "qhat", Op: ir.OpAShr, Type: ir.TypeI32, Args: []string{"sum"}, Imm: 26},
			{Dst: "q32", Op: ir.OpConst, Type: ir.TypeI32, Imm: 3329},
			{Dst: "tq", Op: ir.OpMul, Type: ir.TypeI32, Args: []string{"qhat", "q32"}},
			{Dst: "r", Op: ir.OpSub, Type: ir.TypeI32, Args: []string{"a32", "tq"}},
			{Dst: "sign", Op: ir.OpAShr, Type: ir.TypeI32, Args: []string{"r"}, Imm: 31},
			{Dst: "adj", Op: ir.OpAnd, Type: ir.TypeI32, Args: []string{"sign", "q32"}},
			{Dst: "canon", Op: ir.OpAdd, Type: ir.TypeI32, Args: []string{"r", "adj"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"canon"}},
		},
	}
}

func buildMLDSAFreeze() ir.Kernel {
	return ir.Kernel{
		Name:    "MLDSAFreeze",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeI32, Label: ir.LabelSecret, Range: ir.Interval{Min: -2147483648, Max: 2143289343}},
		},
		ReturnType: ir.TypeU32,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "bias", Op: ir.OpConst, Type: ir.TypeI32, Imm: 1 << 22},
			{Dst: "sum", Op: ir.OpAdd, Type: ir.TypeI32, Args: []string{"a", "bias"}},
			{Dst: "t", Op: ir.OpAShr, Type: ir.TypeI32, Args: []string{"sum"}, Imm: 23},
			{Dst: "a64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"a"}},
			{Dst: "t64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"t"}},
			{Dst: "q64", Op: ir.OpConst, Type: ir.TypeI64, Imm: 8380417},
			{Dst: "tq", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"t64", "q64"}},
			{Dst: "r", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"a64", "tq"}},
			{Dst: "sign", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"r"}, Imm: 63},
			{Dst: "adj", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"sign", "q64"}},
			{Dst: "canon", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"r", "adj"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"canon"}},
		},
	}
}

func buildMLDSAPower2RoundPacked() ir.Kernel {
	return ir.Kernel{
		Name:    "MLDSAPower2RoundPacked",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 8380416}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "bias", Op: ir.OpConst, Type: ir.TypeU32, Imm: 4095},
			{Dst: "s", Op: ir.OpAdd, Type: ir.TypeU32, Args: []string{"a", "bias"}},
			{Dst: "a1", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"s"}, Imm: 13},
			{Dst: "a64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"a"}},
			{Dst: "a1_64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"a1"}},
			{Dst: "a1_sh", Op: ir.OpShl, Type: ir.TypeI64, Args: []string{"a1_64"}, Imm: 13},
			{Dst: "a0_64", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"a64", "a1_sh"}},
			{Dst: "a0_u32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"a0_64"}},
			{Dst: "hi64", Op: ir.OpCast, Type: ir.TypeU64, Args: []string{"a1"}},
			{Dst: "hi", Op: ir.OpShl, Type: ir.TypeU64, Args: []string{"hi64"}, Imm: 32},
			{Dst: "lo", Op: ir.OpCast, Type: ir.TypeU64, Args: []string{"a0_u32"}},
			{Dst: "res", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"hi", "lo"}},
		},
	}
}

func decompose95232PrefixInsts() []ir.Inst {
	return []ir.Inst{
		{Dst: "r64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"r"}},
		{Dst: "c127", Op: ir.OpConst, Type: ir.TypeI64, Imm: 127},
		{Dst: "s0", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"r64", "c127"}},
		{Dst: "t0", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"s0"}, Imm: 7},
		{Dst: "cmul", Op: ir.OpConst, Type: ir.TypeI64, Imm: 11275},
		{Dst: "p0", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"t0", "cmul"}},
		{Dst: "cbias", Op: ir.OpConst, Type: ir.TypeI64, Imm: 1 << 23},
		{Dst: "s1", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"p0", "cbias"}},
		{Dst: "a1raw", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"s1"}, Imm: 24},
		{Dst: "c43", Op: ir.OpConst, Type: ir.TypeI64, Imm: 43},
		{Dst: "d43", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"c43", "a1raw"}},
		{Dst: "wmask", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"d43"}, Imm: 63},
		{Dst: "wclr", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"wmask", "a1raw"}},
		{Dst: "a1x", Op: ir.OpXor, Type: ir.TypeI64, Args: []string{"a1raw", "wclr"}},
		{Dst: "c63", Op: ir.OpConst, Type: ir.TypeI64, Imm: 63},
		{Dst: "a1", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"a1x", "c63"}},
		{Dst: "c2g", Op: ir.OpConst, Type: ir.TypeI64, Imm: 190464},
		{Dst: "p1", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"a1", "c2g"}},
		{Dst: "a0raw", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"r64", "p1"}},
		{Dst: "chalf", Op: ir.OpConst, Type: ir.TypeI64, Imm: 4190208},
		{Dst: "dhalf", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"chalf", "a0raw"}},
		{Dst: "qmask", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"dhalf"}, Imm: 63},
		{Dst: "cq", Op: ir.OpConst, Type: ir.TypeI64, Imm: 8380417},
		{Dst: "qadj", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"qmask", "cq"}},
		{Dst: "a0", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"a0raw", "qadj"}},
	}
}

func decompose261888PrefixInsts() []ir.Inst {
	return []ir.Inst{
		{Dst: "r64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"r"}},
		{Dst: "c127", Op: ir.OpConst, Type: ir.TypeI64, Imm: 127},
		{Dst: "s0", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"r64", "c127"}},
		{Dst: "t0", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"s0"}, Imm: 7},
		{Dst: "cmul", Op: ir.OpConst, Type: ir.TypeI64, Imm: 1025},
		{Dst: "p0", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"t0", "cmul"}},
		{Dst: "cbias", Op: ir.OpConst, Type: ir.TypeI64, Imm: 1 << 21},
		{Dst: "s1", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"p0", "cbias"}},
		{Dst: "a1raw", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"s1"}, Imm: 22},
		{Dst: "c15", Op: ir.OpConst, Type: ir.TypeI64, Imm: 15},
		{Dst: "a1", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"a1raw", "c15"}},
		{Dst: "c2g", Op: ir.OpConst, Type: ir.TypeI64, Imm: 523776},
		{Dst: "p1", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"a1", "c2g"}},
		{Dst: "a0raw", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"r64", "p1"}},
		{Dst: "chalf", Op: ir.OpConst, Type: ir.TypeI64, Imm: 4190208},
		{Dst: "dhalf", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"chalf", "a0raw"}},
		{Dst: "qmask", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"dhalf"}, Imm: 63},
		{Dst: "cq", Op: ir.OpConst, Type: ir.TypeI64, Imm: 8380417},
		{Dst: "qadj", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"qmask", "cq"}},
		{Dst: "a0", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"a0raw", "qadj"}},
	}
}

func packDecomposeTailInsts() []ir.Inst {
	return []ir.Inst{
		{Dst: "hi64", Op: ir.OpCast, Type: ir.TypeU64, Args: []string{"a1"}},
		{Dst: "hi", Op: ir.OpShl, Type: ir.TypeU64, Args: []string{"hi64"}, Imm: 32},
		{Dst: "lo32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"a0"}},
		{Dst: "lo", Op: ir.OpCast, Type: ir.TypeU64, Args: []string{"lo32"}},
		{Dst: "res", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"hi", "lo"}},
	}
}

func buildMLDSADecompose95232Packed() ir.Kernel {
	body := append(decompose95232PrefixInsts(), packDecomposeTailInsts()...)
	return ir.Kernel{
		Name:    "MLDSADecompose95232Packed",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "r", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 8380416}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body:       body,
	}
}

func buildMLDSADecompose261888Packed() ir.Kernel {
	body := append(decompose261888PrefixInsts(), packDecomposeTailInsts()...)
	return ir.Kernel{
		Name:    "MLDSADecompose261888Packed",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "r", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 8380416}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "res",
		Body:       body,
	}
}

func buildMLDSAUseHint95232() ir.Kernel {
	body := append(decompose95232PrefixInsts(),
		ir.Inst{Dst: "zero", Op: ir.OpConst, Type: ir.TypeI64, Imm: 0},
		ir.Inst{Dst: "one", Op: ir.OpConst, Type: ir.TypeI64, Imm: 1},
		ir.Inst{Dst: "neg1", Op: ir.OpConst, Type: ir.TypeI64, Imm: -1},
		ir.Inst{Dst: "negR0", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"zero", "a0"}},
		ir.Inst{Dst: "posMask", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"negR0"}, Imm: 63},
		ir.Inst{Dst: "notPos", Op: ir.OpXor, Type: ir.TypeI64, Args: []string{"posMask", "neg1"}},
		ir.Inst{Dst: "inc0", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"a1", "one"}},
		ir.Inst{Dst: "incD", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"c43", "inc0"}},
		ir.Inst{Dst: "incM", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"incD"}, Imm: 63},
		ir.Inst{Dst: "incC", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"incM", "inc0"}},
		ir.Inst{Dst: "inc", Op: ir.OpXor, Type: ir.TypeI64, Args: []string{"inc0", "incC"}},
		ir.Inst{Dst: "dec0", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"a1", "one"}},
		ir.Inst{Dst: "decM", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"dec0"}, Imm: 63},
		ir.Inst{Dst: "c44", Op: ir.OpConst, Type: ir.TypeI64, Imm: 44},
		ir.Inst{Dst: "decA", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"decM", "c44"}},
		ir.Inst{Dst: "dec", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"dec0", "decA"}},
		ir.Inst{Dst: "selInc", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"inc", "posMask"}},
		ir.Inst{Dst: "selDec", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"dec", "notPos"}},
		ir.Inst{Dst: "adj", Op: ir.OpOr, Type: ir.TypeI64, Args: []string{"selInc", "selDec"}},
		ir.Inst{Dst: "h64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"hint"}},
		ir.Inst{Dst: "hBit", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"h64", "one"}},
		ir.Inst{Dst: "hMask", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"zero", "hBit"}},
		ir.Inst{Dst: "notH", Op: ir.OpXor, Type: ir.TypeI64, Args: []string{"hMask", "neg1"}},
		ir.Inst{Dst: "selAdj", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"adj", "hMask"}},
		ir.Inst{Dst: "selA1", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"a1", "notH"}},
		ir.Inst{Dst: "out64", Op: ir.OpOr, Type: ir.TypeI64, Args: []string{"selAdj", "selA1"}},
		ir.Inst{Dst: "res", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"out64"}},
	)
	return ir.Kernel{
		Name:    "MLDSAUseHint95232",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "hint", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 1}},
			{Name: "r", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 8380416}},
		},
		ReturnType: ir.TypeU32,
		ReturnExpr: "res",
		Body:       body,
	}
}

func buildMLDSAUseHint261888() ir.Kernel {
	body := append(decompose261888PrefixInsts(),
		ir.Inst{Dst: "zero", Op: ir.OpConst, Type: ir.TypeI64, Imm: 0},
		ir.Inst{Dst: "one", Op: ir.OpConst, Type: ir.TypeI64, Imm: 1},
		ir.Inst{Dst: "neg1", Op: ir.OpConst, Type: ir.TypeI64, Imm: -1},
		ir.Inst{Dst: "negR0", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"zero", "a0"}},
		ir.Inst{Dst: "posMask", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"negR0"}, Imm: 63},
		ir.Inst{Dst: "notPos", Op: ir.OpXor, Type: ir.TypeI64, Args: []string{"posMask", "neg1"}},
		ir.Inst{Dst: "inc0", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"a1", "one"}},
		ir.Inst{Dst: "inc", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"inc0", "c15"}},
		ir.Inst{Dst: "dec0", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"a1", "one"}},
		ir.Inst{Dst: "dec", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"dec0", "c15"}},
		ir.Inst{Dst: "selInc", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"inc", "posMask"}},
		ir.Inst{Dst: "selDec", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"dec", "notPos"}},
		ir.Inst{Dst: "adj", Op: ir.OpOr, Type: ir.TypeI64, Args: []string{"selInc", "selDec"}},
		ir.Inst{Dst: "h64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"hint"}},
		ir.Inst{Dst: "hBit", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"h64", "one"}},
		ir.Inst{Dst: "hMask", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"zero", "hBit"}},
		ir.Inst{Dst: "notH", Op: ir.OpXor, Type: ir.TypeI64, Args: []string{"hMask", "neg1"}},
		ir.Inst{Dst: "selAdj", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"adj", "hMask"}},
		ir.Inst{Dst: "selA1", Op: ir.OpAnd, Type: ir.TypeI64, Args: []string{"a1", "notH"}},
		ir.Inst{Dst: "out64", Op: ir.OpOr, Type: ir.TypeI64, Args: []string{"selAdj", "selA1"}},
		ir.Inst{Dst: "res", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"out64"}},
	)
	return ir.Kernel{
		Name:    "MLDSAUseHint261888",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "hint", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 1}},
			{Name: "r", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 8380416}},
		},
		ReturnType: ir.TypeU32,
		ReturnExpr: "res",
		Body:       body,
	}
}
