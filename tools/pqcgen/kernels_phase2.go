package main

import (
	"fmt"

	"gosuda.org/pqc/tools/pqcgen/ir"
)

func buildPhase2ConservativeKernels() []ir.Kernel {
	return []ir.Kernel{
		buildF3Freeze(),
		buildFqFreeze("FqFreeze4591", 4591, 239492840),
		buildFqFreeze("FqFreeze7177", 7177, 153199335),
		buildFqFreeze("FqFreeze7879", 7879, 139549642),
		buildDivStepInner(),
		buildHQCGFMul(),
		buildHQCBarrettReduce("HQCBarrettReduce17669", 17669, 62228288),
		buildHQCBarrettReduce("HQCBarrettReduce35851", 35851, 30668924),
		buildHQCBarrettReduce("HQCBarrettReduce57637", 57637, 19076489),
		buildHQCRMHadamardStep(),
		buildHQCCTDupCheckStep(),
		buildFrodoMAC4x8Lane(),
		buildGF2XorBlock8(),
	}
}

func buildRootX448Kernels() []ir.Kernel {
	return []ir.Kernel{
		buildX448CarryStep(),
	}
}

// buildF3Freeze maps any int16 in [-32768, 32767] to {-1, 0, 1} congruent mod 3 without DIV.
func buildF3Freeze() ir.Kernel {
	return ir.Kernel{
		Name:    "F3Freeze",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeI16, Label: ir.LabelSecret, Range: ir.Interval{Min: -32768, Max: 32767}},
		},
		ReturnType: ir.TypeI16,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "a32", Op: ir.OpCast, Type: ir.TypeI32, Args: []string{"a"}},
			{Dst: "m", Op: ir.OpConst, Type: ir.TypeI32, Imm: 43691},
			{Dst: "prod", Op: ir.OpMul, Type: ir.TypeI32, Args: []string{"a32", "m"}},
			{Dst: "bias", Op: ir.OpConst, Type: ir.TypeI32, Imm: 65536},
			{Dst: "sum", Op: ir.OpAdd, Type: ir.TypeI32, Args: []string{"prod", "bias"}},
			{Dst: "qhat", Op: ir.OpAShr, Type: ir.TypeI32, Args: []string{"sum"}, Imm: 17},
			{Dst: "three", Op: ir.OpConst, Type: ir.TypeI32, Imm: 3},
			{Dst: "q3", Op: ir.OpMul, Type: ir.TypeI32, Args: []string{"qhat", "three"}},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeI32, Args: []string{"a32", "q3"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeI16, Args: []string{"diff"}},
		},
	}
}

// buildFqFreeze reduces a in [-33554432, 33554432] to [-(q-1)/2, (q-1)/2] mod q without DIV.
func buildFqFreeze(name string, q, mult int64) ir.Kernel {
	return ir.Kernel{
		Name:    name,
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeI32, Label: ir.LabelSecret, Range: ir.Interval{Min: -33554432, Max: 33554432}},
		},
		ReturnType: ir.TypeI16,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "a64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"a"}},
			{Dst: "m64", Op: ir.OpConst, Type: ir.TypeI64, Imm: mult},
			{Dst: "prod", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"a64", "m64"}},
			{Dst: "bias", Op: ir.OpConst, Type: ir.TypeI64, Imm: 1 << 39},
			{Dst: "sum", Op: ir.OpAdd, Type: ir.TypeI64, Args: []string{"prod", "bias"}},
			{Dst: "qhat", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"sum"}, Imm: 40},
			{Dst: "q64", Op: ir.OpConst, Type: ir.TypeI64, Imm: q},
			{Dst: "tq", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"qhat", "q64"}},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"a64", "tq"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeI16, Args: []string{"diff"}},
		},
	}
}

// buildDivStepInner performs the constant-time Bernstein-Yang divstep decision:
// swap = (delta > 0) && (g0 != 0), deltaNew = swap ? (1 - delta) : (1 + delta).
// Returns (swap << 31) | uint32(uint16(deltaNew)).
func buildDivStepInner() ir.Kernel {
	return ir.Kernel{
		Name:    "DivStepInner",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "delta", Type: ir.TypeI32, Label: ir.LabelSecret, Range: ir.Interval{Min: -4096, Max: 4096}},
			{Name: "g0", Type: ir.TypeI16, Label: ir.LabelSecret, Range: ir.Interval{Min: -4096, Max: 4096}},
		},
		ReturnType: ir.TypeU32,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "z32", Op: ir.OpConst, Type: ir.TypeI32, Imm: 0},
			{Dst: "negD", Op: ir.OpSub, Type: ir.TypeI32, Args: []string{"z32", "delta"}},
			{Dst: "negDu", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"negD"}},
			{Dst: "dPos", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"negDu"}, Imm: 31},
			{Dst: "g32", Op: ir.OpCast, Type: ir.TypeI32, Args: []string{"g0"}},
			{Dst: "negG", Op: ir.OpSub, Type: ir.TypeI32, Args: []string{"z32", "g32"}},
			{Dst: "g32u", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"g32"}},
			{Dst: "negGu", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"negG"}},
			{Dst: "gOr", Op: ir.OpOr, Type: ir.TypeU32, Args: []string{"g32u", "negGu"}},
			{Dst: "gNZ", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"gOr"}, Imm: 31},
			{Dst: "swap", Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{"dPos", "gNZ"}},
			{Dst: "swapI", Op: ir.OpCast, Type: ir.TypeI32, Args: []string{"swap"}},
			{Dst: "one32", Op: ir.OpConst, Type: ir.TypeI32, Imm: 1},
			{Dst: "two32", Op: ir.OpConst, Type: ir.TypeI32, Imm: 2},
			{Dst: "twoSwap", Op: ir.OpMul, Type: ir.TypeI32, Args: []string{"two32", "swapI"}},
			{Dst: "sign", Op: ir.OpSub, Type: ir.TypeI32, Args: []string{"one32", "twoSwap"}},
			{Dst: "dsign", Op: ir.OpMul, Type: ir.TypeI32, Args: []string{"delta", "sign"}},
			{Dst: "dNew", Op: ir.OpAdd, Type: ir.TypeI32, Args: []string{"one32", "dsign"}},
			{Dst: "d16", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"dNew"}},
			{Dst: "dLo", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"d16"}},
			{Dst: "sHi", Op: ir.OpShl, Type: ir.TypeU32, Args: []string{"swap"}, Imm: 31},
			{Dst: "res", Op: ir.OpOr, Type: ir.TypeU32, Args: []string{"sHi", "dLo"}},
		},
	}
}

// buildHQCGFMul computes constant-time multiplication in GF(2^8) modulo x^8 + x^4 + x^3 + x^2 + 1 (0x11d).
func buildHQCGFMul() ir.Kernel {
	body := []ir.Inst{
		{Dst: "a16", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"a"}},
		{Dst: "b16", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"b"}},
		{Dst: "zero16", Op: ir.OpConst, Type: ir.TypeU16, Imm: 0},
		{Dst: "one16", Op: ir.OpConst, Type: ir.TypeU16, Imm: 1},
		{Dst: "poly", Op: ir.OpConst, Type: ir.TypeU16, Imm: 0x11d},
		{Dst: "p0", Op: ir.OpConst, Type: ir.TypeU16, Imm: 0},
	}
	body, prevP := appendHQCGFMulPartialProducts(body, "p0")
	body, cur := appendHQCGFReduceMod11D(body, prevP)
	body = append(body, ir.Inst{Dst: "res", Op: ir.OpCast, Type: ir.TypeU8, Args: []string{cur}})
	return ir.Kernel{
		Name:    "HQCGFMul",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 255}},
			{Name: "b", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 255}},
		},
		ReturnType: ir.TypeU8,
		ReturnExpr: "res",
		Body:       body,
	}
}

func appendHQCGFMulPartialProducts(body []ir.Inst, prevP string) ([]ir.Inst, string) {
	for bit := range 8 {
		sh := fmt.Sprintf("bsh%d", bit)
		bt := fmt.Sprintf("bt%d", bit)
		mk := fmt.Sprintf("mk%d", bit)
		ash := fmt.Sprintf("ash%d", bit)
		term := fmt.Sprintf("tm%d", bit)
		nextP := fmt.Sprintf("p%d", bit+1)
		if bit == 0 {
			body = append(body,
				ir.Inst{Dst: bt, Op: ir.OpAnd, Type: ir.TypeU16, Args: []string{"b16", "one16"}},
				ir.Inst{Dst: mk, Op: ir.OpSub, Type: ir.TypeU16, Args: []string{"zero16", bt}},
				ir.Inst{Dst: term, Op: ir.OpAnd, Type: ir.TypeU16, Args: []string{"a16", mk}},
				ir.Inst{Dst: nextP, Op: ir.OpXor, Type: ir.TypeU16, Args: []string{prevP, term}},
			)
		} else {
			body = append(body,
				ir.Inst{Dst: sh, Op: ir.OpLShr, Type: ir.TypeU16, Args: []string{"b16"}, Imm: int64(bit)},
				ir.Inst{Dst: bt, Op: ir.OpAnd, Type: ir.TypeU16, Args: []string{sh, "one16"}},
				ir.Inst{Dst: mk, Op: ir.OpSub, Type: ir.TypeU16, Args: []string{"zero16", bt}},
				ir.Inst{Dst: ash, Op: ir.OpShl, Type: ir.TypeU16, Args: []string{"a16"}, Imm: int64(bit)},
				ir.Inst{Dst: term, Op: ir.OpAnd, Type: ir.TypeU16, Args: []string{ash, mk}},
				ir.Inst{Dst: nextP, Op: ir.OpXor, Type: ir.TypeU16, Args: []string{prevP, term}},
			)
		}
		prevP = nextP
	}
	return body, prevP
}

func appendHQCGFReduceMod11D(body []ir.Inst, cur string) ([]ir.Inst, string) {
	for bit := 14; bit >= 8; bit-- {
		hb := fmt.Sprintf("hb%d", bit)
		rm := fmt.Sprintf("rm%d", bit)
		psh := fmt.Sprintf("psh%d", bit)
		pm := fmt.Sprintf("pm%d", bit)
		nxt := fmt.Sprintf("r%d", bit)
		shiftAmt := int64(bit - 8)
		body = append(body,
			ir.Inst{Dst: hb, Op: ir.OpLShr, Type: ir.TypeU16, Args: []string{cur}, Imm: int64(bit)},
			ir.Inst{Dst: rm, Op: ir.OpSub, Type: ir.TypeU16, Args: []string{"zero16", hb}},
		)
		if shiftAmt == 0 {
			body = append(body,
				ir.Inst{Dst: pm, Op: ir.OpAnd, Type: ir.TypeU16, Args: []string{"poly", rm}},
				ir.Inst{Dst: nxt, Op: ir.OpXor, Type: ir.TypeU16, Args: []string{cur, pm}},
			)
		} else {
			body = append(body,
				ir.Inst{Dst: psh, Op: ir.OpShl, Type: ir.TypeU16, Args: []string{"poly"}, Imm: shiftAmt},
				ir.Inst{Dst: pm, Op: ir.OpAnd, Type: ir.TypeU16, Args: []string{psh, rm}},
				ir.Inst{Dst: nxt, Op: ir.OpXor, Type: ir.TypeU16, Args: []string{cur, pm}},
			)
		}
		cur = nxt
	}
	return body, cur
}

// buildHQCBarrettReduce reduces any 24-bit unsigned integer x in [0, 16777215] modulo n without DIV.
func buildHQCBarrettReduce(name string, n, mult int64) ir.Kernel {
	return ir.Kernel{
		Name:    name,
		Package: "kernels",
		Params: []ir.Param{
			{Name: "x", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 16777215}},
		},
		ReturnType: ir.TypeU16,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "x64", Op: ir.OpCast, Type: ir.TypeU64, Args: []string{"x"}},
			{Dst: "m64", Op: ir.OpConst, Type: ir.TypeU64, Imm: mult},
			{Dst: "prod", Op: ir.OpMul, Type: ir.TypeU64, Args: []string{"x64", "m64"}},
			{Dst: "qh64", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"prod"}, Imm: 40},
			{Dst: "n64", Op: ir.OpConst, Type: ir.TypeU64, Imm: n},
			{Dst: "qn64", Op: ir.OpMul, Type: ir.TypeU64, Args: []string{"qh64", "n64"}},
			{Dst: "r64", Op: ir.OpSub, Type: ir.TypeU64, Args: []string{"x64", "qn64"}},
			{Dst: "r32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"r64"}},
			{Dst: "n32", Op: ir.OpConst, Type: ir.TypeU32, Imm: n},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeU32, Args: []string{"r32", "n32"}},
			{Dst: "borrow", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"diff"}, Imm: 31},
			{Dst: "z32", Op: ir.OpConst, Type: ir.TypeU32, Imm: 0},
			{Dst: "mask", Op: ir.OpSub, Type: ir.TypeU32, Args: []string{"z32", "borrow"}},
			{Dst: "addBack", Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{"n32", "mask"}},
			{Dst: "red", Op: ir.OpAdd, Type: ir.TypeU32, Args: []string{"diff", "addBack"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"red"}},
		},
	}
}

// buildHQCRMHadamardStep computes one Fast Hadamard Transform butterfly (a+b, a-b) packed into uint32.
func buildHQCRMHadamardStep() ir.Kernel {
	return ir.Kernel{
		Name:    "HQCRMHadamardStep",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeI16, Label: ir.LabelSecret, Range: ir.Interval{Min: -16383, Max: 16383}},
			{Name: "b", Type: ir.TypeI16, Label: ir.LabelSecret, Range: ir.Interval{Min: -16383, Max: 16383}},
		},
		ReturnType: ir.TypeU32,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "sum", Op: ir.OpAdd, Type: ir.TypeI16, Args: []string{"a", "b"}},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeI16, Args: []string{"a", "b"}},
			{Dst: "s16", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"sum"}},
			{Dst: "d16", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"diff"}},
			{Dst: "s32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"s16"}},
			{Dst: "d32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"d16"}},
			{Dst: "sHi", Op: ir.OpShl, Type: ir.TypeU32, Args: []string{"s32"}, Imm: 16},
			{Dst: "res", Op: ir.OpOr, Type: ir.TypeU32, Args: []string{"sHi", "d32"}},
		},
	}
}

// buildHQCCTDupCheckStep checks cand == existing in constant time and ORs into found in {0, 1}.
func buildHQCCTDupCheckStep() ir.Kernel {
	return ir.Kernel{
		Name:    "HQCCTDupCheckStep",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "cand", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "existing", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "found", Type: ir.TypeU32, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 1}},
		},
		ReturnType: ir.TypeU32,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "diff", Op: ir.OpXor, Type: ir.TypeU32, Args: []string{"cand", "existing"}},
			{Dst: "z32", Op: ir.OpConst, Type: ir.TypeU32, Imm: 0},
			{Dst: "negDiff", Op: ir.OpSub, Type: ir.TypeU32, Args: []string{"z32", "diff"}},
			{Dst: "orVal", Op: ir.OpOr, Type: ir.TypeU32, Args: []string{"diff", "negDiff"}},
			{Dst: "nz", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"orVal"}, Imm: 31},
			{Dst: "one", Op: ir.OpConst, Type: ir.TypeU32, Imm: 1},
			{Dst: "eq", Op: ir.OpXor, Type: ir.TypeU32, Args: []string{"one", "nz"}},
			{Dst: "res", Op: ir.OpOr, Type: ir.TypeU32, Args: []string{"found", "eq"}},
		},
	}
}

// buildFrodoMAC4x8Lane computes acc + a0*b0 + a1*b1 + a2*b2 + a3*b3 mod 2^16 for 4x8 tiled FrodoKEM matmul.
func buildFrodoMAC4x8Lane() ir.Kernel {
	return ir.Kernel{
		Name:    "FrodoMAC4x8Lane",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "acc", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "a0", Type: ir.TypeU16, Label: ir.LabelPublic, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "b0", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "a1", Type: ir.TypeU16, Label: ir.LabelPublic, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "b1", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "a2", Type: ir.TypeU16, Label: ir.LabelPublic, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "b2", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "a3", Type: ir.TypeU16, Label: ir.LabelPublic, Range: ir.Interval{Min: 0, Max: 65535}},
			{Name: "b3", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 65535}},
		},
		ReturnType: ir.TypeU16,
		ReturnExpr: "s3",
		Body: []ir.Inst{
			{Dst: "p0", Op: ir.OpMul, Type: ir.TypeU16, Args: []string{"a0", "b0"}},
			{Dst: "s0", Op: ir.OpAdd, Type: ir.TypeU16, Args: []string{"acc", "p0"}},
			{Dst: "p1", Op: ir.OpMul, Type: ir.TypeU16, Args: []string{"a1", "b1"}},
			{Dst: "s1", Op: ir.OpAdd, Type: ir.TypeU16, Args: []string{"s0", "p1"}},
			{Dst: "p2", Op: ir.OpMul, Type: ir.TypeU16, Args: []string{"a2", "b2"}},
			{Dst: "s2", Op: ir.OpAdd, Type: ir.TypeU16, Args: []string{"s1", "p2"}},
			{Dst: "p3", Op: ir.OpMul, Type: ir.TypeU16, Args: []string{"a3", "b3"}},
			{Dst: "s3", Op: ir.OpAdd, Type: ir.TypeU16, Args: []string{"s2", "p3"}},
		},
	}
}

// buildX448CarryStep extracts the exact radix-2^56 carry from (lo + 2^64*hi + carryIn)
// with branch-free 64-bit unsigned overflow detection: hi < 2^55, carryIn < 2^62.
func buildX448CarryStep() ir.Kernel {
	return ir.Kernel{
		Name:    "X448CarryStep",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "lo", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, MaxU64: ^uint64(0)}},
			{Name: "hi", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 36028797018963967}},
			{Name: "carryIn", Type: ir.TypeU64, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 4611686018427387903}},
		},
		ReturnType: ir.TypeU64,
		ReturnExpr: "carryOut",
		Body: []ir.Inst{
			{Dst: "sumLo", Op: ir.OpAdd, Type: ir.TypeU64, Args: []string{"lo", "carryIn"}},
			{Dst: "ab", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"lo", "carryIn"}},
			{Dst: "aob", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"lo", "carryIn"}},
			{Dst: "ns", Op: ir.OpNot, Type: ir.TypeU64, Args: []string{"sumLo"}},
			{Dst: "cMid", Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{"aob", "ns"}},
			{Dst: "cOr", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"ab", "cMid"}},
			{Dst: "c64", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"cOr"}, Imm: 63},
			{Dst: "sumHi", Op: ir.OpAdd, Type: ir.TypeU64, Args: []string{"hi", "c64"}},
			{Dst: "loSh", Op: ir.OpLShr, Type: ir.TypeU64, Args: []string{"sumLo"}, Imm: 56},
			{Dst: "hiSh", Op: ir.OpShl, Type: ir.TypeU64, Args: []string{"sumHi"}, Imm: 8},
			{Dst: "carryOut", Op: ir.OpOr, Type: ir.TypeU64, Args: []string{"loSh", "hiSh"}},
		},
	}
}
