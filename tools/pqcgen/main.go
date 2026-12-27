package main

import (
	"fmt"
	"os"
	"path/filepath"

	"gosuda.org/pqc/tools/pqcgen/emit"
	"gosuda.org/pqc/tools/pqcgen/ir"
)

func buildMVPPhase0Kernels() []ir.Kernel {
	base := []ir.Kernel{
		buildMontgomeryReduce(),
		buildBarrettReduce(),
		buildCompress1(),
		buildDecompress1(),
		buildCompress4(),
		buildDecompress4(),
		buildCompress5(),
		buildDecompress5(),
		buildCompress10(),
		buildDecompress10(),
		buildCompress11(),
		buildDecompress11(),
		buildMLKEMCanonicalize(),
		buildMLKEMPack12Pair(),
		buildMLDSAMontgomeryReduce(),
		buildMLDSAReduce32(),
		buildMLDSAFreeze(),
		buildMLDSAPower2RoundPacked(),
		buildMLDSADecompose95232Packed(),
		buildMLDSADecompose261888Packed(),
		buildMLDSAUseHint95232(),
		buildMLDSAUseHint261888(),
		buildKeccakF1600Round(),
		buildGF2XorBlock8(),
	}
	return base
}

func buildMontgomeryReduce() ir.Kernel {
	return ir.Kernel{
		Name:    "MontgomeryReduce",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeI32, Label: ir.LabelSecret, Range: ir.Interval{Min: -109084672, Max: 109084671}},
		},
		ReturnType: ir.TypeI16,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "a16", Op: ir.OpCast, Type: ir.TypeI16, Args: []string{"a"}},
			{Dst: "qinv", Op: ir.OpConst, Type: ir.TypeI16, Imm: -3327},
			{Dst: "t", Op: ir.OpMul, Type: ir.TypeI16, Args: []string{"a16", "qinv"}},
			{Dst: "t32", Op: ir.OpCast, Type: ir.TypeI32, Args: []string{"t"}},
			{Dst: "q32", Op: ir.OpConst, Type: ir.TypeI32, Imm: 3329},
			{Dst: "prod", Op: ir.OpMul, Type: ir.TypeI32, Args: []string{"t32", "q32"}},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeI32, Args: []string{"a", "prod"}},
			{Dst: "shifted", Op: ir.OpAShr, Type: ir.TypeI32, Args: []string{"diff"}, Imm: 16},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeI16, Args: []string{"shifted"}},
		},
	}
}

func buildBarrettReduce() ir.Kernel {
	return ir.Kernel{
		Name:    "BarrettReduce",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeI16, Label: ir.LabelSecret, Range: ir.Interval{Min: -32768, Max: 32767}},
		},
		ReturnType: ir.TypeI16,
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
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeI32, Args: []string{"a32", "tq"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeI16, Args: []string{"diff"}},
		},
	}
}

type compressSpec struct {
	name    string
	wideTy  ir.Type
	retTy   ir.Type
	bits    int64
	mulc    int64
	shift   int64
	outMask int64
}

func buildCompressKernel(cs compressSpec) ir.Kernel {
	return ir.Kernel{
		Name:    cs.name,
		Package: "kernels",
		Params: []ir.Param{
			{Name: "x", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 3328}},
		},
		ReturnType: cs.retTy,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "xw", Op: ir.OpCast, Type: cs.wideTy, Args: []string{"x"}},
			{Dst: "s", Op: ir.OpShl, Type: cs.wideTy, Args: []string{"xw"}, Imm: cs.bits},
			{Dst: "half", Op: ir.OpConst, Type: cs.wideTy, Imm: 1665},
			{Dst: "d", Op: ir.OpAdd, Type: cs.wideTy, Args: []string{"s", "half"}},
			{Dst: "mulc", Op: ir.OpConst, Type: cs.wideTy, Imm: cs.mulc},
			{Dst: "p", Op: ir.OpMul, Type: cs.wideTy, Args: []string{"d", "mulc"}},
			{Dst: "q", Op: ir.OpLShr, Type: cs.wideTy, Args: []string{"p"}, Imm: cs.shift},
			{Dst: "mask", Op: ir.OpConst, Type: cs.wideTy, Imm: cs.outMask},
			{Dst: "m", Op: ir.OpAnd, Type: cs.wideTy, Args: []string{"q", "mask"}},
			{Dst: "res", Op: ir.OpCast, Type: cs.retTy, Args: []string{"m"}},
		},
	}
}

func buildCompress4() ir.Kernel {
	return buildCompressKernel(compressSpec{
		name: "Compress4", wideTy: ir.TypeU32, retTy: ir.TypeU8,
		bits: 4, mulc: 40317, shift: 27, outMask: 15,
	})
}

func buildDecompress4() ir.Kernel {
	return ir.Kernel{
		Name:    "Decompress4",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "y", Type: ir.TypeU8, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 15}},
		},
		ReturnType: ir.TypeU16,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "y32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"y"}},
			{Dst: "q32", Op: ir.OpConst, Type: ir.TypeU32, Imm: 3329},
			{Dst: "p", Op: ir.OpMul, Type: ir.TypeU32, Args: []string{"y32", "q32"}},
			{Dst: "bias", Op: ir.OpConst, Type: ir.TypeU32, Imm: 8},
			{Dst: "s", Op: ir.OpAdd, Type: ir.TypeU32, Args: []string{"p", "bias"}},
			{Dst: "r", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"s"}, Imm: 4},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeU16, Args: []string{"r"}},
		},
	}
}

func buildCompress10() ir.Kernel {
	return buildCompressKernel(compressSpec{
		name: "Compress10", wideTy: ir.TypeU64, retTy: ir.TypeU16,
		bits: 10, mulc: 1290167, shift: 32, outMask: 1023,
	})
}

func buildMLDSAMontgomeryReduce() ir.Kernel {
	return ir.Kernel{
		Name:    "MLDSAMontgomeryReduce",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeI64, Label: ir.LabelSecret, Range: ir.Interval{Min: -17996808470921216, Max: 17996808470921215}},
		},
		ReturnType: ir.TypeI32,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "a32", Op: ir.OpCast, Type: ir.TypeI32, Args: []string{"a"}},
			{Dst: "qinv", Op: ir.OpConst, Type: ir.TypeI32, Imm: 58728449},
			{Dst: "t", Op: ir.OpMul, Type: ir.TypeI32, Args: []string{"a32", "qinv"}},
			{Dst: "t64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"t"}},
			{Dst: "q64", Op: ir.OpConst, Type: ir.TypeI64, Imm: 8380417},
			{Dst: "prod", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"t64", "q64"}},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"a", "prod"}},
			{Dst: "shifted", Op: ir.OpAShr, Type: ir.TypeI64, Args: []string{"diff"}, Imm: 32},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeI32, Args: []string{"shifted"}},
		},
	}
}

func buildMLDSAReduce32() ir.Kernel {
	return ir.Kernel{
		Name:    "MLDSAReduce32",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypeI32, Label: ir.LabelSecret, Range: ir.Interval{Min: -2147483648, Max: 2143289343}},
		},
		ReturnType: ir.TypeI32,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "bias", Op: ir.OpConst, Type: ir.TypeI32, Imm: 1 << 22},
			{Dst: "sum", Op: ir.OpAdd, Type: ir.TypeI32, Args: []string{"a", "bias"}},
			{Dst: "t", Op: ir.OpAShr, Type: ir.TypeI32, Args: []string{"sum"}, Imm: 23},
			{Dst: "a64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"a"}},
			{Dst: "t64", Op: ir.OpCast, Type: ir.TypeI64, Args: []string{"t"}},
			{Dst: "q64", Op: ir.OpConst, Type: ir.TypeI64, Imm: 8380417},
			{Dst: "tq", Op: ir.OpMul, Type: ir.TypeI64, Args: []string{"t64", "q64"}},
			{Dst: "diff", Op: ir.OpSub, Type: ir.TypeI64, Args: []string{"a64", "tq"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeI32, Args: []string{"diff"}},
		},
	}
}

func buildKeccakLoadInsts() []ir.Inst {
	insts := make([]ir.Inst, 0, 25)
	for i := range 25 {
		insts = append(insts, ir.Inst{
			Dst: fmt.Sprintf("a%d", i), Op: ir.OpLoad, Type: ir.TypeU64, Args: []string{"a"}, Idx: i,
		})
	}
	return insts
}

func buildKeccakThetaInsts() []ir.Inst {
	insts := buildKeccakLoadInsts()
	for x := range 5 {
		insts = append(insts,
			ir.Inst{Dst: fmt.Sprintf("c%d_1", x), Op: ir.OpXor, Type: ir.TypeU64, Args: []string{fmt.Sprintf("a%d", x), fmt.Sprintf("a%d", x+5)}},
			ir.Inst{Dst: fmt.Sprintf("c%d_2", x), Op: ir.OpXor, Type: ir.TypeU64, Args: []string{fmt.Sprintf("c%d_1", x), fmt.Sprintf("a%d", x+10)}},
			ir.Inst{Dst: fmt.Sprintf("c%d_3", x), Op: ir.OpXor, Type: ir.TypeU64, Args: []string{fmt.Sprintf("c%d_2", x), fmt.Sprintf("a%d", x+15)}},
			ir.Inst{Dst: fmt.Sprintf("c%d", x), Op: ir.OpXor, Type: ir.TypeU64, Args: []string{fmt.Sprintf("c%d_3", x), fmt.Sprintf("a%d", x+20)}},
		)
	}
	for x := range 5 {
		prev := (x + 4) % 5
		next := (x + 1) % 5
		insts = append(insts,
			ir.Inst{Dst: fmt.Sprintf("rotc%d", next), Op: ir.OpRotL64, Type: ir.TypeU64, Args: []string{fmt.Sprintf("c%d", next)}, Imm: 1},
			ir.Inst{Dst: fmt.Sprintf("d%d", x), Op: ir.OpXor, Type: ir.TypeU64, Args: []string{fmt.Sprintf("c%d", prev), fmt.Sprintf("rotc%d", next)}},
		)
	}
	return insts
}

func buildKeccakRhoPiInsts() []ir.Inst {
	rhoPi := [25][3]int{
		{0, 0, 0},
		{1, 10, 1},
		{2, 20, 62},
		{3, 5, 28},
		{4, 15, 27},
		{5, 16, 36},
		{6, 1, 44},
		{7, 11, 6},
		{8, 21, 55},
		{9, 6, 20},
		{10, 7, 3},
		{11, 17, 10},
		{12, 2, 43},
		{13, 12, 25},
		{14, 22, 39},
		{15, 23, 41},
		{16, 8, 45},
		{17, 18, 15},
		{18, 3, 21},
		{19, 13, 8},
		{20, 14, 18},
		{21, 24, 2},
		{22, 9, 61},
		{23, 19, 56},
		{24, 4, 14},
	}
	insts := make([]ir.Inst, 0, 50)
	for _, entry := range rhoPi {
		src, dst, rot := entry[0], entry[1], entry[2]
		tName := fmt.Sprintf("t%d", src)
		insts = append(insts, ir.Inst{
			Dst: tName, Op: ir.OpXor, Type: ir.TypeU64, Args: []string{fmt.Sprintf("a%d", src), fmt.Sprintf("d%d", src%5)},
		})
		if rot == 0 {
			insts = append(insts, ir.Inst{Dst: fmt.Sprintf("b%d", dst), Op: ir.OpCast, Type: ir.TypeU64, Args: []string{tName}})
		} else {
			insts = append(insts, ir.Inst{Dst: fmt.Sprintf("b%d", dst), Op: ir.OpRotL64, Type: ir.TypeU64, Args: []string{tName}, Imm: int64(rot)})
		}
	}
	return insts
}

func buildKeccakChiIotaInsts() []ir.Inst {
	insts := make([]ir.Inst, 0, 102)
	for row := range 5 {
		base := row * 5
		for x := range 5 {
			i0, i1, i2 := base+x, base+(x+1)%5, base+(x+2)%5
			n1, andName, outName := fmt.Sprintf("nb%d", i0), fmt.Sprintf("and%d", i0), fmt.Sprintf("out%d", i0)
			insts = append(insts,
				ir.Inst{Dst: n1, Op: ir.OpNot, Type: ir.TypeU64, Args: []string{fmt.Sprintf("b%d", i1)}},
				ir.Inst{Dst: andName, Op: ir.OpAnd, Type: ir.TypeU64, Args: []string{n1, fmt.Sprintf("b%d", i2)}},
				ir.Inst{Dst: outName, Op: ir.OpXor, Type: ir.TypeU64, Args: []string{fmt.Sprintf("b%d", i0), andName}},
			)
			if i0 == 0 {
				insts = append(insts,
					ir.Inst{Dst: "out0_rc", Op: ir.OpXor, Type: ir.TypeU64, Args: []string{outName, "rc"}},
					ir.Inst{Op: ir.OpStore, Type: ir.TypeU64, Args: []string{"a", "out0_rc"}, Idx: 0},
				)
			} else {
				insts = append(insts, ir.Inst{Op: ir.OpStore, Type: ir.TypeU64, Args: []string{"a", outName}, Idx: i0})
			}
		}
	}
	return insts
}

func buildKeccakF1600Round() ir.Kernel {
	body := buildKeccakThetaInsts()
	body = append(body, buildKeccakRhoPiInsts()...)
	body = append(body, buildKeccakChiIotaInsts()...)
	return ir.Kernel{
		Name:    "KeccakF1600Round",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "a", Type: ir.TypePtr25U64, Label: ir.LabelSecret, AliasGroup: "state"},
			{Name: "rc", Type: ir.TypeU64, Label: ir.LabelPublic},
		},
		Body: body,
	}
}

func buildGF2XorBlock8() ir.Kernel {
	body := make([]ir.Inst, 0, 32)
	for i := range 8 {
		d, s, x := fmt.Sprintf("d%d", i), fmt.Sprintf("s%d", i), fmt.Sprintf("x%d", i)
		body = append(body,
			ir.Inst{Dst: d, Op: ir.OpLoad, Type: ir.TypeU64, Args: []string{"dst"}, Idx: i},
			ir.Inst{Dst: s, Op: ir.OpLoad, Type: ir.TypeU64, Args: []string{"src"}, Idx: i},
			ir.Inst{Dst: x, Op: ir.OpXor, Type: ir.TypeU64, Args: []string{d, s}},
			ir.Inst{Op: ir.OpStore, Type: ir.TypeU64, Args: []string{"dst", x}, Idx: i},
		)
	}
	return ir.Kernel{
		Name:    "GF2XorBlock8",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "dst", Type: ir.TypePtr8U64, Label: ir.LabelSecret, AliasGroup: "dst"},
			{Name: "src", Type: ir.TypePtr8U64, Label: ir.LabelSecret, AliasGroup: "src"},
		},
		Disjoint:   [][2]string{{"dst", "src"}},
		EmitUnsafe: true,
		Body:       body,
	}
}

func generateAll(root string) error {
	cleanRoot, err := filepath.Abs(filepath.Clean(root))
	if err != nil {
		return fmt.Errorf("resolve root: %w", err)
	}
	if err := generatePhase1(cleanRoot); err != nil {
		return err
	}
	if err := generatePhase2(cleanRoot); err != nil {
		return err
	}
	if err := generatePhase3(cleanRoot); err != nil {
		return err
	}
	_, err = generateProtocols(cleanRoot, filepath.Join(cleanRoot, "spec", "protocol"))
	return err
}

func generatePhase1(cleanRoot string) error {
	kernels := buildMVPPhase0Kernels()
	if err := writeGeneratedGo(cleanRoot, kernels); err != nil {
		return err
	}
	if err := writeGeneratedAsm(cleanRoot); err != nil {
		return err
	}
	return writeGeneratedIR(cleanRoot, kernels)
}

func generatePhase2(cleanRoot string) error {
	p2Kernels := buildPhase2ConservativeKernels()
	x448Kernels := buildRootX448Kernels()
	if err := writeGeneratedRootX448Go(cleanRoot, x448Kernels); err != nil {
		return err
	}
	if err := writeGeneratedPhase2Go(cleanRoot, p2Kernels); err != nil {
		return err
	}
	if err := writeGeneratedPhase2Asm(cleanRoot); err != nil {
		return err
	}
	irKernels := make([]ir.Kernel, 0, len(p2Kernels)+len(x448Kernels))
	irKernels = append(irKernels, p2Kernels...)
	irKernels = append(irKernels, x448Kernels...)
	return writeGeneratedPhase2IR(cleanRoot, irKernels)
}

func generatePhase3(cleanRoot string) error {
	p3Root := buildPhase3RootKernels()
	p3Cons := buildPhase3ConservativeKernels()
	if err := writeGeneratedPureGoFile(filepath.Join(cleanRoot, "internal", "kernels"), "phase3_gen.go", p3Root); err != nil {
		return err
	}
	if err := writeGeneratedPureGoFile(filepath.Join(cleanRoot, "conservative", "internal", "kernels"), "phase3_gen.go", p3Cons); err != nil {
		return err
	}
	allP3 := make([]ir.Kernel, 0, len(p3Root)+len(p3Cons))
	allP3 = append(allP3, p3Root...)
	allP3 = append(allP3, p3Cons...)
	return writeGeneratedIRDir(filepath.Join(cleanRoot, "verify", "ir", "phase3"), allP3)
}

func writeGeneratedPureGoFile(outDir, filename string, kernels []ir.Kernel) error {
	if err := os.MkdirAll(outDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return fmt.Errorf("mkdir %s: %w", outDir, err)
	}
	pureSrc, err := emit.PureGo("kernels", kernels)
	if err != nil {
		return fmt.Errorf("emit %s: %w", filename, err)
	}
	if err := os.WriteFile(filepath.Join(outDir, filename), pureSrc, 0o600); err != nil { //nolint:gosec // CLI generator output
		return fmt.Errorf("write %s: %w", filename, err)
	}
	return nil
}

func writeGeneratedIRDir(irDir string, kernels []ir.Kernel) error {
	if err := os.MkdirAll(irDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return fmt.Errorf("mkdir %s: %w", irDir, err)
	}
	for _, k := range kernels {
		raw, err := k.MarshalCanonical()
		if err != nil {
			return fmt.Errorf("marshal ir %s: %w", k.Name, err)
		}
		if err := os.WriteFile(filepath.Join(irDir, k.Name+".ir.json"), raw, 0o600); err != nil { //nolint:gosec // CLI generator output
			return fmt.Errorf("write ir %s: %w", k.Name, err)
		}
	}
	return nil
}

func writeGeneratedRootX448Go(cleanRoot string, kernels []ir.Kernel) error {
	outDir := filepath.Join(cleanRoot, "internal", "kernels")
	if err := os.MkdirAll(outDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return fmt.Errorf("mkdir %s: %w", outDir, err)
	}
	pureSrc, err := emit.PureGo("kernels", kernels)
	if err != nil {
		return fmt.Errorf("emit root x448 purego: %w", err)
	}
	if err := os.WriteFile(filepath.Join(outDir, "x448_purego_gen.go"), pureSrc, 0o600); err != nil { //nolint:gosec // CLI generator output
		return fmt.Errorf("write x448_purego_gen.go: %w", err)
	}
	return nil
}

func writeGeneratedPhase2Go(cleanRoot string, kernels []ir.Kernel) error {
	outDir := filepath.Join(cleanRoot, "conservative", "internal", "kernels")
	if err := os.MkdirAll(outDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return fmt.Errorf("mkdir %s: %w", outDir, err)
	}
	pureSrc, err := emit.PureGo("kernels", kernels)
	if err != nil {
		return fmt.Errorf("emit phase2 purego: %w", err)
	}
	unsafeSrc, err := emit.UnsafeLE("kernels", kernels)
	if err != nil {
		return fmt.Errorf("emit phase2 unsafe: %w", err)
	}
	fallbackSrc, err := emit.DispatchFallback("kernels", kernels)
	if err != nil {
		return fmt.Errorf("emit phase2 fallback: %w", err)
	}
	files := [3]struct {
		name string
		data []byte
	}{
		{"phase2_purego_gen.go", pureSrc},
		{"phase2_unsafe_le_gen.go", unsafeSrc},
		{"phase2_fallback_gen.go", fallbackSrc},
	}
	for _, f := range files {
		if err := os.WriteFile(filepath.Join(outDir, f.name), f.data, 0o600); err != nil { //nolint:gosec // CLI generator output
			return fmt.Errorf("write %s: %w", f.name, err)
		}
	}
	return nil
}

func writeGeneratedPhase2Asm(cleanRoot string) error {
	outDir := filepath.Join(cleanRoot, "conservative", "internal", "kernels")
	if err := os.MkdirAll(outDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return fmt.Errorf("mkdir %s: %w", outDir, err)
	}
	files := [2]struct {
		name string
		data []byte
	}{
		{"phase2_amd64_gen.s", emit.Phase2AMD64Asm()},
		{"phase2_arm64_gen.s", emit.Phase2ARM64Asm()},
	}
	for _, f := range files {
		if err := os.WriteFile(filepath.Join(outDir, f.name), f.data, 0o600); err != nil { //nolint:gosec // CLI generator output
			return fmt.Errorf("write %s: %w", f.name, err)
		}
	}
	return nil
}

func writeGeneratedPhase2IR(cleanRoot string, kernels []ir.Kernel) error {
	irDir := filepath.Join(cleanRoot, "verify", "ir", "phase2")
	if err := os.MkdirAll(irDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return fmt.Errorf("mkdir %s: %w", irDir, err)
	}
	for _, k := range kernels {
		raw, err := k.MarshalCanonical()
		if err != nil {
			return fmt.Errorf("marshal phase2 ir %s: %w", k.Name, err)
		}
		if err := os.WriteFile(filepath.Join(irDir, k.Name+".ir.json"), raw, 0o600); err != nil { //nolint:gosec // CLI generator output
			return fmt.Errorf("write phase2 ir %s: %w", k.Name, err)
		}
	}
	return nil
}

func writeGeneratedAsm(cleanRoot string) error {
	keccakDir := filepath.Join(cleanRoot, "internal", "keccak")
	kernelsDir := filepath.Join(cleanRoot, "internal", "kernels")
	aegisDir := filepath.Join(cleanRoot, "internal", "aegis256")
	for _, d := range []string{keccakDir, kernelsDir, aegisDir} {
		if err := os.MkdirAll(d, 0o750); err != nil { //nolint:gosec // CLI generator target directory
			return fmt.Errorf("mkdir %s: %w", d, err)
		}
	}
	files := [8]struct {
		dir  string
		name string
		data []byte
	}{
		{keccakDir, "perm4x_arm64_gen.s", emit.KeccakARM64SHA3Asm()},
		{keccakDir, "perm4x_amd64_gen.s", emit.KeccakAMD64AVX2Asm()},
		{kernelsDir, "ntt_arm64_gen.s", emit.NTTARM64NEONAsm()},
		{kernelsDir, "ntt_amd64_gen.s", emit.NTTAMD64AVX2Asm()},
		{kernelsDir, "x448_arm64_gen.s", emit.X448ARM64Asm()},
		{kernelsDir, "x448_amd64_gen.s", emit.X448AMD64Asm()},
		{aegisDir, "aes_arm64_gen.s", emit.AEGISARM64CryptoAsm()},
		{aegisDir, "aes_amd64_gen.s", emit.AEGISAMD64AESNIAsm()},
	}
	for _, f := range files {
		if err := os.WriteFile(filepath.Join(f.dir, f.name), f.data, 0o600); err != nil {
			return fmt.Errorf("write %s: %w", f.name, err)
		}
	}
	return nil
}

func writeGeneratedGo(cleanRoot string, kernels []ir.Kernel) error {
	outDir := filepath.Join(cleanRoot, "internal", "kernels")
	if err := os.MkdirAll(outDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return fmt.Errorf("mkdir %s: %w", outDir, err)
	}
	pureSrc, err := emit.PureGo("kernels", kernels)
	if err != nil {
		return fmt.Errorf("emit purego: %w", err)
	}
	unsafeSrc, err := emit.UnsafeLE("kernels", kernels)
	if err != nil {
		return fmt.Errorf("emit unsafe: %w", err)
	}
	fallbackSrc, err := emit.DispatchFallback("kernels", kernels)
	if err != nil {
		return fmt.Errorf("emit fallback: %w", err)
	}
	files := [3]struct {
		name string
		data []byte
	}{
		{"mvp_purego_gen.go", pureSrc},
		{"mvp_unsafe_le_gen.go", unsafeSrc},
		{"mvp_fallback_gen.go", fallbackSrc},
	}
	for _, f := range files {
		if err := os.WriteFile(filepath.Join(outDir, f.name), f.data, 0o600); err != nil { //nolint:gosec // CLI generator output
			return fmt.Errorf("write %s: %w", f.name, err)
		}
	}
	return nil
}

func writeGeneratedIR(cleanRoot string, kernels []ir.Kernel) error {
	irDir := filepath.Join(cleanRoot, "verify", "ir")
	if err := os.MkdirAll(irDir, 0o750); err != nil { //nolint:gosec // CLI generator target directory
		return fmt.Errorf("mkdir %s: %w", irDir, err)
	}
	for _, k := range kernels {
		raw, err := k.MarshalCanonical()
		if err != nil {
			return fmt.Errorf("marshal ir %s: %w", k.Name, err)
		}
		if err := os.WriteFile(filepath.Join(irDir, k.Name+".ir.json"), raw, 0o600); err != nil { //nolint:gosec // CLI generator output
			return fmt.Errorf("write ir %s: %w", k.Name, err)
		}
	}
	return nil
}

func parseProtocolArgs(args []string) (specDir, repoRoot string) {
	specDir = filepath.Join("spec", "protocol")
	repoRoot = "."
	for i := 0; i+1 < len(args); i++ {
		switch args[i] {
		case "--spec-dir":
			specDir = args[i+1]
			i++
		case "--repo-root":
			repoRoot = args[i+1]
			i++
		}
	}
	return specDir, repoRoot
}

func runProtocolCommand(args []string) (int, error) {
	specDir, repoRoot := parseProtocolArgs(args)
	absRoot, err := filepath.Abs(filepath.Clean(repoRoot))
	if err != nil {
		return 0, err
	}
	absSpec, err := filepath.Abs(filepath.Clean(specDir))
	if err != nil {
		return 0, err
	}
	return generateProtocols(absRoot, absSpec)
}

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintf(os.Stderr, "usage: pqcgen <repo-root> | pqcgen protocol --spec-dir <dir> --repo-root <root>\n")
		os.Exit(2)
	}
	if os.Args[1] == "protocol" {
		n, err := runProtocolCommand(os.Args[2:])
		if err != nil {
			fmt.Fprintf(os.Stderr, "pqcgen protocol: %v\n", err)
			os.Exit(1)
		}
		fmt.Printf("pqcgen: generated cascaded Go protocols and %d ProVerif models\n", n)
		return
	}
	if err := generateAll(os.Args[1]); err != nil {
		fmt.Fprintf(os.Stderr, "pqcgen: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("pqcgen: generated %d MVP kernels, %d Phase 2 kernels, %d Phase 3 kernels, and cascaded protocols\n",
		len(buildMVPPhase0Kernels()), len(buildPhase2ConservativeKernels()), len(buildPhase3RootKernels())+len(buildPhase3ConservativeKernels()))
}
