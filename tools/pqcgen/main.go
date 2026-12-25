package main

import (
	"fmt"
	"os"
	"path/filepath"

	"gosuda.org/pqc/tools/pqcgen/emit"
	"gosuda.org/pqc/tools/pqcgen/ir"
)

func buildMVPPhase0Kernels() []ir.Kernel {
	return []ir.Kernel{
		buildMontgomeryReduce(),
		buildBarrettReduce(),
		buildCompress4(),
		buildKeccakF1600Round(),
		buildGF2XorBlock8(),
	}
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

func buildCompress4() ir.Kernel {
	return ir.Kernel{
		Name:    "Compress4",
		Package: "kernels",
		Params: []ir.Param{
			{Name: "x", Type: ir.TypeU16, Label: ir.LabelSecret, Range: ir.Interval{Min: 0, Max: 3328}},
		},
		ReturnType: ir.TypeU8,
		ReturnExpr: "res",
		Body: []ir.Inst{
			{Dst: "x32", Op: ir.OpCast, Type: ir.TypeU32, Args: []string{"x"}},
			{Dst: "s", Op: ir.OpShl, Type: ir.TypeU32, Args: []string{"x32"}, Imm: 4},
			{Dst: "half", Op: ir.OpConst, Type: ir.TypeU32, Imm: 1665},
			{Dst: "d", Op: ir.OpAdd, Type: ir.TypeU32, Args: []string{"s", "half"}},
			{Dst: "mulc", Op: ir.OpConst, Type: ir.TypeU32, Imm: 40317},
			{Dst: "p", Op: ir.OpMul, Type: ir.TypeU32, Args: []string{"d", "mulc"}},
			{Dst: "q", Op: ir.OpLShr, Type: ir.TypeU32, Args: []string{"p"}, Imm: 27},
			{Dst: "mask", Op: ir.OpConst, Type: ir.TypeU32, Imm: 15},
			{Dst: "m", Op: ir.OpAnd, Type: ir.TypeU32, Args: []string{"q", "mask"}},
			{Dst: "res", Op: ir.OpCast, Type: ir.TypeU8, Args: []string{"m"}},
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
	kernels := buildMVPPhase0Kernels()
	if err := writeGeneratedGo(cleanRoot, kernels); err != nil {
		return err
	}
	return writeGeneratedIR(cleanRoot, kernels)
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

func main() {
	if len(os.Args) < 2 {
		fmt.Fprintf(os.Stderr, "usage: pqcgen <repo-root>\n")
		os.Exit(2)
	}
	if err := generateAll(os.Args[1]); err != nil {
		fmt.Fprintf(os.Stderr, "pqcgen: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("pqcgen: generated %d MVP kernels\n", len(buildMVPPhase0Kernels()))
}
