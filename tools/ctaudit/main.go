package main

import (
	"context"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"

	"gosuda.org/pqc/tools/ctaudit/audit"
)

func runCommand(ctx context.Context, args []string) error {
	sub, root := args[0], args[1]
	if sub == "meta" {
		return runMetaCmd(args)
	}
	if sub == "edgegen" {
		return runEdgegenCmd(root)
	}
	if sub == "memsafe-report" {
		return audit.WriteMemoryInventory(ctx, root, os.Stdout)
	}
	return runAuditCmd(ctx, sub, root)
}

func runMetaCmd(args []string) error {
	if len(args) == 2 {
		return validateAllMetaFiles(args[1])
	}
	return audit.ValidateMetaFile(args[2])
}

func runEdgegenCmd(root string) error {
	n, err := audit.GenerateEdgeCorpora(root)
	if err != nil {
		return err
	}
	_, _ = fmt.Printf("ctaudit edgegen: wrote %d corpora\n", n)
	return nil
}

func runAuditCmd(ctx context.Context, sub, root string) error {
	pkgs := audit.DefaultRepoPackages()
	objdumpPkgs := slices.Concat(pkgs.CTPkgs, pkgs.ExpObjdumpPkgs)
	fixedWidthPkgs := slices.Concat(pkgs.CTPkgs, pkgs.ExpFixedWidthPkgs)
	handlers := map[string]func() error{
		"check-bce":      func() error { return audit.CheckBCE(ctx, root, pkgs.CTPkgs) },
		"objdump":        func() error { return audit.CheckObjdump(ctx, root, objdumpPkgs) },
		"zeroize":        func() error { return audit.CheckZeroizeObjdump(ctx, root, pkgs.ZeroizePkgs) },
		"globals":        func() error { return audit.CheckGlobals(ctx, root, pkgs.AllPkgs) },
		"fixedwidth":     func() error { return audit.CheckFixedWidth(ctx, root, fixedWidthPkgs) },
		"isolation":      func() error { return audit.CheckModuleIsolation(ctx, root) },
		"unsafe":         func() error { return audit.CheckUnsafeAllowlist(ctx, root) },
		"asm":            func() error { return audit.CheckAsmSafety(ctx, root) },
		"nopanic":        func() error { return audit.CheckNoPanic(ctx, root, pkgs.AllPkgs) },
		"docs":           func() error { return audit.CheckDocs(ctx, root) },
		"ci-cache":       func() error { return audit.CheckCICache(ctx, root) },
		"memsafe":        func() error { return audit.CheckMemSafe(ctx, root) },
		"memsafe-gate":   func() error { return audit.CheckMemSafeGate(ctx, root) },
		"binsec-harness": func() error { return audit.CheckBinsecHarnesses(ctx, root) },
		"declassify":     func() error { return audit.CheckDeclassify(ctx, root) },
		"linked-binary":  func() error { return audit.CheckLinkedBinarySmoke(ctx, root) },
		"dit":            func() error { return audit.CheckDIT(ctx, root) },
		"all":            func() error { return runAllAudits(ctx, root) },
	}
	fn, ok := handlers[sub]
	if !ok {
		return fmt.Errorf("unknown command %q", sub)
	}
	return fn()
}

func runAllAudits(ctx context.Context, root string) error {
	pkgs := audit.DefaultRepoPackages()
	objdumpPkgs := slices.Concat(pkgs.CTPkgs, pkgs.ExpObjdumpPkgs)
	fixedWidthPkgs := slices.Concat(pkgs.CTPkgs, pkgs.ExpFixedWidthPkgs)
	checks := []func() error{
		func() error { return audit.CheckBCE(ctx, root, pkgs.CTPkgs) },
		func() error { return audit.CheckObjdump(ctx, root, objdumpPkgs) },
		func() error { return audit.CheckZeroizeObjdump(ctx, root, pkgs.ZeroizePkgs) },
		func() error { return audit.CheckGlobals(ctx, root, pkgs.AllPkgs) },
		func() error { return audit.CheckFixedWidth(ctx, root, fixedWidthPkgs) },
		func() error { return audit.CheckModuleIsolation(ctx, root) },
		func() error { return audit.CheckUnsafeAllowlist(ctx, root) },
		func() error { return audit.CheckAsmSafety(ctx, root) },
		func() error { return audit.CheckNoPanic(ctx, root, pkgs.AllPkgs) },
		func() error { return audit.CheckDocs(ctx, root) },
		func() error { return audit.CheckCICache(ctx, root) },
		func() error { return audit.CheckMemSafeGate(ctx, root) },
		func() error { return audit.CheckBinsecHarnesses(ctx, root) },
		func() error { return audit.CheckDeclassify(ctx, root) },
		func() error { return audit.CheckLinkedBinarySmoke(ctx, root) },
		func() error { return audit.CheckDIT(ctx, root) },
		func() error { return validateAllMetaFiles(root) },
	}
	for _, fn := range checks {
		if err := fn(); err != nil {
			return err
		}
	}
	return nil
}

func validateAllMetaFiles(root string) error {
	cleanRoot := filepath.Clean(root)
	return filepath.WalkDir(cleanRoot, func(path string, d fs.DirEntry, err error) error { //nolint:gosec // CLI audit root directory
		if err != nil {
			return err
		}
		if d.IsDir() {
			if d.Name() == ".git" || d.Name() == "testdata" {
				return filepath.SkipDir
			}
			return nil
		}
		if d.Name() == "META.yml" {
			return audit.ValidateMetaFile(path)
		}
		return nil
	})
}

func main() {
	if len(os.Args) < 3 {
		fmt.Fprintf(os.Stderr, "usage: ctaudit <check-bce|objdump|zeroize|globals|fixedwidth|isolation|unsafe|asm|nopanic|docs|ci-cache|memsafe|memsafe-gate|memsafe-report|binsec-harness|declassify|linked-binary|dit|meta|edgegen|all> <repo-root>\n")
		os.Exit(2)
	}
	if err := runCommand(context.Background(), os.Args[1:]); err != nil {
		fmt.Fprintf(os.Stderr, "ctaudit FAIL: %v\n", err)
		os.Exit(1)
	}
	if os.Args[1] != "memsafe-report" {
		fmt.Printf("ctaudit PASS: %s\n", os.Args[1])
	}
}
