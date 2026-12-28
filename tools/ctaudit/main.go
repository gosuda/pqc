package main

import (
	"context"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"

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
	consRoot := filepath.Join(root, "conservative")
	expRoot := filepath.Join(root, "exp")
	pkgs := audit.DefaultRepoPackages()
	handlers := map[string]func() error{
		"check-bce": func() error {
			return runChecks(
				func() error { return audit.CheckBCE(ctx, root, pkgs.RootBCE) },
				func() error { return audit.CheckBCE(ctx, consRoot, pkgs.ConservativeBCE) },
			)
		},
		"objdump": func() error {
			return runChecks(
				func() error { return audit.CheckObjdump(ctx, root, pkgs.RootObjdump) },
				func() error { return audit.CheckObjdump(ctx, consRoot, pkgs.ConservativeObj) },
				func() error { return audit.CheckObjdump(ctx, expRoot, pkgs.ExpObjdump) },
			)
		},
		"zeroize": func() error {
			return runChecks(
				func() error { return audit.CheckZeroizeObjdump(ctx, root, pkgs.RootZeroize) },
				func() error { return audit.CheckZeroizeObjdump(ctx, consRoot, pkgs.ConservativeZero) },
				func() error { return audit.CheckZeroizeObjdump(ctx, expRoot, pkgs.ExpZeroize) },
			)
		},
		"globals": func() error {
			return runChecks(
				func() error { return audit.CheckGlobals(ctx, root, pkgs.RootAll) },
				func() error { return audit.CheckGlobals(ctx, consRoot, pkgs.ConservativeAll) },
				func() error { return audit.CheckGlobals(ctx, expRoot, pkgs.ExpAll) },
			)
		},
		"fixedwidth": func() error {
			return runChecks(
				func() error { return audit.CheckFixedWidth(ctx, root, pkgs.RootFixedWidth) },
				func() error { return audit.CheckFixedWidth(ctx, consRoot, pkgs.ConservativeFW) },
				func() error { return audit.CheckFixedWidth(ctx, expRoot, pkgs.ExpFixedWidth) },
			)
		},
		"isolation": func() error { return audit.CheckModuleIsolation(ctx, root) },
		"unsafe":    func() error { return audit.CheckUnsafeAllowlist(ctx, root) },
		"asm":       func() error { return audit.CheckAsmSafety(ctx, root) },
		"nopanic": func() error {
			return runChecks(
				func() error { return audit.CheckNoPanic(ctx, root, pkgs.RootAll) },
				func() error { return audit.CheckNoPanic(ctx, consRoot, pkgs.ConservativeAll) },
				func() error { return audit.CheckNoPanic(ctx, expRoot, pkgs.ExpAll) },
			)
		},
		"docs":     func() error { return audit.CheckDocs(ctx, root) },
		"ci-cache": func() error { return audit.CheckCICache(ctx, root) },
		"memsafe":  func() error { return audit.CheckMemSafe(ctx, root) },
		"all":      func() error { return runAllAudits(ctx, root) },
	}
	fn, ok := handlers[sub]
	if !ok {
		return fmt.Errorf("unknown command %q", sub)
	}
	return fn()
}

func runChecks(fns ...func() error) error {
	for _, fn := range fns {
		if err := fn(); err != nil {
			return err
		}
	}
	return nil
}

func runAllAudits(ctx context.Context, root string) error {
	consRoot := filepath.Join(root, "conservative")
	expRoot := filepath.Join(root, "exp")
	pkgs := audit.DefaultRepoPackages()
	checks := []func() error{
		func() error { return audit.CheckBCE(ctx, root, pkgs.RootBCE) },
		func() error { return audit.CheckBCE(ctx, consRoot, pkgs.ConservativeBCE) },
		func() error { return audit.CheckObjdump(ctx, root, pkgs.RootObjdump) },
		func() error { return audit.CheckObjdump(ctx, consRoot, pkgs.ConservativeObj) },
		func() error { return audit.CheckObjdump(ctx, expRoot, pkgs.ExpObjdump) },
		func() error { return audit.CheckZeroizeObjdump(ctx, root, pkgs.RootZeroize) },
		func() error { return audit.CheckZeroizeObjdump(ctx, consRoot, pkgs.ConservativeZero) },
		func() error { return audit.CheckZeroizeObjdump(ctx, expRoot, pkgs.ExpZeroize) },
		func() error { return audit.CheckGlobals(ctx, root, pkgs.RootAll) },
		func() error { return audit.CheckGlobals(ctx, consRoot, pkgs.ConservativeAll) },
		func() error { return audit.CheckGlobals(ctx, expRoot, pkgs.ExpAll) },
		func() error { return audit.CheckFixedWidth(ctx, root, pkgs.RootFixedWidth) },
		func() error { return audit.CheckFixedWidth(ctx, consRoot, pkgs.ConservativeFW) },
		func() error { return audit.CheckFixedWidth(ctx, expRoot, pkgs.ExpFixedWidth) },
		func() error { return audit.CheckModuleIsolation(ctx, root) },
		func() error { return audit.CheckUnsafeAllowlist(ctx, root) },
		func() error { return audit.CheckAsmSafety(ctx, root) },
		func() error { return audit.CheckNoPanic(ctx, root, pkgs.RootAll) },
		func() error { return audit.CheckNoPanic(ctx, consRoot, pkgs.ConservativeAll) },
		func() error { return audit.CheckNoPanic(ctx, expRoot, pkgs.ExpAll) },
		func() error { return audit.CheckDocs(ctx, root) },
		func() error { return audit.CheckCICache(ctx, root) },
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
		fmt.Fprintf(os.Stderr, "usage: ctaudit <check-bce|objdump|zeroize|globals|fixedwidth|isolation|unsafe|asm|nopanic|docs|ci-cache|memsafe|meta|edgegen|all> <repo-root>\n")
		os.Exit(2)
	}
	if err := runCommand(context.Background(), os.Args[1:]); err != nil {
		fmt.Fprintf(os.Stderr, "ctaudit FAIL: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("ctaudit PASS: %s\n", os.Args[1])
}
