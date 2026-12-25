package main

import (
	"context"
	"fmt"
	"os"

	"gosuda.org/pqc/tools/ctaudit/audit"
)

var (
	bcePkgs     = []string{"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256"}
	allCorePkgs = []string{".", "./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/cpu", "./internal/wire", "./internal/secretmem"}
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
	if len(args) < 3 {
		return fmt.Errorf("usage: ctaudit meta <repo-root> <meta-path>")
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
	switch sub {
	case "check-bce":
		return audit.CheckBCE(ctx, root, bcePkgs)
	case "objdump":
		return audit.CheckObjdump(ctx, root, bcePkgs)
	case "globals":
		return audit.CheckGlobals(ctx, root, allCorePkgs)
	case "fixedwidth":
		return audit.CheckFixedWidth(ctx, root, bcePkgs)
	case "all":
		return runAllAudits(ctx, root)
	default:
		return fmt.Errorf("unknown command %q", sub)
	}
}

func runAllAudits(ctx context.Context, root string) error {
	checks := []func() error{
		func() error { return audit.CheckBCE(ctx, root, bcePkgs) },
		func() error { return audit.CheckObjdump(ctx, root, bcePkgs) },
		func() error { return audit.CheckGlobals(ctx, root, allCorePkgs) },
		func() error { return audit.CheckFixedWidth(ctx, root, bcePkgs) },
	}
	for _, fn := range checks {
		if err := fn(); err != nil {
			return err
		}
	}
	return nil
}

func main() {
	if len(os.Args) < 3 {
		fmt.Fprintf(os.Stderr, "usage: ctaudit <check-bce|objdump|globals|fixedwidth|meta|edgegen|all> <repo-root>\n")
		os.Exit(2)
	}
	if err := runCommand(context.Background(), os.Args[1:]); err != nil {
		fmt.Fprintf(os.Stderr, "ctaudit FAIL: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("ctaudit PASS: %s\n", os.Args[1])
}
