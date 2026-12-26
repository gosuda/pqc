package main

import (
	"context"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"

	"gosuda.org/pqc/tools/ctaudit/audit"
)

var (
	bcePkgs = append([]string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/aesgcmsiv", "./internal/prehash", "./internal/ed448",
		"./x448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
	}, optionalGo127Pkgs()...)
	fixedWidthPkgs = append([]string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/aesgcmsiv", "./internal/prehash", "./internal/ed448",
		"./x448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
	}, optionalGo127Pkgs()...)
	objdumpPkgs = append([]string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/aesgcmsiv", "./internal/prehash", "./internal/ed448",
		"./x448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
	}, optionalGo127Pkgs()...)
	zeroizePkgs = []string{
		".",
		"./x448",
		"./internal/cascade", "./internal/boxaead",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
		"./hpke", "./secretbox", "./sealbox", "./authbox", "./authbox/psk", "./x509key",
	}
	allCorePkgs = append([]string{
		".",
		"./internal/kernels", "./internal/subtleext", "./internal/keccak", "./internal/aegis256", "./internal/aesgcmsiv", "./internal/boxaead", "./internal/cascade", "./internal/ed448",
		"./internal/cpu", "./internal/wire", "./internal/secretmem", "./internal/slicealias", "./internal/prehash",
		"./x448",
		"./kem/mlkem", "./kem/hybrid/xwing", "./kem/hybrid/mlkemecdh",
		"./sign/mldsa", "./sign/slhdsa", "./sign/hybrid/mldsaed25519", "./sign/hybrid/mldsaed448",
		"./hpke", "./secretbox", "./sealbox", "./authbox", "./authbox/psk", "./x509key", "./registry",
	}, optionalGo127Pkgs()...)

	consBcePkgs = []string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak",
		"./kem/sntrup", "./kem/openssh", "./kem/hqc",
		"./kem/frodo", "./kem/mceliece",
		"./sign/stateful/lms", "./sign/stateful/xmss",
	}
	consFixedWidthPkgs = []string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak",
		"./kem/sntrup", "./kem/openssh", "./kem/hqc",
		"./kem/frodo", "./kem/mceliece",
		"./sign/stateful/lms", "./sign/stateful/xmss",
	}
	consObjdumpPkgs = []string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak",
		"./kem/sntrup", "./kem/openssh", "./kem/hqc",
		"./kem/frodo", "./kem/mceliece",
		"./sign/stateful/lms", "./sign/stateful/xmss",
	}
	consZeroizePkgs = []string{
		"./kem/sntrup", "./kem/openssh", "./kem/hqc",
		"./kem/frodo", "./kem/mceliece",
		"./sign/stateful", "./sign/stateful/internal/statecore", "./sign/stateful/lms", "./sign/stateful/xmss",
		"./suite",
	}
	consAllPkgs = []string{
		"./internal/kernels", "./internal/subtleext", "./internal/keccak",
		"./internal/cpu", "./internal/secretmem", "./internal/slicealias",
		"./kem/sntrup", "./kem/openssh", "./kem/hqc",
		"./kem/frodo", "./kem/mceliece",
		"./sign/stateful", "./sign/stateful/internal/statecore", "./sign/stateful/lms", "./sign/stateful/xmss",
		"./suite",
	}
	expAllPkgs = []string{
		".",
		"./internal/voleith", "./internal/sigtest", "./internal/slicealias",
		"./cascade",
		"./sign/fndsa", "./sign/faest", "./sign/mayo", "./sign/sdith", "./sign/uov",
	}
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
	switch sub {
	case "check-bce":
		return runPair(
			func() error { return audit.CheckBCE(ctx, root, bcePkgs) },
			func() error { return audit.CheckBCE(ctx, consRoot, consBcePkgs) },
		)
	case "objdump":
		return runPair(
			func() error { return audit.CheckObjdump(ctx, root, objdumpPkgs) },
			func() error { return audit.CheckObjdump(ctx, consRoot, consObjdumpPkgs) },
		)
	case "zeroize":
		return runPair(
			func() error { return audit.CheckZeroizeObjdump(ctx, root, zeroizePkgs) },
			func() error { return audit.CheckZeroizeObjdump(ctx, consRoot, consZeroizePkgs) },
		)
	case "globals":
		expRoot := filepath.Join(root, "exp")
		if err := audit.CheckGlobals(ctx, root, allCorePkgs); err != nil {
			return err
		}
		if err := audit.CheckGlobals(ctx, consRoot, consAllPkgs); err != nil {
			return err
		}
		return audit.CheckGlobals(ctx, expRoot, expAllPkgs)
	case "fixedwidth":
		return runPair(
			func() error { return audit.CheckFixedWidth(ctx, root, fixedWidthPkgs) },
			func() error { return audit.CheckFixedWidth(ctx, consRoot, consFixedWidthPkgs) },
		)
	case "isolation":
		return audit.CheckModuleIsolation(ctx, root)
	case "nopanic":
		expRoot := filepath.Join(root, "exp")
		if err := audit.CheckNoPanic(ctx, root, allCorePkgs); err != nil {
			return err
		}
		if err := audit.CheckNoPanic(ctx, consRoot, consAllPkgs); err != nil {
			return err
		}
		return audit.CheckNoPanic(ctx, expRoot, expAllPkgs)
	case "docs":
		return audit.CheckDocs(ctx, root)
	case "all":
		return runAllAudits(ctx, root)
	default:
		return fmt.Errorf("unknown command %q", sub)
	}
}

func runPair(a, b func() error) error {
	if err := a(); err != nil {
		return err
	}
	return b()
}

func runAllAudits(ctx context.Context, root string) error {
	consRoot := filepath.Join(root, "conservative")
	expRoot := filepath.Join(root, "exp")
	checks := []func() error{
		func() error { return audit.CheckBCE(ctx, root, bcePkgs) },
		func() error { return audit.CheckBCE(ctx, consRoot, consBcePkgs) },
		func() error { return audit.CheckObjdump(ctx, root, objdumpPkgs) },
		func() error { return audit.CheckObjdump(ctx, consRoot, consObjdumpPkgs) },
		func() error { return audit.CheckZeroizeObjdump(ctx, root, zeroizePkgs) },
		func() error { return audit.CheckZeroizeObjdump(ctx, consRoot, consZeroizePkgs) },
		func() error { return audit.CheckGlobals(ctx, root, allCorePkgs) },
		func() error { return audit.CheckGlobals(ctx, consRoot, consAllPkgs) },
		func() error { return audit.CheckGlobals(ctx, expRoot, expAllPkgs) },
		func() error { return audit.CheckFixedWidth(ctx, root, fixedWidthPkgs) },
		func() error { return audit.CheckFixedWidth(ctx, consRoot, consFixedWidthPkgs) },
		func() error { return audit.CheckModuleIsolation(ctx, root) },
		func() error { return audit.CheckNoPanic(ctx, root, allCorePkgs) },
		func() error { return audit.CheckNoPanic(ctx, consRoot, consAllPkgs) },
		func() error { return audit.CheckNoPanic(ctx, expRoot, expAllPkgs) },
		func() error { return audit.CheckDocs(ctx, root) },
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
		fmt.Fprintf(os.Stderr, "usage: ctaudit <check-bce|objdump|globals|fixedwidth|isolation|nopanic|meta|edgegen|all> <repo-root>\n")
		os.Exit(2)
	}
	if err := runCommand(context.Background(), os.Args[1:]); err != nil {
		fmt.Fprintf(os.Stderr, "ctaudit FAIL: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("ctaudit PASS: %s\n", os.Args[1])
}
