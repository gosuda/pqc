package main

import (
	"context"
	"flag"
	"fmt"
	"os"

	"gosuda.org/pqc/tools/pqctv/verify"
)

func main() {
	if len(os.Args) < 3 || os.Args[1] != "verify" {
		fmt.Fprintf(os.Stderr, "usage: pqctv verify [-require-solvers] [-require-clang] <repo-root>\n")
		os.Exit(2)
	}
	fs := flag.NewFlagSet("verify", flag.ExitOnError)
	reqSolvers := fs.Bool("require-solvers", false, "fail if bitwuzla/z3 are absent from PATH")
	reqClang := fs.Bool("require-clang", false, "fail if clang is absent from PATH")
	if err := fs.Parse(os.Args[2:]); err != nil || fs.NArg() < 1 {
		fmt.Fprintf(os.Stderr, "usage: pqctv verify [-require-solvers] [-require-clang] <repo-root>\n")
		os.Exit(2)
	}
	rep, err := verify.VerifyRepo(context.Background(), fs.Arg(0), verify.VerifyOptions{
		RequireSolvers: *reqSolvers,
		RequireClang:   *reqClang,
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "pqctv FAIL: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("pqctv PASS: verified %d kernels across %d targets (smt-queries=%d solvers=%v c-harness=%s)\n",
		rep.CheckedKernels, rep.CheckedTargets, rep.EmittedQueries, rep.SolversRun, rep.CHarnessIRPath)
}
