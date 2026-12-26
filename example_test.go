package pqc_test

import (
	"fmt"

	"gosuda.org/pqc"
)

func ExampleLookupSuiteSpec() {
	spec, ok := pqc.LookupSuiteSpec(pqc.SuiteSealBoxX448MLKEM1024AEGIS256)
	fmt.Println(ok, spec.Name, spec.TagSize)
	// Output:
	// true SealBox-X448-MLKEM1024-AEGIS256-CMT 32
}
