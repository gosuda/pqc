package pqc_test

import (
	"fmt"

	"gosuda.org/pqc"
)

func ExampleLookupSuiteSpec() {
	spec, ok := pqc.LookupSuiteSpec(pqc.SuiteSealBoxXWingAEGIS256)
	fmt.Println(ok, spec.Name, spec.TagSize)
	// Output:
	// true SealBox-XWing-SHAKE256-AEGIS256-CMT 32
}
