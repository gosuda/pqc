package conservative_test

import (
	"fmt"

	"gosuda.org/pqc/conservative/suite"
)

func Example() {
	fmt.Println(suite.SealBoxX448MLKEM1024HQC5().Name())
	// Output:
	// SealBox-X448-MLKEM1024-HQC5-AEGIS256-CMT
}
