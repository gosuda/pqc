package exp_test

import (
	"fmt"

	"gosuda.org/pqc/exp/cascade"
)

func Example() {
	fmt.Println(cascade.SuiteX448MLKEM1024AEGIS256().Name())
	// Output:
	// CascadePQS-X448-MLKEM1024-AEGIS256-CMT
}
