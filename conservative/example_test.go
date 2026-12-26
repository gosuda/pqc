package conservative_test

import (
	"fmt"

	"gosuda.org/pqc/conservative/suite"
)

func Example() {
	fmt.Println(suite.KEMSNTRUP761HQC192Draft2025X448().Name())
	// Output:
	// sntrup761+HQC-192-Draft2025+X448
}
