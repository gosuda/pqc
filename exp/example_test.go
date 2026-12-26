package exp_test

import (
	"fmt"

	"gosuda.org/pqc/exp/session"
)

func Example() {
	fmt.Println(session.SuiteXWingAES256GCMCTX().Name())
	// Output:
	// PQSession-XWing-SHAKE256-AES256GCM-CTX
}
