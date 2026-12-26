package session_test

import (
	"fmt"

	"gosuda.org/pqc/exp/session"
)

func ExampleNewHandshake() {
	suite := session.SuiteXWingAES256GCMCTX()
	initKey, err := session.GenerateStaticKey(suite)
	if err != nil {
		panic(err)
	}
	defer initKey.Destroy()
	respKey, err := session.GenerateStaticKey(suite)
	if err != nil {
		panic(err)
	}
	defer respKey.Destroy()

	ihs, err := session.NewHandshake(session.HandshakeConfig{
		Suite: suite, Pattern: session.PatternPQIK, Initiator: true,
		LocalStatic: initKey, RemoteStatic: respKey.PublicKey(),
	})
	if err != nil {
		panic(err)
	}
	defer ihs.Destroy()
	rhs, err := session.NewHandshake(session.HandshakeConfig{
		Suite: suite, Pattern: session.PatternPQIK, Initiator: false,
		LocalStatic: respKey,
	})
	if err != nil {
		panic(err)
	}
	defer rhs.Destroy()

	f1, _ := ihs.WriteMessage(nil)
	_, _ = rhs.ReadMessage(f1)
	f2, _ := rhs.WriteMessage(nil)
	_, _ = ihs.ReadMessage(f2)

	iSess, _ := ihs.Finish()
	defer iSess.Destroy()
	rSess, _ := rhs.Finish()
	defer rSess.Destroy()

	ct, _ := iSess.Seal([]byte("pqnoise message"), nil)
	pt, _ := rSess.Open(ct, nil)
	fmt.Printf("%s\n", pt)
	// Output:
	// pqnoise message
}
