package cookie_test

import (
	"net/netip"
	"testing"

	"gosuda.org/pqc/cascade/cookie"
)

func FuzzCookieUnwrap(f *testing.F) {
	guard, err := cookie.NewCookieGuardWithConfig(cookie.Config{ReplayCapacity: 64})
	if err != nil {
		f.Fatalf("NewCookieGuard: %v", err)
	}
	defer guard.Destroy()

	peer := netip.MustParseAddrPort("203.0.113.1:5000")
	f1 := sampleF1(0x42)
	initPkt, _ := cookie.WrapInitial(f1)
	ch, _ := guard.Challenge(peer, f1)
	retryPkt, _ := cookie.WrapRetry(ch, f1)

	f.Add([]byte(nil))
	f.Add([]byte{0x01})
	f.Add([]byte{0x02})
	f.Add([]byte{0x03})
	f.Add(initPkt)
	f.Add(ch)
	f.Add(retryPkt)

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 16384 {
			return
		}
		_, _, _ = guard.Unwrap(peer, data, true)
		_, _, _ = guard.Unwrap(peer, data, false)
		_, _ = cookie.WrapRetry(data, f1)
	})
}
