package mceliece

import "testing"

func assertMCZeroBytes(t *testing.T, name string, b []byte) {
	t.Helper()
	for i, v := range b {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after zeroize", name, i, v)
		}
	}
}

func assertMCZeroU16(t *testing.T, name string, s []uint16) {
	t.Helper()
	for i, v := range s {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after zeroize", name, i, v)
		}
	}
}

func assertMCZeroU64(t *testing.T, name string, s []uint64) {
	t.Helper()
	for i, v := range s {
		if v != 0 {
			t.Fatalf("%s[%d] = %#x after zeroize", name, i, v)
		}
	}
}

func TestDestroyZeroesAllSecretFields(t *testing.T) {
	ws, err := NewWorkspace(McEliece348864f())
	if err != nil {
		t.Fatalf("NewWorkspace: %v", err)
	}
	sk, err := GenerateKeyWithWorkspace(ws)
	if err != nil {
		t.Fatalf("GenerateKeyWithWorkspace: %v", err)
	}
	// Verify post-call workspace wipe already cleared scratch buffers.
	ws.mu.Lock()
	assertMCZeroU64(t, "ws.mat", ws.mat)
	assertMCZeroBytes(t, "ws.prgBuf", ws.prgBuf)
	ws.mu.Unlock()

	ws.Destroy()
	ws.mu.Lock()
	wsClosed := ws.closed
	ws.mu.Unlock()
	if !wsClosed {
		t.Fatal("ws.closed = false after Destroy")
	}

	sk.Destroy()
	sk.mu.RLock()
	defer sk.mu.RUnlock()
	assertMCZeroBytes(t, "sk.seed", sk.seed[:])
	assertMCZeroU16(t, "sk.g", sk.g[:])
	assertMCZeroBytes(t, "sk.cbits", sk.cbits)
	assertMCZeroBytes(t, "sk.s", sk.s[:])
	assertMCZeroBytes(t, "sk.raw", sk.raw)
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
