package mceliece

import "testing"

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
	for i, w := range ws.mat {
		if w != 0 {
			t.Fatalf("ws.mat[%d] = %#x after GenerateKeyWithWorkspace", i, w)
		}
	}
	for i, b := range ws.prgBuf {
		if b != 0 {
			t.Fatalf("ws.prgBuf[%d] = %#x after GenerateKeyWithWorkspace", i, b)
		}
	}
	ws.Destroy()
	if !ws.closed {
		t.Fatal("ws.closed = false after Destroy")
	}

	sk.Destroy()
	for i, b := range sk.seed {
		if b != 0 {
			t.Fatalf("sk.seed[%d] = %#x after Destroy", i, b)
		}
	}
	for i, v := range sk.g {
		if v != 0 {
			t.Fatalf("sk.g[%d] = %#x after Destroy", i, v)
		}
	}
	for i, b := range sk.cbits {
		if b != 0 {
			t.Fatalf("sk.cbits[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sk.s {
		if b != 0 {
			t.Fatalf("sk.s[%d] = %#x after Destroy", i, b)
		}
	}
	for i, b := range sk.raw {
		if b != 0 {
			t.Fatalf("sk.raw[%d] = %#x after Destroy", i, b)
		}
	}
	if !sk.destroyed {
		t.Fatal("sk.destroyed = false after Destroy")
	}
}
