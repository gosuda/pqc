// Compiled only by check_snapshot.py. No observer is part of the library.
package secretbox

import (
	"bytes"
	"errors"
	"sync"
	"sync/atomic"
	"testing"

	"gosuda.org/pqc"
)

type scheduledKey interface {
	ExportRaw() ([]byte, error)
	ExportBinary() ([]byte, error)
	AppendSeal([]byte, []byte, []byte) ([]byte, error)
	Open([]byte, []byte) ([]byte, error)
	Destroy()
}

func TestScheduledSnapshots(t *testing.T) {
	for _, stage := range []string{"partial", "ready"} {
		t.Run(stage, func(t *testing.T) {
			raw := bytes.Repeat([]byte{0xd3}, KeySize)
			defer clear(raw)
			makeKey := func() *Key {
				k, err := Default().ImportKey(raw)
				if err != nil {
					t.Fatal(err)
				}
				return k
			}
			makeDet := func() *DeterministicKey {
				k, err := ImportDeterministicKey(raw)
				if err != nil {
					t.Fatal(err)
				}
				return k
			}
			for _, op := range []string{"seal", "raw", "binary"} {
				runSnapshot(t, stage, op, makeKey(), makeKey())
				runSnapshot(t, stage, op, makeDet(), makeDet())
			}
		})
	}
}

func runSnapshot(t *testing.T, stage, op string, k, control scheduledKey) {
	t.Helper()
	defer control.Destroy()
	defer k.Destroy()
	original := snapshotEvent
	defer func() { snapshotEvent = original }()
	reached, resume := make(chan struct{}), make(chan struct{})
	var revocations atomic.Int32
	snapshotEvent = func(_ *keyLifetime, at string) {
		if at == "revoked" {
			revocations.Add(1)
		}
		if at == stage {
			close(reached)
			<-resume
		}
	}
	msg := []byte("before")
	dst := bytes.Repeat([]byte{0x39}, 256)
	before := bytes.Clone(dst)
	var packet []byte
	var err error
	var operation sync.WaitGroup
	operation.Go(func() {
		switch op {
		case "seal":
			packet, err = k.AppendSeal(dst[:1], msg, nil)
		case "raw":
			packet, err = k.ExportRaw()
		case "binary":
			packet, err = k.ExportBinary()
		}
	})
	<-reached
	var destroyers sync.WaitGroup
	destroyers.Go(k.Destroy)
	destroyers.Go(k.Destroy)
	destroyers.Wait()
	close(resume)
	operation.Wait()
	snapshotEvent = original
	if revocations.Load() != 1 {
		t.Fatalf("revoked %d times", revocations.Load())
	}
	if stage == "partial" {
		if !errors.Is(err, pqc.ErrKeyDestroyed) || packet != nil || !bytes.Equal(dst, before) {
			t.Fatalf("partial snapshot published output: %v", err)
		}
		return
	}
	if op != "seal" {
		defer clear(packet)
		want, controlErr := control.ExportRaw()
		if op == "binary" {
			clear(want)
			want, controlErr = control.ExportBinary()
		}
		defer clear(want)
		if err != nil || controlErr != nil || !bytes.Equal(want, packet) {
			t.Fatalf("%s after completed snapshot: %v, %v", op, err, controlErr)
		}
		return
	}
	if err != nil || len(packet) < 2 || packet[0] != before[0] {
		t.Fatalf("lost complete snapshot: %v", err)
	}
	plain, err := control.Open(packet[1:], nil)
	if err != nil || !bytes.Equal(plain, msg) {
		t.Fatalf("wrong key after destruction: %v", err)
	}
}
