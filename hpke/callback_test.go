package hpke

import (
	"context"
	"crypto"
	stdmlkem "crypto/mlkem"
	"errors"
	"runtime"
	"sync"
	"testing"
	"time"

	"gosuda.org/pqc"
)

type callbackSignals struct {
	exportStarted  chan struct{}
	exportFinished chan struct{}
	destroySupport chan destructorObservation
	releaseExport  func()
	releaseDestroy func()
}

type destructorObservation struct {
	support      pqc.OperationSupport
	exportActive bool
}

func newCallbackTestKey(t *testing.T) (PrivateKey, callbackSignals) {
	t.Helper()
	export, destroy := make(chan struct{}), make(chan struct{})
	s := callbackSignals{
		exportStarted: make(chan struct{}), exportFinished: make(chan struct{}), destroySupport: make(chan destructorObservation, 2),
		releaseExport: sync.OnceFunc(func() { close(export) }), releaseDestroy: sync.OnceFunc(func() { close(destroy) }),
	}
	t.Cleanup(s.releaseExport)
	t.Cleanup(s.releaseDestroy)
	var sk PrivateKey
	desc := privateMLKEMDescriptor(0xFF00, pqc.Security{})
	desc.PrivateKeyBytes = func(d crypto.Decapsulator) ([]byte, error) {
		defer close(s.exportFinished)
		close(s.exportStarted)
		<-export
		return d.(*stdmlkem.DecapsulationKey768).Bytes(), nil
	}
	desc.DestroyPrivateKey = func(crypto.Decapsulator) {
		got := destructorObservation{support: sk.Support(pqc.OpExportRaw)}
		select {
		case <-s.exportFinished:
		default:
			got.exportActive = true
		}
		s.destroySupport <- got
		<-destroy
	}
	k, err := NewPrivateKEM(desc)
	if err != nil {
		t.Fatal(err)
	}
	sk, err = k.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	return sk, s
}

func TestPrivateKEMCallbackLifetime(t *testing.T) {
	sk, s := newCallbackTestKey(t)
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	exported, destroyed := make(chan error, 1), make(chan struct{}, 2)
	var group sync.WaitGroup
	group.Go(func() {
		raw, err := sk.Bytes()
		clear(raw)
		exported <- err
	})
	awaitCallback(t, ctx, s.exportStarted)
	destroy := func() { sk.Destroy(); destroyed <- struct{}{} }
	group.Go(destroy)
	group.Go(destroy)
	awaitCallback(t, ctx, destroyedSupport(ctx, sk, &group))
	select {
	case <-s.destroySupport:
		t.Fatal("destructor ran before the private export returned")
	default:
	}
	s.releaseExport()
	if err := awaitCallback(t, ctx, exported); err != nil {
		t.Fatalf("in-flight export: %v", err)
	}
	checkDestructorObservation(t, awaitCallback(t, ctx, s.destroySupport))
	select {
	case <-destroyed:
		t.Fatal("Destroy returned before the destructor finished")
	default:
	}
	s.releaseDestroy()
	awaitCallback(t, ctx, destroyed)
	awaitCallback(t, ctx, destroyed)
	group.Wait()
	select {
	case <-s.destroySupport:
		t.Fatal("destructor ran more than once")
	default:
	}
}

func checkDestructorObservation(t *testing.T, got destructorObservation) {
	t.Helper()
	if got.exportActive {
		t.Fatal("destructor overlapped the active export callback")
	}
	if got.support.Allowed || !errors.Is(got.support.Reason, pqc.ErrKeyDestroyed) {
		t.Fatalf("destructor reentry reported %+v", got.support)
	}
}

func destroyedSupport(ctx context.Context, sk PrivateKey, group *sync.WaitGroup) <-chan struct{} {
	done := make(chan struct{})
	group.Go(func() {
		defer close(done)
		for ctx.Err() == nil && !errors.Is(sk.Support(pqc.OpExportRaw).Reason, pqc.ErrKeyDestroyed) {
			runtime.Gosched()
		}
	})
	return done
}

func awaitCallback[T any](t *testing.T, ctx context.Context, ch <-chan T) T {
	t.Helper()
	select {
	case v := <-ch:
		return v
	case <-ctx.Done():
		t.Fatalf("waiting for HPKE callback: %v", ctx.Err())
		var zero T
		return zero
	}
}

func TestPrivateKEMPanicReleasesLease(t *testing.T) {
	desc := privateMLKEMDescriptor(0xFF00, pqc.Security{})
	want := errors.New("provider panic")
	desc.PrivateKeyBytes = func(crypto.Decapsulator) ([]byte, error) { panic(want) }
	k, err := NewPrivateKEM(desc)
	if err != nil {
		t.Fatal(err)
	}
	sk, err := k.GenerateKey()
	if err != nil {
		t.Fatal(err)
	}
	func() {
		defer func() {
			got := recover()
			err, _ := got.(error)
			if !errors.Is(err, want) {
				t.Errorf("recovered %v, want %v", got, want)
			}
		}()
		_, _ = sk.Bytes()
	}()
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()
	done := make(chan struct{})
	var group sync.WaitGroup
	group.Go(func() { sk.Destroy(); close(done) })
	awaitCallback(t, ctx, done)
	group.Wait()
}
