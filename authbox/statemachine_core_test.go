package authbox

import (
	"encoding/binary"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func TestCloseAuthStreamPreservesFields(t *testing.T) {
	states := []authStreamState{
		initAuthStreamState(false),
		initAuthStreamState(true),
		{ExpectDelegate: false, Delegated: true, FinalSeen: false, Closed: false, ChunkSeq: 5},
		{ExpectDelegate: false, Delegated: true, FinalSeen: true, Closed: false, ChunkSeq: 42},
	}
	for _, st := range states {
		next := closeAuthStream(st)
		if !next.Closed {
			t.Fatalf("closeAuthStream(%+v) did not set Closed", st)
		}
		if next.ExpectDelegate != st.ExpectDelegate ||
			next.Delegated != st.Delegated ||
			next.FinalSeen != st.FinalSeen ||
			next.ChunkSeq != st.ChunkSeq {
			t.Fatalf("closeAuthStream(%+v) altered state fields: %+v", st, next)
		}
	}
}

func TestStreamReaderCloseFailAndResultCore(t *testing.T) {
	sr := &StreamReader{sm: initAuthStreamState(false)}
	sr.mu.Lock()
	res := sr.resultLocked()
	sr.mu.Unlock()
	if !errors.Is(res, pqc.ErrStreamIncomplete) {
		t.Fatalf("resultLocked before FinalSeen = %v, want ErrStreamIncomplete", res)
	}
	if err := sr.Close(); !errors.Is(err, pqc.ErrStreamIncomplete) {
		t.Fatalf("Close before FinalSeen = %v, want ErrStreamIncomplete", err)
	}
	if !sr.sm.Closed {
		t.Fatal("Close did not close authStreamState via closeAuthStream")
	}

	srFail := &StreamReader{sm: initAuthStreamState(true)}
	sentinel := errors.New("boom")
	srFail.mu.Lock()
	srFail.failLocked(sentinel)
	failRes := srFail.resultLocked()
	srFail.mu.Unlock()
	if !srFail.sm.Closed || !errors.Is(failRes, sentinel) {
		t.Fatalf("failLocked state = (closed=%v, res=%v)", srFail.sm.Closed, failRes)
	}

	srFinal := &StreamReader{sm: authStreamState{FinalSeen: true, ChunkSeq: 1}}
	if err := srFinal.Close(); err != nil {
		t.Fatalf("Close after FinalSeen = %v, want nil", err)
	}
	if !srFinal.sm.Closed {
		t.Fatal("Close after FinalSeen did not set sm.Closed")
	}
}

func TestParseDelegatePayloadDecodeU16BE(t *testing.T) {
	const (
		wantAlg = pqc.SigAlgID(0x1234)
		pkLen   = 3
		sigLen  = 4
	)
	raw := make([]byte, 2+4+pkLen+4+sigLen)
	binary.BigEndian.PutUint16(raw[0:2], uint16(wantAlg))
	binary.BigEndian.PutUint32(raw[2:6], pkLen)
	copy(raw[6:9], []byte{1, 2, 3})
	binary.BigEndian.PutUint32(raw[9:13], sigLen)
	copy(raw[13:17], []byte{4, 5, 6, 7})

	pk, sig, ok := parseDelegatePayload(raw, wantAlg, pkLen, sigLen)
	if !ok || len(pk) != pkLen || len(sig) != sigLen {
		t.Fatalf("parseDelegatePayload valid = (%x, %x, %v)", pk, sig, ok)
	}
	if _, _, ok := parseDelegatePayload(raw, wantAlg+1, pkLen, sigLen); ok {
		t.Fatal("parseDelegatePayload accepted mismatched ephAlgID")
	}
	if _, _, ok := parseDelegatePayload(raw[:1], wantAlg, pkLen, sigLen); ok {
		t.Fatal("parseDelegatePayload accepted truncated payload")
	}
}
