package boxaead

import (
	"bytes"
	"errors"
	"testing"

	"gosuda.org/pqc"
)

func TestReaderCompletion(t *testing.T) {
	cfg := StreamConfig{AEADID: pqc.AEADAEGIS256CMT, StreamKey: make([]byte, 32), MaxFramePayload: 1024, StreamHeader: makeStreamHeader(pqc.ModeStream, pqc.SuiteSecretBoxAEGIS256CMT, 1024)}
	var wire bytes.Buffer
	w := NewChunkWriter(&wire, mustInitStreamState(t, cfg), 1024)
	if _, err := w.Write([]byte("payload")); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	data := wire.Bytes()
	for _, tc := range []struct {
		name  string
		input []byte
		want  error
	}{
		{"valid", data, nil},
		{"truncated", data[:len(data)-1], pqc.ErrTruncatedStream},
		{"trailing", append(bytes.Clone(data), 1), pqc.ErrTrailingData},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := bytes.NewReader(tc.input)
			checkEarlyClose(t, cfg, src)
			r := NewChunkReader(src, mustInitStreamState(t, cfg))
			if err := r.VerifyEnd(); !errors.Is(err, tc.want) {
				t.Fatal(err)
			}
			if r.Complete() != (tc.want == nil) {
				t.Fatal("incorrect completion state")
			}
			for range 2 {
				if err := r.Close(); !errors.Is(err, tc.want) {
					t.Fatalf("close: %v", err)
				}
				if err := r.Abort(); err != nil {
					t.Fatal(err)
				}
			}
		})
	}
	r := NewChunkReader(bytes.NewReader(data), mustInitStreamState(t, cfg))
	var p [1]byte
	if n, err := r.Read(p[:]); err != nil || n != 1 || p[0] != 'p' || !r.Complete() {
		t.Fatalf("pending final frame: %d %v", n, err)
	}
	if err := r.Close(); err != nil {
		t.Fatal(err)
	}
}

func checkEarlyClose(t *testing.T, cfg StreamConfig, src *bytes.Reader) {
	t.Helper()
	n := src.Len()
	r := NewChunkReader(src, mustInitStreamState(t, cfg))
	if r.Complete() || !errors.Is(r.Close(), pqc.ErrStreamIncomplete) || src.Len() != n {
		t.Fatal("early Close consumed input or authenticated")
	}
	if err := r.Abort(); err != nil || !errors.Is(r.Close(), pqc.ErrStreamIncomplete) {
		t.Fatal("abort changed result")
	}
}
