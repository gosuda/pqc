package boxaead

import (
	"io"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

// ChunkReader decrypts and authenticates frames from a StreamState with fail-closed cleanup.
type ChunkReader struct {
	mu sync.Mutex
	// +checklocks:mu
	r io.Reader
	// +checklocks:mu
	state *StreamState
	// +checklocks:mu
	pending []byte
	// +checklocks:mu
	eof bool
	// +checklocks:mu
	closed bool
	// +checklocks:mu
	err error
}

// NewChunkReader constructs a ChunkReader over an initialized StreamState.
func NewChunkReader(r io.Reader, state *StreamState) *ChunkReader {
	return &ChunkReader{r: r, state: state}
}

// Read authenticates frames and copies decrypted plaintext into p.
func (cr *ChunkReader) Read(p []byte) (int, error) {
	if cr == nil {
		return 0, pqc.ErrInvalidInput
	}
	cr.mu.Lock()
	defer cr.mu.Unlock()
	if cr.state == nil {
		return 0, pqc.ErrInvalidInput
	}
	if cr.err != nil {
		return 0, cr.err
	}
	if cr.closed {
		return 0, pqc.ErrClosed
	}
	if len(p) == 0 {
		return 0, nil
	}
	return cr.readLocked(p)
}

// +checklocks:cr.mu
func (cr *ChunkReader) readLocked(p []byte) (int, error) {
	if len(cr.pending) == 0 {
		if cr.eof {
			return 0, io.EOF
		}
		if err := cr.fillNextLocked(); err != nil {
			cr.err = err
			cr.state.Destroy()
			return 0, err
		}
	}
	n := copy(p, cr.pending)
	subtleext.ClearBytes(cr.pending[:n])
	cr.pending = cr.pending[n:]
	if len(cr.pending) == 0 && cr.eof {
		cr.pending = nil
		cr.state.Destroy()
		return n, io.EOF
	}
	return n, nil
}

// Complete reports whether the final frame and the input boundary were authenticated.
func (cr *ChunkReader) Complete() bool {
	if cr == nil {
		return false
	}
	cr.mu.Lock()
	defer cr.mu.Unlock()
	return cr.eof
}

// VerifyEnd discards remaining plaintext while authenticating the stream.
func (cr *ChunkReader) VerifyEnd() error {
	if cr == nil {
		return pqc.ErrInvalidInput
	}
	cr.mu.Lock()
	defer cr.mu.Unlock()
	if cr.state == nil {
		return pqc.ErrInvalidInput
	}
	if cr.closed || cr.err != nil {
		return cr.resultLocked()
	}
	for {
		subtleext.ClearBytes(cr.pending)
		cr.pending = nil
		if cr.eof {
			cr.state.Destroy()
			return nil
		}
		if err := cr.fillNextLocked(); err != nil {
			cr.err = err
			cr.state.Destroy()
			return err
		}
	}
}

// +checklocks:cr.mu
func (cr *ChunkReader) resultLocked() error {
	if cr.err != nil {
		return cr.err
	}
	if !cr.eof {
		return pqc.ErrStreamIncomplete
	}
	return nil
}

// Close reports the verification result so far. It does not read from the source.
func (cr *ChunkReader) Close() error {
	if cr == nil {
		return pqc.ErrInvalidInput
	}
	cr.mu.Lock()
	defer cr.mu.Unlock()
	if !cr.closed {
		cr.closed = true
		if cap(cr.pending) > 0 {
			subtleext.ClearBytes(cr.pending[:cap(cr.pending)])
		}
		cr.pending = nil
		if cr.state != nil {
			cr.state.Destroy()
		}
	}
	return cr.resultLocked()
}

// Abort wipes pending plaintext without asking the caller to verify completion.
func (cr *ChunkReader) Abort() error {
	_ = cr.Close()
	return nil
}

// +checklocks:cr.mu
func (cr *ChunkReader) fillNextLocked() error {
	for {
		ft, pt, err := cr.state.ReadFrame(cr.r, false)
		if err != nil {
			return err
		}
		if ft == FrameRekey {
			continue
		}
		cr.pending = pt
		if ft == FrameFinal {
			cr.eof = true
		}
		return nil
	}
}
