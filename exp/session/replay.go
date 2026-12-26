package session

// replayWindow implements a constant-memory 128-message sliding anti-replay window.
// Callers MUST invoke check before AEAD Open and mark ONLY after AEAD Open succeeds.
type replayWindow struct {
	size        uint64
	initialized bool
	highest     uint64
	bitmapLo    uint64 // offsets 0..63 below highest
	bitmapHi    uint64 // offsets 64..127 below highest
}

func newReplayWindow(size uint64) replayWindow {
	if size == 0 || size > MaxReplayWindow {
		size = DefaultReplayWindow
	}
	return replayWindow{size: size}
}

func (w *replayWindow) reset() {
	w.initialized = false
	w.highest = 0
	w.bitmapLo = 0
	w.bitmapHi = 0
}

// check returns true iff counter has not been seen and falls inside [highest-size+1, infinity).
func (w *replayWindow) check(counter uint64) bool {
	if !w.initialized {
		return true
	}
	if counter > w.highest {
		return true
	}
	diff := w.highest - counter
	if diff >= w.size {
		return false
	}
	if diff < 64 {
		return (w.bitmapLo>>diff)&1 == 0
	}
	return (w.bitmapHi>>(diff-64))&1 == 0
}

// mark records counter as seen after AEAD authentication has succeeded.
func (w *replayWindow) mark(counter uint64) {
	if !w.initialized {
		w.initialized = true
		w.highest = counter
		w.bitmapLo = 1
		w.bitmapHi = 0
		return
	}
	if counter > w.highest {
		shift := counter - w.highest
		w.shiftLeft(shift)
		w.highest = counter
		w.bitmapLo |= 1
		return
	}
	diff := w.highest - counter
	if diff >= w.size {
		return
	}
	if diff < 64 {
		w.bitmapLo |= uint64(1) << diff
		return
	}
	w.bitmapHi |= uint64(1) << (diff - 64)
}

func (w *replayWindow) shiftLeft(shift uint64) {
	if shift >= MaxReplayWindow {
		w.bitmapLo = 0
		w.bitmapHi = 0
		return
	}
	if shift >= 64 {
		w.bitmapHi = w.bitmapLo << (shift - 64)
		w.bitmapLo = 0
		return
	}
	w.bitmapHi = (w.bitmapHi << shift) | (w.bitmapLo >> (64 - shift))
	w.bitmapLo <<= shift
}
