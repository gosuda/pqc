package cascade

const (
	// DefaultReplayWindow is the 128-packet sliding anti-replay window size.
	DefaultReplayWindow = 128
	// MaxReplayWindow is the maximum supported sliding anti-replay window size.
	MaxReplayWindow = 128
)

// replayWindow implements a constant-memory 128-packet sliding anti-replay window.
// Callers MUST invoke check before AEAD Open and mark ONLY after AEAD Open succeeds.
type replayWindow struct {
	size        uint64
	initialized bool
	highest     uint64
	bitmap      [2]uint64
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
	w.bitmap[0] = 0
	w.bitmap[1] = 0
}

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
		return (w.bitmap[0]>>diff)&1 == 0
	}
	return (w.bitmap[1]>>(diff-64))&1 == 0
}

func (w *replayWindow) mark(counter uint64) {
	if !w.initialized {
		w.initialized = true
		w.highest = counter
		w.bitmap[0] = 1
		w.bitmap[1] = 0
		return
	}
	if counter > w.highest {
		w.shiftLeft(counter - w.highest)
		w.highest = counter
		w.bitmap[0] |= 1
		return
	}
	diff := w.highest - counter
	if diff >= w.size {
		return
	}
	if diff < 64 {
		w.bitmap[0] |= uint64(1) << diff
		return
	}
	w.bitmap[1] |= uint64(1) << (diff - 64)
}

func (w *replayWindow) shiftLeft(shift uint64) {
	if shift >= MaxReplayWindow {
		w.bitmap[0] = 0
		w.bitmap[1] = 0
		return
	}
	if shift >= 64 {
		w.bitmap[1] = w.bitmap[0] << (shift - 64)
		w.bitmap[0] = 0
		return
	}
	w.bitmap[1] = (w.bitmap[1] << shift) | (w.bitmap[0] >> (64 - shift))
	w.bitmap[0] <<= shift
}
