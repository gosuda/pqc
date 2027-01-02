package cascade

import (
	"crypto/aes"
	"crypto/cipher"
	"encoding/binary"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/subtleext"
)

type sendState struct {
	core       pqsSessionCoreState
	epoch      uint32
	seq        uint64
	curSeg     uint64
	chain      [64]byte
	seg        segCipher
	hpKey      [32]byte
	hpBlock    cipher.Block
	streamCore pqsStreamCoreState
	failed     bool
}

type sendEpochInit struct {
	suite      Suite
	epoch      uint32
	chain0     *[64]byte
	hpKey      *[32]byte
	headerMask bool
}

func (st *sendState) initEpoch(in sendEpochInit) error {
	if st.failed || st.core.Failed {
		return pqc.ErrKeyDestroyed
	}
	segKey, baseIV, nextChain, err := deriveSegmentMaterial(in.chain0, 0, in.suite.ivLen())
	if err != nil {
		return err
	}
	defer subtleext.Clear32(&segKey)
	defer subtleext.Clear32(&baseIV)
	defer subtleext.ClearBytes(nextChain[:])

	var blk cipher.Block
	if in.headerMask {
		blk, err = aes.NewCipher(in.hpKey[:])
		if err != nil {
			return err
		}
	}
	if err := st.seg.init(in.suite, &segKey, &baseIV); err != nil {
		return err
	}
	st.epoch = in.epoch
	st.seq = 0
	st.core.SendEpoch = in.epoch
	st.core.SendSeq = 0
	st.curSeg = 0
	st.chain = nextChain
	st.hpKey = *in.hpKey
	st.hpBlock = blk
	return nil
}

func (st *sendState) ensureSegment(s Suite, targetSeg uint64) error {
	for st.curSeg < targetSeg {
		nextIdx := st.curSeg + 1
		segKey, baseIV, nextChain, err := deriveSegmentMaterial(&st.chain, nextIdx, s.ivLen())
		if err != nil {
			return err
		}
		err = st.seg.init(s, &segKey, &baseIV)
		subtleext.Clear32(&segKey)
		subtleext.Clear32(&baseIV)
		if err != nil {
			subtleext.ClearBytes(nextChain[:])
			return err
		}
		subtleext.ClearBytes(st.chain[:])
		st.chain = nextChain
		subtleext.ClearBytes(nextChain[:])
		st.curSeg = nextIdx
	}
	return nil
}

func (st *sendState) isStreamFailed() bool {
	return st.failed || st.core.Failed || st.streamCore.Failed
}

//go:noinline
func (st *sendState) destroy() {
	if st == nil {
		return
	}
	st.seg.clear()
	subtleext.ClearBytes(st.chain[:])
	subtleext.Clear32(&st.hpKey)
	st.hpBlock = nil
	st.failed = true
	st.core.Failed = true
	st.streamCore.Failed = true
}

type epochSlot struct {
	core          pqsEpochRecvState
	replay        replayWindow
	chain         [64]byte
	curSeg        segCipher
	prevSeg       segCipher
	nextSegCached bool
	nextSegCipher segCipher
	nextSegChain  [64]byte
	hpKey         [32]byte
	hpBlock       cipher.Block
}

type epochSlotInit struct {
	suite      Suite
	epoch      uint32
	chain0     *[64]byte
	hpKey      *[32]byte
	headerMask bool
	replayWin  uint64
}

func (sl *epochSlot) init(in epochSlotInit) error {
	sl.destroy()
	segKey, baseIV, nextChain, err := deriveSegmentMaterial(in.chain0, 0, in.suite.ivLen())
	if err != nil {
		return err
	}
	defer subtleext.Clear32(&segKey)
	defer subtleext.Clear32(&baseIV)
	defer subtleext.ClearBytes(nextChain[:])

	var blk cipher.Block
	if in.headerMask {
		blk, err = aes.NewCipher(in.hpKey[:])
		if err != nil {
			return err
		}
	}
	if err := sl.curSeg.init(in.suite, &segKey, &baseIV); err != nil {
		return err
	}
	sl.core = pqsEpochRecvState{Active: true, Epoch: in.epoch, CurSeg: 0}
	sl.replay = newReplayWindow(in.replayWin)
	sl.chain = nextChain
	sl.hpKey = *in.hpKey
	sl.hpBlock = blk
	return nil
}

//go:noinline
func (sl *epochSlot) destroy() {
	if sl == nil {
		return
	}
	sl.curSeg.clear()
	sl.prevSeg.clear()
	sl.nextSegCipher.clear()
	subtleext.ClearBytes(sl.chain[:])
	subtleext.ClearBytes(sl.nextSegChain[:])
	subtleext.Clear32(&sl.hpKey)
	sl.hpBlock = nil
	sl.nextSegCached = false
	sl.replay.reset()
	sl.core = pqsEpochRecvState{}
}

func (sl *epochSlot) advanceStreamSeg(s Suite, nextSeg uint64) error {
	segKey, baseIV, nextChain, err := deriveSegmentMaterial(&sl.chain, nextSeg, s.ivLen())
	if err != nil {
		return err
	}
	err = sl.curSeg.init(s, &segKey, &baseIV)
	subtleext.Clear32(&segKey)
	subtleext.Clear32(&baseIV)
	if err != nil {
		subtleext.ClearBytes(nextChain[:])
		return err
	}
	subtleext.ClearBytes(sl.chain[:])
	sl.chain = nextChain
	subtleext.ClearBytes(nextChain[:])
	sl.core.CurSeg = nextSeg
	return nil
}

func (sl *epochSlot) candidateCipher(s Suite, pktSeg uint64) (*segCipher, bool) {
	if pktSeg == sl.core.CurSeg {
		return &sl.curSeg, true
	}
	if sl.core.HasPrevSeg && sl.core.CurSeg > 0 && pktSeg == sl.core.CurSeg-1 {
		return &sl.prevSeg, true
	}
	if sl.core.CurSeg < maxSegCore && pktSeg == sl.core.CurSeg+1 {
		return sl.ensureNextSegCache(s, pktSeg)
	}
	return nil, false
}

func (sl *epochSlot) ensureNextSegCache(s Suite, pktSeg uint64) (*segCipher, bool) {
	if sl.nextSegCached {
		return &sl.nextSegCipher, true
	}
	segKey, baseIV, nextChain, err := deriveSegmentMaterial(&sl.chain, pktSeg, s.ivLen())
	if err != nil {
		return nil, false
	}
	err = sl.nextSegCipher.init(s, &segKey, &baseIV)
	subtleext.Clear32(&segKey)
	subtleext.Clear32(&baseIV)
	if err != nil {
		subtleext.ClearBytes(nextChain[:])
		return nil, false
	}
	sl.nextSegChain = nextChain
	subtleext.ClearBytes(nextChain[:])
	sl.nextSegCached = true
	return &sl.nextSegCipher, true
}

func (sl *epochSlot) unmaskHeader(wireHdr, sample []byte, masked bool) [datagramHeaderSize]byte {
	var plain [datagramHeaderSize]byte
	copy(plain[:], wireHdr)
	if !masked || sl.hpBlock == nil {
		return plain
	}
	var mask [datagramHeaderSize]byte
	var zero [datagramHeaderSize]byte
	cipher.NewCTR(sl.hpBlock, sample).XORKeyStream(mask[:], zero[:])
	for i := range datagramHeaderSize {
		plain[i] ^= mask[i]
	}
	subtleext.ClearBytes(mask[:])
	return plain
}

func (sl *epochSlot) tryOpenPacket(s Suite, packet, userAAD []byte, headerMask bool) (pt []byte, pktSeq uint64, ok bool) {
	if !sl.core.Active {
		return nil, 0, false
	}
	ctAndTag := packet[datagramHeaderSize:]
	sample := ctAndTag[len(ctAndTag)-16:]
	plainHdr := sl.unmaskHeader(packet[:datagramHeaderSize], sample, headerMask)
	if plainHdr[0]&0x3F != 0 {
		return nil, 0, false
	}
	if (plainHdr[0] >> 6) != uint8(sl.core.Epoch&0x03) {
		return nil, 0, false
	}
	pktSeq = binary.BigEndian.Uint64(plainHdr[1:datagramHeaderSize])
	pktSeg := pktSeq / segSizeCore
	if !isValidCandidateSegCore(sl.core, pktSeg) || !sl.replay.check(pktSeq) {
		return nil, 0, false
	}
	cand, candOK := sl.candidateCipher(s, pktSeg)
	if !candOK {
		return nil, 0, false
	}
	aad := buildDatagramAAD(sl.core.Epoch, &plainHdr, userAAD)
	pt, err := cand.open(nil, ctAndTag, aad, pktSeq%segSizeCore)
	if err != nil {
		return nil, 0, false
	}
	return pt, pktSeq, true
}

func (sl *epochSlot) planAuthenticatedStep(pktSeq, replayWin uint64) pqsEpochOpenStep {
	return stepEpochRecvOpenCore(sl.core, pqsEpochOpenInput{
		PktSeq:       pktSeq,
		ReplayWindow: replayWin,
		AlreadySeen:  false,
		AEADOK:       true,
	})
}

func (sl *epochSlot) applyAuthenticatedStep(step pqsEpochOpenStep, pktSeq uint64) {
	sl.core = step.Next
	sl.replay.mark(pktSeq)
	if step.PromoteNextSeg {
		sl.prevSeg.clear()
		sl.prevSeg = sl.curSeg
		sl.curSeg = sl.nextSegCipher
		sl.nextSegCipher = segCipher{}
		subtleext.ClearBytes(sl.chain[:])
		sl.chain = sl.nextSegChain
		subtleext.ClearBytes(sl.nextSegChain[:])
		sl.nextSegCached = false
	} else if step.WipePrevSeg {
		sl.prevSeg.clear()
	}
}

type recvState struct {
	core               pqsSessionCoreState
	curSlot            epochSlot
	prevSlot           epochSlot
	pendingSlot        epochSlot
	rRoot              [64]byte
	pendingSendActive  bool
	pendingSendEpoch   uint32
	pendingSendChain   [64]byte
	pendingSendHPKey   [32]byte
	outbound           outboundRatchet
	inbound            inboundRatchet
	nextRatchetID      uint32
	ratchetIDExhausted bool
	streamCore         pqsStreamCoreState
}

//go:noinline
func (st *recvState) destroy() {
	if st == nil {
		return
	}
	st.curSlot.destroy()
	st.prevSlot.destroy()
	st.pendingSlot.destroy()
	subtleext.ClearBytes(st.rRoot[:])
	subtleext.ClearBytes(st.pendingSendChain[:])
	subtleext.Clear32(&st.pendingSendHPKey)
	st.pendingSendActive = false
	st.outbound.destroy()
	st.inbound.destroy()
	st.core.Failed = true
	st.streamCore.Failed = true
}
