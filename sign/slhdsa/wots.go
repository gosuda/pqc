package slhdsa

import "gosuda.org/pqc/internal/subtleext"

type chainSpan struct {
	start uint32
	steps uint32
}

func (c *slhCtx) wotsChain(dst, x []byte, span chainSpan, a *adrs) {
	n := c.spec.n
	if n <= 0 || n > maxN || len(dst) < n || len(x) < n || !wotsChainSpanValid(int(span.start), int(span.steps)) {
		return
	}
	copy(dst[:n], x[:n])
	for j := span.start; j < span.start+span.steps; j++ {
		a.setHash(j)
		c.hashF(dst[:n], dst[:n], a)
	}
}

func wotsMsgDigits(out *[maxWotsLen]uint32, msg []byte, n int) bool {
	return wotsMsgDigitsVerified(out, msg, n)
}

func (c *slhCtx) wotsPKGen(dst []byte, baseAdrs *adrs) {
	if c.spec.isSHAKE {
		c.wotsPKGen4x(dst, baseAdrs)
		return
	}
	n, wLen := c.spec.n, c.spec.wotsLen()
	if n <= 0 || n > maxN || wLen <= 0 || wLen > maxWotsLen || len(dst) < n {
		return
	}
	skAdrs := *baseAdrs
	skAdrs.setTypeAndClear(adrsWOTSPRF)
	skAdrs.setKeyPair(getKeyPair(baseAdrs))

	chainAdrs := *baseAdrs
	var tmp [maxWotsLen * maxN]byte
	var skElem [maxN]byte
	for i := range wLen {
		skAdrs.setChain(uint32(i))
		c.prf(skElem[:n], &skAdrs)
		chainAdrs.setChain(uint32(i))
		c.wotsChain(sliceRange(tmp[:], i*n, (i+1)*n), skElem[:n], chainSpan{start: 0, steps: 15}, &chainAdrs)
	}
	subtleext.ClearBytes(skElem[:])
	c.finishWOTSPK(dst[:n], sliceRange(tmp[:], 0, wLen*n), baseAdrs)
}

func (c *slhCtx) finishWOTSPK(dst, pkElems []byte, baseAdrs *adrs) {
	pkAdrs := *baseAdrs
	pkAdrs.setTypeAndClear(adrsWOTSPK)
	pkAdrs.setKeyPair(getKeyPair(baseAdrs))
	c.hashT(dst, pkElems, &pkAdrs)
}

type wots4xState struct {
	cur [4][maxN]byte
	nxt [4][maxN]byte
	out [4][maxN]byte
	skA [4]adrs
	chA [4]adrs
	n   int
}

func (ws *wots4xState) init(baseAdrs *adrs, n int) {
	ws.n = n
	kp := getKeyPair(baseAdrs)
	for lane := range 4 {
		ws.skA[lane] = *baseAdrs
		ws.skA[lane].setTypeAndClear(adrsWOTSPRF)
		ws.skA[lane].setKeyPair(kp)
		ws.chA[lane] = *baseAdrs
	}
}

func (ws *wots4xState) clear() {
	clearBuf4(&ws.cur)
	clearBuf4(&ws.nxt)
	clearBuf4(&ws.out)
}

func (ws *wots4xState) setChains(base, wLen int) {
	for lane := range 4 {
		idx := max(0, min(base+lane, wLen-1))
		ws.skA[lane].setChain(uint32(idx)) //nolint:gosec // idx in [0, 66]
		ws.chA[lane].setChain(uint32(idx)) //nolint:gosec // idx in [0, 66]
	}
}

func (ws *wots4xState) writeLanes(dst []byte, src *[4][maxN]byte, base, wLen int) {
	n := ws.n
	if n <= 0 || n > maxN {
		return
	}
	for lane := range 4 {
		pos := base + lane
		if pos < wLen {
			copy(sliceRange(dst, pos*n, (pos+1)*n), src[lane][:n])
		}
	}
}

func (ws *wots4xState) runFixed15(c *slhCtx) {
	n := ws.n
	if n <= 0 || n > maxN {
		return
	}
	skPtrs := [4]*adrs{&ws.skA[0], &ws.skA[1], &ws.skA[2], &ws.skA[3]}
	chPtrs := [4]*adrs{&ws.chA[0], &ws.chA[1], &ws.chA[2], &ws.chA[3]}
	curS := [4][]byte{ws.cur[0][:n], ws.cur[1][:n], ws.cur[2][:n], ws.cur[3][:n]}
	nxtS := [4][]byte{ws.nxt[0][:n], ws.nxt[1][:n], ws.nxt[2][:n], ws.nxt[3][:n]}
	c.prf4x(curS, skPtrs)
	for step := range uint32(15) {
		for lane := range 4 {
			ws.chA[lane].setHash(step)
		}
		c.hashF4x(nxtS, curS, chPtrs)
		ws.cur = ws.nxt
	}
}

func (ws *wots4xState) runVar(c *slhCtx, va wots4xVarArgs) {
	n := ws.n
	if n <= 0 || n > maxN {
		return
	}
	chPtrs := [4]*adrs{&ws.chA[0], &ws.chA[1], &ws.chA[2], &ws.chA[3]}
	curS := [4][]byte{ws.cur[0][:n], ws.cur[1][:n], ws.cur[2][:n], ws.cur[3][:n]}
	nxtS := [4][]byte{ws.nxt[0][:n], ws.nxt[1][:n], ws.nxt[2][:n], ws.nxt[3][:n]}
	for lane := range 4 {
		if va.rems[lane] == 0 {
			copy(ws.out[lane][:n], ws.cur[lane][:n])
		}
	}
	for step := range va.maxR {
		for lane := range 4 {
			ws.chA[lane].setHash(va.starts[lane] + step)
		}
		c.hashF4x(nxtS, curS, chPtrs)
		ws.cur = ws.nxt
		for lane := range 4 {
			if step+1 == va.rems[lane] {
				copy(ws.out[lane][:n], ws.cur[lane][:n])
			}
		}
	}
}

func clearBuf4(b *[4][maxN]byte) {
	for lane := range 4 {
		subtleext.ClearBytes(b[lane][:])
	}
}

func (c *slhCtx) wotsPKGen4x(dst []byte, baseAdrs *adrs) {
	n, wLen := c.spec.n, c.spec.wotsLen()
	if n <= 0 || n > maxN || wLen <= 0 || wLen > maxWotsLen || len(dst) < n {
		return
	}
	var tmp [maxWotsLen * maxN]byte
	var ws wots4xState
	ws.init(baseAdrs, n)
	for i := 0; i < wLen; i += 4 {
		ws.setChains(i, wLen)
		ws.runFixed15(c)
		ws.writeLanes(tmp[:], &ws.cur, i, wLen)
	}
	ws.clear()
	c.finishWOTSPK(dst[:n], sliceRange(tmp[:], 0, wLen*n), baseAdrs)
}

func (c *slhCtx) wotsSign(sigOut, msg []byte, baseAdrs *adrs) {
	if c.spec.isSHAKE {
		c.wotsSign4x(sigOut, msg, baseAdrs)
		return
	}
	n, wLen := c.spec.n, c.spec.wotsLen()
	if n <= 0 || n > maxN || wLen <= 0 || wLen > maxWotsLen || len(sigOut) < wLen*n {
		return
	}
	var digits [maxWotsLen]uint32
	if !wotsMsgDigits(&digits, msg, n) {
		return
	}

	skAdrs := *baseAdrs
	skAdrs.setTypeAndClear(adrsWOTSPRF)
	skAdrs.setKeyPair(getKeyPair(baseAdrs))

	chainAdrs := *baseAdrs
	var skElem [maxN]byte
	for i := range wLen {
		skAdrs.setChain(uint32(i))
		c.prf(skElem[:n], &skAdrs)
		chainAdrs.setChain(uint32(i))
		c.wotsChain(sliceRange(sigOut, i*n, (i+1)*n), skElem[:n], chainSpan{start: 0, steps: digits[i]}, &chainAdrs)
	}
	subtleext.ClearBytes(skElem[:])
}

type wots4xVarArgs struct {
	starts [4]uint32
	rems   [4]uint32
	maxR   uint32
}

func loadWOTSSignSteps(digits *[maxWotsLen]uint32, base, wLen int) (steps [4]uint32, maxS uint32) {
	for lane := range 4 {
		idx := min(base+lane, wLen-1)
		if idx >= 0 && idx < maxWotsLen {
			steps[lane] = digits[idx]
			maxS = max(maxS, steps[lane])
		}
	}
	return steps, maxS
}

func (c *slhCtx) wotsSign4x(sigOut, msg []byte, baseAdrs *adrs) {
	n, wLen := c.spec.n, c.spec.wotsLen()
	if n <= 0 || n > maxN || wLen <= 0 || wLen > maxWotsLen || len(sigOut) < wLen*n {
		return
	}
	var digits [maxWotsLen]uint32
	if !wotsMsgDigits(&digits, msg, n) {
		return
	}

	var ws wots4xState
	ws.init(baseAdrs, n)
	skPtrs := [4]*adrs{&ws.skA[0], &ws.skA[1], &ws.skA[2], &ws.skA[3]}
	curS := [4][]byte{ws.cur[0][:n], ws.cur[1][:n], ws.cur[2][:n], ws.cur[3][:n]}

	for i := 0; i < wLen; i += 4 {
		ws.setChains(i, wLen)
		steps, maxS := loadWOTSSignSteps(&digits, i, wLen)
		c.prf4x(curS, skPtrs)
		ws.runVar(c, wots4xVarArgs{rems: steps, maxR: maxS})
		ws.writeLanes(sigOut, &ws.out, i, wLen)
	}
	ws.clear()
}

func (c *slhCtx) wotsPKFromSig(dst, sig, msg []byte, baseAdrs *adrs) {
	if c.spec.isSHAKE {
		c.wotsPKFromSig4x(dst, sig, msg, baseAdrs)
		return
	}
	n, wLen := c.spec.n, c.spec.wotsLen()
	if n <= 0 || n > maxN || wLen <= 0 || wLen > maxWotsLen || len(dst) < n || len(sig) < wLen*n {
		return
	}
	var digits [maxWotsLen]uint32
	if !wotsMsgDigits(&digits, msg, n) {
		return
	}

	var tmp [maxWotsLen * maxN]byte
	c.wotsVerifyChains(tmp[:], sig, &digits, baseAdrs)
	c.finishWOTSPK(dst[:n], sliceRange(tmp[:], 0, wLen*n), baseAdrs)
}

func (c *slhCtx) wotsVerifyChains(tmp, sig []byte, digits *[maxWotsLen]uint32, baseAdrs *adrs) {
	n, wLen := c.spec.n, c.spec.wotsLen()
	if wLen <= 0 || wLen > maxWotsLen {
		return
	}
	chainAdrs := *baseAdrs
	for i := range wLen {
		start, steps, ok := wotsVerifyChainSpan(int(digits[i]))
		if !ok {
			return
		}
		chainAdrs.setChain(uint32(i))
		c.wotsChain(sliceRange(tmp, i*n, (i+1)*n), sliceRange(sig, i*n, (i+1)*n), chainSpan{start: start, steps: steps}, &chainAdrs)
	}
}

func (ws *wots4xState) loadVerifyBatch(digits *[maxWotsLen]uint32, sig []byte, base, wLen int) wots4xVarArgs {
	var va wots4xVarArgs
	n := ws.n
	if n <= 0 || n > maxN {
		return va
	}
	for lane := range 4 {
		idx := min(base+lane, wLen-1)
		if idx < 0 || idx >= maxWotsLen {
			continue
		}
		start, steps, ok := wotsVerifyChainSpan(int(digits[idx]))
		if !ok {
			continue
		}
		ws.chA[lane].setChain(uint32(idx))
		va.starts[lane] = start
		va.rems[lane] = steps
		va.maxR = max(va.maxR, va.rems[lane])
		copy(ws.cur[lane][:n], sliceRange(sig, idx*n, (idx+1)*n))
	}
	return va
}

func (c *slhCtx) wotsPKFromSig4x(dst, sig, msg []byte, baseAdrs *adrs) {
	n, wLen := c.spec.n, c.spec.wotsLen()
	if n <= 0 || n > maxN || wLen <= 0 || wLen > maxWotsLen || len(dst) < n || len(sig) < wLen*n {
		return
	}
	var digits [maxWotsLen]uint32
	if !wotsMsgDigits(&digits, msg, n) {
		return
	}

	var tmp [maxWotsLen * maxN]byte
	var ws wots4xState
	ws.init(baseAdrs, n)
	for i := 0; i < wLen; i += 4 {
		va := ws.loadVerifyBatch(&digits, sig, i, wLen)
		ws.runVar(c, va)
		ws.writeLanes(tmp[:], &ws.out, i, wLen)
	}
	c.finishWOTSPK(dst[:n], sliceRange(tmp[:], 0, wLen*n), baseAdrs)
}
