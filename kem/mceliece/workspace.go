package mceliece

import (
	"encoding/binary"
	"sync"

	"gosuda.org/pqc"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

// Workspace owns reusable, pointer-free (noscan) scratch buffers for Classic McEliece
// key generation so callers can reuse large matrix buffers with 0 allocs/op and zero global state.
type Workspace struct {
	mu     sync.Mutex
	params Parameters
	// +checklocks:mu
	closed bool
	// +checklocks:mu
	mat []uint64 // mt * rowWordsAligned (pointer-free noscan)
	// +checklocks:mu
	rowTmp []uint64 // rowWordsAligned (for masked GF2XorBlock8)
	// +checklocks:mu
	sortBuf []uint64 // q entries
	// +checklocks:mu
	perm []uint16 // q entries
	// +checklocks:mu
	support []uint16 // q entries
	// +checklocks:mu
	gPoly []uint16 // t + 1
	// +checklocks:mu
	beta []uint16 // t
	// +checklocks:mu
	polyMat []uint16 // (t + 1) * t
	// +checklocks:mu
	invG []uint16 // n entries
	// +checklocks:mu
	prgBuf []byte // n/8 + 4*q + 2*t + 32
	// +checklocks:mu
	benes benesScratch
}

// NewWorkspace allocates a caller-owned reusable keygen workspace for params.
func NewWorkspace(params Parameters) (*Workspace, error) {
	lay, ok := lookupMcElieceParamLayoutCore(params.id)
	if !ok {
		return nil, pqc.ErrInvalidInput
	}
	rowW := int(lay.RowWords)
	q := int(lay.Q)
	t := int(lay.T)
	prgLen := int(lay.PRGLen)
	ws := &Workspace{
		params:  params,
		mat:     make([]uint64, params.mt*rowW),
		rowTmp:  make([]uint64, rowW),
		sortBuf: make([]uint64, q),
		perm:    make([]uint16, q),
		support: make([]uint16, q),
		gPoly:   make([]uint16, t+1),
		beta:    make([]uint16, t),
		polyMat: make([]uint16, (t+1)*t),
		invG:    make([]uint16, params.n),
		prgBuf:  make([]byte, prgLen),
		benes: benesScratch{
			layers: make([]uint8, (2*params.m-1)*(q/2)),
			sortA:  make([]uint64, q),
			inv:    make([]uint16, q),
			step:   make([]uint16, q),
			cmin:   make([]uint16, q),
			nxt:    make([]uint16, q),
			mStack: make([]uint16, 2*q),
		},
	}
	return ws, nil
}

// Parameters returns the parameter set bound to ws.
func (ws *Workspace) Parameters() Parameters {
	if ws == nil {
		return Parameters{}
	}
	return ws.params
}

// +checklocks:ws.mu
func (ws *Workspace) clearScratchLocked() {
	if ws == nil {
		return
	}
	subtleext.ClearU64(ws.mat)
	subtleext.ClearU64(ws.rowTmp)
	subtleext.ClearU64(ws.sortBuf)
	subtleext.ClearU16(ws.perm)
	subtleext.ClearU16(ws.support)
	subtleext.ClearU16(ws.gPoly)
	subtleext.ClearU16(ws.beta)
	subtleext.ClearU16(ws.polyMat)
	subtleext.ClearU16(ws.invG)
	subtleext.ClearBytes(ws.prgBuf)
	subtleext.ClearBytes(ws.benes.layers)
	subtleext.ClearU64(ws.benes.sortA)
	subtleext.ClearU16(ws.benes.inv)
	subtleext.ClearU16(ws.benes.step)
	subtleext.ClearU16(ws.benes.cmin)
	subtleext.ClearU16(ws.benes.nxt)
	subtleext.ClearU16(ws.benes.mStack)
}

// Destroy zeroes all workspace scratch buffers and marks ws closed.
func (ws *Workspace) Destroy() {
	if ws == nil {
		return
	}
	ws.mu.Lock()
	defer ws.mu.Unlock()
	if ws.closed {
		return
	}
	ws.clearScratchLocked()
	ws.closed = true
}

// ctXorRowMasked computes dstRow ^= srcRow & mask using verified GF2XorBlock8 in 8-word blocks.
func ctXorRowMasked(dstRow, srcRow, tmpRow []uint64, mask uint64) {
	n := len(dstRow)
	if len(srcRow) < n || len(tmpRow) < n {
		return
	}
	srcRow = srcRow[:n]
	tmpRow = tmpRow[:n]
	for i := range dstRow {
		tmpRow[i] = srcRow[i] & mask
	}
	dCur := dstRow
	tCur := tmpRow
	for len(dCur) >= 8 && len(tCur) >= 8 {
		kernels.GF2XorBlock8((*[8]uint64)(dCur[:8]), (*[8]uint64)(tCur[:8]))
		dCur = dCur[8:]
		tCur = tCur[8:]
	}
}

func matRow(mat []uint64, r, rowW int) []uint64 {
	if r < 0 || rowW <= 0 {
		return nil
	}
	start := r * rowW
	end := start + rowW
	if start < 0 || end < start || end > len(mat) {
		return nil
	}
	return mat[start:end]
}

func fillParityMatrixColumn(p Parameters, mat []uint64, colIdx int, alphaVal [2]uint16) {
	rowW := p.rowWordsAligned()
	alpha, val := alphaVal[0], alphaVal[1]
	wIdx := colIdx >> 6
	bitVal := uint64(1) << uint8(colIdx&63)
	for j := range p.t {
		for b := range p.m {
			row := j*p.m + b
			if idx := row*rowW + wIdx; idx >= 0 && idx < len(mat) {
				mask := uint64(0) - uint64((val>>uint8(b&15))&1)
				mat[idx] |= bitVal & mask
			}
		}
		val = gfMul(p, val, alpha)
	}
}

func fillParityMatrixCols(p Parameters, mat []uint64, supSlice, invGSlice []uint16) {
	for i, alpha := range supSlice {
		if i < len(invGSlice) {
			fillParityMatrixColumn(p, mat, i, [2]uint16{alpha, invGSlice[i]})
		}
	}
}

func computeInvGEvals(p Parameters, gSlice, supSlice, invGSlice []uint16) bool {
	var zeroMask uint8
	for i, alpha := range supSlice {
		gv := gfEvalPoly(p, gSlice, alpha)
		zeroMask |= 1 ^ subtleext.IsNonZeroU32(uint32(gv))
		if i < len(invGSlice) {
			invGSlice[i] = gfInv(p, gv)
		}
	}
	return !subtleext.DeclassifyBool(zeroMask != 0, "mceliece-keygen-singular-retry") // pqc:declassify=mceliece_keygen_singular_retry_independent
}

// +checklocks:ws.mu
func (ws *Workspace) takeMatrixSlices() (gPoly, sup, invG []uint16, ok bool) {
	if ws == nil {
		return nil, nil, nil, false
	}
	n, t := ws.params.n, ws.params.t
	gPoly, _, ok1 := takeU16(ws.gPoly, t+1)
	sup, _, ok2 := takeU16(ws.support, n)
	invG, _, ok3 := takeU16(ws.invG, n)
	return gPoly, sup, invG, n > 0 && t > 0 && ok1 && ok2 && ok3
}

// Systematic keys record the first 32 pivot positions in the 64-bit field.
const systematicPivotMask uint64 = 0xffffffff

// buildAndReduceMatrix constructs the mt x n Goppa parity-check matrix in ws.mat and performs
// constant-time systematic (or semi-systematic 'f') Gaussian elimination using GF2XorBlock8.
// Returns (pivotMask, ok).
//
// +checklocks:ws.mu
func (ws *Workspace) buildAndReduceMatrix() (uint64, bool) {
	gPoly, sup, invG, ok := ws.takeMatrixSlices()
	if !ok {
		return 0, false
	}
	p := ws.params
	rowW := p.rowWordsAligned()
	clear(ws.mat)
	if !computeInvGEvals(p, gPoly, sup, invG) {
		return 0, false
	}
	fillParityMatrixCols(p, ws.mat, sup, invG)
	if p.semiSys {
		return ws.reduceSemiSystematic(rowW)
	}
	if !ws.reduceSystematic(rowW) {
		return 0, false
	}
	return systematicPivotMask, true
}

// +checklocks:ws.mu
func (ws *Workspace) eliminateColumnRange(startCol, endCol, rowW int) bool {
	allOK := uint64(1)
	for col := startCol; col < endCol; col++ {
		hasPivot, boundsOK := ws.eliminateColumn(col, rowW)
		if !boundsOK {
			return false
		}
		allOK &= hasPivot
	}
	return !subtleext.DeclassifyBool(allOK == 0, "mceliece-keygen-singular-retry") // pqc:declassify=mceliece_keygen_singular_retry_independent
}

// +checklocks:ws.mu
func (ws *Workspace) reduceSystematic(rowW int) bool {
	if ws == nil {
		return false
	}
	return ws.eliminateColumnRange(0, ws.params.mt, rowW)
}

// +checklocks:ws.mu
func (ws *Workspace) eliminatePivotRows(col, startRow, rowW int) bool {
	if ws == nil {
		return false
	}
	wIdx, bitOff := col>>6, uint8(col&63)
	pivRow := matRow(ws.mat, col, rowW)
	if wIdx < 0 || wIdx >= len(pivRow) {
		return false
	}
	for r := startRow; r < ws.params.mt; r++ {
		if r == col {
			continue
		}
		rRow := matRow(ws.mat, r, rowW)
		if wIdx >= len(rRow) {
			return false
		}
		mask := uint64(0) - ((rRow[wIdx] >> bitOff) & 1)
		ctXorRowMasked(rRow, pivRow, ws.rowTmp, mask)
	}
	return true
}

// +checklocks:ws.mu
func (ws *Workspace) pullPivotFromBelow(col, rowW int) (hasPivot uint64, boundsOK bool) {
	if ws == nil {
		return 0, false
	}
	wIdx, bitOff := col>>6, uint8(col&63)
	pivRow := matRow(ws.mat, col, rowW)
	if wIdx < 0 || wIdx >= len(pivRow) {
		return 0, false
	}
	for r := col + 1; r < ws.params.mt; r++ {
		curBit := (pivRow[wIdx] >> bitOff) & 1
		rRow := matRow(ws.mat, r, rowW)
		if wIdx >= len(rRow) {
			return 0, false
		}
		rBit := (rRow[wIdx] >> bitOff) & 1
		mask := uint64(0) - ((1 ^ curBit) & rBit)
		ctXorRowMasked(pivRow, rRow, ws.rowTmp, mask)
	}
	return (pivRow[wIdx] >> bitOff) & 1, true
}

// +checklocks:ws.mu
func (ws *Workspace) eliminateColumn(col, rowW int) (hasPivot uint64, boundsOK bool) {
	hasPivot, boundsOK = ws.pullPivotFromBelow(col, rowW)
	if !boundsOK {
		return 0, false
	}
	if !ws.eliminatePivotRows(col, 0, rowW) {
		return 0, false
	}
	return hasPivot, true
}

//ct:strict
//go:noinline
func ctCTZ64(v uint64) uint8 {
	var c, seen uint64
	for i := range 64 { // ct:public-loop
		bit := (v >> uint8(i)) & 1
		seen |= bit
		c += 1 ^ seen
	}
	return uint8(c & 63)
}

//ct:strict
//go:noinline
func ctOneHot64(idx uint8) uint64 {
	var out uint64
	for j := range 64 { // ct:public-loop
		eq := uint64(1 ^ subtleext.IsNonZeroU32(uint32(idx)^uint32(j)))
		out |= (uint64(1) << uint8(j)) & (uint64(0) - eq)
	}
	return out
}

//ct:strict
//go:noinline
func ctApply32ColSwaps(w64 uint64, colBits *[32]uint64) uint64 {
	for i := range 32 { // ct:public-loop
		bi := uint64(0) - ((w64 >> uint8(i)) & 1)
		bj := uint64(0) - uint64(subtleext.IsNonZeroU64(w64&colBits[i]))
		diff := bi ^ bj
		w64 ^= diff & ((uint64(1) << uint8(i)) | colBits[i])
	}
	return w64
}

func readRowWindow64(row []uint64, split int) uint64 {
	wIdx, bitOff := split>>6, uint8(split&63)
	if wIdx < 0 || wIdx >= len(row) {
		return 0
	}
	if bitOff == 0 {
		return row[wIdx]
	}
	v := row[wIdx] >> bitOff
	if wIdx+1 < len(row) {
		v |= row[wIdx+1] << (64 - bitOff)
	}
	return v
}

func writeRowWindow64(row []uint64, split int, w64 uint64) {
	wIdx, bitOff := split>>6, uint8(split&63)
	if wIdx < 0 || wIdx >= len(row) {
		return
	}
	if bitOff == 0 {
		row[wIdx] = w64
		return
	}
	loMask := (uint64(1) << bitOff) - 1
	row[wIdx] = (row[wIdx] & loMask) | (w64 << bitOff)
	if wIdx+1 < len(row) {
		row[wIdx+1] = (row[wIdx+1] & ^loMask) | (w64 >> (64 - bitOff))
	}
}

func ctReduceSubMat32x64(buf *[32]uint64, ctzList *[32]uint8, colBits *[32]uint64) (uint64, bool) {
	var cMask uint64
	var singularMask uint64
	for i := range 32 {
		t := buf[i]
		for j := i + 1; j < 32; j++ {
			t |= buf[j]
		}
		singularMask |= uint64(1 ^ subtleext.IsNonZeroU64(t))
		ctz := ctCTZ64(t)
		ctzList[i] = ctz
		cb := ctOneHot64(ctz)
		colBits[i] = cb
		cMask |= cb
		for j := i + 1; j < 32; j++ {
			cur := uint64(subtleext.IsNonZeroU64(buf[i] & cb))
			rowBit := uint64(subtleext.IsNonZeroU64(buf[j] & cb))
			buf[i] ^= buf[j] & (uint64(0) - ((1 ^ cur) & rowBit))
		}
		for j := i + 1; j < 32; j++ {
			rowBit := uint64(subtleext.IsNonZeroU64(buf[j] & cb))
			buf[j] ^= buf[i] & (uint64(0) - rowBit)
		}
	}
	if subtleext.DeclassifyBool(singularMask != 0, "mceliece-keygen-singular-retry") { // pqc:declassify=mceliece_keygen_singular_retry_independent
		return 0, false
	}
	return cMask, true
}

func ctSwapSlice64(arr []uint16, ctzList *[32]uint8) {
	if len(arr) < 64 {
		return
	}
	a64 := arr[:64]
	for i := range 32 {
		ctz := uint32(ctzList[i])
		for j := i + 1; j < 64; j++ {
			eq := uint16(1 ^ subtleext.IsNonZeroU32(ctz^uint32(j)))
			m16 := subtleext.SelectMaskU16(eq)
			diff := (a64[i] ^ a64[j]) & m16
			a64[i] ^= diff
			a64[j] ^= diff
		}
	}
}

// reduceSemiSystematic implements Classic McEliece 'f' variant constant-time mov_columns
// on columns [mt-32 .. mt+31] with zero secret branches, secret indices, or secret shifts.
//
// +checklocks:ws.mu
func (ws *Workspace) reduceSemiSystematic(rowW int) (uint64, bool) {
	if ws == nil {
		return 0, false
	}
	p := ws.params
	split, okSplit := validateMcElieceSemiSysSplitCore(p.id, rowW, len(ws.mat))
	if !okSplit || !ws.eliminateColumnRange(0, split, rowW) {
		return 0, false
	}
	var subBuf [32]uint64
	for i := range 32 {
		subBuf[i] = readRowWindow64(matRow(ws.mat, split+i, rowW), split)
	}
	var ctzList [32]uint8
	var colBits [32]uint64
	cMask, ok := ctReduceSubMat32x64(&subBuf, &ctzList, &colBits)
	subtleext.ClearU64(subBuf[:])
	if !ok {
		return 0, false
	}
	ws.applyMovColumnsCT(split, rowW, &ctzList, &colBits)
	subtleext.ClearBytes(ctzList[:])
	subtleext.ClearU64(colBits[:])
	if !ws.eliminateColumnRange(split, p.mt, rowW) {
		return 0, false
	}
	return cMask, true
}

// +checklocks:ws.mu
func (ws *Workspace) applyMovColumnsCT(split, rowW int, ctzList *[32]uint8, colBits *[32]uint64) {
	if ws == nil {
		return
	}
	for r := range ws.params.mt {
		row := matRow(ws.mat, r, rowW)
		w64 := readRowWindow64(row, split)
		writeRowWindow64(row, split, ctApply32ColSwaps(w64, colBits))
	}
	if _, supTail, okS := takeU16(ws.support, split); okS {
		ctSwapSlice64(supTail, ctzList)
	}
	if _, permTail, okP := takeU16(ws.perm, split); okP {
		ctSwapSlice64(permTail, ctzList)
	}
}

func readBitByte(row []uint64, col int) byte {
	w, off := col>>6, uint8(col&63)
	if w < 0 || w >= len(row) {
		return 0
	}
	v := row[w] >> off
	if off > 56 && w+1 < len(row) {
		v |= row[w+1] << (64 - off)
	}
	return byte(v & 0xFF)
}

func extractRowBytes(outRow []byte, row []uint64, mt, k int) {
	fullBytes := k >> 3
	remBits := k & 7
	for b := range fullBytes {
		if b < len(outRow) {
			outRow[b] = readBitByte(row, mt+(b<<3))
		}
	}
	if remBits > 0 && fullBytes >= 0 && fullBytes < len(outRow) {
		outRow[fullBytes] = readBitByte(row, mt+(fullBytes<<3)) & ((byte(1) << uint8(remBits&7)) - 1)
	}
}

// packPublicKey extracts the mt x k right submatrix T from ws.mat into dst.
//
// +checklocks:ws.mu
func (ws *Workspace) packPublicKey(dst []byte) {
	p := ws.params
	rowW := p.rowWordsAligned()
	pkB, rowB, mt := p.pkBytes, p.pkRowBytes, p.mt
	if pkB <= 0 || pkB > len(dst) || rowB <= 0 {
		return
	}
	clear(dst[:pkB])
	remDst := dst[:pkB]
	for r := range mt {
		row := matRow(ws.mat, r, rowW)
		if len(remDst) < rowB {
			break
		}
		extractRowBytes(remDst[:rowB], row, mt, p.k)
		remDst = remDst[rowB:]
	}
}

type secretKeyPackIn struct {
	delta  *[SeedSize]byte
	cMask  uint64
	g      []uint16
	cbits  []byte
	sBytes []byte
}

func writeGoppaPolyLE(rem []byte, g []uint16, t int) ([]byte, bool) {
	for i := range t {
		if len(rem) < 2 || i >= len(g) {
			return nil, false
		}
		binary.LittleEndian.PutUint16(rem[:2], g[i])
		rem = rem[2:]
	}
	return rem, true
}

func packSecretKeyBytes(p Parameters, dst []byte, in secretKeyPackIn) {
	if _, okSK := computeMcElieceSKLayoutCore(p.id, len(dst)); !okSK || len(dst) < 40 {
		return
	}
	copy(dst[:32], in.delta[:])
	binary.LittleEndian.PutUint64(dst[32:40], in.cMask)
	rem, ok := writeGoppaPolyLE(dst[40:], in.g, p.t)
	if !ok {
		return
	}
	if cbB := p.cbitsBytes; cbB > 0 && min(len(rem), len(in.cbits)) >= cbB {
		copy(rem[:cbB], in.cbits[:cbB])
		rem = rem[cbB:]
	}
	if sLen := p.n >> 3; sLen > 0 && min(len(rem), len(in.sBytes)) >= sLen {
		copy(rem[:sLen], in.sBytes[:sLen])
	}
}
