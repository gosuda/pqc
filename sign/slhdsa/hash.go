package slhdsa

import (
	"crypto/sha256"
	"crypto/sha512"
	"encoding/binary"

	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/subtleext"
)

const (
	adrsWOTSHash  uint32 = 0
	adrsWOTSPK    uint32 = 1
	adrsTree      uint32 = 2
	adrsFORSTree  uint32 = 3
	adrsFORSRoots uint32 = 4
	adrsWOTSPRF   uint32 = 5
	adrsFORSPRF   uint32 = 6
)

type adrs [32]byte

func (a *adrs) setLayer(l uint32) { binary.BigEndian.PutUint32(a[0:4], l) }

func (a *adrs) setTree(t uint64) {
	a[4], a[5], a[6], a[7] = 0, 0, 0, 0
	binary.BigEndian.PutUint64(a[8:16], t)
}

func (a *adrs) setTypeAndClear(typ uint32) {
	binary.BigEndian.PutUint32(a[16:20], typ)
	clear(a[20:32])
}

func (a *adrs) setKeyPair(kp uint32)   { binary.BigEndian.PutUint32(a[20:24], kp) }
func (a *adrs) setChain(c uint32)      { binary.BigEndian.PutUint32(a[24:28], c) }
func (a *adrs) setTreeHeight(h uint32) { binary.BigEndian.PutUint32(a[24:28], h) }
func (a *adrs) setHash(h uint32)       { binary.BigEndian.PutUint32(a[28:32], h) }
func (a *adrs) setTreeIndex(i uint32)  { binary.BigEndian.PutUint32(a[28:32], i) }

func (a *adrs) compress() [22]byte {
	var c [22]byte
	c[0] = a[3]
	copy(c[1:9], a[8:16])
	c[9] = a[19]
	copy(c[10:22], a[20:32])
	return c
}

type slhCtx struct {
	spec   paramSpec
	skSeed [maxN]byte
	pkSeed [maxN]byte
	pkRoot [maxN]byte
}

func (c *slhCtx) prf(dst []byte, a *adrs) {
	n := c.spec.n
	if n < 0 || n > maxN || len(dst) < n {
		return
	}
	if c.spec.isSHAKE {
		s := keccak.NewSHAKE256()
		s.Write(c.pkSeed[:n])
		s.Write(a[:])
		s.Write(c.skSeed[:n])
		s.Read(dst[:n])
		s.Zeroize()
		return
	}
	var buf [64 + 22 + maxN]byte
	copy(buf[:n], c.pkSeed[:n])
	ac := a.compress()
	copy(buf[64:86], ac[:])
	copy(buf[86:86+n], c.skSeed[:n])
	sum := sha256.Sum256(buf[:86+n])
	copy(dst[:n], sum[:n])
	subtleext.ClearBytes(buf[:])
	subtleext.Clear32(&sum)
}

func (c *slhCtx) prf4x(dst [4][]byte, a [4]*adrs) {
	n := c.spec.n
	if n < 0 || n > maxN || len(dst[0]) < n || len(dst[1]) < n || len(dst[2]) < n || len(dst[3]) < n {
		return
	}
	d0, d1, d2, d3 := dst[0][:n], dst[1][:n], dst[2][:n], dst[3][:n]
	inLen := n + 32 + n
	var inBuf [4][2*maxN + 32]byte
	for lane := range 4 {
		copy(inBuf[lane][:n], c.pkSeed[:n])
		copy(inBuf[lane][n:n+32], a[lane][:])
		copy(inBuf[lane][n+32:], c.skSeed[:n])
	}
	var s keccak.Sponge4x
	s.InitSHAKE256x4(inBuf[0][:inLen], inBuf[1][:inLen], inBuf[2][:inLen], inBuf[3][:inLen])
	s.ReadExact(d0, d1, d2, d3)
	s.Zeroize()
	for lane := range 4 {
		subtleext.ClearBytes(inBuf[lane][:])
	}
}

func allLensAtLeast(s [4][]byte, n int) bool {
	return len(s[0]) >= n && len(s[1]) >= n && len(s[2]) >= n && len(s[3]) >= n
}

func (c *slhCtx) hashF4x(dst, in [4][]byte, a [4]*adrs) {
	if !allLensAtLeast(dst, c.spec.n) || !allLensAtLeast(in, c.spec.n) {
		return
	}
	n := c.spec.n
	if n < 0 || n > maxN {
		return
	}
	d0, d1, d2, d3 := sliceRange(dst[0], 0, n), sliceRange(dst[1], 0, n), sliceRange(dst[2], 0, n), sliceRange(dst[3], 0, n)
	inLen := n + 32 + n
	var inBuf [4][2*maxN + 32]byte
	for lane := range 4 {
		copy(inBuf[lane][:n], c.pkSeed[:n])
		copy(inBuf[lane][n:n+32], a[lane][:])
		copy(inBuf[lane][n+32:], sliceRange(in[lane], 0, n))
	}
	var s keccak.Sponge4x
	s.InitSHAKE256x4(inBuf[0][:inLen], inBuf[1][:inLen], inBuf[2][:inLen], inBuf[3][:inLen])
	s.ReadExact(d0, d1, d2, d3)
	s.Zeroize()
	for lane := range 4 {
		subtleext.ClearBytes(inBuf[lane][:])
	}
}

func (c *slhCtx) hashF(dst, in []byte, a *adrs) {
	n := c.spec.n
	if n < 0 || n > maxN || len(dst) < n || len(in) < n {
		return
	}
	if c.spec.isSHAKE {
		s := keccak.NewSHAKE256()
		s.Write(c.pkSeed[:n])
		s.Write(a[:])
		s.Write(in[:n])
		s.Read(dst[:n])
		s.Zeroize()
		return
	}
	var buf [64 + 22 + maxN]byte
	copy(buf[:n], c.pkSeed[:n])
	ac := a.compress()
	copy(buf[64:86], ac[:])
	copy(buf[86:86+n], in[:n])
	sum := sha256.Sum256(buf[:86+n])
	copy(dst[:n], sum[:n])
	subtleext.ClearBytes(buf[:])
	subtleext.Clear32(&sum)
}

func (c *slhCtx) hashT(dst, in []byte, a *adrs) {
	n := c.spec.n
	if n < 0 || n > maxN || len(dst) < n {
		return
	}
	if c.spec.isSHAKE {
		s := keccak.NewSHAKE256()
		s.Write(c.pkSeed[:n])
		s.Write(a[:])
		s.Write(in)
		s.Read(dst[:n])
		s.Zeroize()
		return
	}
	if len(in) > maxWotsLen*maxN {
		return
	}
	ac := a.compress()
	var buf [128 + 22 + maxWotsLen*maxN]byte
	copy(buf[:n], c.pkSeed[:n])
	if n == 16 {
		copy(buf[64:86], ac[:])
		copy(buf[86:86+len(in)], in)
		sum := sha256.Sum256(buf[:86+len(in)])
		copy(dst[:n], sum[:n])
		return
	}
	copy(buf[128:150], ac[:])
	copy(buf[150:150+len(in)], in)
	sum := sha512.Sum512(buf[:150+len(in)])
	copy(dst[:n], sum[:n])
}

func (c *slhCtx) hashH(dst, left, right []byte, a *adrs) {
	n := c.spec.n
	if n < 0 || n > maxN || len(left) < n || len(right) < n {
		return
	}
	var buf [2 * maxN]byte
	copy(buf[:n], left[:n])
	copy(buf[n:], right[:n])
	c.hashT(dst, buf[:2*n], a)
}

func partsFitStack(parts [3][]byte) bool {
	return len(parts[0]) <= 4096 && len(parts[1]) <= 4096-len(parts[0]) && len(parts[2]) <= 4096-len(parts[0])-len(parts[1])
}

func (c *slhCtx) prfMsg(dst, skPRF []byte, parts [3][]byte) {
	n := c.spec.n
	if n < 0 || n > maxN || len(dst) < n || len(skPRF) < n {
		return
	}
	if c.spec.isSHAKE {
		s := keccak.NewSHAKE256()
		s.Write(skPRF[:n])
		s.Write(parts[0])
		s.Write(parts[1])
		s.Write(parts[2])
		s.Read(dst[:n])
		s.Zeroize()
		return
	}
	if partsFitStack(parts) {
		hmacStack(dst[:n], skPRF[:n], parts, n != 16)
		return
	}
	hmacStream(dst[:n], skPRF[:n], parts, n != 16)
}

func hmacStack(dst, key []byte, parts [3][]byte, is512 bool) {
	bs := 64
	if is512 {
		bs = 128
	}
	var innerBuf [128 + 4096]byte
	var outerBuf [128 + 64]byte
	copy(innerBuf[:bs], key)
	copy(outerBuf[:bs], key)
	for i := range bs {
		innerBuf[i] ^= 0x36
		outerBuf[i] ^= 0x5c
	}
	rem := innerBuf[bs:]
	n0 := copy(rem, parts[0])
	rem = rem[n0:]
	n1 := copy(rem, parts[1])
	rem = rem[n1:]
	n2 := copy(rem, parts[2])
	off := bs + n0 + n1 + n2
	if off < 0 || off > len(innerBuf) {
		return
	}
	if !is512 {
		inSum := sha256.Sum256(innerBuf[:off])
		copy(outerBuf[64:96], inSum[:])
		outSum := sha256.Sum256(outerBuf[:96])
		copy(dst, outSum[:])
		subtleext.ClearBytes(innerBuf[:])
		subtleext.ClearBytes(outerBuf[:])
		subtleext.Clear32(&inSum)
		subtleext.Clear32(&outSum)
		return
	}
	inSum := sha512.Sum512(innerBuf[:off])
	copy(outerBuf[128:192], inSum[:])
	outSum := sha512.Sum512(outerBuf[:192])
	copy(dst, outSum[:])
	subtleext.ClearBytes(innerBuf[:])
	subtleext.ClearBytes(outerBuf[:])
	subtleext.ClearBytes(inSum[:])
	subtleext.ClearBytes(outSum[:])
}

func hmacStream(dst, key []byte, parts [3][]byte, is512 bool) {
	bs := 64
	h := sha256.New()
	if is512 {
		bs = 128
		h = sha512.New()
	}
	var ipad, opad [128]byte
	copy(ipad[:bs], key)
	copy(opad[:bs], key)
	for i := range bs {
		ipad[i] ^= 0x36
		opad[i] ^= 0x5c
	}
	_, _ = h.Write(ipad[:bs])
	_, _ = h.Write(parts[0])
	_, _ = h.Write(parts[1])
	_, _ = h.Write(parts[2])
	var inSum, outSum [64]byte
	inDigest := h.Sum(inSum[:0])
	h.Reset()
	_, _ = h.Write(opad[:bs])
	_, _ = h.Write(inDigest)
	outDigest := h.Sum(outSum[:0])
	copy(dst, outDigest)
	h.Reset()
	subtleext.ClearBytes(ipad[:])
	subtleext.ClearBytes(opad[:])
	subtleext.ClearBytes(inSum[:])
	subtleext.ClearBytes(outSum[:])
}

func (c *slhCtx) hMsg(dst, r, mPrefix, msg []byte) {
	n := c.spec.n
	m := c.spec.m
	if n < 0 || n > maxN || m < 0 || m > len(dst) || len(r) < n {
		return
	}
	if c.spec.isSHAKE {
		s := keccak.NewSHAKE256()
		s.Write(r[:n])
		s.Write(c.pkSeed[:n])
		s.Write(c.pkRoot[:n])
		s.Write(mPrefix)
		s.Write(msg)
		s.Read(dst[:m])
		s.Zeroize()
		return
	}
	c.hMsgSHA(dst[:m], r[:n], mPrefix, msg)
}

func (c *slhCtx) hMsgSHA(dst, r, mPrefix, msg []byte) {
	n := c.spec.n
	if n < 0 || n > maxN {
		return
	}
	var inner [64]byte
	innerLen := c.hMsgInnerDigest(&inner, r, mPrefix, msg)
	if innerLen < 0 || innerLen > len(inner) {
		return
	}

	var seed [maxN + maxN + 64]byte
	copy(seed[:n], r)
	copy(seed[n:], c.pkSeed[:n])
	copy(seed[2*n:2*n+innerLen], inner[:innerLen])
	mgf1Stack(dst, seed[:2*n+innerLen], n != 16)
}

func (c *slhCtx) hMsgInnerDigest(inner *[64]byte, r, mPrefix, msg []byte) int {
	n := c.spec.n
	if n < 0 || n > maxN {
		return 0
	}
	if len(r) <= n && len(mPrefix) <= 4096-3*n && len(msg) <= 4096-3*n-len(mPrefix) {
		var buf [4096]byte
		rem := buf[:]
		n0 := copy(rem, r)
		rem = rem[n0:]
		n1 := copy(rem, c.pkSeed[:n])
		rem = rem[n1:]
		n2 := copy(rem, c.pkRoot[:n])
		rem = rem[n2:]
		n3 := copy(rem, mPrefix)
		rem = rem[n3:]
		n4 := copy(rem, msg)
		off := n0 + n1 + n2 + n3 + n4
		if off < 0 || off > len(buf) {
			return 0
		}
		if n == 16 {
			s := sha256.Sum256(buf[:off])
			copy(inner[:32], s[:])
			return 32
		}
		s := sha512.Sum512(buf[:off])
		copy(inner[:64], s[:])
		return 64
	}
	return c.hMsgInnerStream(inner, r, mPrefix, msg)
}

func (c *slhCtx) hMsgInnerStream(inner *[64]byte, r, mPrefix, msg []byte) int {
	n := c.spec.n
	if n < 0 || n > maxN {
		return 0
	}
	if n == 16 {
		h := sha256.New()
		_, _ = h.Write(r)
		_, _ = h.Write(c.pkSeed[:n])
		_, _ = h.Write(c.pkRoot[:n])
		_, _ = h.Write(mPrefix)
		_, _ = h.Write(msg)
		h.Sum(inner[:0])
		return 32
	}
	h := sha512.New()
	_, _ = h.Write(r)
	_, _ = h.Write(c.pkSeed[:n])
	_, _ = h.Write(c.pkRoot[:n])
	_, _ = h.Write(mPrefix)
	_, _ = h.Write(msg)
	h.Sum(inner[:0])
	return 64
}

func mgf1Stack(dst, seed []byte, is512 bool) {
	var inBuf [maxN + maxN + 64 + 4]byte
	sLen := copy(inBuf[:len(inBuf)-4], seed)
	if sLen < 0 || sLen > len(inBuf)-4 {
		return
	}
	rem := dst
	for ctr := uint32(0); len(rem) > 0; ctr++ {
		binary.BigEndian.PutUint32(inBuf[sLen:sLen+4], ctr)
		if !is512 {
			blk := sha256.Sum256(inBuf[:sLen+4])
			rem = rem[copy(rem, blk[:]):]
			continue
		}
		blk := sha512.Sum512(inBuf[:sLen+4])
		rem = rem[copy(rem, blk[:]):]
	}
}
