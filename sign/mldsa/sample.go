package mldsa

import (
	"gosuda.org/pqc/internal/keccak"
	"gosuda.org/pqc/internal/kernels"
	"gosuda.org/pqc/internal/subtleext"
)

func parseRejNTTBlock(out *poly, j int, buf *[keccak.RateSHAKE128]byte) int {
	for off := 0; off < 168 && uint(j) < 256; off += 3 {
		v := (uint32(buf[off]) | uint32(buf[off+1])<<8 | uint32(buf[off+2])<<16) & 0x7FFFFF
		if v < uint32(kernels.MLDSAQ) {
			out[uint(j)] = int32(v)
			j++
		}
	}
	return j
}

func rejNTTPoly(rho *[32]byte, col, row uint8) poly {
	var out poly
	var seed [34]byte
	copy(seed[:32], rho[:])
	seed[32] = col
	seed[33] = row
	xof := keccak.NewSHAKE128()
	xof.Write(seed[:])
	var buf [keccak.RateSHAKE128]byte
	j := 0
	for j < 256 {
		xof.Read(buf[:])
		j = parseRejNTTBlock(&out, j, &buf)
	}
	return out
}

func rejNTTPoly4x(rho *[32]byte, cols, rows [4]uint8, out *[4]poly) {
	var seeds [4][34]byte
	for lane := 0; lane < 4; {
		copy(seeds[lane][:32], rho[:])
		seeds[lane][32] = cols[lane]
		seeds[lane][33] = rows[lane]
		lane++
	}
	var xof keccak.Sponge4x
	xof.InitSHAKE128x4(seeds[0][:], seeds[1][:], seeds[2][:], seeds[3][:])
	var bufs [4][keccak.RateSHAKE128]byte
	var counts [4]uint16
	for counts[0] < 256 || counts[1] < 256 || counts[2] < 256 || counts[3] < 256 {
		xof.SqueezeBlocks(bufs[0][:], bufs[1][:], bufs[2][:], bufs[3][:])
		for lane := 0; lane < 4; {
			if counts[lane] < 256 {
				counts[lane] = uint16(parseRejNTTBlock(&out[lane], int(counts[lane]), &bufs[lane])) //nolint:gosec // <= 256
			}
			lane++
		}
	}
}

func rejBoundedPoly(rhop *[64]byte, nonce uint16, eta int32) poly {
	var out poly
	var seed [66]byte
	copy(seed[:64], rhop[:])
	seed[64] = byte(nonce & 0xFF)
	seed[65] = byte((nonce >> 8) & 0xFF)
	xof := keccak.NewSHAKE256()
	xof.Write(seed[:])
	var buf [keccak.RateSHAKE256]byte
	j := 0
	for j < 256 {
		xof.Read(buf[:])
		for idx := 0; idx < len(buf); {
			b := buf[idx]
			j = acceptBoundedNibble(&out, j, b&0x0F, eta)
			if j >= 256 {
				break
			}
			j = acceptBoundedNibble(&out, j, b>>4, eta)
			if j >= 256 {
				break
			}
			idx++
		}
	}
	xof.Zeroize()
	subtleext.ClearBytes(seed[:])
	subtleext.ClearBytes(buf[:])
	return out
}

func acceptBoundedNibble(out *poly, j int, z byte, eta int32) int {
	if j < 0 || j >= 256 {
		return j
	}
	if eta == 2 {
		if z < 15 {
			q := (uint16(z) * 205) >> 10
			rem := int32(z) - int32(q)*5
			out[j] = 2 - rem
			return j + 1
		}
		return j
	}
	if z < 9 {
		out[j] = 4 - int32(z)
		return j + 1
	}
	return j
}

func nextBallByte(xof *keccak.Sponge, buf *[keccak.RateSHAKE256]byte, pos *int) byte {
	if uint(*pos) >= uint(len(buf)) {
		xof.Read(buf[:])
		*pos = 0
	}
	p := *pos
	*pos = p + 1
	if uint(p) >= uint(len(buf)) {
		return 0
	}
	return buf[uint(p)]
}

func sampleInBall(ctilde []byte, tau int) poly {
	var c poly
	if tau < 0 || tau > 256 {
		return c
	}
	xof := keccak.NewSHAKE256()
	xof.Write(ctilde)
	var buf [keccak.RateSHAKE256]byte
	xof.Read(buf[:])
	var signs uint64
	for i := 0; i < 8; {
		signs |= uint64(buf[i]) << uint(8*i)
		i++
	}
	pos := 8
	for i := 256 - tau; i < 256; i++ {
		var j uint8
		for {
			b := nextBallByte(&xof, &buf, &pos)
			if int(b) <= i {
				j = b
				break
			}
		}
		c[i] = c[j]
		c[j] = 1 - 2*int32(signs&1)
		signs >>= 1
	}
	xof.Zeroize()
	subtleext.ClearBytes(buf[:])
	return c
}

func expandMaskPoly(rhopp *[64]byte, nonce uint16, spec paramSpec) poly {
	zLen := spec.polyZBytes
	if zLen < 0 || zLen > 640 {
		return poly{}
	}
	var seed [66]byte
	copy(seed[:64], rhopp[:])
	seed[64] = byte(nonce & 0xFF)
	seed[65] = byte((nonce >> 8) & 0xFF)
	var buf [640]byte
	zSlice := buf[:zLen]
	keccak.SumSHAKE256(zSlice, seed[:])
	var out poly
	unpackZ(&out, zSlice, spec.gamma1)
	subtleext.ClearBytes(seed[:])
	subtleext.ClearBytes(buf[:])
	return out
}

func expandMask4x(rhopp *[64]byte, nonces [4]uint16, spec paramSpec, out *[4]poly) {
	zLen := spec.polyZBytes
	if zLen < 0 || zLen > 640 {
		return
	}
	var seeds [4][66]byte
	for lane := 0; lane < 4; {
		copy(seeds[lane][:64], rhopp[:])
		seeds[lane][64] = byte(nonces[lane] & 0xFF)
		seeds[lane][65] = byte((nonces[lane] >> 8) & 0xFF)
		lane++
	}
	var xof keccak.Sponge4x
	xof.InitSHAKE256x4(seeds[0][:], seeds[1][:], seeds[2][:], seeds[3][:])
	var bufs [4][640]byte
	xof.ReadExact(bufs[0][:zLen], bufs[1][:zLen], bufs[2][:zLen], bufs[3][:zLen])
	xof.Zeroize()
	for lane := 0; lane < 4; {
		unpackZ(&out[lane], bufs[lane][:zLen], spec.gamma1)
		subtleext.ClearBytes(seeds[lane][:])
		subtleext.ClearBytes(bufs[lane][:])
		lane++
	}
}

func expandMaskVec(rhopp *[64]byte, kappa uint16, spec paramSpec, y *[maxL]poly) {
	var batch [4]poly
	expandMask4x(rhopp, [4]uint16{kappa, kappa + 1, kappa + 2, kappa + 3}, spec, &batch)
	y[0] = batch[0]
	y[1] = batch[1]
	y[2] = batch[2]
	y[3] = batch[3]
	if spec.l == 5 {
		y[4] = expandMaskPoly(rhopp, kappa+4, spec)
	} else if spec.l == 7 {
		expandMask4x(rhopp, [4]uint16{kappa + 4, kappa + 5, kappa + 6, kappa + 6}, spec, &batch)
		y[4] = batch[0]
		y[5] = batch[1]
		y[6] = batch[2]
	}
	for lane := 0; lane < 4; {
		clearPoly(&batch[lane])
		lane++
	}
}
