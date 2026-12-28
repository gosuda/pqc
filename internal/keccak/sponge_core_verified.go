package keccak

// Layer 1 Gobra-verified core rate, state, padding, and block-planning logic
// for Sponge and Sponge4x (zero runtime/clear/range/panic dependencies).

const (
	// RateSHA3256 is the sponge rate in bytes for SHA3-256.
	RateSHA3256 = 136
	// RateSHA3512 is the sponge rate in bytes for SHA3-512.
	RateSHA3512 = 72
	// RateSHAKE128 is the sponge rate in bytes for SHAKE128 and TurboSHAKE128.
	RateSHAKE128 = 168
	// RateSHAKE256 is the sponge rate in bytes for SHAKE256 and TurboSHAKE256.
	RateSHAKE256 = 136

	dsSHA3       byte  = 0x06
	dsSHAKE      byte  = 0x1F
	dsTurboSHAKE uint8 = 0x1F
)

/*@
pure
decreases
@*/

func validSpongeRate(rate int) bool {
	return rate > 0 && rate <= RateSHAKE128 && rate%8 == 0
}

/*@
requires true
ensures  ok ==> (1 <= resolved && resolved <= 127)
ensures  (ds == 0) ==> (ok && resolved == dsTurboSHAKE)
ensures  (1 <= ds && ds <= 127) ==> (ok && resolved == ds)
ensures  (ds > 127) ==> (!ok && resolved == 0)
@*/

func resolveTurboDS(ds uint8) (resolved uint8, ok bool) {
	if ds == 0 {
		return dsTurboSHAKE, true
	}
	if int(ds) < 1 || int(ds) > 0x7F {
		return 0, false
	}
	return ds, true
}

/*@
pure
decreases
@*/

func validSpongeState(rate, pos int, squeezing bool) bool {
	return validSpongeRate(rate) &&
		((squeezing && pos >= 0 && pos <= rate) || (!squeezing && pos >= 0 && pos < rate))
}

/*@
requires true
ensures  ok ==> (validSpongeRate(rate) && lanes == rate/8 && 1 <= lanes && lanes <= 21)
ensures  !ok ==> (!validSpongeRate(rate) && lanes == 0)
@*/

func spongeRateLanes(rate int) (lanes int, ok bool) {
	if !validSpongeRate(rate) {
		return 0, false
	}
	return rate / 8, true
}

/*@
requires true
ensures  ok ==> (validSpongeRate(rate) && 0 <= pos && pos < rate && remLen > 0)
ensures  ok ==> (0 < take && take <= remLen && pos+take <= rate)
ensures  ok ==> (0 <= nextPos && nextPos < rate)
ensures  ok ==> (permute ==> (pos+take == rate && nextPos == 0))
ensures  ok ==> (!permute ==> (pos+take < rate && nextPos == pos+take))
ensures  !ok ==> (take == 0 && !permute && nextPos == 0)
@*/

func spongeAbsorbPlan(rate, pos, remLen int) (take int, permute bool, nextPos int, ok bool) {
	if !validSpongeRate(rate) || pos < 0 || pos >= rate || remLen <= 0 {
		return 0, false, 0, false
	}
	if pos == 0 && remLen >= rate {
		return rate, true, 0, true
	}
	avail := rate - pos
	if remLen < avail {
		return remLen, false, pos + remLen, true
	}
	return avail, true, 0, true
}

/*@
requires acc(buf)
ensures  acc(buf)
ensures  ok ==> (validSpongeRate(rate) && 0 <= pos && pos < rate)
ensures  !ok ==> (!validSpongeRate(rate) || pos < 0 || pos >= rate)
@*/

func spongePadBlock(buf *[RateSHAKE128]byte, rate, pos int, ds uint8) (ok bool) {
	if !validSpongeRate(rate) || pos < 0 || pos >= rate {
		return false
	}
	//@ invariant pos <= i && i <= rate && acc(buf)
	for i := pos; i < rate; {
		buf[i] = 0
		i++
	}
	buf[pos] = buf[pos] ^ byte(ds)
	buf[rate-1] = buf[rate-1] ^ byte(0x80)
	return true
}

/*@
requires true
ensures  ok ==> (validSpongeRate(rate) && 0 <= pos && pos <= rate && outLen > 0)
ensures  ok ==> (0 <= startPos && startPos < rate && 0 < take && take <= outLen && startPos+take <= rate)
ensures  ok ==> (nextPos == startPos+take && 0 < nextPos && nextPos <= rate)
ensures  ok ==> (needPermute ==> (pos == rate && startPos == 0))
ensures  ok ==> (!needPermute ==> (pos < rate && startPos == pos))
ensures  !ok ==> (!needPermute && startPos == 0 && take == 0 && nextPos == 0)
@*/

func spongeSqueezePlan(rate, pos, outLen int) (needPermute bool, startPos int, take int, nextPos int, ok bool) {
	if !validSpongeRate(rate) || pos < 0 || pos > rate || outLen <= 0 {
		return false, 0, 0, 0, false
	}
	start := pos
	need := false
	if start == rate {
		start = 0
		need = true
	}
	avail := rate - start
	if outLen < avail {
		return need, start, outLen, start + outLen, true
	}
	return need, start, avail, rate, true
}

/*@
pure
decreases
@*/

func validSponge4xRate(rate int) bool {
	return rate == RateSHAKE128 || rate == RateSHAKE256
}

/*@
requires true
ensures  ok ==> (validSponge4xRate(rate) && maxIn == rate-1 && words == rate/8 && (words == 17 || words == 21))
ensures  !ok ==> (!validSponge4xRate(rate) && maxIn == 0 && words == 0)
@*/

func sponge4xLaneParams(rate int) (maxIn int, words int, ok bool) {
	if rate == RateSHAKE128 {
		return RateSHAKE128 - 1, 21, true
	}
	if rate == RateSHAKE256 {
		return RateSHAKE256 - 1, 17, true
	}
	return 0, 0, false
}

/*@
pure
decreases
@*/

func sponge4xValidAbsorbLen(rate, n int) bool {
	return validSponge4xRate(rate) && n >= 0 && n < rate
}

/*@
pure
decreases
@*/

func sponge4xValidSqueezeLen(rate, n int) bool {
	return validSponge4xRate(rate) && n == rate
}

/*@
pure
decreases
@*/

func sponge4xEqualLens(n0, n1, n2, n3 int) bool {
	return n0 >= 0 && n1 == n0 && n2 == n0 && n3 == n0
}

/*@
requires acc(b)
requires forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
ensures  acc(b)
ensures  forall i int :: 0 <= i && i < len(src) ==> acc(&src[i], 1/8)
ensures  ok ==> (validSponge4xRate(rate) && len(src) < rate && words == rate/8 && (words == 17 || words == 21))
ensures  !ok ==> (words == 0)
@*/

func sponge4xPadLane(b *[RateSHAKE128]byte, src []byte, rate int) (words int, ok bool) {
	if !validSponge4xRate(rate) || rate > RateSHAKE128 || len(src) >= rate {
		return 0, false
	}
	n := len(src)
	//@ invariant 0 <= i && i <= n && acc(b)
	//@ invariant forall k int :: 0 <= k && k < len(src) ==> acc(&src[k], 1/8)
	for i := 0; i < n; {
		b[i] = src[i]
		i++
	}
	//@ invariant n <= i && i <= rate && acc(b)
	for i := n; i < rate; {
		b[i] = 0
		i++
	}
	b[n] = b[n] ^ dsSHAKE
	if rate == RateSHAKE256 {
		b[RateSHAKE256-1] = b[RateSHAKE256-1] ^ byte(0x80)
		return 17, true
	}
	b[RateSHAKE128-1] = b[RateSHAKE128-1] ^ byte(0x80)
	return 21, true
}
