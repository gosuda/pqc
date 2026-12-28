package keccak

// Layer 1 Gobra-verified core rate, domain-separation, state, padding, and
// block-planning logic for Sponge (zero runtime/clear/range/panic dependencies).

const (
	// RateSHA3256 is the sponge rate in bytes for SHA3-256.
	RateSHA3256 = 136
	// RateSHA3512 is the sponge rate in bytes for SHA3-512.
	RateSHA3512 = 72
	// RateSHAKE128 is the sponge rate in bytes for SHAKE128.
	RateSHAKE128 = 168
	// RateSHAKE256 is the sponge rate in bytes for SHAKE256.
	RateSHAKE256 = 136

	dsSHA3  uint8 = 0x06
	dsSHAKE uint8 = 0x1F
)

/*@
pure
decreases
@*/

func validSpongeRate(rate int) bool {
	return rate > 0 && rate <= RateSHAKE128 && rate%8 == 0
}

/*@
pure
decreases
@*/

func validSpongeDS(ds uint8) bool {
	return ds == dsSHA3 || ds == dsSHAKE
}

/*@
pure
decreases
@*/

func validSpongeState(rate, pos int, squeezing bool) bool {
	return validSpongeRate(rate) && pos >= 0 && ((squeezing && pos <= rate) || (!squeezing && pos < rate))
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
ensures  ok ==> (validSpongeRate(rate) && validSpongeDS(ds) && 0 <= pos && pos < rate)
ensures  !ok ==> (!validSpongeRate(rate) || !validSpongeDS(ds) || pos < 0 || pos >= rate)
@*/

func spongePadBlock(buf *[RateSHAKE128]byte, rate, pos int, ds uint8) (ok bool) {
	if !validSpongeRate(rate) || !validSpongeDS(ds) || pos < 0 || pos >= rate {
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
