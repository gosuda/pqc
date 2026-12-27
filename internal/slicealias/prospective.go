package slicealias

// ProspectiveAppend reports whether appending extra bytes to dst will reuse dst's
// existing backing array, and if so returns the exact slice region dst[len(dst):len(dst)+extra]
// that will be overwritten.
/*@
requires 0 <= cap(dst) && 0 <= len(dst) && len(dst) <= cap(dst)
ensures  extra <= 0 ==> (!willReuse && out == nil)
ensures  (extra > 0 && cap(dst)-len(dst) < extra) ==> (!willReuse && out == nil)
ensures  (extra > 0 && cap(dst)-len(dst) >= extra) ==> (willReuse && len(out) == extra)
@*/
func ProspectiveAppend(dst []byte, extra int) (out []byte, willReuse bool) {
	if extra <= 0 {
		return nil, false
	}
	origLen := len(dst)
	if cap(dst)-origLen < extra {
		return nil, false
	}
	return dst[origLen : origLen+extra], true
}
