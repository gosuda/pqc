package mldsa

import "testing"

func TestUnpackHintsCanonicalRoundTrip(t *testing.T) {
	for _, p := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		spec, err := p.spec()
		if err != nil {
			t.Fatal(err)
		}
		t.Run(spec.name, func(t *testing.T) {
			var srcH [maxK][256]uint8
			// Place valid strictly increasing hints across polynomials, including boundary indices 0 and 255.
			srcH[0][0] = 1
			srcH[0][17] = 1
			srcH[0][255] = 1
			srcH[spec.k-1][42] = 1
			srcH[spec.k-1][200] = 1

			buf := make([]byte, spec.omega+spec.k)
			packHints(buf, &srcH, spec.k, spec.omega)

			var dstH [maxK][256]uint8
			if !unpackHints(&dstH, buf, spec.k, spec.omega) {
				t.Fatal("unpackHints rejected canonical packed hints")
			}
			if dstH != srcH {
				t.Fatal("unpackHints round-trip mismatch")
			}

			// Exact-omega hints (zero padding bytes remaining) must succeed.
			var maxH [maxK][256]uint8
			for j := range spec.omega {
				maxH[0][j*2] = 1
			}
			packHints(buf, &maxH, spec.k, spec.omega)
			var dstMax [maxK][256]uint8
			if !unpackHints(&dstMax, buf, spec.k, spec.omega) || dstMax != maxH {
				t.Fatal("unpackHints rejected exact-omega canonical hints")
			}
		})
	}
}

func TestUnpackHintsAdversarialRejections(t *testing.T) {
	for _, p := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		spec, err := p.spec()
		if err != nil {
			t.Fatal(err)
		}
		t.Run(spec.name, func(t *testing.T) {
			k, omega := spec.k, spec.omega
			makeValid := func() []byte {
				var h [maxK][256]uint8
				h[0][5] = 1
				h[0][20] = 1
				h[1][10] = 1
				h[1][30] = 1
				buf := make([]byte, omega+k)
				packHints(buf, &h, k, omega)
				return buf
			}

			cases := []struct {
				name   string
				mutate func([]byte) []byte
			}{
				{
					name: "non_monotonic_indices_poly0",
					mutate: func(b []byte) []byte {
						b[0], b[1] = 20, 5
						return b
					},
				},
				{
					name: "non_monotonic_indices_poly1",
					mutate: func(b []byte) []byte {
						b[2], b[3] = 30, 10
						return b
					},
				},
				{
					name: "duplicate_index_poly0",
					mutate: func(b []byte) []byte {
						b[0], b[1] = 12, 12
						return b
					},
				},
				{
					name: "duplicate_index_poly1",
					mutate: func(b []byte) []byte {
						b[2], b[3] = 30, 30
						return b
					},
				},
				{
					name: "non_monotonic_cumulative_tail_counts",
					mutate: func(b []byte) []byte {
						b[omega] = 3
						b[omega+1] = 2
						return b
					},
				},
				{
					name: "trailing_nonzero_padding_first_unused",
					mutate: func(b []byte) []byte {
						b[4] = 0x01
						return b
					},
				},
				{
					name: "trailing_nonzero_padding_last_byte",
					mutate: func(b []byte) []byte {
						b[omega-1] = 0xFF
						return b
					},
				},
				{
					name: "overflow_total_hints_omega_plus_1",
					mutate: func(b []byte) []byte {
						b[omega+k-1] = byte(omega + 1)
						return b
					},
				},
				{
					name: "overflow_total_hints_255",
					mutate: func(b []byte) []byte {
						b[omega+k-1] = 0xFF
						return b
					},
				},
				{
					name: "truncated_buffer_minus_1",
					mutate: func(b []byte) []byte {
						return b[:len(b)-1]
					},
				},
				{
					name: "truncated_buffer_empty",
					mutate: func(_ []byte) []byte {
						return nil
					},
				},
				{
					name: "oversized_buffer_plus_1",
					mutate: func(b []byte) []byte {
						return append(b, 0x00)
					},
				},
			}

			for _, tc := range cases {
				t.Run(tc.name, func(t *testing.T) {
					buf := tc.mutate(makeValid())
					var out [maxK][256]uint8
					if unpackHints(&out, buf, k, omega) {
						t.Fatalf("unpackHints accepted malformed input %s", tc.name)
					}
				})
			}

			// Out-of-range k and omega arguments must also be rejected without panicking.
			var out [maxK][256]uint8
			valid := makeValid()
			if unpackHints(&out, valid, -1, omega) || unpackHints(&out, valid, maxK+1, omega) ||
				unpackHints(&out, valid, k, -1) || unpackHints(&out, valid, k, 129) {
				t.Fatal("unpackHints accepted out-of-range k/omega")
			}
		})
	}
}

func findHintSwapOffset(sig []byte, hintOff, k, omega int) int {
	prev := 0
	for i := range k {
		end := int(sig[hintOff+omega+i])
		if end-prev >= 2 {
			return hintOff + prev
		}
		prev = end
	}
	return -1
}

func assertMalleableHintRejected(t *testing.T, pk *PublicKey, msg, sig []byte) {
	t.Helper()
	spec, err := pk.Parameters().spec()
	if err != nil {
		t.Fatal(err)
	}
	hintOff := len(sig) - (spec.omega + spec.k)
	totalHints := int(sig[len(sig)-1])
	if totalHints >= spec.omega {
		t.Fatalf("precondition failed: signature has %d hints (omega=%d), no trailing padding byte to test", totalHints, spec.omega)
	}
	badPad := append([]byte(nil), sig...)
	badPad[hintOff+spec.omega-1] ^= 0x01
	if Verify(pk, msg, badPad, nil) == nil {
		t.Fatal("Verify accepted signature with non-zero trailing hint padding")
	}

	badCount := append([]byte(nil), sig...)
	badCount[len(badCount)-1] = byte(spec.omega + 1)
	if Verify(pk, msg, badCount, nil) == nil {
		t.Fatal("Verify accepted signature with hint count > omega")
	}

	swapOff := findHintSwapOffset(sig, hintOff, spec.k, spec.omega)
	if swapOff < 0 {
		t.Fatalf("precondition failed: signature has no polynomial with >=2 hints to test swap malleability")
	}
	badSwap := append([]byte(nil), sig...)
	badSwap[swapOff], badSwap[swapOff+1] = badSwap[swapOff+1], badSwap[swapOff]
	if Verify(pk, msg, badSwap, nil) == nil {
		t.Fatal("Verify accepted signature with non-monotonic swapped hint indices")
	}
}

func checkVerifyRejectsMalleableHints(t *testing.T, p Parameters, seed *[SeedSize]byte, msg []byte) {
	t.Helper()
	sk, err := NewPrivateKey(p, seed[:])
	if err != nil {
		t.Fatal(err)
	}
	defer sk.Destroy()
	pk := sk.PublicKey()

	sig, err := sk.SignDeterministic(msg, nil)
	if err != nil {
		t.Fatal(err)
	}
	if err := Verify(pk, msg, sig, nil); err != nil {
		t.Fatalf("baseline Verify failed: %v", err)
	}
	assertMalleableHintRejected(t, pk, msg, sig)
}

func TestVerifyRejectsMalleableSignatureHints(t *testing.T) {
	var seed [SeedSize]byte
	seed[0] = 0x33
	msg := []byte("fips-204-adversarial-hint-malleability")

	for _, p := range []Parameters{MLDSA44(), MLDSA65(), MLDSA87()} {
		t.Run(p.String(), func(t *testing.T) {
			checkVerifyRejectsMalleableHints(t, p, &seed, msg)
		})
	}
}
