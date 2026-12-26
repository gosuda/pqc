package slicealias_test

import (
	"testing"

	"gosuda.org/pqc/internal/slicealias"
)

func TestAnyOverlapAndInexactOverlap(t *testing.T) {
	buf := make([]byte, 32)
	other := make([]byte, 32)

	cases := []struct {
		name      string
		x, y      []byte
		wantAny   bool
		wantInext bool
	}{
		{name: "both_nil", x: nil, y: nil, wantAny: false, wantInext: false},
		{name: "empty_left", x: buf[:0], y: buf[:8], wantAny: false, wantInext: false},
		{name: "empty_right", x: buf[:8], y: buf[:0], wantAny: false, wantInext: false},
		{name: "disjoint_allocs", x: buf[:16], y: other[:16], wantAny: false, wantInext: false},
		{name: "adjacent_non_overlapping", x: buf[:16], y: buf[16:32], wantAny: false, wantInext: false},
		{name: "exact_same_slice", x: buf[4:20], y: buf[4:20], wantAny: true, wantInext: false},
		{name: "same_start_diff_len", x: buf[4:12], y: buf[4:20], wantAny: true, wantInext: false},
		{name: "partial_overlap_shift_right", x: buf[0:16], y: buf[8:24], wantAny: true, wantInext: true},
		{name: "partial_overlap_shift_left", x: buf[8:24], y: buf[0:16], wantAny: true, wantInext: true},
		{name: "single_byte_overlap", x: buf[0:9], y: buf[8:16], wantAny: true, wantInext: true},
		{name: "contained_offset", x: buf[0:32], y: buf[4:12], wantAny: true, wantInext: true},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := slicealias.AnyOverlap(tc.x, tc.y); got != tc.wantAny {
				t.Fatalf("AnyOverlap = %v, want %v", got, tc.wantAny)
			}
			if got := slicealias.InexactOverlap(tc.x, tc.y); got != tc.wantInext {
				t.Fatalf("InexactOverlap = %v, want %v", got, tc.wantInext)
			}
		})
	}
}
