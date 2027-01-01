package pqcfile

import (
	"errors"
	"strings"
	"testing"
)

func TestDurabilityErrorWithNoCause(t *testing.T) {
	for _, err := range []*DurabilityError{nil, {}} {
		if errors.Unwrap(err) != nil || !strings.Contains(err.Error(), "result published") {
			t.Fatalf("expected publication status and no underlying cause: %v", err)
		}
	}
}
