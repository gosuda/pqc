package audit

import (
	"strings"
	"testing"
)

func TestMemSafeNegativePredicate(t *testing.T) {
	for _, tc := range []struct {
		name, predicate, caller, finding string
	}{
		{"guarded", "if x == nil { return true }; return flag", "if !missing(r, flag) { r.Run() }", ""},
		{"alternate-false", "if flag { return false }; if x == nil { return true }; return false", "if !missing(r, flag) { r.Run() }", "nil-iface-call"},
		{"unknown", "if x == nil { return flag }; return false", "if !missing(r, flag) { r.Run() }", "nil-iface-call"},
		{"typed-nil", "if x == nil { return true }; return false", "if !missing(ptr, flag) { _ = *ptr }", "nil-deref"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := `package predicate
 type Runner interface{ Run() }
 func missing(x any, flag bool) bool { ` + tc.predicate + ` }
 func Use(r Runner, ptr *int, flag bool) { ` + tc.caller + ` }
 `
			root := makeMemSafeRepo(t, "", map[string]string{"predicate.go": src})
			err := CheckMemSafe(t.Context(), root)
			if tc.finding == "" {
				if err != nil {
					t.Fatal(err)
				}
				return
			}
			if err == nil || !strings.Contains(err.Error(), "["+tc.finding+"]") {
				t.Fatalf("expected %s, got %v", tc.finding, err)
			}
		})
	}
}
