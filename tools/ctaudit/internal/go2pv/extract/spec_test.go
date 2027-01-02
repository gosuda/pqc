package extract

import "testing"

func TestYAML12ScalarUnquotingParity(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{`"\\.//^\\"`, `\.//^\`},
		{`"\\.//^\\" # inline comment`, `\.//^\`},
		{`"slash\/zero\0hex\x2e"`, "slash/zero\x00hex."},
		{`'single''quoted' # comment`, `single'quoted`},
		{`plain-val # trailing comment`, `plain-val`},
		{`# comment only`, ``},
	}
	for _, tc := range cases {
		got, err := unquoteYAMLScalar(tc.in)
		if err != nil {
			t.Fatalf("unquoteYAMLScalar(%q) unexpected error: %v", tc.in, err)
		}
		if got != tc.want {
			t.Errorf("unquoteYAMLScalar(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestYAML12ValidationErrors(t *testing.T) {
	badScalars := []string{
		`"unterminated`,
		`'unterminated`,
		`"valid"trailing`,
		`'valid'trailing`,
		`"bad\qescape"`,
		`"short\x2"`,
	}
	for _, s := range badScalars {
		if _, err := unquoteYAMLScalar(s); err == nil {
			t.Errorf("unquoteYAMLScalar(%q) unexpectedly succeeded", s)
		}
	}

	if _, err := parseProtocolYAML("tab.yml", "family: test\ndomains:\n\tk: v\n"); err == nil {
		t.Error("parseProtocolYAML accepted tab indentation")
	}
	if _, err := parseProtocolYAML("dup.yml", "family: test\ndomains:\n  a: x\n  a: y\n"); err == nil {
		t.Error("parseProtocolYAML accepted duplicate domain key")
	}
}
