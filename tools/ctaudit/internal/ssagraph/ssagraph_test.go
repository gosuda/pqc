package ssagraph

import (
	"path/filepath"
	"slices"
	"testing"
)

func repoRoot(t *testing.T) string {
	t.Helper()
	abs, err := filepath.Abs(filepath.Join("..", "..", "..", ".."))
	if err != nil {
		t.Fatalf("resolve repo root: %v", err)
	}
	return abs
}

func TestBuildConfigEnvDeterminism(t *testing.T) {
	cfg := BuildConfig("linux", "amd64", []string{"purego"})
	want := []string{
		"GOWORK=off",
		"CGO_ENABLED=0",
		"GOFIPS140=off",
		"GOEXPERIMENT=",
		"GOOS=linux",
		"GOARCH=amd64",
	}
	for _, kv := range want {
		if !slices.Contains(cfg.Env, kv) {
			t.Errorf("BuildConfig missing required env %q", kv)
		}
	}
	if !slices.Contains(cfg.BuildFlags, "-mod=readonly") || !slices.Contains(cfg.BuildFlags, "-tags=purego") {
		t.Errorf("unexpected BuildFlags: %v", cfg.BuildFlags)
	}
}

func TestBuildVTAAndTransparentClosureReachability(t *testing.T) {
	root := repoRoot(t)
	cfg := BuildConfig("linux", "amd64", nil)
	g, err := BuildVTA("ssagraph-test", root, cfg, "./authbox", "./kem/hybrid/xwing")
	if err != nil {
		t.Fatalf("BuildVTA: %v", err)
	}

	if got := CanonicalSSAName(nil); got != "" {
		t.Fatalf("CanonicalSSAName(nil) = %q, want empty", got)
	}

	// authbox.(*SigningKey).SealTo invokes computeSingleBind inside secretmem.Do closure.
	reached, err := g.Reachable([]string{
		ModulePath + "/authbox.(*SigningKey).SealTo",
		ModulePath + "/kem/hybrid/xwing.(*PublicKey).Encapsulate",
	})
	if err != nil {
		t.Fatalf("Reachable: %v", err)
	}
	assertReachableSymbols(t, reached, []string{
		ModulePath + "/authbox.computeSingleBind",
		ModulePath + "/kem/hybrid/xwing.combineSharedSecret",
		ModulePath + "/kem/hybrid/xwing.buildXWingCombinerInputCore",
	})
	assertWrapperClassification(t, g)

	// Missing root must fail closed.
	if _, err := g.Reachable([]string{ModulePath + "/authbox.NonExistentSymbol"}); err == nil {
		t.Fatal("Reachable unexpectedly succeeded for unknown symbol")
	}
}

func assertReachableSymbols(t *testing.T, reached map[string]bool, syms []string) {
	t.Helper()
	for _, wantSym := range syms {
		if !reached[wantSym] {
			t.Errorf("expected VTA reachability for %s", wantSym)
		}
	}
}

func assertWrapperClassification(t *testing.T, g *Graph) {
	t.Helper()
	wrappers := g.ByName[ModulePath+"/internal/secretmem.Do"]
	if len(wrappers) == 0 || !IsTransparentClosureWrapper(wrappers[0]) {
		t.Fatalf("expected %s/internal/secretmem.Do to be classified as transparent closure wrapper", ModulePath)
	}
	if IsTransparentClosureWrapper(nil) {
		t.Fatal("IsTransparentClosureWrapper(nil) = true, want false")
	}
}
