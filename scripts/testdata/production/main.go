// This program links the same registry and ML-KEM entry points as a baseline
// consumer. Build it with scripts/check_production.sh, not as a test binary.
package main

import (
	"bytes"
	"crypto/fips140"
	"fmt"
	"log"
	"runtime/debug"
	"strings"

	"gosuda.org/pqc"
	"gosuda.org/pqc/kem/mlkem"
	"gosuda.org/pqc/registry"
)

func main() {
	if !fips140.Enabled() || !strings.HasPrefix(fips140.Version(), "v") {
		log.Fatal("expected FIPS mode and a frozen cryptographic module")
	}
	info, ok := debug.ReadBuildInfo()
	if !ok {
		log.Fatal("no module build information")
	}
	var frozen string
	for _, s := range info.Settings {
		if s.Key == "GOFIPS140" {
			frozen = s.Value
		}
	}
	if frozen != fips140.Version() && !strings.HasPrefix(frozen, fips140.Version()+"-") {
		log.Fatalf("frozen module %q disagrees with runtime %q", frozen, fips140.Version())
	}
	checkRegistry()
	for _, p := range []mlkem.Parameters{mlkem.MLKEM768(), mlkem.MLKEM1024()} {
		checkKEM(p)
	}
	fmt.Printf("production probe: %s, GOFIPS140=%s, ML-KEM-768/1024 passed\n", info.GoVersion, frozen)
}

func checkRegistry() {
	b := registry.NewBuilder()
	if err := b.AddBaseline(); err != nil {
		log.Fatal(err)
	}
	r := b.Build()
	ids := [...]pqc.SuiteID{0x11, 0x12, 0x13, 0x21, 0x22, 0x31, 0x32, 0x41, 0x42}
	if len(r.List()) != len(ids) {
		log.Fatal("unexpected baseline suite count")
	}
	for _, id := range ids {
		if _, ok := r.Lookup(id); !ok {
			log.Fatalf("missing baseline suite %x", id)
		}
	}
}

func checkKEM(p mlkem.Parameters) {
	sk, err := mlkem.GenerateKey(p)
	if err != nil {
		log.Fatal(err)
	}
	defer sk.Destroy()
	ss, ct, err := sk.PublicKey().Encapsulate()
	if err != nil {
		log.Fatal(err)
	}
	defer clear(ss)
	got, err := sk.Decapsulate(ct)
	defer clear(got)
	if err != nil || len(ss) != p.SharedKeySize() || !bytes.Equal(ss, got) {
		log.Fatalf("%s encapsulation mismatch: %v", p, err)
	}
}
