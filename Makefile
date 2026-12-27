GO_BUILD_FLAGS ?=

.PHONY: build test test-purego test-race check-bce ctaudit edgegen pqcgen pqctv pqctv-ci smt-asm smt-asm-ci lean4 lean4-ci gobra gobra-ci cryptoline cryptoline-ci binsec binsec-ci proverif proverif-ci audit-reproduce

build:
	CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...
	cd conservative && CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...
	cd exp && CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...
	cd tools/pqcgen && CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...
	cd tools/pqctv && CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...
	cd tools/ctaudit && CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...

test:
	CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...
	CGO_ENABLED=0 go test -tags=pqckat $(GO_BUILD_FLAGS) ./...
	cd conservative && CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...
	cd conservative && CGO_ENABLED=0 go test -tags=pqckat $(GO_BUILD_FLAGS) ./...
	cd exp && CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...
	cd test/diffuzz && CGO_ENABLED=0 go test -tags=pqckat $(GO_BUILD_FLAGS) ./...
	cd tools/pqcgen && CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...
	cd tools/pqctv && CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...
	cd tools/ctaudit && CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...

test-purego:
	CGO_ENABLED=0 go test -tags=purego,pqckat $(GO_BUILD_FLAGS) ./...
	cd conservative && CGO_ENABLED=0 go test -tags=purego,pqckat $(GO_BUILD_FLAGS) ./...
	cd exp && CGO_ENABLED=0 go test -tags=purego $(GO_BUILD_FLAGS) ./...

test-race:
	go test -race $(GO_BUILD_FLAGS) ./...
	cd conservative && go test -race $(GO_BUILD_FLAGS) ./...
	cd exp && go test -race $(GO_BUILD_FLAGS) ./...
	cd tools/pqcgen && go test -race $(GO_BUILD_FLAGS) ./...
	cd tools/pqctv && go test -race $(GO_BUILD_FLAGS) ./...
	cd tools/ctaudit && go test -race $(GO_BUILD_FLAGS) ./...

pqcgen:
	cd tools/pqcgen && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . ../..
	cd tools/pqcgen && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . protocol --spec-dir ../../spec/protocol --repo-root ../..

check-bce:
	cd tools/ctaudit && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . check-bce ../..

ctaudit:
	cd tools/ctaudit && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . all ../..

edgegen:
	cd tools/ctaudit && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . edgegen ../..

pqctv:
	cd tools/pqctv && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . verify ../..

pqctv-ci:
	cd tools/pqctv && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . verify -require-solvers -require-clang ../..

smt-asm:
	./verify/smt_asm/run_smt_asm.sh

smt-asm-ci:
	./verify/smt_asm/run_smt_asm.sh --require-solvers

gobra:
	./verify/gobra/run_gobra.sh

gobra-ci:
	./verify/gobra/run_gobra.sh --require-tools

cryptoline:
	./verify/cryptoline/verify_cryptoline.sh

cryptoline-ci:
	./verify/cryptoline/verify_cryptoline.sh --require-tools

binsec:
	./verify/binsec/run_binsec.sh

binsec-ci:
	./verify/binsec/run_binsec.sh --require-tools

proverif:
	./verify/proverif/run_proverif.sh

proverif-ci:
	./verify/proverif/run_proverif.sh --require-tools

lean4:
	@bash -euo pipefail -c ' \
	if grep -rnE "(native_decide|@\[implemented_by|@\[extern|(^|[^A-Za-z0-9_])unsafe([^A-Za-z0-9_]|$$))" spec/lean4/Spec >/dev/null 2>&1; then echo "lean4: found forbidden native_decide/implemented_by/extern/unsafe in spec/lean4/Spec" >&2; exit 1; fi; \
	if command -v lake >/dev/null 2>&1; then \
		$(MAKE) lean4-ci; \
	else \
		if grep -rnw "sorry" spec/lean4/Spec >/dev/null 2>&1; then echo "lean4: found sorry in spec/lean4/Spec" >&2; exit 1; fi; \
		if grep -rnE "^[[:space:]]*axiom[[:space:]]" spec/lean4/Spec >/dev/null 2>&1; then echo "lean4: found axiom in spec/lean4/Spec" >&2; exit 1; fi; \
		test -s spec/generated/scalar_mvp.smt2 && test -s spec/generated/scalar_mvp.cl && test -s spec/generated/phase2_scalar.smt2 && test -s spec/generated/phase2_scalar.cl && test -s spec/generated/phase3_scalar.smt2; \
		echo "lean4: lake not in PATH; verified 0 sorry/axiom/unsafe/native_decide and non-empty committed spec/generated artifacts"; \
	fi'

lean4-ci:
	@bash -euo pipefail -c ' \
	if grep -rnE "(native_decide|@\[implemented_by|@\[extern|(^|[^A-Za-z0-9_])unsafe([^A-Za-z0-9_]|$$))" spec/lean4/Spec >/dev/null 2>&1; then echo "lean4-ci: found forbidden native_decide/implemented_by/extern/unsafe in spec/lean4/Spec" >&2; exit 1; fi; \
	cd spec/lean4; \
	lake clean; \
	OUT="$$(lake build 2>&1)" || { printf "%s\n" "$$OUT"; exit 1; }; \
	printf "%s\n" "$$OUT"; \
	if printf "%s\n" "$$OUT" | grep -qF "declaration uses '\''sorry'\''"; then echo "lean4-ci: found sorry in lake build output" >&2; exit 1; fi; \
	printf "%s\n" "$$OUT" | python3 -c "import glob,re,sys; allowed={\"propext\",\"Classical.choice\",\"Quot.sound\",\"Lean.ofReduceBool\",\"Lean.trustCompiler\"}; text=sys.stdin.read(); deps=list(re.finditer(r\"'\''([A-Za-z0-9_.]+)'\'' depends on axioms: \[([^\]]*)\]\", text)); none=list(re.finditer(r\"'\''([A-Za-z0-9_.]+)'\'' does not depend on any axioms\", text)); total=len(deps)+len(none); sys.exit(f\"expected >= 114 #print axioms lines, got {total}\") if total < 114 else None; bad=[a for m in deps for a in re.findall(r\"[A-Za-z0-9_.]+\", m.group(2)) if a not in allowed]; sys.exit(f\"disallowed Lean axioms: {sorted(set(bad))}\") if bad else None; printed={m.group(1) for m in deps}|{m.group(1) for m in none}; declared=set(); [((m0:=re.match(r\"^\s*namespace\s+([A-Za-z0-9_.]+)\", line)) and ns.append(m0.group(1)), (m1:=re.match(r\"^\s*end\s+([A-Za-z0-9_.]+)\", line)) and ns and ns[-1]==m1.group(1) and ns.pop(), (m2:=re.match(r\"^(?!\s*private\s+)\s*theorem\s+([A-Za-z0-9_.]+)\", line)) and declared.add(\".\".join(ns+[m2.group(1)]) if ns else m2.group(1))) for p in sorted(glob.glob(\"Spec/*.lean\")) for ns in [[]] for line in open(p)]; missing=sorted(declared-printed); sys.exit(f\"theorems missing #print axioms ({len(missing)}): {missing[:10]}\") if missing else None"; \
	lake exe export_artifacts'

audit-reproduce:
	./scripts/reproduce_audit.sh
