GO_BUILD_FLAGS ?=

.PHONY: build test test-purego test-race check-bce ctaudit edgegen pqcgen go2pv go2pv-check go2lean go2lean-check pqctv pqctv-ci smt-asm smt-asm-ci lean4 lean4-ci lean4-specs-ci lean4-refinement-ci gobra gobra-ci gobra-core-ci gobra-stateful-ci gobra-cascade-exp-ci cryptoline cryptoline-ci binsec binsec-ci binsec-core-ci binsec-conservative-ci binsec-exp-ci proverif proverif-ci cryptoverif cryptoverif-ci audit-reproduce

build:
	CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...
	cd tools/pqcgen && CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...
	cd tools/pqctv && CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...
	cd tools/ctaudit && CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...
	cd tools/go2lean && CGO_ENABLED=0 go build $(GO_BUILD_FLAGS) ./...

test:
	CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...
	CGO_ENABLED=0 go test -tags=pqckat $(GO_BUILD_FLAGS) ./...
	cd test/diffuzz && CGO_ENABLED=0 go test -tags=pqckat $(GO_BUILD_FLAGS) ./...
	cd tools/pqcgen && CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...
	cd tools/pqctv && CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...
	cd tools/ctaudit && CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...
	cd tools/go2lean && CGO_ENABLED=0 go test $(GO_BUILD_FLAGS) ./...

test-purego:
	CGO_ENABLED=0 go test -tags=purego,pqckat $(GO_BUILD_FLAGS) ./...

test-race:
	go test -race $(GO_BUILD_FLAGS) ./...
	cd tools/pqcgen && go test -race $(GO_BUILD_FLAGS) ./...
	cd tools/pqctv && go test -race $(GO_BUILD_FLAGS) ./...
	cd tools/ctaudit && go test -race $(GO_BUILD_FLAGS) ./...
	cd tools/go2lean && go test -race $(GO_BUILD_FLAGS) ./...

pqcgen:
	cd tools/pqcgen && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . ../..
	cd tools/pqcgen && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . protocol --spec-dir ../../spec/protocol --repo-root ../..

go2pv:
	cd tools/ctaudit && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) ./cmd/go2pv generate --repo-root ../..

go2pv-check:
	cd tools/ctaudit && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) ./cmd/go2pv verify --repo-root ../..

go2lean:
	cd tools/go2lean && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . generate --config ../../verify/go2lean.yml --repo-root ../.. --out ../../spec/lean4/Spec/GoModel

go2lean-check:
	cd tools/go2lean && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . verify-soundness --config ../../verify/go2lean.yml --repo-root ../..

check-bce:
	cd tools/ctaudit && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . check-bce ../..

ctaudit:
	cd tools/ctaudit && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) . all ../..
	cd tools/ctaudit && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) ./cmd/productionpaths -manifest ../../verify/production.yml -check-reachability
	cd tools/ctaudit && CGO_ENABLED=0 go run $(GO_BUILD_FLAGS) ./cmd/go2pv verify --repo-root ../..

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

gobra-core-ci:
	./verify/gobra/run_gobra.sh --shard core --require-tools

gobra-stateful-ci:
	./verify/gobra/run_gobra.sh --shard stateful --require-tools

gobra-cascade-exp-ci:
	./verify/gobra/run_gobra.sh --shard cascade_exp --require-tools

cryptoline:
	./verify/cryptoline/verify_cryptoline.sh

cryptoline-ci:
	./verify/cryptoline/verify_cryptoline.sh --require-tools

binsec:
	./verify/binsec/run_binsec.sh

binsec-ci:
	./verify/binsec/run_binsec.sh --require-tools

binsec-core-ci:
	./verify/binsec/run_binsec.sh --shard core --require-tools

binsec-conservative-ci:
	./verify/binsec/run_binsec.sh --shard conservative --require-tools

binsec-exp-ci:
	./verify/binsec/run_binsec.sh --shard exp --require-tools

proverif:
	./verify/proverif/run_proverif.sh

proverif-ci:
	./verify/proverif/run_proverif.sh --require-tools

cryptoverif:
	./verify/cryptoverif/run_cryptoverif.sh

cryptoverif-ci:
	./verify/cryptoverif/run_cryptoverif.sh --require-tools

lean4:
	@bash -euo pipefail -c ' \
	if ! find spec/lean4/Spec -type f -name "*.lean" -print0 | xargs -0 awk '\''{ line = $$0; sub(/--.*/, "", line); if (line ~ /(^|[^A-Za-z0-9_])(native_decide|unsafe|implemented_by|extern|sorry|partial|opaque|admit|ofReduceBool|reduceBool|trustCompiler|addDecl|axiomDecl)([^A-Za-z0-9_]|$$)/ || line ~ /^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((private|protected|scoped|local)[[:space:]]+)*axiom([^A-Za-z0-9_]|$$)/ || line ~ /^[[:space:]]*import[[:space:]]+Lean([^A-Za-z0-9_]|$$)/) { print FILENAME ":" FNR ":" $$0 > "/dev/stderr"; bad = 1 } } END { if (NR == 0) { print "lean4: no .lean files found under spec/lean4/Spec" > "/dev/stderr"; exit 1 } exit bad }'\''; then echo "lean4: found forbidden soundness token or import Lean in spec/lean4/Spec" >&2; exit 1; fi; \
	if command -v lake >/dev/null 2>&1; then \
		$(MAKE) lean4-ci; \
	else \
		test -s spec/generated/scalar_mvp.smt2 && test -s spec/generated/scalar_mvp.cl && test -s spec/generated/phase2_scalar.smt2 && test -s spec/generated/phase2_scalar.cl && test -s spec/generated/phase3_scalar.smt2 && test -s spec/generated/simd_contracts.json && test -s spec/generated/aegis_asm.smt2 && test -s spec/generated/keccak_rc.smt2 && test -s spec/generated/root_bitops.smt2; \
		test -s spec/lean4/Spec/GoModel.lean && test -s spec/lean4/Spec/GoModel/Runtime.lean && test -s spec/lean4/Spec/GoModel/StdCrypto.lean && test -s spec/lean4/Spec/VerifyGoModels.lean; \
		PYTHONDONTWRITEBYTECODE=1 python3 scripts/check_lean_nonvacuity.py --require-refinement-lib; \
		PYTHONDONTWRITEBYTECODE=1 python3 -m unittest scripts/test_check_lean_nonvacuity.py; \
		PYTHONDONTWRITEBYTECODE=1 python3 verify/cryptoline/check_simd_export_parity.py; \
		echo "lean4: lake not in PATH; verified 0 forbidden soundness tokens or import Lean, 4-rule non-vacuity gate, and non-empty committed spec/generated and Spec/GoModel artifacts"; \
	fi'

lean4-ci:
	./scripts/lean4_ci.sh

lean4-specs-ci:
	./scripts/lean4_ci.sh --specs

lean4-refinement-ci:
	./scripts/lean4_ci.sh --refinement

audit-reproduce:
	./scripts/reproduce_audit.sh
