#!/usr/bin/env bash
set -euo pipefail

# Single-command external audit reproduction script for gosuda.org/pqc.
# Reproduces Lean 4 proofs/artifacts, tools/pqctv, Gobra, CryptoLine, Binsec/Rel,
# ProVerif, CryptoVerif, tools/ctaudit, and two-path deterministic reproducible
# builds across tools and the single root cryptographic library module (gosuda.org/pqc).

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
REQUIRE_EXTERNAL=0
OUT_DIR=""
JSON_OUTPUT=0
SKIP_PQCTV=0
SKIP_SMT_ASM=0
SKIP_CRYPTOVERIF=0
SKIP_CTAUDIT=0

while [ "$#" -gt 0 ]; do
	case "$1" in
		--require-external-tools)
			REQUIRE_EXTERNAL=1
			shift
			;;
		--json)
			JSON_OUTPUT=1
			shift
			;;
		--skip-pqctv)
			SKIP_PQCTV=1
			shift
			;;
		--skip-smt-asm)
			SKIP_SMT_ASM=1
			shift
			;;
		--skip-cryptoverif)
			SKIP_CRYPTOVERIF=1
			shift
			;;
		--skip-ctaudit)
			SKIP_CTAUDIT=1
			shift
			;;
		--out)
			if [ "$#" -lt 2 ]; then
				echo "reproduce_audit: --out requires a directory argument" >&2
				exit 2
			fi
			OUT_DIR="$2"
			shift 2
			;;
		*)
			echo "usage: $0 [--require-external-tools] [--out <dir>] [--json] [--skip-pqctv] [--skip-smt-asm] [--skip-cryptoverif] [--skip-ctaudit]" >&2
			exit 2
			;;
	esac
done

GO_BUILD_FLAGS=(-trimpath -buildvcs=false -ldflags="-buildid=")
TMP_BASE="${TMPDIR:-/tmp}"
TMP_BASE="${TMP_BASE%/}"
WORK_TMP="$(mktemp -d "$TMP_BASE/pqc-audit-XXXXXX")"
trap 'rm -rf "$WORK_TMP"' EXIT

SUMMARY_FILE="$WORK_TMP/audit-summary.txt"
: > "$SUMMARY_FILE"
LAYER_IDS=()
LAYER_LABELS=()
LAYER_STATUSES=()
LAYER_RESULTS=()

log_step() {
	if [ "$JSON_OUTPUT" -eq 1 ]; then
		printf "[audit] %s\n" "$1" >&2
	else
		printf "[audit] %s\n" "$1"
	fi
	printf "%s\n" "$1" >> "$SUMMARY_FILE"
}

emit_receipt_json() {
	local overall_status="$1"
	local commit_sha go_ver ts_utc
	commit_sha="$(git -C "$REPO_ROOT" rev-parse HEAD 2>/dev/null || printf "unknown")"
	go_ver="$(go env GOVERSION 2>/dev/null || printf "unknown")"
	ts_utc="$(date -u +"%Y-%m-%dT%H:%M:%SZ")"

	printf '{\n'
	printf '  "commit_sha": "%s",\n' "$commit_sha"
	printf '  "go_version": "%s",\n' "$go_ver"
	printf '  "timestamp_utc": "%s",\n' "$ts_utc"
	printf '  "status": "%s",\n' "$overall_status"
	printf '  "layers": [\n'
	local i=0
	local n="${#LAYER_IDS[@]}"
	while [ "$i" -lt "$n" ]; do
		local comma=","
		if [ "$i" -eq $((n - 1)) ]; then
			comma=""
		fi
		printf '    {"layer": "%s", "label": "%s", "status": "%s", "result": "%s"}%s\n' \
			"${LAYER_IDS[$i]}" "${LAYER_LABELS[$i]}" "${LAYER_STATUSES[$i]}" "${LAYER_RESULTS[$i]}" "$comma"
		i=$((i + 1))
	done
	printf '  ]\n'
	printf '}\n'
}

sha256_file() {
	if command -v sha256sum >/dev/null 2>&1; then
		sha256sum "$1" | awk '{print $1}'
	else
		shasum -a 256 "$1" | awk '{print $1}'
	fi
}

check_lean4() {
	# Always confirm committed Lean 4 specs contain zero sorry, partial, unauthorized axiom
	# declarations, or escape hatches, and that committed exported artifacts exist and are non-empty.
	if ! find "$REPO_ROOT/spec/lean4/Spec" -type f -name '*.lean' -print0 | xargs -0 awk '
		{
			line = $0
			sub(/--.*/, "", line)
			if (line ~ /(^|[^A-Za-z0-9_])(sorry|partial|opaque|admit|ofReduceBool|reduceBool|trustCompiler|addDecl|axiomDecl)([^A-Za-z0-9_]|$)/) {
				print FILENAME ":" FNR ":" $0 > "/dev/stderr"
				bad = 1
			}
			if (line ~ /^[[:space:]]*(@\[[^]]*\][[:space:]]*)*((private|protected|scoped|local)[[:space:]]+)*axiom([^A-Za-z0-9_]|$)/) {
				print FILENAME ":" FNR ":" $0 > "/dev/stderr"
				bad = 1
			}
			if (line ~ /(^|[^A-Za-z0-9_])(native_decide|unsafe|implemented_by|extern)([^A-Za-z0-9_]|$)/) {
				print FILENAME ":" FNR ":" $0 > "/dev/stderr"
				bad = 1
			}
			if (line ~ /^[[:space:]]*import[[:space:]]+Lean([^A-Za-z0-9_]|$)/) {
				print FILENAME ":" FNR ":" $0 > "/dev/stderr"
				bad = 1
			}
		}
		END {
			if (NR == 0) {
				print "reproduce_audit: no .lean files found under spec/lean4/Spec" > "/dev/stderr"
				exit 1
			}
			exit bad
		}
	'; then
		echo "reproduce_audit: found forbidden soundness token or import Lean in spec/lean4/Spec" >&2
		return 1
	fi
	for req in \
		"$REPO_ROOT/spec/generated/scalar_mvp.smt2" \
		"$REPO_ROOT/spec/generated/scalar_mvp.cl" \
		"$REPO_ROOT/spec/generated/phase2_scalar.smt2" \
		"$REPO_ROOT/spec/generated/phase2_scalar.cl" \
		"$REPO_ROOT/spec/generated/phase3_scalar.smt2" \
		"$REPO_ROOT/spec/generated/simd_contracts.json" \
		"$REPO_ROOT/spec/generated/aegis_asm.smt2" \
		"$REPO_ROOT/spec/generated/keccak_rc.smt2" \
		"$REPO_ROOT/spec/generated/root_bitops.smt2" \
		"$REPO_ROOT/spec/lean4/Spec/GoModel.lean" \
		"$REPO_ROOT/spec/lean4/Spec/GoModel/Runtime.lean" \
		"$REPO_ROOT/spec/lean4/Spec/GoModel/StdCrypto.lean" \
		"$REPO_ROOT/spec/lean4/Spec/VerifyGoModels.lean" \
		"$REPO_ROOT/spec/lean4/Spec/Refinement/RootKEMSign.lean" \
		"$REPO_ROOT/spec/lean4/Spec/Refinement/RootCurveAEAD.lean" \
		"$REPO_ROOT/spec/lean4/Spec/Refinement/RootProtocols.lean" \
		"$REPO_ROOT/spec/lean4/Spec/Refinement/Conservative.lean" \
		"$REPO_ROOT/spec/lean4/Spec/Refinement/ExpSigs.lean"; do
		if [ ! -s "$req" ]; then
			echo "reproduce_audit: missing or empty committed artifact: $req" >&2
			return 1
		fi
	done
	PYTHONDONTWRITEBYTECODE=1 python3 "$REPO_ROOT/scripts/check_lean_nonvacuity.py" --require-refinement-lib
	PYTHONDONTWRITEBYTECODE=1 python3 -m unittest "$REPO_ROOT/scripts/test_check_lean_nonvacuity.py"
	if [ "$REQUIRE_EXTERNAL" -eq 1 ]; then
		if ! command -v lake >/dev/null 2>&1; then
			echo "reproduce_audit: lake not found in PATH (--require-external-tools)" >&2
			return 1
		fi
		(cd "$REPO_ROOT" && make lean4-ci)
	else
		(cd "$REPO_ROOT" && make lean4)
	fi
}

check_go2lean() {
	(cd "$REPO_ROOT" && make go2lean-check) || return 1

	local drift_root="$WORK_TMP/go2lean-drift"
	local gen_dir="$drift_root/GoModel"
	local gen_umbrella="$drift_root/GoModel.lean"
	rm -rf "$drift_root"
	mkdir -p "$gen_dir"

	(cd "$REPO_ROOT/tools/go2lean" && CGO_ENABLED=0 GOWORK=off go run . generate \
		--config "$REPO_ROOT/verify/go2lean.yml" \
		--repo-root "$REPO_ROOT" \
		--out "$gen_dir" \
		--umbrella "$gen_umbrella") || return 1

	if ! diff -u "$REPO_ROOT/spec/lean4/Spec/GoModel.lean" "$gen_umbrella"; then
		echo "reproduce_audit: drift detected in spec/lean4/Spec/GoModel.lean" >&2
		return 1
	fi

	local committed_list="$drift_root/committed.list"
	local generated_list="$drift_root/generated.list"
	(cd "$REPO_ROOT/spec/lean4/Spec/GoModel" && \
		find . -maxdepth 1 -type f -name '*.lean' -exec basename {} \; | \
		awk '$0 != "Runtime.lean" && $0 != "StdCrypto.lean"' | \
		LC_ALL=C sort) > "$committed_list"
	(cd "$gen_dir" && \
		find . -maxdepth 1 -type f -name '*.lean' -exec basename {} \; | \
		LC_ALL=C sort) > "$generated_list"

	if [ ! -s "$generated_list" ]; then
		echo "reproduce_audit: go2lean generated 0 unit .lean files" >&2
		return 1
	fi
	if ! diff -u "$committed_list" "$generated_list"; then
		echo "reproduce_audit: spec/lean4/Spec/GoModel/ file set mismatch (missing or orphan .lean files)" >&2
		return 1
	fi

	local nested_lean
	nested_lean="$(find "$REPO_ROOT/spec/lean4/Spec/GoModel" -mindepth 2 -type f -name '*.lean')"
	if [ -n "$nested_lean" ]; then
		echo "reproduce_audit: unexpected nested .lean files under spec/lean4/Spec/GoModel: $nested_lean" >&2
		return 1
	fi

	local fname
	while IFS= read -r fname; do
		if ! diff -u "$REPO_ROOT/spec/lean4/Spec/GoModel/$fname" "$gen_dir/$fname"; then
			echo "reproduce_audit: drift detected in spec/lean4/Spec/GoModel/$fname" >&2
			return 1
		fi
	done < "$generated_list"
}

check_go2pv() {
	(cd "$REPO_ROOT" && make go2pv-check) || return 1

	local drift_root="$WORK_TMP/go2pv-drift"
	local gen_dir="$drift_root/generated"
	rm -rf "$drift_root"
	mkdir -p "$gen_dir"

	(cd "$REPO_ROOT/tools/ctaudit" && CGO_ENABLED=0 GOWORK=off go run "${GO_BUILD_FLAGS[@]}" ./cmd/go2pv generate \
		--repo-root "$REPO_ROOT" \
		--out "$gen_dir") || return 1

	local committed_list="$drift_root/committed.list"
	local generated_list="$drift_root/generated.list"
	(cd "$REPO_ROOT/verify/proverif/generated" && \
		find . -maxdepth 1 -type f -exec basename {} \; | LC_ALL=C sort) > "$committed_list"
	(cd "$gen_dir" && \
		find . -maxdepth 1 -type f -exec basename {} \; | LC_ALL=C sort) > "$generated_list"

	if [ ! -s "$generated_list" ]; then
		echo "reproduce_audit: go2pv generated 0 files" >&2
		return 1
	fi
	if ! diff -u "$committed_list" "$generated_list"; then
		echo "reproduce_audit: verify/proverif/generated/ file set mismatch (missing or orphan files)" >&2
		return 1
	fi

	local nested_pv
	nested_pv="$(find "$REPO_ROOT/verify/proverif/generated" -mindepth 2 -type f)"
	if [ -n "$nested_pv" ]; then
		echo "reproduce_audit: unexpected nested files under verify/proverif/generated: $nested_pv" >&2
		return 1
	fi

	local fname
	while IFS= read -r fname; do
		if ! diff -u "$REPO_ROOT/verify/proverif/generated/$fname" "$gen_dir/$fname"; then
			echo "reproduce_audit: drift detected in verify/proverif/generated/$fname" >&2
			return 1
		fi
	done < "$generated_list"

	PYTHONDONTWRITEBYTECODE=1 python3 "$REPO_ROOT/scripts/check_deviations.py" --root "$REPO_ROOT"
}

check_pqctv() {
	if [ "$REQUIRE_EXTERNAL" -eq 1 ]; then
		(cd "$REPO_ROOT" && make pqctv-ci)
	else
		(cd "$REPO_ROOT" && make pqctv)
	fi
}

check_smt_asm() {
	if [ "$REQUIRE_EXTERNAL" -eq 1 ]; then
		(cd "$REPO_ROOT" && make smt-asm-ci)
	else
		(cd "$REPO_ROOT" && make smt-asm)
	fi
}

check_gobra() {
	if [ "$REQUIRE_EXTERNAL" -eq 1 ]; then
		(cd "$REPO_ROOT" && make gobra-ci)
	else
		(cd "$REPO_ROOT" && make gobra)
	fi
}

check_cryptoline() {
	if [ "$REQUIRE_EXTERNAL" -eq 1 ]; then
		(cd "$REPO_ROOT" && make cryptoline-ci)
	else
		(cd "$REPO_ROOT" && make cryptoline)
	fi
}

check_binsec() {
	if [ "$REQUIRE_EXTERNAL" -eq 1 ]; then
		(cd "$REPO_ROOT" && make binsec-ci)
	else
		(cd "$REPO_ROOT" && make binsec)
	fi
}

check_ctaudit() {
	(cd "$REPO_ROOT" && make ctaudit)
}

check_proverif() {
	if [ "$REQUIRE_EXTERNAL" -eq 1 ]; then
		(cd "$REPO_ROOT" && make proverif-ci)
	else
		(cd "$REPO_ROOT" && make proverif)
	fi
}

check_cryptoverif() {
	if [ "$REQUIRE_EXTERNAL" -eq 1 ]; then
		(cd "$REPO_ROOT" && make cryptoverif-ci)
	else
		(cd "$REPO_ROOT" && make cryptoverif)
	fi
}

verify_reproducible_binary() {
	local label="$1"
	local bin_a="$2"
	local bin_b="$3"

	if [ ! -s "$bin_a" ] || [ ! -s "$bin_b" ]; then
		echo "reproduce_audit: missing or empty built binary for $label" >&2
		return 1
	fi

	local sha_a sha_b
	sha_a="$(sha256_file "$bin_a")" || return 1
	sha_b="$(sha256_file "$bin_b")" || return 1
	if [ -z "$sha_a" ] || [ -z "$sha_b" ]; then
		echo "reproduce_audit: empty sha256 digest for $label" >&2
		return 1
	fi
	printf "repro-build[%s] sha256(alpha)=%s sha256(beta)=%s\n" "$label" "$sha_a" "$sha_b" >> "$SUMMARY_FILE"

	if [ "$sha_a" != "$sha_b" ]; then
		echo "reproduce_audit: reproducible build mismatch for $label: $sha_a != $sha_b" >&2
		return 1
	fi

	# Build pattern list carefully so root containers (HOME=/root -> dirname=/) never match "//".
	local patterns=(-e "$REPO_ROOT" -e "path-alpha" -e "path-beta" -e "Go build ID:")
	if [ -n "${HOME:-}" ] && [ "$HOME" != "/" ]; then
		patterns+=(-e "$HOME")
		local home_root
		home_root="$(dirname "$HOME")"
		if [ -n "$home_root" ] && [ "$home_root" != "/" ]; then
			patterns+=(-e "$home_root/")
		fi
	fi

	if LC_ALL=C grep -aF "${patterns[@]}" "$bin_a" >/dev/null; then
		echo "reproduce_audit: deterministic build check failed: embedded source path or build ID found in $label" >&2
		return 1
	elif [ "$?" -ne 1 ]; then
		echo "reproduce_audit: could not inspect $label" >&2
		return 1
	fi
	local bid
	bid="$(go tool buildid "$bin_a")" || return 1
	if [ -n "$bid" ]; then
		echo "reproduce_audit: deterministic build check failed: non-empty Go buildid in $label: $bid" >&2
		return 1
	fi
	printf "deterministic reproducible build verified [%s]: sha256=%s (0 embedded source paths, 0 build IDs)\n" "$label" "$sha_a"
	printf '%s  %s\n' "$sha_a" "$label" >> "$WORK_TMP/reproducible.sha256"
}

read_gomod_ver() {
	local gomod="$1"
	local mod="$2"
	awk -v m="$mod" '
		{
			sub(/\/\/.*/, "")
			if ($1 == "require" && $2 == "(") { in_req = 1; next }
			if ($1 == "require" && $2 == m && $3 != "") { print $3; exit }
			if (in_req && $1 == ")") { in_req = 0; next }
			if (in_req && $1 == m && $2 != "") { print $2; exit }
		}
	' "$gomod"
}

write_pqc_repro_harness() {
	local harness_dir="$1"
	local src_dir="$2"
	local xcrypto_ver xsys_ver
	xcrypto_ver="$(read_gomod_ver "$src_dir/go.mod" "golang.org/x/crypto")"
	xsys_ver="$(read_gomod_ver "$src_dir/go.mod" "golang.org/x/sys")"
	if [ -z "$xcrypto_ver" ] || [ -z "$xsys_ver" ]; then
		echo "reproduce_audit: failed to derive golang.org/x/crypto or golang.org/x/sys version from $src_dir/go.mod" >&2
		return 1
	fi
	mkdir -p "$harness_dir"
	cat > "$harness_dir/go.mod" <<EOF
module reproharness

go 1.27.0

require gosuda.org/pqc v0.0.0

require (
	golang.org/x/crypto $xcrypto_ver // indirect
	golang.org/x/sys $xsys_ver // indirect
)

replace gosuda.org/pqc => ../src
EOF
	cp "$src_dir/go.sum" "$harness_dir/go.sum"
	cat > "$harness_dir/main.go" <<'EOF'
package main

import (
	"fmt"

	"gosuda.org/pqc/authbox"
	"gosuda.org/pqc/cascade"
	"gosuda.org/pqc/curve/x448"
	"gosuda.org/pqc/sealbox"
	"gosuda.org/pqc/secretbox"
	"gosuda.org/pqc/sign/exp/fndsa"
	"gosuda.org/pqc/suites"
)

func main() {
	sbKey, err := secretbox.Default().GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sbKey.Destroy()
	sbCT, err := sbKey.Seal([]byte("repro"), nil)
	if err != nil {
		panic(err)
	}
	sbPT, err := sbKey.Open(sbCT, nil)
	if err != nil {
		panic(err)
	}
	sealSK, err := sealbox.Default().GenerateKey()
	if err != nil {
		panic(err)
	}
	defer sealSK.Destroy()
	sealCT, err := sealSK.PublicKey().Seal(sbPT, nil)
	if err != nil {
		panic(err)
	}
	sealPT, err := sealSK.Open(sealCT, nil)
	if err != nil {
		panic(err)
	}
	casSuite := cascade.Default()
	cliID, err := casSuite.GenerateIdentity()
	if err != nil {
		panic(err)
	}
	defer cliID.Destroy()
	srvID, err := casSuite.GenerateIdentity()
	if err != nil {
		panic(err)
	}
	defer srvID.Destroy()
	cliHS, err := cascade.NewClient(cascade.ClientConfig{Identity:cliID, Peer:cascade.PinnedPeer(srvID.PublicKey())})
	if err != nil {
		panic(err)
	}
	defer cliHS.Destroy()
	srvHS, err := cascade.NewServer(cascade.ServerConfig{Identity:srvID, Peer:cascade.PinnedPeer(cliID.PublicKey())})
	if err != nil {
		panic(err)
	}
	defer srvHS.Destroy()
	f1, err := cliHS.WriteFlight(nil, nil)
	if err != nil {
		panic(err)
	}
	if _, err := srvHS.ReadFlight(f1); err != nil {
		panic(err)
	}
	f2, err := srvHS.WriteFlight(nil, nil)
	if err != nil {
		panic(err)
	}
	if _, err := cliHS.ReadFlight(f2); err != nil {
		panic(err)
	}
	cliSess, _, err := cliHS.Finish()
	if err != nil {
		panic(err)
	}
	defer cliSess.Destroy()
	srvSess, _, err := srvHS.Finish()
	if err != nil {
		panic(err)
	}
	defer srvSess.Destroy()
	casPkt, err := cliSess.Seal(sealPT, nil)
	if err != nil {
		panic(err)
	}
	_, casPT, err := srvSess.Open(casPkt, nil)
	if err != nil {
		panic(err)
	}
	fmt.Println(
		len(casPT),
		x448.PublicKeySize,
		secretbox.Default().ID(),
		sealbox.Default().ID(),
		authbox.Default().Spec().ID,
		suites.SealBoxConservative().Spec().ID,
		casSuite.ID(),
		fndsa.FNDSA512().PublicKeySize(),
	)
}
EOF
}

check_reproducible_build() {
	local dir_a="$WORK_TMP/path-alpha/src"
	local dir_b="$WORK_TMP/path-beta-longer-dir/src"
	mkdir -p "$dir_a" "$dir_b" || return 1

	# Copy repository source (excluding .git and local Lake build cache) into two distinct filesystem paths.
	(cd "$REPO_ROOT" && tar --exclude='.git' --exclude='spec/lean4/.lake' -cf - .) | (cd "$dir_a" && tar -xf -) || return 1
	(cd "$REPO_ROOT" && tar --exclude='.git' --exclude='spec/lean4/.lake' -cf - .) | (cd "$dir_b" && tar -xf -) || return 1

	# 1. tools/ctaudit binary
	(cd "$dir_a/tools/ctaudit" && CGO_ENABLED=0 GOWORK=off go build "${GO_BUILD_FLAGS[@]}" -o "$WORK_TMP/ctaudit-a" .) || return 1
	(cd "$dir_b/tools/ctaudit" && CGO_ENABLED=0 GOWORK=off go build "${GO_BUILD_FLAGS[@]}" -o "$WORK_TMP/ctaudit-b" .) || return 1
	verify_reproducible_binary "tools/ctaudit" "$WORK_TMP/ctaudit-a" "$WORK_TMP/ctaudit-b" || return 1

	# 2. tools/pqctv binary
	(cd "$dir_a/tools/pqctv" && CGO_ENABLED=0 GOWORK=off go build "${GO_BUILD_FLAGS[@]}" -o "$WORK_TMP/pqctv-a" .) || return 1
	(cd "$dir_b/tools/pqctv" && CGO_ENABLED=0 GOWORK=off go build "${GO_BUILD_FLAGS[@]}" -o "$WORK_TMP/pqctv-b" .) || return 1
	verify_reproducible_binary "tools/pqctv" "$WORK_TMP/pqctv-a" "$WORK_TMP/pqctv-b" || return 1

	# 3. tools/go2lean binary
	(cd "$dir_a/tools/go2lean" && CGO_ENABLED=0 GOWORK=off go build "${GO_BUILD_FLAGS[@]}" -o "$WORK_TMP/go2lean-a" .) || return 1
	(cd "$dir_b/tools/go2lean" && CGO_ENABLED=0 GOWORK=off go build "${GO_BUILD_FLAGS[@]}" -o "$WORK_TMP/go2lean-b" .) || return 1
	verify_reproducible_binary "tools/go2lean" "$WORK_TMP/go2lean-a" "$WORK_TMP/go2lean-b" || return 1

	# 4. Single-module PQC library binary linking core, conservative, cascade, and experimental packages
	local h_a="$WORK_TMP/path-alpha/harness"
	local h_b="$WORK_TMP/path-beta-longer-dir/harness"
	write_pqc_repro_harness "$h_a" "$dir_a" || return 1
	write_pqc_repro_harness "$h_b" "$dir_b" || return 1
	(cd "$h_a" && CGO_ENABLED=0 GOWORK=off go build "${GO_BUILD_FLAGS[@]}" -o "$WORK_TMP/pqc-app-a" .) || return 1
	(cd "$h_b" && CGO_ENABLED=0 GOWORK=off go build "${GO_BUILD_FLAGS[@]}" -o "$WORK_TMP/pqc-app-b" .) || return 1
	verify_reproducible_binary "pqc-library" "$WORK_TMP/pqc-app-a" "$WORK_TMP/pqc-app-b" || return 1
}

layer_mode() {
	local mode="ARTIFACT_CHECK_ONLY"
	if [ "$REQUIRE_EXTERNAL" -eq 1 ]; then
		mode="LIVE_PROVED"
	else
		local all_present=1
		for cmd in "$@"; do
			if ! command -v "$cmd" >/dev/null 2>&1; then
				all_present=0
				break
			fi
		done
		if [ "$all_present" -eq 1 ]; then
			mode="LIVE_PROVED"
		fi
	fi
	printf "%s" "$mode"
}

run_layer() {
	local layer_id="$1"
	local label="$2"
	local mode="$3"
	shift 3
	log_step "START: $label [$mode]"
	local rc=0
	if [ "$JSON_OUTPUT" -eq 1 ]; then
		"$@" >&2 || rc=$?
	else
		"$@" || rc=$?
	fi
	LAYER_IDS+=("$layer_id")
	LAYER_LABELS+=("$label")
	LAYER_STATUSES+=("$mode")
	if [ "$rc" -eq 0 ]; then
		LAYER_RESULTS+=("PASS")
		log_step "PASS:  $label [$mode]"
	else
		LAYER_RESULTS+=("FAIL")
		log_step "FAIL:  $label [$mode]"
		if [ -n "$OUT_DIR" ]; then
			mkdir -p "$OUT_DIR"
			cp "$SUMMARY_FILE" "$OUT_DIR/audit-summary.txt"
			emit_receipt_json "FAIL" > "$OUT_DIR/audit-receipt.json"
		fi
		if [ "$JSON_OUTPUT" -eq 1 ]; then
			emit_receipt_json "FAIL"
		fi
		exit 1
	fi
}

run_layer "lean4" "Layer 0 Lean 4" "$(layer_mode lake)" check_lean4
run_layer "go2lean" "Layer 0b tools/go2lean" "LIVE_PROVED" check_go2lean
run_layer "go2pv" "Layer 5b tools/ctaudit/cmd/go2pv and deviations" "LIVE_PROVED" check_go2pv
if [ "$SKIP_PQCTV" -eq 0 ]; then
	run_layer "pqctv" "Layer 2 tools/pqctv" "$(layer_mode bitwuzla z3 clang)" check_pqctv
fi
if [ "$SKIP_SMT_ASM" -eq 0 ]; then
	run_layer "smt_asm" "Layer 3 smt-asm" "$(layer_mode bitwuzla z3)" check_smt_asm
fi
run_layer "gobra" "Layer 1 Gobra" "$(layer_mode gobra)" check_gobra
run_layer "cryptoline" "Layer 3 CryptoLine" "$(layer_mode cv)" check_cryptoline
run_layer "binsec" "Binsec/Rel ABIInternal" "$(layer_mode binsec)" check_binsec
run_layer "proverif" "Layer 5 ProVerif" "$(layer_mode proverif)" check_proverif
if [ "$SKIP_CRYPTOVERIF" -eq 0 ]; then
	run_layer "cryptoverif" "Layer 6 CryptoVerif" "$(layer_mode cryptoverif)" check_cryptoverif
fi
if [ "$SKIP_CTAUDIT" -eq 0 ]; then
	run_layer "ctaudit" "tools/ctaudit all" "LIVE_PROVED" check_ctaudit
fi
run_layer "reproducible_builds" "Two-path deterministic reproducible builds" "LIVE_PROVED" check_reproducible_build

OVERALL_STATUS="LIVE_PROVED"
for st in "${LAYER_STATUSES[@]}"; do
	if [ "$st" != "LIVE_PROVED" ]; then
		OVERALL_STATUS="ARTIFACT_CHECK_ONLY"
		break
	fi
done

RECEIPT_FILE="$WORK_TMP/audit-receipt.json"
emit_receipt_json "$OVERALL_STATUS" > "$RECEIPT_FILE"

if [ -n "$OUT_DIR" ]; then
	mkdir -p "$OUT_DIR"
	cp "$SUMMARY_FILE" "$OUT_DIR/audit-summary.txt"
	cp "$RECEIPT_FILE" "$OUT_DIR/audit-receipt.json"
	cp "$WORK_TMP/reproducible.sha256" "$OUT_DIR/reproducible.sha256"
	(
		cd "$REPO_ROOT"
		find spec/lean4/Spec spec/lean4/lakefile.lean spec/lean4/lean-toolchain spec/generated spec/protocol verify verify/gobra/manifest.json verify/gobra/shards spec/generated/simd_contracts.json -type f \( -name '*.lean' -o -name '*.smt2' -o -name '*.cl' -o -name '*.gobra' -o -name '*.yml' -o -name '*.ini' -o -name '*.sh' -o -name '*.py' -o -name '*.c' -o -name '*.pv' -o -name '*.ocv' -o -name '*.txt' -o -name '*.json' -o -name 'lean-toolchain' \) | LC_ALL=C sort -u | while IFS= read -r f; do
			printf "%s  %s\n" "$(sha256_file "$f")" "$f"
		done
	) > "$OUT_DIR/artifacts.sha256"
	if [ "$JSON_OUTPUT" -eq 1 ]; then
		printf "wrote audit bundle manifest to %s\n" "$OUT_DIR" >&2
	else
		printf "wrote audit bundle manifest to %s\n" "$OUT_DIR"
	fi
fi

if [ "$JSON_OUTPUT" -eq 1 ]; then
	cat "$RECEIPT_FILE"
else
	echo "AUDIT REPRODUCTION PASS: all checks succeeded"
fi
