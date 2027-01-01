#!/usr/bin/env bash
set -euo pipefail

# Deterministic untrusted-input parser fuzzing and corpus replay harness across
# the single root module (gosuda.org/pqc), covering root FuzzInspectPacket and
# FuzzInspectKey, ./secretbox, ./sealbox (anonymous and PSK), ./authbox,
# ./internal/wire, ./curve/{ed448,decaf448}, ./kem/{mlkem,sntrup,hqc},
# ./sign/mldsa, ./sign/stateful/{lms,xmss}, ./hpke, ./x509key, ./cascade,
# ./cascade/cookie, ./cascade/netconn, ./suites, and all other Fuzz* parser targets.

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
FUZZTIME="0"
FILTER_PKG=""
MIN_TARGETS=22

usage() {
	echo "usage: $0 [--fuzztime=<duration>] [--pkg=<import-path-substring>]" >&2
	exit 2
}

while [ "$#" -gt 0 ]; do
	case "$1" in
		--fuzztime=*)
			FUZZTIME="${1#--fuzztime=}"
			shift
			;;
		--fuzztime)
			if [ "$#" -lt 2 ]; then
				usage
			fi
			FUZZTIME="$2"
			shift 2
			;;
		--pkg=*)
			FILTER_PKG="${1#--pkg=}"
			shift
			;;
		--pkg)
			if [ "$#" -lt 2 ]; then
				usage
			fi
			FILTER_PKG="$2"
			shift 2
			;;
		-h|--help)
			usage
			;;
		*)
			usage
			;;
	esac
done

GO_EXTRA_FLAGS=()
if [ -n "${GO_BUILD_FLAGS:-}" ]; then
	while IFS= read -r -d '' tok; do
		GO_EXTRA_FLAGS+=("$tok")
	done < <(PYTHONDONTWRITEBYTECODE=1 python3 -c 'import os, shlex, sys; sys.stdout.write("\0".join(shlex.split(os.environ["GO_BUILD_FLAGS"])) + "\0")')
fi

MODULES=(".")
DISCOVERED_MODS=()
DISCOVERED_PKGS=()
DISCOVERED_FNS=()
UNIQUE_MOD_PKGS=()

has_unique_mod_pkg() {
	local key="$1"
	local existing
	for existing in ${UNIQUE_MOD_PKGS[@]+"${UNIQUE_MOD_PKGS[@]}"}; do
		if [ "$existing" = "$key" ]; then
			return 0
		fi
	done
	return 1
}

discover_module_targets() {
	local mod="$1"
	local mod_path="$REPO_ROOT/$mod"
	local pkg_list fn_list line pkg dir fn

	pkg_list="$(cd "$mod_path" && CGO_ENABLED=0 go list -f '{{.ImportPath}} {{.Dir}}' ./...)"
	while IFS= read -r line; do
		[ -n "$line" ] || continue
		pkg="${line%% *}"
		dir="${line#* }"
		if ! grep -qE '^func[[:space:]]+Fuzz[A-Z0-9_]' "$dir"/*_test.go 2>/dev/null; then
			continue
		fi
		fn_list="$(cd "$mod_path" && CGO_ENABLED=0 go test ${GO_EXTRA_FLAGS[@]+"${GO_EXTRA_FLAGS[@]}"} -list='^Fuzz' "$pkg")"
		while IFS= read -r fn; do
			case "$fn" in
				Fuzz*)
					DISCOVERED_MODS+=("$mod")
					DISCOVERED_PKGS+=("$pkg")
					DISCOVERED_FNS+=("$fn")
					if ! has_unique_mod_pkg "${mod}|${pkg}"; then
						UNIQUE_MOD_PKGS+=("${mod}|${pkg}")
					fi
					;;
			esac
		done <<< "$fn_list"
	done <<< "$pkg_list"
}

for mod in "${MODULES[@]}"; do
	discover_module_targets "$mod"
done

TOTAL_TARGETS="${#DISCOVERED_FNS[@]}"
if [ "$TOTAL_TARGETS" -lt "$MIN_TARGETS" ]; then
	echo "fuzz_parsers: FAIL: discovered $TOTAL_TARGETS fuzz targets (minimum required: $MIN_TARGETS)" >&2
	exit 1
fi

for req_fn in FuzzInspectPacket FuzzInspectKey FuzzCascadeParsers FuzzCookieUnwrap FuzzNetConnHandshake \
	FuzzLMSVerifyAndBlob FuzzXMSSVerifyAndBlob FuzzV3Profiles; do
	found_req=0
	for fn in "${DISCOVERED_FNS[@]}"; do
		if [ "$fn" = "$req_fn" ]; then
			found_req=1
			break
		fi
	done
	if [ "$found_req" -eq 0 ]; then
		echo "fuzz_parsers: FAIL: required fuzz target $req_fn not discovered" >&2
		exit 1
	fi
done

printf "[fuzz] discovered %d fuzz targets across %d packages\n" "$TOTAL_TARGETS" "${#UNIQUE_MOD_PKGS[@]}"

matches_filter() {
	local pkg="$1"
	if [ -z "$FILTER_PKG" ]; then
		return 0
	fi
	case "$pkg" in
		*"$FILTER_PKG"*) return 0 ;;
		*) return 1 ;;
	esac
}

REPLAY_COUNT=0
for entry in "${UNIQUE_MOD_PKGS[@]}"; do
	mod="${entry%%|*}"
	pkg="${entry#*|}"
	if ! matches_filter "$pkg"; then
		continue
	fi
	printf "[fuzz] corpus replay: %s (%s)\n" "$pkg" "$mod"
	(cd "$REPO_ROOT/$mod" && CGO_ENABLED=0 go test ${GO_EXTRA_FLAGS[@]+"${GO_EXTRA_FLAGS[@]}"} -count=1 -run='^Fuzz' "$pkg")
	REPLAY_COUNT=$((REPLAY_COUNT + 1))
done

if [ "$REPLAY_COUNT" -eq 0 ]; then
	echo "fuzz_parsers: FAIL: filter --pkg=$FILTER_PKG matched 0 packages" >&2
	exit 1
fi

if [ "$FUZZTIME" != "0" ] && [ -n "$FUZZTIME" ]; then
	FUZZ_COUNT=0
	idx=0
	while [ "$idx" -lt "$TOTAL_TARGETS" ]; do
		mod="${DISCOVERED_MODS[$idx]}"
		pkg="${DISCOVERED_PKGS[$idx]}"
		fn="${DISCOVERED_FNS[$idx]}"
		idx=$((idx + 1))
		if ! matches_filter "$pkg"; then
			continue
		fi
		printf "[fuzz] fuzzing %s %s (fuzztime=%s)\n" "$pkg" "$fn" "$FUZZTIME"
		(cd "$REPO_ROOT/$mod" && CGO_ENABLED=0 go test ${GO_EXTRA_FLAGS[@]+"${GO_EXTRA_FLAGS[@]}"} -run='^$' -fuzz="^${fn}$" -fuzztime="$FUZZTIME" "$pkg")
		FUZZ_COUNT=$((FUZZ_COUNT + 1))
	done
	printf "[fuzz] PASS: fuzzed %d targets with fuzztime=%s\n" "$FUZZ_COUNT" "$FUZZTIME"
else
	MATCHED_TARGETS=0
	idx=0
	while [ "$idx" -lt "$TOTAL_TARGETS" ]; do
		if matches_filter "${DISCOVERED_PKGS[$idx]}"; then
			MATCHED_TARGETS=$((MATCHED_TARGETS + 1))
		fi
		idx=$((idx + 1))
	done
	printf "[fuzz] PASS: replayed corpus for %d targets across %d packages\n" "$MATCHED_TARGETS" "$REPLAY_COUNT"
fi
