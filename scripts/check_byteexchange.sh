#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

usage() {
    echo 'usage: check_byteexchange.sh {amd64|arm64|386|s390x} [emulator [args...]]' >&2
    exit 2
}

arch=${1:-}
case "$arch" in
    amd64|arm64|386|s390x) shift ;;
    *) usage ;;
esac

export GOWORK=off GOTOOLCHAIN=local GOPROXY=off GOSUMDB=off
host_os=$(go env GOHOSTOS)
host_arch=$(go env GOHOSTARCH)
if [[ $# != 0 ]]; then
    emulator_version=$("$1" --version)
    runner="emulated (${emulator_version%%$'\n'*})"
elif [[ "$arch" == s390x ]]; then
    echo 'linux/s390x requires an explicit QEMU user-mode emulator' >&2
    exit 2
elif [[ "$host_os/$host_arch" == "linux/$arch" ]]; then
    runner=native
elif [[ "$arch" == 386 && "$host_os/$host_arch" == linux/amd64 ]]; then
    runner=native-compatibility
else
    echo "linux/$arch requires a matching Linux host or an explicit emulator" >&2
    exit 2
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export GOOS=linux GOARCH="$arch" CGO_ENABLED=0 GOFIPS140=off GODEBUG=fips140=off
compiler=$(go env GOVERSION)

for flavor in default purego; do
    tags=
    if [[ "$flavor" == purego ]]; then tags=purego; fi
    go build -tags "$tags" -o "$work/byteexchange" ./scripts/testdata/byteexchange
    "$@" "$work/byteexchange" . "$arch" > "$work/$flavor.digest"
    digest=$(<"$work/$flavor.digest")
    if [[ ! "$digest" =~ ^[0-9a-f]{64}$ ]]; then
        echo "linux/$arch $flavor did not emit one SHA-256 digest" >&2
        exit 1
    fi
    printf 'target=linux/%s build=%s execution=%s compiler=%s corpus_sha256=%s\n' \
        "$arch" "$flavor" "$runner" "$compiler" "$digest" >> "$work/evidence"
done
if ! cmp -s "$work/default.digest" "$work/purego.digest"; then
    echo "linux/$arch default and purego corpus digests disagree" >&2
    cat "$work/evidence" >&2
    exit 1
fi

cat "$work/evidence"
if [[ -n "${PQC_BYTEEXCHANGE_EVIDENCE:-}" ]]; then
    cp "$work/evidence" "$PQC_BYTEEXCHANGE_EVIDENCE"
fi
cat "$work/default.digest"
