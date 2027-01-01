#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export GOWORK=off CGO_ENABLED=0 GOFIPS140=certified
bin="$work/probe"
go build -o "$bin" ./scripts/testdata/production
go version -m "$bin" > "$work/buildinfo"
if grep -Eq '(^|[[:space:],=])pqckat([[:space:],]|$)' "$work/buildinfo"; then
    echo 'production probe: pqckat is a test-only build tag' >&2
    exit 1
fi
go tool nm "$bin" > "$work/symbols"
if grep -Eq 'gosuda\.org/pqc/(sign/(exp|stateful)/|sign/slhdsa\.|kem/(sntrup|frodo|mceliece|hqc)\.|internal/acvptest\.|.*ForKAT)' "$work/symbols"; then
    echo 'production probe: unexpected optional or test code linked' >&2
    exit 1
fi
"$bin"
