#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export CGO_ENABLED=1 CC=clang
go test -tags=diffuzz -count=1 "$@" ./internal/kernels/cgodiff
(cd test/diffuzz && go test -tags=diffuzz,pqckat -count=1 "$@" ./...)
