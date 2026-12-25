#!/usr/bin/env sh
set -eu

GO_PRIVACY_FLAGS="-trimpath -buildvcs=false"
EXTRA_LDFLAGS="${GO_LDFLAGS:-}"

CGO_ENABLED=0 go build ${GO_PRIVACY_FLAGS} -ldflags="-buildid= ${EXTRA_LDFLAGS}" "$@"
