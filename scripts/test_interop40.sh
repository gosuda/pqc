#!/bin/sh
set -eu

if [ "$#" -ne 1 ] || [ -z "$1" ]; then
    printf 'usage: %s PATH_TO_JSON\n' "${0##*/}" >&2
    exit 2
fi

# Every key and operation output is temporary and private to this invocation.
umask 077
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
exec python3 -I "$root/test/interop40/run.py" "$1"
