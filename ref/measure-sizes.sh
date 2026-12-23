#!/usr/bin/env bash
# Measures worst-case serialized sizes of agreement messages under hash-based
# sortition, by running _go-algorand/agreement/hashsortition_size_test.go inside
# a temporary worktree of the go-algorand submodule. The submodule checkout is
# not modified. Output is written to _go-algorand/sizes.txt.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
sub="$here/../go-algorand"
tmp="$(mktemp -d)"
work="$tmp/go-algorand"
trap 'git -C "$sub" worktree remove --force "$work" 2>/dev/null || true; rm -rf "$tmp"' EXIT

git -C "$sub" worktree add --quiet --detach "$work" HEAD
cp "$here/_go-algorand/agreement/hashsortition_size_test.go" "$work/agreement/"

# System tools first: libsodium's configure runs `echo` and `make`, and a
# same-named binary earlier on PATH (for example in a Go bin directory) hangs it.
export PATH="/usr/bin:/bin:$PATH"
(cd "$work" && make libsodium >/dev/null 2>&1)

{
  echo "# go-algorand $(git -C "$sub" rev-parse --short HEAD), $(go version | cut -d' ' -f3-)"
  (cd "$work" && go test ./agreement/ -run 'TestHashSortition' -count=1 -v) |
    grep -v '^=== ' | sed -E 's/^ *hashsortition_size_test.go:[0-9]+: //'
} | tee "$here/_go-algorand/sizes.txt"
