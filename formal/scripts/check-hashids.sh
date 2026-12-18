#!/bin/sh
# Fails if `existingAlgorandHashIDs` in Domain.lean differs from the HashID
# constants in the pinned go-algorand/protocol/hash.go.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
go="$root/go-algorand/protocol/hash.go"
lean="$root/formal/HashSortition/Domain.lean"
[ -f "$go" ] || { echo "check-hashids: $go missing (run: git submodule update --init)" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
grep -o 'HashID = "[A-Za-z0-9]*"' "$go" | sed 's/.*"\(.*\)"/\1/' | sort -u > "$tmp/go"
sed -n '/^def existingAlgorandHashIDs/,/\]/p' "$lean" | grep -o '"[A-Za-z0-9]*"' | tr -d '"' | sort -u > "$tmp/lean"
[ -s "$tmp/go" ] || { echo "check-hashids: no HashID constants found in $go" >&2; exit 1; }
if ! diff "$tmp/go" "$tmp/lean" > "$tmp/diff"; then
  echo "check-hashids: Domain.lean and hash.go differ ('<' only in hash.go, '>' only in Lean):" >&2
  cat "$tmp/diff" >&2
  exit 1
fi
echo "check-hashids: $(wc -l < "$tmp/go" | tr -d ' ') HashIDs match"
