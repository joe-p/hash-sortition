#!/bin/sh
# Fails if `existingAlgorandHashIDs` in Domain.lean differs from the HashID
# constants in the pinned go-algorand/protocol/hash.go, or if either list
# contains a duplicate.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
go="$root/go-algorand/protocol/hash.go"
lean="$root/formal/HashSortition/Domain.lean"
[ -f "$go" ] || { echo "check-hashids: $go missing (run: git submodule update --init)" >&2; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# Extract the quoted value of every `HashID = "..."` constant, whatever the
# alignment spaces and the characters in the value.
{ grep -oE 'HashID[[:space:]]*=[[:space:]]*"[^"]*"' "$go" || true; } |
  grep -oE '"[^"]*"' | tr -d '"' | sort > "$tmp/go"
sed -n '/^def existingAlgorandHashIDs/,/\]/p' "$lean" |
  grep -oE '"[^"]*"' | tr -d '"' | sort > "$tmp/lean"
[ -s "$tmp/go" ] || { echo "check-hashids: no HashID constants found in $go" >&2; exit 1; }
for list in go lean; do
  dups=$(uniq -d "$tmp/$list")
  [ -z "$dups" ] || { echo "check-hashids: duplicate HashIDs in $list:" $dups >&2; exit 1; }
done
if ! diff "$tmp/go" "$tmp/lean" > "$tmp/diff"; then
  echo "check-hashids: Domain.lean and hash.go differ ('<' only in hash.go, '>' only in Lean):" >&2
  cat "$tmp/diff" >&2
  exit 1
fi
echo "check-hashids: $(wc -l < "$tmp/go" | tr -d ' ') HashIDs match"
