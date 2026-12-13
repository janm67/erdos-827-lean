#!/bin/sh
set -eu
cd "$(dirname "$0")"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
for file in PairRows.lean CrossRows.lean RoundDesign.lean RadiusCross.lean
do
  echo "Checking $file"
  if ! lean -j1 "$file" >"$log" 2>&1 || grep -q 'sorryAx' "$log"
  then
    cat "$log"
    exit 1
  fi
  tail -n 2 "$log"
done
