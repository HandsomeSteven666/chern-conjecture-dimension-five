#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
base="$(realpath "${1:?Provide the 24 December source ZIP}")"
delta="$(realpath "${2:?Provide the 25 December source ZIP}")"
increment="$(realpath "${3:?Provide the 26 December source ZIP}")"
printf '%s  %s\n' '22bf407bdfd6df929721d912e5617bc72eb462f15b5e12ae2fa62ed418c273c4' "$base" '45da802ffb0cb5816eb41d7dfc7ed63dee87d2c2905fef666acf55e0b7ad5ea0' "$delta" '1be78e80c76ad6faa12dc9a0ff25a6e60aed836ed826367507e172cb18dcddd1' "$increment" | sha256sum -c -
(cd "$here"; sha256sum -c ARCHIVES.sha256)
work="$(mktemp -d)"
echo "Replay work directory: $work"
unzip -q "$base" -d "$work"
unzip -q "$delta" -d "$work"
unzip -q "$increment" -d "$work"
(cd "$work/lean-commutator-delta"; sha256sum -c SHA256SUMS)
(cd "$work/lean-commutator-increment"; sha256sum -c SHA256SUMS)
cd "$work/lean-commutator-stage"
sha256sum -c SHA256SUMS
lake update
lake exe cache get
mkdir -p .replay-objects
replay_order() {
  local order="$1"
  cp "$order" ./increment-replay-order.txt
  lake env bash -eu -c '
    export LEAN_PATH="$PWD/.replay-objects:${LEAN_PATH:-}"
    while IFS= read -r module; do
      lean --trust=0 --root="$PWD" -j1 -o "$PWD/.replay-objects/$module.olean" "$module.lean"
    done < increment-replay-order.txt
  '
}
add_stage() {
  local src="$1" order="$2"
  for source in "$src"/*.lean; do
    target="$(basename "$source")"
    if [ -e "$target" ]; then echo "Unexpected existing module: $target" >&2; exit 1; fi
    cp "$source" "$target"
  done
  replay_order "$order"
}
replay_order "$PWD/replay-order.txt"
add_stage "$work/lean-commutator-delta/delta" "$work/lean-commutator-delta/delta-replay-order.txt"
add_stage "$work/lean-commutator-increment/delta" "$work/lean-commutator-increment/delta-replay-order.txt"
for v in 01 02 03 04 05; do
  dir="$work/volume-$v"
  mkdir "$dir"
  unzip -q "$here/chern5-lean-commutator-increment-20261227-v$v.zip" -d "$dir"
  (cd "$dir"; sha256sum -c SHA256SUMS)
  add_stage "$dir/delta" "$dir/delta-replay-order.txt"
done
echo "Completed all source volumes; inspect the emitted axiom reports."
