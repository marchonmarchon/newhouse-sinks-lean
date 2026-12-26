#!/usr/bin/env bash
# Run in the repository root after lake build, using lake env bash verification/check.sh.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH"
lean --version
cp examples/Classical.lean "$tmp/PublicResult.lean"
lean --root="$tmp" -o "$tmp/PublicResult.olean" "$tmp/PublicResult.lean"
lean -o "$tmp/Audit.olean" audit/Audit.lean
lean NewhouseAudit.lean
for example in examples/*.lean; do
  if [[ "$example" != examples/Classical.lean ]]; then lean "$example"; fi
done
mods=()
for f in *.lean; do
  if [[ "$f" != NewhouseAudit.lean ]]; then mods+=("${f%.lean}"); fi
done
lean --run verification/Replay.lean "${mods[@]}" PublicResult Audit
