#!/usr/bin/env bash
# Run inside the pinned Lake environment, from a trusted source checkout.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
echo "Fresh verification directory: $work"
mkdir -p "$work/lean"
cp ./*.lean check.sh verify.py replay.py lean-toolchain "$work/lean/"
cd "$work"
bash lean/check.sh > modular.log 2>&1
python3 lean/verify.py modular.log
python3 lean/replay.py
lean -o Replay.olean Replay.lean > combined.log 2>&1
python3 - <<'PY'
from pathlib import Path
modular = [x for x in Path("modular.log").read_text().splitlines() if "depends on axioms:" in x]
combined = Path("combined.log").read_text().splitlines()
if sorted(modular) != sorted(combined):
    raise SystemExit("Combined proof diagnostics differ from modular reports")
print(f"Combined check matched {len(modular)} dependency reports.")
PY
LEAN_PATH="$work:${LEAN_PATH:-}" leanchecker -v Replay
