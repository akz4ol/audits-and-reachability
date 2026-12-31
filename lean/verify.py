"""Check module coverage and Lean's printed dependencies after check.sh."""
from pathlib import Path
import re
import sys
base = Path(__file__).resolve().parent
log = Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else (base / "verification.txt").read_text()
modules = (base / "check.sh").read_text().split("for module in ")[1].split(";")[0].split()
assert modules == re.findall(r"^Checking (\w+)$", log, re.M), "module order differs"
assert sorted(modules) == sorted(p.stem for p in base.glob("*.lean")), "unchecked source"
assert not re.search(r"error|sorryAx|warning|panic", log), "compiler diagnostic"
reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.M)
allowed = {"propext", "Classical.choice", "choice", "Quot.sound"}
for declaration, deps in reports:
    assert set(deps.split(", ")) <= allowed, (declaration, deps)
needed = 0
for name in modules:
    source = (base / (name + ".lean")).read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source), name
    needed += source.count("#print axioms ")
assert len(reports) == needed, "missing dependency reports"
print(f"{len(modules)} modules and {len(reports)} dependency reports passed.")
