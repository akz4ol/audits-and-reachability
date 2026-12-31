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
assert log.startswith("Lean (version 4.33.1,"), "unexpected Lean version"
blocks = re.split(r"^Checking \w+$", log, flags=re.M)[1:]
needed = 0
for name, block in zip(modules, blocks, strict=True):
    source = (base / (name + ".lean")).read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", source), name
    printed = re.findall(r"^#print axioms (\S+)", source, re.M)
    actual = re.findall(r"^'([^']+)' depends on axioms:", block, re.M)
    assert len(printed) == len(actual), name
    for requested, full in zip(printed, actual):
        assert full == requested or full.endswith("." + requested), (name, requested, full)
    needed += len(printed)
assert len(reports) == needed, "missing dependency reports"
print(f"{len(modules)} modules and {len(reports)} dependency reports passed.")
