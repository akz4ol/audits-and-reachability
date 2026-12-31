# Lean verification guide

Use Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. The toolchain, direct dependency and transitive revisions are in lean-toolchain, lakefile.toml and lake-manifest.json. The manifest was adapted from the development cache with the project name and direct requirement matched to this project. A cold installation has not been tested. The development uses no project-specific axioms or admitted proofs. The dependency reports use the standard principles propext, Classical.choice and Quot.sound. An unqualified choice refers to Classical.choice.

## Rebuild

From this directory with elan and enough disk space, run

    lake exe cache get
    (set -e; lake env bash check.sh > rebuild.txt 2>&1)
    python3 verify.py rebuild.txt

The script checks each declaration by compiling modules in dependency order. A bare lake build does not invoke this sequence. To check the supplied log alone run python3 verify.py. That check is not a substitute for rebuilding.

Use a fresh checkout without a build directory for a clean project rebuild. Local verification started with an empty project build directory and cached pinned dependencies on LEAN_PATH. The first 53 modules were compiled in order, then 19 additional modules were compiled against that tree. The first manifest check detected newly added sources. We rechecked the original transcript against the original 53 sources and then matched all final source files byte for byte with their compiler inputs. The modular transcript contains the first run and the successful extension logs in dependency order. A separate combined source replay used no project binaries. A cold network installation was not tested.

## Main statements

- [Hardness.lean](Hardness.lean) constructs the graph reduction, and [Tables.lean](Tables.lean) combines it with the population and table bounds. The allowed sampling counts and decision predicate are in [Concrete.lean](Concrete.lean).
- [General.lean](General.lean) proves the randomized lower bounds on arbitrary probability spaces. [Tapes.lean](Tapes.lean) proves the finite partition lemma. [Asymptotic.lean](Asymptotic.lean) gives explicit inequalities in the slack regime.
- Read [the verification audit](../VERIFICATION.md) for hypotheses and the remaining paper arguments.

## Additional replay

From the parent directory run python3 lean/replay.py and then, in a configured Mathlib environment, lean -j 3 Replay.lean. The generator puts the modules in check.sh order, hoists Mathlib imports, removes internal imports and closes file scopes. The original theorem bodies are preserved. Compare all 101 dependency reports with lean/replay.txt. The 73 reports on the v1.0.0 tag precede the separate probability margin and recourse checks. Combined elaboration has a shared environment and does not test module isolation. Use check.sh for the modular check.

## Isolated replay

Run `lake env bash clean-check.sh` from this directory after obtaining the pinned dependencies. The script creates a new temporary project build directory, compiles each module, checks the declaration names and axiom lists, compares them against a combined compilation and invokes Lean's own `leanchecker` on the combined module. Use a shell with the pinned toolchain on PATH. This is a convenience wrapper for the individual checks described above. It leaves its working directory in place for inspection.
