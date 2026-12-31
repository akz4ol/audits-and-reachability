# Stratified audits and threshold reachability — Lean 4 proofs and experiments

Anup Kumar · Independent Researcher · [ORCID](https://orcid.org/0009-0006-0409-2784)

1. [The complexity of verifying mixtures of stratified audits](https://doi.org/10.5281/zenodo.25839455)
2. [Threshold reachability under edge failures: Space bounds and insertion recourse](https://doi.org/10.5281/zenodo.25839604)

[Software archive v1.0.0](https://doi.org/10.5281/zenodo.25839660) · [Verification scope](VERIFICATION.md) · [Lean instructions](lean/README.md) · [Reproduction](replication/README.md)

## Check the proofs

With Lean 4.33.1 and the pinned Mathlib dependencies installed, run these commands from the repository root.

    cd lean
    lake exe cache get
    lake env bash check.sh > rebuild.txt 2>&1
    python3 verify.py rebuild.txt

**Proof development only.** The archived v1.0.0 release has 56 modules and 73 dependency reports. This branch has 72 modules and 101 reports. The modular rebuild and independent combined replay agree. See the [verification audit](VERIFICATION.md) for the hypotheses and outstanding work. In particular, the first paper still needs machine-level complexity proofs and the second has a five-probe specification without a verified word RAM implementation. The DOI links and citation metadata describe the archived release.

## Reproduce the experiments

Use the six commands in the replication guide on a copy of replication/. The inputs are synthetic. Check the distributed files before rerunning the experiments with shasum -a 256 -c SHA256SUMS.

OpenAI’s ChatGPT and Codex assisted with the arguments, text, Lean and Python. Both papers are preprints without external peer review. Please report reproduction problems or prior work in the issue tracker.

Copyright 2026 Anup Kumar. Software under Apache-2.0. The separately distributed manuscripts and illustrations use CC BY 4.0.
