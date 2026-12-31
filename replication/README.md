# Reproducing the finite checks

Use Python 3.14.6 with the standard library. Run in a copy of this directory since the programs write data tables. Leave assertions enabled.

    python3 audits.py
    python3 bridge.py
    python3 counterexample.py
    python3 stress.py
    python3 graphs.py
    python3 prior_checks.py

Seeds are 731 and 641 for audits, 887 for stress, 331 for graphs and 244 for earlier checks. The bridge and grid obstruction are deterministic. Compare all columns except seconds and exhaustive_seconds. Expect 96 grid, 32 reduction, 1200 stress, 21 bridge, 4 position, 3 oracle and 5 update rows. The bridge searches active subsets, pads the selected audit witness and checks the exact gap before converting the ratio to a float for display. The earlier checks use a separate scale and are independent of the bridge.
