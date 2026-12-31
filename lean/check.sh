#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
export LEAN_PATH="$PWD/build:${LEAN_PATH:-}"
lean --version
for module in Imports Audit Cancellation Grid Product GridSearch Threshold Recourse Dominator Information Dyadic Randomized Selector Rows Constants Allocation Separation Reduction Binomial Padding Rounding Transfer Caps Matching Polygon Planar Certified Graph GraphSpace Population Exact Tapes General Growth Asymptotic HalfEdges Layout Realize Labels Colored Parameters Magnitude Clique Valid Concrete Hardness Size Union Tables Greedy Rational Emit Sharp Compile LabelsTransfer Storage Margins Sorted AllocationGrid SharpCounts FixedSource ForcedEdges OracleIndex Farthest Static NoFailure Exposure Probes ExpiryUpper Composition EdgeLower GraphGap; do
    echo "Checking $module"
    lean -o "build/$module.olean" "$module.lean"
done
