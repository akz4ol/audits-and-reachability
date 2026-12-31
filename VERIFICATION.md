# Verification audit

Development branch, pending manuscript verification. All 72 Lean modules passed the compiler checks. The 101 printed dependency reports contain only standard Lean axioms. The graph-to-audit equivalence and both randomized graph lower bounds now have kernel-checked proofs. Neither manuscript is entirely formalized. In particular the Lean development does not establish membership or hardness in a formal library of parameterized complexity classes.

## B — Stratified audit verification

**Strongest statement.** [Audit.bounded_reduction](lean/Tables.lean) quantifies over every Boolean adjacency function on a nonempty finite label set and every target size. It constructs an instance that is legal, accepts exactly when a clique exists, uses 4k+3 plan slots, has polynomially bounded population, and has a polynomial-size coefficient table with a local selection rule. The word legal refers to the explicit conditions in [Instance.legal](lean/Concrete.lean). They include a positive threshold at most one, positive scales and integral unaudited counts between the number of omissions and the family size. Plan weights have a fixed formula. The predicate accepts uses binomial coefficients. A list of family names represents an allocation by its multiplicities.

The input has n+1 labels per class in Lean and n in the paper. For the ordinary graph, hasClique requires distinct vertices and both adjacency directions. For an undirected graph this is the usual clique predicate. The target is the equal-size subfamily of audit instances described in Theorem 2. The code represents the plans by the offset matrix and the common parameters. Multiple identical plans can be merged, so the support size can decrease.

| Obligation | Kernel evidence |
|---|---|
| Copy the graph into k color classes | [copies_correct and graph_reduction](lean/Hardness.lean) |
| Match a color-pair relation by signed labels | [matching, aligned and misaligned](lean/Colored.lean) and [missing](lean/Matching.lean) |
| Rational labels, unit circle and separation | [Labels](lean/Labels.lean) and [Caps](lean/Caps.lean) |
| Projection of every opposite half-edge subset | [Polygon](lean/Polygon.lean), [Planar](lean/Planar.lean) and [HalfEdges](lean/HalfEdges.lean) |
| Actual coordinate array, mask sums and integral vertex choices | [Layout](lean/Layout.lean) and [Realize](lean/Realize.lean) |
| Repair the anchor before comparing directions | [downward](lean/Parameters.lean) and [repair](lean/Realize.lean) |
| Scale, rounding, separation, energy bound | [Parameters](lean/Parameters.lean), [Magnitude](lean/Magnitude.lean) and [Rounding](lean/Rounding.lean) |
| Discharge all geometric inputs to certified_reduction | [explicit_reduction and clique_to_audit](lean/Clique.lean) |
| Padding and strict quarter-unit margin | [Padding](lean/Padding.lean), [Reduction](lean/Reduction.lean), [Constants](lean/Constants.lean) and [Separation](lean/Separation.lean) |
| Integer counts, threshold, binomial conversion | [Valid](lean/Valid.lean) and [Concrete](lean/Concrete.lean) |
| Population polynomial and table size | [Size](lean/Size.lean) and [Tables](lean/Tables.lean) |

### Exact arithmetic

[Rational](lean/Rational.lean) and [Emit](lean/Emit.lean) supply exact rational calculations for each original column, the integral threshold and the rational probability cutoff. The lookup takes a named coordinate rather than an abstract real matrix index. The proof relates that name to the chosen finite equivalence. The additional dummy columns are zero by definition. The integer table entry uses a true floor even for a negative number. The proof of the common cutoff is separate from the proof of the per-column selection rule. These statements do not certify a binary serializer or measure the execution cost of a full reduction.

[Compile](lean/Compile.lean) constructs all coefficients including dummy columns and proves equality of the resulting instance with the geometric construction. The theorem rational_reduction includes validity, the decision equivalence, plan count, population bound and rational cutoff. The theorem resources supplies one constant and one natural degree bounding the population plus the table size for every graph and parameter.

[GraphGap](lean/GraphGap.lean) specializes the probability margin to the rational output for every graph and target size. It rewrites all terms as binomial probabilities. For any estimate within the stated radius of the best feasible value, estimate_decides compares it with the exact cutoff. The two hypotheses are an attainable lower witness and a uniform upper bound. They avoid assuming that an approximation algorithm supplies the optimizer.

### Selection and approximation

[Sorted](lean/Sorted.lean) implements the mathematical top-set recursion. At equal score the smaller position wins, with arbitrary remaining ties. The proof relates products over a prefix to a binomial quotient. [AllocationGrid](lean/AllocationGrid.lean) proves the prefix model and constructs a legal grid candidate of the right cardinality for any positive reference value. [SharpCounts](lean/SharpCounts.lean) supplies the six feasible counts at denominator 64 J³ and the relative error calculation for the example in [Sharp](lean/Sharp.lean).

[Exposure](lean/Exposure.lean) proves exact candidate selection via an exponential supporting inequality. Read its premises carefully. A finite family of directions must refine all linear score comparisons, distinct inferior scores must be separated from the benchmark by at least δ, and every approximated score must have error strictly below δ/2. An efficient construction of the cover, zero-factor handling in that algorithm, the uniform precision estimates and the enumeration time remain to be verified.

### Complexity boundary

The size certificate Poly is the inductive grammar of nonnegative integer polynomials generated by constants, the argument, addition, multiplication and fixed powers. Both bounding expressions are given explicitly. It is a size certificate only. For fixed dimensions, common_parameters proves that the common output parameters depend on the input through the allowed edge count. local_table proves the coefficient lookup from that count and one enable bit per column. The table bound counts entries, not CPU instructions.

[Composition](lean/Composition.lean) composes two supplied resource bounds and decision equivalences. The factor functions must be monotone. Cost and output size are charged together. This verifies the arithmetic of composition. The structure permits arbitrary maps with supplied numerical costs and does not enforce computability.

The paper proves uniform polynomial construction time by enumerating the slots, computing rational entries and bounding operand lengths. The formal development has no costed bit-machine simulation of that algorithm, no imported theorem that Clique is W[1]-complete, and no verified implementation of a fixed-parameter reduction on encoded inputs. Consequently graph_reduction and bounded_reduction must not be advertised as a full machine-checked W[1]-hardness proof. The absolute risk margin is now checked in Margins.lean. The translation to bit-operation costs and consequences for complexity classes remain paper arguments.

### Other B results

[Greedy](lean/Greedy.lean) checks monotonicity of the scalar sampling ratio, prefix feasibility under the stated tie ordering, an exchange inequality for top selections, and the grid guarantee from a selection meeting the size and order conditions. No oracle for product optimality is needed in greedy_grid. Constructing the sorted order, the full connection from the sample space to the marginal list, and counting bit operations are still paper steps. The [grid_miss theorem](lean/Sharp.lean) verifies strict log-score separation for every grid direction in the sharpness example. The denominator and arithmetic-score calculations and the arrangement method are paper proofs. The identity and numerical estimates in the earlier modules are retained.

## C — Threshold reachability

[General](lean/General.lean) proves position_tapes and optional_tapes. The seed space has an arbitrary measurable space and probability measure. There is no finiteness or countability restriction on the tapes. The encoder and decoder are arbitrary functions of the same seed, a model that can expose all random tapes to both parties. Each required error event must be measurable and have probability at most ε. The common probability measure cannot depend on the graph. The proof includes ε = 0.

[Tapes](lean/Tapes.lean) groups seeds using the finite Boolean table of errors on the relevant graph and query families. It proves measurability of each cell, drops zero-mass cells, chooses representatives and preserves every error marginal. This avoids a measurability assumption on the individual messages. [Information](lean/Information.lean) uses injectivity of the message and error vector at each fixed seed, auxiliary Bernoulli likelihoods and a logarithm inequality. Actual query errors can be correlated.

| Obligation | Kernel evidence |
|---|---|
| Paths after deleting explicit ordered pairs, failure budget | [Graph](lean/Graph.lean) and [Selector](lean/Selector.lean) |
| Exact finite count | [Exact](lean/Exact.lean) |
| Finite support and vertex count for randomized instances | [Population](lean/Population.lean) |
| Represent the threshold relations by a single last-active-level function | [block_weight and optional_weight](lean/Union.lean) |
| Dyadic common query, finite seed lower bounds | [Dyadic](lean/Dyadic.lean), [Randomized](lean/Randomized.lean) and [GraphSpace](lean/GraphSpace.lean) |
| Positive rate, block length and terminal count | [Growth](lean/Growth.lean) |
| Uniform lower inequality and padded record encoding | [Asymptotic](lean/Asymptotic.lean) |
| Union of individual level preservers | [simultaneous](lean/Static.lean), discharging the premise of [nested_union](lean/Union.lean) |
| Projected insertion cost and dominator criterion | [Recourse](lean/Recourse.lean) and [Dominator](lean/Dominator.lean) |

The Lean variable k denotes tree depth, with k+1 allowed failures. In the optional construction d denotes the number of positions. Natural logarithms in Lean give the same constants by division by ln 2. With R equal to the number of levels times two to the power of the failure budget, the lower constant in bits is (1−h₂(ε))δ/8 for log base two. The upper record constant is 7. These are inequalities with explicit hypotheses. They are not an invocation of an asymptotic theorem for arbitrary graph algorithms.

### Preservers, labelled graphs and queries

[FixedSource](lean/FixedSource.lean) transfers the lower inequality from the finite family to any single prescribed source and a loopless expiry matrix, including value zero for absent edges. [ExpiryUpper](lean/ExpiryUpper.lean) supplies an encoder and a common decoder on the same input type for d ≤ n and n ≥ 2. [Storage](lean/Storage.lean) permits repeated records across levels.

[Farthest](lean/Farthest.lean) proves the binary cut bound using submodularity. [Static](lean/Static.lean) expands outgoing arcs into ports and uses minimality to bound indegrees. The result verifies the established [Baswana, Choudhary and Roditty bound](https://doi.org/10.1137/16M1087643). No claim of a new static sparsity theorem is made.

[NoFailure](lean/NoFailure.lean) proves the n−1 upper bound. [Probes](lean/Probes.lean) gives the matching star. [ForcedEdges](lean/ForcedEdges.lean) counts indispensable terminal arcs and selects parameters. [EdgeLower](lean/EdgeLower.lean) proves the labelled expiry version for n ≥ 4, positive d and positive failure budget K. It forces at least n min(n, 2^K d)/16 arcs on an acyclic instance. Padding can add empty levels.

[OracleIndex](lean/OracleIndex.lean) constructs intervals for a laminar family by finite choice. [Probes](lean/Probes.lean) supplies five reads from a table of 5nd cells, each with n+1 possible contents. This is a mathematical random-access specification. Preprocessing, packing addresses and operations in a word RAM, the complete asymptotic substitutions including the square-root regime, and the full translation of the dynamic sequence to a costed implementation are outside this check.

## Post-release proof checks

[Margins](lean/Margins.lean) adds two results after the archived v1.0.0 release. The archived transcripts and preprint claims refer to the earlier version.

- **B.** probability_gap starts from the bounded integer source, the paired columns and the scale hypotheses of reduction. It proves a strict absolute probability distance above 1 / (8 T² (2r + 1)) for every feasible omission list, including repetitions. In particular the denominator has fixed polynomial degree in T and r. This uses the elementary inequality (1+x)^m ≤ 2 under x ≥ 0 and mx ≤ 1/2.
- **C.** linear_changes compares each projected difference with the difference of the full stored edge sets. When b ≥ 8C and b ≥ 1 the amortized number of additions is at least (3b+1)/8. The assumptions require subgraph containment and preservation for the designated cuts and an initial cap C(3b+1). No online restriction is necessary.

The two results in Margins preceded the new modules described above.

## Reproduction

See the [Lean build guide](lean/README.md) and [compiler transcript](lean/verification.txt). The two manuscript PDFs were rebuilt from the supplied sources. All six experimental programs were rerun. Six CSV tables matched the earlier data apart from timings. The graph bridge was rerun with the manuscript floor rule, scale and 61 slots and its CSV was replaced. These tests are finite checks. The papers are preprints without external peer review.
