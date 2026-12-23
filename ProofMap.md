# How the Lean proof matches the manuscript

The public theorem is `Flow8.eightFlow` in `Flow8/Verified.lean`. Its
direct graph form is `Flow8.signedGraph_has_nowhereZero_8_flow`.
`Flow8/Basic.lean` represents an edge by an identifier with two indexed
ends. Parallel edges therefore remain distinct, and a loop contributes
once at each of its two ends. An integer 8-flow has conservation at every
vertex and values of absolute value between 1 and 7.

| Part of the manuscript | Lean modules |
| --- | --- |
| Reduction to connected cubic graphs | [`GlobalReduction`](Flow8/GlobalReduction.lean), [`Cubic`](Flow8/Cubic.lean), [`Reduction`](Flow8/Reduction.lean) |
| Cut-piece partition and quotient | [`Partition`](Flow8/Partition.lean), [`Quotient`](Flow8/Quotient.lean), [`RemainderPorts`](Flow8/RemainderPorts.lean) |
| Cut-piece extension | [`CutPieceSeed`](Flow8/CutPieceSeed.lean), [`CutPieceLift`](Flow8/CutPieceLift.lean), [`CutPieceMixed`](Flow8/CutPieceMixed.lean), [`Single`](Flow8/Single.lean), [`DoubleLocal`](Flow8/DoubleLocal.lean) |
| The weighted Tutte argument | [`FactorCriterion`](Flow8/FactorCriterion.lean), [`ThreeConnectedLift`](Flow8/ThreeConnectedLift.lean), [`RemainingTutte`](Flow8/RemainingTutte.lean), [`CutPieceProfile`](Flow8/CutPieceProfile.lean) |
| Forests, end-pairing and routing | [`ForestWiring`](Flow8/ForestWiring.lean), [`ForestAssembly`](Flow8/ForestAssembly.lean), [`ActualPaths`](Flow8/ActualPaths.lean), [`Pairing`](Flow8/Pairing.lean), [`RoutedWiring`](Flow8/RoutedWiring.lean) |
| The remaining components | [`RemainingSeedGeometry`](Flow8/RemainingSeedGeometry.lean), [`RemainingLocal`](Flow8/RemainingLocal.lean), [`RemainderOracle`](Flow8/RemainderOracle.lean) |
| Global gluing | [`PartitionAssembly`](Flow8/PartitionAssembly.lean), [`Manuscript`](Flow8/Manuscript.lean), [`Theorem`](Flow8/Theorem.lean), [`Verified`](Flow8/Verified.lean) |

## Statements in the revised paper

Import [Flow8.Paper](Flow8/Paper.lean) to use the statements below. Names in the table are relative to the namespace `Flow8`.

| Statement | Declaration |
| --- | --- |
| Remaining-component lemma | `SignedGraph.remaining_component_extension` |
| Cut-piece extension lemma, all three parts in order | `SignedGraph.cut_piece_extension` |
| Path of cut-pieces with one boundary edge | `Assembly.chain_end_single` |
| Path of cut-pieces with two boundary edges | `Assembly.chain_path_values` |
| Appendix theorem for 3-edge-connected graphs | `threeConnectedEight` |

**Remaining components.** The cut condition applies to nonempty connected proper subsets of the chosen vertex set. For an arbitrary nonempty proper subset, each component has its boundary contained in the boundary of the subset. This gives the cut bound used in [RemainingLocal](Flow8/RemainingLocal.lean). The equivalence `π` partitions the boundary into `H`, `L` and `D`. The two size conditions are `Subsingleton D` and `2 ≤ Fintype.card L + Fintype.card D`. They imply that `L` is nonempty. The routing hypothesis allows walks of length zero. [LightLight](Flow8/LightLight.lean) uses the case of two boundary edges with one prescribed light value, one other light value and no heavy edges.

**Cut-pieces.** The paper characterizes unbalance by the impossibility of switching all internal edges positive. This is the hypothesis `¬ ∃ σ, G.SwitchesPositive P σ`. For a one-edge boundary, [Single](Flow8/Single.lean) uses it to show the unique loop is negative. The global assembly can also derive this hypothesis from flow-admissibility via `not_switch_positive_single`. For two boundary edges, [DoubleLocal](Flow8/DoubleLocal.lean) handles a heavy and a light value, and [LightLight](Flow8/LightLight.lean) handles two light values. Each conclusion refers to the original bidirection.

**Paths.** [Assembly](Flow8/Assembly.lean) represents each two-edge boundary by a relation on the possible pairs of values. Composition identifies the two uses of a shared edge. For fixed light `s`, the three conclusions for `(s,t)`, `(s,−6)` and `(s,6)` allow separate choices of local flows. [PartitionAssembly](Flow8/PartitionAssembly.lean) establishes the relations for the actual pieces. [ConcreteAssembly](Flow8/ConcreteAssembly.lean) converts compatible assignments into flows.

**Appendix.** [ThreeConnectedLift](Flow8/ThreeConnectedLift.lean) gives the direct argument from the balanced modular flow. The proof uses `noPorts_start_even` for parity and `noPorts_extension` for the factor argument. It separates components consisting of a subdivision vertex, components meeting a proper nonempty set of original vertices and components containing all original vertices. The general 8-flow proof uses this same lift in the 3-edge-connected case.

## Choices in the global proof

- In the balanced two-edge case the paper invokes Jaeger’s theorem. [Manuscript](Flow8/Manuscript.lean) obtains the three binary coordinates from an integer 8-flow on the smaller positive graph by induction.
- The paper takes the symmetric difference of fundamental cycles to obtain an even edge set whose complement is a forest. [EvenSubgraph](Flow8/EvenSubgraph.lean) maximizes the size of the even edge set. A cycle in its complement would enlarge that set.
- The paper minimizes total path length in a spanning tree. [TerminalPaths](Flow8/TerminalPaths.lean) minimizes the total length of walks in the connected graph. [Pairing](Flow8/Pairing.lean) alternates heavy and light labels using the two pairings of ends. A loop in the quotient has two distinct ends.

## Tutte's inequality for the remaining-component lemma

In [RemainingTutte.lean](Flow8/RemainingTutte.lean), `extends_of_factor_criterion` verifies the required Tutte inequality for the auxiliary network. Its proof separates the cases for the terminal vertex, components containing an original vertex, and components consisting of a subdivision vertex. In the same file, `extendFlow` applies `exists_factor` from [FactorCriterion.lean](Flow8/FactorCriterion.lean).

## Previously cited results

- `Flow8.deVosBalancedSix` proves the manuscript's balanced modular-flow
  input rather than assuming it. `CRT.lean` verifies the equivalence to
  the published product-group convention. See Matt DeVos, Jiaao Li,
  You Lu, Rong Luo, Cun-Quan Zhang, and Zhang Zhang, “Flows on
  flow-admissible signed graphs,” *JCTB* 149 (2021), 198–221,
  Theorem 1.3. [DOI](https://doi.org/10.1016/j.jctb.2020.04.008)
- `DevosSeed/STTwoPair.lean` and `DevosSeed/LLZComplete.lean` supply
  the two-pair and restricted multiple-pair weak-linkage results needed
  by the seed proof. The latter is specialized to the subcubic supports
  used in the balanced-flow proof. See Lu, Luo, and Zhang,
  *European Journal of Combinatorics* 69 (2018), 36–48, Theorems 1.4–1.5.
  [DOI](https://doi.org/10.1016/j.ejc.2017.09.002)
- `FactorKit/` adapts a checked simple-graph f-factor proof.
  `FactorCriterion.lean` builds the exact multigraph factor instance with
  its original edge identifiers. [Source](https://github.com/jtraverso/tutte-f-factor/tree/dc3bbce463c80c499d3e9fa072d13f9145d907d0)
- Ordinary Seymour six-flow and Graph Minor topology are imported as
  Lean developments. The final axiom audit is transitive across those
  dependencies.
