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

The two-involution
labeling in `Pairing.lean` is the light/heavy labeling of paired ends. The same edge contributes two distinct ends even when
it is a quotient loop.

The formal proof supplies the reduction to cubic graphs before using
cubicity. It also makes explicit two details needed to apply the local
lemmas. The cut bound in the remaining-component lemma is for nonempty,
connected **proper** subshores, and the required nonheavy ports are
counted separately. Local signed contributions are converted back to
values in the fixed bidirection before gluing.

## Claim 10 of the December 5 manuscript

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
