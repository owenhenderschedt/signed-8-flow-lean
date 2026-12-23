# A nowhere-zero 8-flow for every flow-admissible signed graph

Lean 4 formalization accompanying *Every flow-admissible signed graph has a nowhere-zero 8-flow*, by Henry Echeverría and Owen Henderschedt.

**Theorem.** Every finite flow-admissible signed graph has a nowhere-zero integer 8-flow. Loops, parallel edges, and disconnected graphs are included. With a fixed bidirection, the flow has integer values of absolute value between 1 and 7 and satisfies conservation at every vertex.

## Read the theorem

The graph-level statement in Lean is

```lean
theorem signedGraph_has_nowhereZero_8_flow
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
    (G : SignedGraph V E) (hAdmissible : G.FlowAdmissible) : G.HasFlow 8
```

This declaration is in the namespace `Flow8`. The graph model represents the two ends of an edge separately, so both ends of a loop enter the conservation equation.

| To find | Open |
| --- | --- |
| The public theorems, including `Flow8.eightFlow` | [Verified.lean](Flow8/Verified.lean) |
| The two extension lemmas, the path claim and the appendix theorem | [Paper.lean](Flow8/Paper.lean) |
| Flow admissibility, conservation, and the integer bound | [Basic.lean](Flow8/Basic.lean) |
| Correspondence between the manuscript and the Lean modules | [Proof map](ProofMap.md) |
| The type checks and transitive axiom checks | [Verification.lean](Flow8/Verification.lean) |

## Reproduce the verification

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository root, run

```sh
lean --version
xargs lake exe cache get < scripts/mathlib-cache-roots.txt
./verify.sh
```

The toolchain is Lean **4.35.0**. Lake uses the checked-in manifest for the dependency revisions. The middle command downloads precompiled mathlib dependencies to speed up a fresh build. The verification script runs `lake build` and `lake build Flow8.Verification`. Building the project from a clean checkout also compiles the required GraphMinor and SeymourSixFlow modules.

The verification module checks the public theorem types and audits the axioms used by the main theorem, the balanced-flow input, the two extension lemmas, both parts of the path claim and the three-edge-connected theorem. It raises an error if any axiom falls outside `propext`, `Classical.choice`, and `Quot.sound`. In particular, a dependency on `sorryAx` fails the check.

## Citation and licenses

Software citation metadata are in [CITATION.cff](CITATION.cff). Cite the manuscript for the mathematical result and the archived software version for a particular Lean formalization.

Original Flow8 code is released under [Apache-2.0](LICENSE). The bundled dependencies and adaptations have their own notices, including the ATLAS terms for the Menger module. See [third-party credits](THIRD_PARTY.md).

Maintainers can follow [RELEASING.md](RELEASING.md) to publish a verified GitHub release and archive it on Zenodo.
