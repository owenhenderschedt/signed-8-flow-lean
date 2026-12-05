-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Logic.Relation
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.contractEdgeSet
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsMap
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_edge_mem_iff
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_isLink_of_mem
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.identifyEndsMap_fiber_eq_of_closed
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be an arbitrary set of edge labels, let `U :
Set α`, and let `w` be an element of the quotient vertex type that is the codomain of the quotient
map `identifyEndsMap G S`.

Assume:

- `U` is nonempty.
- For every edge label `s ∈ S`, `G.source s ∈ U` if and only if `G.target s ∈ U`.
- For every vertex `v ∈ U`, `identifyEndsMap G S v = w`.

Then the in-star of `w` in the contracted graph is exactly the set of original global edge labels
whose target lies in `U` and that are not contracted:
```
(contractEdgeSet G S).inStar w =
  { e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U }
```

Equivalently, for every original global edge label `e : β`, membership in the in-star on the left is
equivalent to `e ∈ G.toGraph.edgeSet`, `e ∉ S`, and `G.target e ∈ U`. The equality therefore has
both directions, retains the original edge-label type `β`, and removes exactly `S`.

The statement is graph-only and introduces no assumptions about parallel edges, flows, connectivity,
`G-u`, `E1/E2`, or finite sums; the out-star transport result is separate.
-/
theorem contractEdgeSet_inStar_eq_of_fiber {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (U : Set α)
    (w :
      Quotient
        (Relation.EqvGen.setoid
          (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)))
    (hU : U.Nonempty)
    (hclosed : ∀ s ∈ S, G.source s ∈ U ↔ G.target s ∈ U)
    (hw : ∀ v ∈ U, identifyEndsMap G S v = w) :
    inStar (contractEdgeSet G S) w =
      {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.target e ∈ U} := by
  ext e
  constructor
  · intro he
    have he_star :
        e ∈ (contractEdgeSet G S).toGraph.edgeSet ∧
          (contractEdgeSet G S).target e = w :=
      (mem_inStar (contractEdgeSet G S) w e).mp he
    have he_retained : e ∈ G.toGraph.edgeSet ∧ e ∉ S :=
      (contractEdgeSet_edge_mem_iff G S e).mp he_star.1
    have htarget : identifyEndsMap G S (G.target e) = w := by
      exact he_star.2
    have htargetU : G.target e ∈ U :=
      (identifyEndsMap_fiber_eq_of_closed G S U w hU hclosed hw (G.target e)).mp
        htarget
    exact ⟨he_retained.1, he_retained.2, htargetU⟩
  · intro he
    have he_retained : e ∈ G.toGraph.edgeSet ∧ e ∉ S := ⟨he.1, he.2.1⟩
    have he_link :
        (contractEdgeSet G S).toGraph.IsLink e
          (identifyEndsMap G S (G.source e))
          (identifyEndsMap G S (G.target e)) :=
      contractEdgeSet_isLink_of_mem G S e he_retained
    have he_contract : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      he_link.edge_mem
    have htarget : identifyEndsMap G S (G.target e) = w :=
      hw (G.target e) he.2.2
    apply (mem_inStar (contractEdgeSet G S) w e).mpr
    exact ⟨he_contract, htarget⟩
