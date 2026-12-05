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

Then the out-star of `w` in the contracted graph is exactly the set of original global edge labels
whose source lies in `U` and that are not contracted:
```
(contractEdgeSet G S).outStar w =
  { e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U }
```

Equivalently, for every original global edge label `e : β`, membership in the out-star on the left
is equivalent to `e ∈ G.toGraph.edgeSet`, `e ∉ S`, and `G.source e ∈ U`. The equality therefore has
both directions, retains the original edge-label type `β`, and removes exactly `S`.

The statement is graph-only and introduces no assumptions about parallel edges, flows, connectivity,
`G-u`, `E1/E2`, or finite sums; the in-star dual is a separate result.
-/
theorem contractEdgeSet_outStar_eq_of_fiber {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (U : Set α)
    (w :
      Quotient
        (Relation.EqvGen.setoid
          (fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y)))
    (hU : U.Nonempty)
    (hclosed : ∀ s ∈ S, G.source s ∈ U ↔ G.target s ∈ U)
    (hw : ∀ v ∈ U, identifyEndsMap G S v = w) :
    outStar (contractEdgeSet G S) w =
      {e : β | e ∈ G.toGraph.edgeSet ∧ e ∉ S ∧ G.source e ∈ U} := by
  ext e
  constructor
  · intro he
    have he_star :
        e ∈ (contractEdgeSet G S).toGraph.edgeSet ∧
          (contractEdgeSet G S).source e = w :=
      (mem_outStar (contractEdgeSet G S) w e).mp he
    have he_retained : e ∈ G.toGraph.edgeSet ∧ e ∉ S :=
      (contractEdgeSet_edge_mem_iff G S e).mp he_star.1
    have hsource : identifyEndsMap G S (G.source e) = w := by
      exact he_star.2
    have hsourceU : G.source e ∈ U :=
      (identifyEndsMap_fiber_eq_of_closed G S U w hU hclosed hw (G.source e)).mp
        hsource
    exact ⟨he_retained.1, he_retained.2, hsourceU⟩
  · intro he
    have he_retained : e ∈ G.toGraph.edgeSet ∧ e ∉ S := ⟨he.1, he.2.1⟩
    have he_link :
        (contractEdgeSet G S).toGraph.IsLink e
          (identifyEndsMap G S (G.source e))
          (identifyEndsMap G S (G.target e)) :=
      contractEdgeSet_isLink_of_mem G S e he_retained
    have he_contract : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      he_link.edge_mem
    have hsource : identifyEndsMap G S (G.source e) = w :=
      hw (G.source e) he.2.2
    apply (mem_outStar (contractEdgeSet G S) w e).mpr
    exact ⟨he_contract, hsource⟩
