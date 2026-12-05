-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Logic.Relation
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.contractEdgeSet
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsMap
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsRel
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be arbitrary, and let `e : β`. Then
```
e ∈ (contractEdgeSet G S).toGraph.edgeSet ↔
  e ∈ G.toGraph.edgeSet ∧ e ∉ S
```

This is the exact retained-edge characterization of the accepted construction: `Graph.map` preserves
the original global edge labels, and the subsequent `Graph.deleteEdges` removes precisely the labels
in `S`. Unfolding the construction uses the accepted `identifyEndsMap G S`, induced by
`identifyEndsRel G S` and its `Relation.EqvGen` quotient semantics. The lemma makes no assertion
about incidence, endpoints, loops, parallel bundles, flows, or connectivity.
-/
lemma contractEdgeSet_edge_mem_iff {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (e : β) :
    e ∈ (contractEdgeSet G S).toGraph.edgeSet ↔
      e ∈ G.toGraph.edgeSet ∧ e ∉ S := by
  change
    (e ∈ (Graph.map (identifyEndsMap G S) G.toGraph).edgeSet ∧ e ∉ S) ↔
      e ∈ G.toGraph.edgeSet ∧ e ∉ S
  rw [Graph.edgeSet_map]
