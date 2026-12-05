-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.contractEdgeSet
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsMap
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_edge_mem_iff
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be arbitrary, and let `e : β`. If
```
e ∈ G.toGraph.edgeSet ∧ e ∉ S
```
then
```
(contractEdgeSet G S).toGraph.IsLink e
  (identifyEndsMap G S (G.source e))
  (identifyEndsMap G S (G.target e))
```

Thus every edge label of `G` that is not in the contracted set remains linked in the underlying
graph of `contractEdgeSet G S`, between the quotient images of its original directed source and
target. The result uses the accepted retained-edge characterization together with the
map-then-delete construction and applies to arbitrary `S`. It makes no assertion about parallel
sets, loops, flows, cuts, connectivity, or `G-u`.
-/
lemma contractEdgeSet_isLink_of_mem {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (e : β)
    (h : e ∈ G.toGraph.edgeSet ∧ e ∉ S) :
    (contractEdgeSet G S).toGraph.IsLink e
      (identifyEndsMap G S (G.source e))
      (identifyEndsMap G S (G.target e)) := by
  have he_survives : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
    (contractEdgeSet_edge_mem_iff G S e).2 h
  change
    e ∈ (Graph.map (identifyEndsMap G S) G.toGraph).edgeSet ∧ e ∉ S at he_survives
  change
    (Graph.deleteEdges (Graph.map (identifyEndsMap G S) G.toGraph) S).IsLink e
      (identifyEndsMap G S (G.source e))
      (identifyEndsMap G S (G.target e))
  rw [Graph.deleteEdges_isLink]
  exact ⟨(G.isLink_source_target e h.1).map (identifyEndsMap G S), he_survives.2⟩
