-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `u : α`. The graph `G-u` obtained by deleting
the vertex `u`, written `deleteVertex G u`, is a `FiniteDirectedMultigraph α β` with the same global
edge type `β` whose underlying graph is Mathlib vertex deletion of the singleton `{u}` and whose
orientation maps are those of `G`:

`(deleteVertex G u).toGraph = G.toGraph.deleteVerts {u}`

`(deleteVertex G u).source = G.source`

`(deleteVertex G u).target = G.target`

Mathlib `Graph.deleteVerts {u}` is the induced subgraph on `V(G) \ {u}`, matching Diestel's `G-u :=
G[V \ {u}]` and the source `G-u` at paper/short6flow.tex L116: `u` and every edge incident with `u`
are removed, while remaining edges keep their identity in `β` and the source/target data of `G`. The
`FiniteDirectedMultigraph` axioms hold because remaining `IsLink` is `G.toGraph.IsLink` at ends
outside `{u}`, so `G.source` and `G.target` remain compatible on the remaining edge set, and because
the vertex and edge sets of `G` are finite. This is ordinary vertex deletion, not contraction `G/S`,
and it does not change the edge type.
-/
def deleteVertex {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α) :
    FiniteDirectedMultigraph α β where
  toGraph := G.toGraph.deleteVerts {u}
  source := G.source
  target := G.target
  isLink_source_target := by
    intro e he
    rw [Graph.edgeSet_deleteVerts] at he
    obtain ⟨x, y, hxy, hx, hy⟩ := he
    have hst := G.isLink_source_target e hxy.edge_mem
    rw [Graph.deleteVerts_isLink]
    rcases hxy.eq_and_eq_or_eq_and_eq hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hst, hx, hy⟩
    · exact ⟨hst, hy, hx⟩
  vertexSet_finite := by
    rw [Graph.vertexSet_deleteVerts]
    exact G.vertexSet_finite.sdiff
  edgeSet_finite := by
    refine Set.Finite.subset G.edgeSet_finite ?_
    intro e he
    rw [Graph.edgeSet_deleteVerts] at he
    obtain ⟨x, y, hxy, _, _⟩ := he
    exact hxy.edge_mem
