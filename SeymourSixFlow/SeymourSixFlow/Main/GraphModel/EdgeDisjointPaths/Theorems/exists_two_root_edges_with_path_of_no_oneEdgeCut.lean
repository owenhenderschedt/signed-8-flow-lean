-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Card
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_two_root_edges_with_reachable_endpoints
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a finite directed multigraph and let `u` be a vertex of `G`. Assume `IsTwoEdgeConnected
G`, `u ∈ G.toGraph.vertexSet`, and `1 < (G.toGraph.vertexSet).ncard`. Set `H := deleteVertex G u`
and assume explicitly the no-one-edge-cut condition `∀ d, ¬ IsOneEdgeCut H d`.

Equivalently, no edge label `d` is the unique edge in the cut between two nonempty disjoint parts of
a bipartition of the vertex set of `H`, with that cut expressed by the committed `cutEdges`
relation; a zero-edge cut is not treated as a singleton cut.

Then there exist distinct global edge labels `e₁` and `e₂` and vertices `x` and `x′` in
`H.toGraph.vertexSet` such that `e₁` and `e₂` belong to `incidentEdges G u`. In the underlying graph
of `G`, the symmetric `Graph.IsLink` relation records incidence of `e₁` between `u` and `x`, and of
`e₂` between `u` and `x′`; the endpoints may coincide, so `x = x′` is allowed. Moreover, there is an
edge-labelled path `R : EdgePath H` whose first vertex is `x` and whose last vertex is `x′`.

The conclusion uses the canonical orientation-agnostic `EdgePath` representation over the deleted
finite directed multigraph, retaining global edge labels and thereby preserving loops and parallel
edges.
-/
theorem exists_two_root_edges_with_path_of_no_oneEdgeCut
    {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (hcard : 1 < (G.toGraph.vertexSet).ncard)
    (hno_cut : ∀ d, ¬ IsOneEdgeCut (deleteVertex G u) d) :
    let H := deleteVertex G u
    ∃ (e₁ e₂ : β) (x x' : α) (R : EdgePath H),
      e₁ ≠ e₂ ∧
        e₁ ∈ incidentEdges G u ∧
          e₂ ∈ incidentEdges G u ∧
            G.toGraph.IsLink e₁ u x ∧
              G.toGraph.IsLink e₂ u x' ∧
                x ∈ H.toGraph.vertexSet ∧
                  x' ∈ H.toGraph.vertexSet ∧
                      R.1.1.head? = some x ∧
                      R.1.1.getLast? = some x' := by
  exact exists_two_root_edges_with_reachable_endpoints G u hG hu hcard hno_cut
