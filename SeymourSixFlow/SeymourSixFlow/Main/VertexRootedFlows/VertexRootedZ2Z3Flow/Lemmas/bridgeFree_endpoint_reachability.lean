-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Card
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β and every vertex u : α, if
IsTwoEdgeConnected G, u ∈ G.toGraph.vertexSet, 1 < G.toGraph.vertexSet.ncard, and every edge label d
: β satisfies ¬ IsOneEdgeCut (deleteVertex G u) d, then, with H = deleteVertex G u, there exist
distinct edge labels e₁,e₂ : β, vertices x,x′ : α, and an EdgePath R in H such that e₁ ∈
incidentEdges G u, e₂ ∈ incidentEdges G u, G.toGraph.IsLink e₁ u x, G.toGraph.IsLink e₂ u x′, and
x,x′ ∈ H.toGraph.vertexSet. The vertex list of R has head x and last vertex x′, so R is a path in H
from x to x′. No distinctness condition is imposed on x and x′, so x = x′ is allowed. The
no-one-edge-cut premise is the universal condition over all edge labels shown above, and all links
use the canonical orientation-agnostic GraphModel representation. No returned pair of disjoint
paths, contraction, flow, SimpleGraph, integer-flow, or additional connectivity assumption is
included.
-/
lemma bridgeFree_endpoint_reachability {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (hsize : 1 < G.toGraph.vertexSet.ncard)
    (hno_cut : ∀ d : β, ¬ IsOneEdgeCut (deleteVertex G u) d) :
    ∃ (e1 e2 : β) (x x' : α) (R : EdgePath (deleteVertex G u)),
      e1 ≠ e2 ∧
        e1 ∈ incidentEdges G u ∧
        e2 ∈ incidentEdges G u ∧
        G.toGraph.IsLink e1 u x ∧
        G.toGraph.IsLink e2 u x' ∧
        x ∈ (deleteVertex G u).toGraph.vertexSet ∧
        x' ∈ (deleteVertex G u).toGraph.vertexSet ∧
        R.1.1.head? = some x ∧
        R.1.1.getLast? = some x' := by
  simpa only using
    (exists_two_root_edges_with_path_of_no_oneEdgeCut G u hG hu hsize hno_cut)
