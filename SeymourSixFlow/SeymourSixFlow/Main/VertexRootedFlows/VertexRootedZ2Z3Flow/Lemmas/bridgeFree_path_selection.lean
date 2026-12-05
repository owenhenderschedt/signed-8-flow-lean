-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Card
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.bridgeFree_endpoint_reachability
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β and every vertex u : α, if
IsTwoEdgeConnected G, u ∈ G.toGraph.vertexSet, 1 < G.toGraph.vertexSet.ncard, and every edge label d
: β satisfies ¬ IsOneEdgeCut (deleteVertex G u) d, then there exist distinct edge labels e₁,e₂ : β,
vertices x,x′ : α, and EdgePaths R, P, P′ in H = deleteVertex G u such that e₁ ∈ incidentEdges G u,
e₂ ∈ incidentEdges G u, G.toGraph.IsLink e₁ u x, G.toGraph.IsLink e₂ u x′, and x,x′ ∈
H.toGraph.vertexSet. The path R has vertex-list endpoints x and x′, and P and P′ each have
vertex-list endpoints x and x′; moreover EdgeDisjoint P P′, List.Nodup P.1.2, and List.Nodup P'.1.2.
No distinctness condition is imposed on x and x′, so x = x′ is allowed. The link and path conditions
use the canonical orientation-agnostic GraphModel representation, and no contraction, flow,
SimpleGraph, integer-flow, or additional connectivity hypothesis is assumed.
-/
lemma bridgeFree_path_selection {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (hsize : 1 < G.toGraph.vertexSet.ncard)
    (hno_cut : ∀ d : β, ¬ IsOneEdgeCut (deleteVertex G u) d) :
    ∃ (e1 e2 : β) (x x' : α)
        (R P P' : EdgePath (deleteVertex G u)),
      e1 ≠ e2 ∧
        e1 ∈ incidentEdges G u ∧
        e2 ∈ incidentEdges G u ∧
        G.toGraph.IsLink e1 u x ∧
        G.toGraph.IsLink e2 u x' ∧
        x ∈ (deleteVertex G u).toGraph.vertexSet ∧
        x' ∈ (deleteVertex G u).toGraph.vertexSet ∧
        R.1.1.head? = some x ∧
        R.1.1.getLast? = some x' ∧
        P.1.1.head? = some x ∧
        P.1.1.getLast? = some x' ∧
        P'.1.1.head? = some x ∧
        P'.1.1.getLast? = some x' ∧
        EdgeDisjoint P P' ∧
        List.Nodup P.1.2 ∧
        List.Nodup P'.1.2 := by
  obtain ⟨e1, e2, x, x', R, he12, he1, he2, hlink1, hlink2,
      hx, hx', hRhead, hRlast⟩ :=
    bridgeFree_endpoint_reachability G u hG hu hsize hno_cut
  obtain ⟨P, P', hPhead, hPlast, hP'head, hP'last, hdisj, hPnodup,
      hP'nodup⟩ :=
    exists_two_edge_disjoint_paths_of_no_oneEdgeCut_with_nodup G u hG
      e1 e2 x x' he12 he1 he2 hx hx' hlink1 hlink2 R hRhead hRlast hno_cut
  exact ⟨e1, e2, x, x', R, P, P', he12, he1, he2, hlink1, hlink2,
    hx, hx', hRhead, hRlast, hPhead, hPlast, hP'head, hP'last, hdisj,
    hPnodup, hP'nodup⟩
