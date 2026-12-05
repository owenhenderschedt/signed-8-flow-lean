-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finset.Disjoint
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgeDisjoint
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.EdgePath
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathEdgeSet
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_edgePath_nodup_subset
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Theorems.exists_two_edge_disjoint_paths_of_no_oneEdgeCut
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let G be a finite directed multigraph, let u be a vertex of G, and set H := deleteVertex G u
exactly. Assume IsTwoEdgeConnected G. Let eₓ and eₓ′ be distinct global edge labels in incidentEdges
G u, and let x and x′ be vertices of H such that the underlying symmetric Graph.IsLink relation
links eₓ to u and x and links eₓ′ to u and x′; x and x′ are allowed to coincide. Assume explicitly
that x and x′ are reachable in H by a witness R : EdgePath H whose first vertex is x and whose last
vertex is x′. Also assume ¬ IsOneEdgeCut H, meaning that there do not exist nonempty disjoint vertex
sets A and B partitioning the vertex set of H and an edge e with cutEdges H A B = {e}; in
particular, a zero-edge cut is not treated as a singleton cut. Then there exist EdgePaths P and P′
over exactly H such that P starts at x and ends at x′, P′ starts at x and ends at x′, and
EdgeDisjoint P P′ holds for their global edge-label supports. Moreover, the global edge-label list
components `P.1.2` and `P′.1.2` are each `List.Nodup`. The paths retain the committed
orientation-agnostic multigraph semantics, including loops and parallel edge labels, and the
conclusion remains valid when x = x′; no additional connectivity predicate, simplicity, flow,
contraction, or SimpleGraph assumption is part of the statement.
-/
theorem exists_two_edge_disjoint_paths_of_no_oneEdgeCut_with_nodup
    {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α)
    (hG : IsTwoEdgeConnected G) :
    let H := deleteVertex G u
    ∀ (e₁ e₂ : β) (x x' : α),
      e₁ ≠ e₂ →
        e₁ ∈ incidentEdges G u →
          e₂ ∈ incidentEdges G u →
            x ∈ H.toGraph.vertexSet →
              x' ∈ H.toGraph.vertexSet →
                G.toGraph.IsLink e₁ u x →
                  G.toGraph.IsLink e₂ u x' →
                    ∀ (R : EdgePath H),
                      R.1.1.head? = some x →
                        R.1.1.getLast? = some x' →
                          (∀ e : β, ¬ IsOneEdgeCut H e) →
                            ∃ P P' : EdgePath H,
                              P.1.1.head? = some x ∧
                                P.1.1.getLast? = some x' ∧
                                  P'.1.1.head? = some x ∧
                                    P'.1.1.getLast? = some x' ∧
                                      EdgeDisjoint P P' ∧
                                          List.Nodup P.1.2 ∧
                                          List.Nodup P'.1.2 := by
  dsimp
  intro e₁ e₂ x x' he12 he₁ he₂ hx hx' hlink₁ hlink₂ R hR_start hR_end hno_cut
  obtain ⟨P, P', hP_start, hP_end, hP'_start, hP'_end, hdisj⟩ :=
    exists_two_edge_disjoint_paths_of_no_oneEdgeCut G u hG e₁ e₂ x x'
      he12 he₁ he₂ hx hx' hlink₁ hlink₂ R hR_start hR_end hno_cut
  obtain ⟨Q, hQ_start_P, hQ_end_P, hQ_nodup, hQ_subset⟩ :=
    exists_edgePath_nodup_subset (deleteVertex G u) P
  obtain ⟨Q', hQ'_start_P', hQ'_end_P', hQ'_nodup, hQ'_subset⟩ :=
    exists_edgePath_nodup_subset (deleteVertex G u) P'
  have hQ_start : Q.1.1.head? = some x :=
    hQ_start_P.trans hP_start
  have hQ_end : Q.1.1.getLast? = some x' :=
    hQ_end_P.trans hP_end
  have hQ'_start : Q'.1.1.head? = some x :=
    hQ'_start_P'.trans hP'_start
  have hQ'_end : Q'.1.1.getLast? = some x' :=
    hQ'_end_P'.trans hP'_end
  have hQ_disjoint : EdgeDisjoint Q Q' := by
    unfold EdgeDisjoint at hdisj ⊢
    rw [Finset.disjoint_left] at hdisj ⊢
    intro d hdQ hdQ'
    exact hdisj (hQ_subset hdQ) (hQ'_subset hdQ')
  exact ⟨Q, Q', hQ_start, hQ_end, hQ'_start, hQ'_end, hQ_disjoint,
    hQ_nodup, hQ'_nodup⟩
