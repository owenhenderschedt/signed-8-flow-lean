-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Operations
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, and for every edge-label
set S ⊆ β, if IsTwoEdgeConnected(G), then the canonical contraction contractEdgeSet(G, S) is also
two-edge-connected:
IsTwoEdgeConnected(contractEdgeSet(G, S)).

The edge-label set S is arbitrary; no endpoint-closure, parallel-set, root, or additional
connectivity hypothesis is assumed.
-/
lemma contract_isTwoEdgeConnected {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (hG : IsTwoEdgeConnected G) :
    IsTwoEdgeConnected (contractEdgeSet G S) := by
  intro W1 W2 hW1 hW2 hdisj hcover
  let q := identifyEndsMap G S
  let V1 : Set α := G.toGraph.vertexSet ∩ q ⁻¹' W1
  let V2 : Set α := G.toGraph.vertexSet ∩ q ⁻¹' W2
  have hvertex :
      (contractEdgeSet G S).toGraph.vertexSet = q '' G.toGraph.vertexSet := by
    change (Graph.deleteEdges (Graph.map q G.toGraph) S).vertexSet =
      q '' G.toGraph.vertexSet
    rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_map]
  have hV1 : V1.Nonempty := by
    rcases hW1 with ⟨w, hw⟩
    have hwQ : w ∈ (contractEdgeSet G S).toGraph.vertexSet := by
      rw [← hcover]
      exact Set.mem_union_left W2 hw
    rw [hvertex] at hwQ
    rcases (Set.mem_image q G.toGraph.vertexSet w).1 hwQ with ⟨v, hv, hqv⟩
    refine ⟨v, ?_⟩
    refine ⟨hv, ?_⟩
    change q v ∈ W1
    rw [hqv]
    exact hw
  have hV2 : V2.Nonempty := by
    rcases hW2 with ⟨w, hw⟩
    have hwQ : w ∈ (contractEdgeSet G S).toGraph.vertexSet := by
      rw [← hcover]
      exact Set.mem_union_right W1 hw
    rw [hvertex] at hwQ
    rcases (Set.mem_image q G.toGraph.vertexSet w).1 hwQ with ⟨v, hv, hqv⟩
    refine ⟨v, ?_⟩
    refine ⟨hv, ?_⟩
    change q v ∈ W2
    rw [hqv]
    exact hw
  have hVdisj : Disjoint V1 V2 := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    exact Set.disjoint_left.1 hdisj hv1.2 hv2.2
  have hVcover : V1 ∪ V2 = G.toGraph.vertexSet := by
    apply Set.Subset.antisymm
    · intro v hv
      rcases hv with hv | hv
      · exact hv.1
      · exact hv.1
    · intro v hv
      have hqv : q v ∈ (contractEdgeSet G S).toGraph.vertexSet := by
        rw [hvertex]
        exact (Set.mem_image q G.toGraph.vertexSet (q v)).2 ⟨v, hv, rfl⟩
      have hside : q v ∈ W1 ∪ W2 := by
        rw [hcover]
        exact hqv
      rcases hside with hside | hside
      · exact Or.inl ⟨hv, hside⟩
      · exact Or.inr ⟨hv, hside⟩
  have hsource : 2 ≤ (cutEdges G V1 V2).ncard :=
    hG V1 V2 hV1 hV2 hVdisj hVcover
  have hcut : cutEdges G V1 V2 ⊆
      cutEdges (contractEdgeSet G S) W1 W2 := by
    intro e he
    change ∃ x y, G.toGraph.IsLink e x y ∧ x ∈ V1 ∧ y ∈ V2 at he
    rcases he with ⟨x, y, hxy, hx, hy⟩
    have hedge : e ∈ G.toGraph.edgeSet := hxy.edge_mem
    have heS : e ∉ S := by
      intro heS
      have heq := identifyEndsMap_source_eq_target_of_mem G S e ⟨hedge, heS⟩
      have hqxy : q x = q y := by
        rcases hxy.eq_and_eq_or_eq_and_eq (G.isLink_source_target e hedge) with h | h
        · simpa [q, h.1, h.2] using heq
        · simpa [q, h.1, h.2] using heq.symm
      have hqy : q x ∈ W2 := by
        simpa [hqxy] using hy.2
      exact Set.disjoint_left.1 hdisj hx.2 hqy
    have hretained : e ∈ (contractEdgeSet G S).toGraph.edgeSet :=
      (contractEdgeSet_edge_mem_iff G S e).2 ⟨hedge, heS⟩
    have hlink := contractEdgeSet_isLink_of_mem G S e
      ((contractEdgeSet_edge_mem_iff G S e).1 hretained)
    change ∃ a b, (contractEdgeSet G S).toGraph.IsLink e a b ∧
      a ∈ W1 ∧ b ∈ W2
    refine ⟨q x, q y, ?_, hx.2, hy.2⟩
    rcases hxy.eq_and_eq_or_eq_and_eq (G.isLink_source_target e hedge) with h | h
    · simpa [q, h.1, h.2] using hlink
    · simpa [q, h.1, h.2] using hlink.symm
  have hQfinite : (cutEdges (contractEdgeSet G S) W1 W2).Finite := by
    apply (contractEdgeSet G S).edgeSet_finite.subset
    intro e he
    change ∃ x y, (contractEdgeSet G S).toGraph.IsLink e x y ∧
      x ∈ W1 ∧ y ∈ W2 at he
    exact he.choose_spec.choose_spec.1.edge_mem
  exact le_trans hsource (Set.ncard_le_ncard hcut hQfinite)
