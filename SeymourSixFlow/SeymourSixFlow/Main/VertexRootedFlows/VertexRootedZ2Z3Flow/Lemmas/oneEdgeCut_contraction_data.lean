-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
import Mathlib.Order.Disjoint
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_isTwoEdgeConnected
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_vertexSet_ncard_lt
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.contract_vertex_mem
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Lemmas.oneEdgeCut_partition
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every vertex u : α, and
every edge label e : β, if IsTwoEdgeConnected G, u ∈ G.toGraph.vertexSet, and IsOneEdgeCut
(deleteVertex G u) e, then there exist vertex sets V₁, V₂ ⊆ α and edge-label sets E₁, E₂ ⊆ β such
that V₁ and V₂ are nonempty and disjoint, V₁ ∪ V₂ = (deleteVertex G u).toGraph.vertexSet, and
cutEdges (deleteVertex G u) V₁ V₂ = {e}; moreover e ∈ G.toGraph.edgeSet, E₁ ∪ E₂ = G.toGraph.edgeSet
\ {e}, and E₁ and E₂ are disjoint. Every d ∈ E₁ has both canonical ends G.source d and G.target d in
V₁ ∪ {u}, and every d ∈ E₂ has both canonical ends G.source d and G.target d in V₂ ∪ {u}.

For i = 1 and i = 2, write Gᵢ = contractEdgeSet G Eᵢ and wᵢ = identifyEndsMap G Eᵢ u. Then
IsTwoEdgeConnected Gᵢ, Gᵢ.toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard, and wᵢ ∈
Gᵢ.toGraph.vertexSet. Every x ∈ Vᵢ ∪ {u} has identifyEndsMap G Eᵢ x = wᵢ, and e ∈ Gᵢ.toGraph.edgeSet
∩ incidentEdges Gᵢ wᵢ. Thus the explicit source side, partition, endpoint, canonical quotient,
identified-root, surviving-edge, and root-incident data are all available for the two contractions.
No additional connectedness, endpoint-closure, parallel-set, SimpleGraph, or integer-flow assumption
is made.
-/
lemma oneEdgeCut_contraction_data {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α) (e : β)
    (hG : IsTwoEdgeConnected G)
    (hu : u ∈ G.toGraph.vertexSet)
    (he : IsOneEdgeCut (deleteVertex G u) e) :
    ∃ (V1 V2 : Set α) (E1 E2 : Set β),
      V1.Nonempty ∧
        V2.Nonempty ∧
        Disjoint V1 V2 ∧
        V1 ∪ V2 = (deleteVertex G u).toGraph.vertexSet ∧
        cutEdges (deleteVertex G u) V1 V2 = {e} ∧
        e ∈ G.toGraph.edgeSet ∧
        E1 ∪ E2 = G.toGraph.edgeSet \ {e} ∧
        Disjoint E1 E2 ∧
        (∀ d ∈ E1,
          G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u}) ∧
        (∀ d ∈ E2,
          G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u}) ∧
        ∃ (w1 : (contractEdgeSet G E1).toGraph.vertexSet)
          (w2 : (contractEdgeSet G E2).toGraph.vertexSet),
          w1.1 = identifyEndsMap G E1 u ∧
            w2.1 = identifyEndsMap G E2 u ∧
            IsTwoEdgeConnected (contractEdgeSet G E1) ∧
            IsTwoEdgeConnected (contractEdgeSet G E2) ∧
            (contractEdgeSet G E1).toGraph.vertexSet.ncard <
              G.toGraph.vertexSet.ncard ∧
            (contractEdgeSet G E2).toGraph.vertexSet.ncard <
              G.toGraph.vertexSet.ncard ∧
            (∀ x ∈ V1 ∪ {u},
              identifyEndsMap G E1 x = w1) ∧
            (∀ x ∈ V2 ∪ {u},
              identifyEndsMap G E2 x = w2) ∧
            e ∈ (contractEdgeSet G E1).toGraph.edgeSet ∩
              incidentEdges (contractEdgeSet G E1) w1 ∧
            e ∈ (contractEdgeSet G E2).toGraph.edgeSet ∩
              incidentEdges (contractEdgeSet G E2) w2 := by
  classical
  rcases oneEdgeCut_partition G u e hu he with
    ⟨V1, V2, E1, E2, hV1, hV2, hdisj, hcover, hcut, heG,
      hEunion, hEdisj, hE1ends, hE2ends⟩
  have hdel_vertex :
      (deleteVertex G u).toGraph.vertexSet = G.toGraph.vertexSet \ {u} := by
    change (G.toGraph.deleteVerts {u}).vertexSet = G.toGraph.vertexSet \ {u}
    rw [Graph.vertexSet_deleteVerts]
  have hu_not_V1 : u ∉ V1 := by
    intro hu1
    have hu_del : u ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [← hcover]
      exact Or.inl hu1
    rw [hdel_vertex] at hu_del
    exact hu_del.2 (by simp)
  have hu_not_V2 : u ∉ V2 := by
    intro hu2
    have hu_del : u ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [← hcover]
      exact Or.inr hu2
    rw [hdel_vertex] at hu_del
    exact hu_del.2 (by simp)
  have hV1G : V1 ⊆ G.toGraph.vertexSet := by
    intro v hv
    have hv_del : v ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [← hcover]
      exact Or.inl hv
    rw [hdel_vertex] at hv_del
    exact hv_del.1
  have hV2G : V2 ⊆ G.toGraph.vertexSet := by
    intro v hv
    have hv_del : v ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [← hcover]
      exact Or.inr hv
    rw [hdel_vertex] at hv_del
    exact hv_del.1
  have hU1G : V1 ∪ {u} ⊆ G.toGraph.vertexSet := by
    intro v hv
    rcases hv with hv | hv
    · exact hV1G hv
    · have hvu : v = u := by
        simpa only [Set.mem_singleton_iff] using hv
      simpa [hvu] using hu
  have hU2G : V2 ∪ {u} ⊆ G.toGraph.vertexSet := by
    intro v hv
    rcases hv with hv | hv
    · exact hV2G hv
    · have hvu : v = u := by
        simpa only [Set.mem_singleton_iff] using hv
      simpa [hvu] using hu
  have hecut_mem : e ∈ cutEdges (deleteVertex G u) V1 V2 := by
    rw [hcut]
    simp
  change ∃ x y, (deleteVertex G u).toGraph.IsLink e x y ∧
      x ∈ V1 ∧ y ∈ V2 at hecut_mem
  rcases hecut_mem with ⟨x, y, hxy_del, hx1, hy2⟩
  have hxy : G.toGraph.IsLink e x y := by
    have hxy_del' : (G.toGraph.deleteVerts ({u} : Set α)).IsLink e x y := by
      change (deleteVertex G u).toGraph.IsLink e x y
      exact hxy_del
    exact ((Graph.deleteVerts_isLink (G.toGraph) ({u} : Set α)).mp hxy_del').1
  have heorient :
      (G.source e = x ∧ G.target e = y) ∨
        (G.source e = y ∧ G.target e = x) := by
    rcases hxy.eq_and_eq_or_eq_and_eq (G.isLink_source_target e heG) with h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr ⟨h.2.symm, h.1.symm⟩
  have hlink_end_mem :
      ∀ {d : β} {a b : α} {U : Set α},
        G.toGraph.IsLink d a b →
          G.source d ∈ U ∧ G.target d ∈ U →
            a ∈ U ∧ b ∈ U := by
    intro d a b U hab hends
    rcases hab.eq_and_eq_or_eq_and_eq
        (G.isLink_source_target d hab.edge_mem) with h | h
    · simpa [h.1, h.2] using hends
    · exact ⟨by simpa [h.1] using hends.2,
        by simpa [h.2] using hends.1⟩
  have hV2u : (V2 ∪ {u}).Nonempty := by
    refine ⟨u, ?_⟩
    exact Or.inr (by simp)
  have hV1u : (V1 ∪ {u}).Nonempty := by
    refine ⟨u, ?_⟩
    exact Or.inr (by simp)
  have hdisj1 : Disjoint V1 (V2 ∪ {u}) := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    rcases hv2 with hv2 | hvu
    · exact Set.disjoint_left.1 hdisj hv1 hv2
    · have hv_eq : v = u := by
        simpa only [Set.mem_singleton_iff] using hvu
      exact hu_not_V1 (by simpa [hv_eq] using hv1)
  have hdisj2 : Disjoint V2 (V1 ∪ {u}) := by
    rw [Set.disjoint_left]
    intro v hv2 hv1
    rcases hv1 with hv1 | hvu
    · exact Set.disjoint_left.1 hdisj.symm hv2 hv1
    · have hv_eq : v = u := by
        simpa only [Set.mem_singleton_iff] using hvu
      exact hu_not_V2 (by simpa [hv_eq] using hv2)
  have hcover1 : V1 ∪ (V2 ∪ {u}) = G.toGraph.vertexSet := by
    apply Set.Subset.antisymm
    · intro v hv
      rcases hv with hv | hv
      · exact hV1G hv
      · rcases hv with hv | hv
        · exact hV2G hv
        · have hv_eq : v = u := by
            simpa only [Set.mem_singleton_iff] using hv
          simpa [hv_eq] using hu
    · intro v hv
      by_cases hv_eq : v = u
      · exact Or.inr (Or.inr (by simp [hv_eq]))
      · have hv_del : v ∈ (deleteVertex G u).toGraph.vertexSet := by
          rw [hdel_vertex]
          exact ⟨hv, by simpa only [Set.mem_singleton_iff] using hv_eq⟩
        have hv_side : v ∈ V1 ∪ V2 := by
          rw [hcover]
          exact hv_del
        rcases hv_side with hv1 | hv2
        · exact Or.inl hv1
        · exact Or.inr (Or.inl hv2)
  have hcover2 : V2 ∪ (V1 ∪ {u}) = G.toGraph.vertexSet := by
    apply Set.Subset.antisymm
    · intro v hv
      rcases hv with hv | hv
      · exact hV2G hv
      · rcases hv with hv | hv
        · exact hV1G hv
        · have hv_eq : v = u := by
            simpa only [Set.mem_singleton_iff] using hv
          simpa [hv_eq] using hu
    · intro v hv
      by_cases hv_eq : v = u
      · exact Or.inr (Or.inr (by simp [hv_eq]))
      · have hv_del : v ∈ (deleteVertex G u).toGraph.vertexSet := by
          rw [hdel_vertex]
          exact ⟨hv, by simpa only [Set.mem_singleton_iff] using hv_eq⟩
        have hv_side : v ∈ V1 ∪ V2 := by
          rw [hcover]
          exact hv_del
        rcases hv_side with hv1 | hv2
        · exact Or.inr (Or.inl hv1)
        · exact Or.inl hv2
  have hcut1_lower : 2 ≤ (cutEdges G V1 (V2 ∪ {u})).ncard :=
    hG V1 (V2 ∪ {u}) hV1 hV2u hdisj1 hcover1
  have hcut2_lower : 2 ≤ (cutEdges G V2 (V1 ∪ {u})).ncard :=
    hG V2 (V1 ∪ {u}) hV2 hV1u hdisj2 hcover2
  have hecut1 : e ∈ cutEdges G V1 (V2 ∪ {u}) := by
    change ∃ a b, G.toGraph.IsLink e a b ∧
      a ∈ V1 ∧ b ∈ V2 ∪ {u}
    exact ⟨x, y, hxy, hx1, Or.inl hy2⟩
  have hecut2 : e ∈ cutEdges G V2 (V1 ∪ {u}) := by
    change ∃ a b, G.toGraph.IsLink e a b ∧
      a ∈ V2 ∧ b ∈ V1 ∪ {u}
    exact ⟨y, x, hxy.symm, hy2, Or.inl hx1⟩
  have hsecond :
      ∀ (A B : Set α), 2 ≤ (cutEdges G A B).ncard →
        ∃ f, f ∈ cutEdges G A B ∧ f ≠ e := by
    intro A B htwo
    by_contra hnone
    have hsub : cutEdges G A B ⊆ ({e} : Set β) := by
      intro f hf
      by_cases hfe : f = e
      · simp [hfe]
      · exact (hnone ⟨f, hf, hfe⟩).elim
    have hle : (cutEdges G A B).ncard ≤ ({e} : Set β).ncard :=
      Set.ncard_le_ncard hsub (by simp)
    have hbad : (2 : Nat) ≤ 1 := by
      calc
        2 ≤ (cutEdges G A B).ncard := htwo
        _ ≤ ({e} : Set β).ncard := hle
        _ = 1 := Set.ncard_singleton e
    omega
  have hnonloop1 :
      ∃ f ∈ E1, ∃ a b : α,
        a ≠ b ∧ f ∈ G.toGraph.edgeSet ∧ G.toGraph.IsLink f a b := by
    rcases hsecond V1 (V2 ∪ {u}) hcut1_lower with
      ⟨f, hfcut, hfne⟩
    change ∃ a b, G.toGraph.IsLink f a b ∧
      a ∈ V1 ∧ b ∈ V2 ∪ {u} at hfcut
    rcases hfcut with ⟨a, b, hflink, ha1, hb⟩
    have hbu : b = u := by
      by_contra hbne
      rcases hb with hb2 | hbu
      · have ha_ne : a ≠ u := by
          intro hau
          exact hu_not_V1 (by simpa [hau] using ha1)
        have hb_ne : b ≠ u := by
          intro hbu'
          exact hu_not_V2 (by simpa [hbu'] using hb2)
        have hfdel : (deleteVertex G u).toGraph.IsLink f a b := by
          change (G.toGraph.deleteVerts ({u} : Set α)).IsLink f a b
          rw [Graph.deleteVerts_isLink]
          exact ⟨hflink,
            (by simpa only [Set.mem_singleton_iff] using ha_ne),
            (by simpa only [Set.mem_singleton_iff] using hb_ne)⟩
        have hfcut : f ∈ cutEdges (deleteVertex G u) V1 V2 := by
          change ∃ c d, (deleteVertex G u).toGraph.IsLink f c d ∧
            c ∈ V1 ∧ d ∈ V2
          exact ⟨a, b, hfdel, ha1, hb2⟩
        have hf_single : f ∈ ({e} : Set β) := by
          rw [← hcut]
          exact hfcut
        have hfe : f = e := by
          simpa only [Set.mem_singleton_iff] using hf_single
        exact (hfne hfe).elim
      · have hbeq : b = u := by
          simpa only [Set.mem_singleton_iff] using hbu
        exact (hbne hbeq).elim
    have hfG : f ∈ G.toGraph.edgeSet := hflink.edge_mem
    have hfD : f ∈ G.toGraph.edgeSet \ {e} := by
      refine ⟨hfG, ?_⟩
      simpa only [Set.mem_singleton_iff] using hfne
    have hfpart : f ∈ E1 ∪ E2 := by
      rw [hEunion]
      exact hfD
    have hfE1 : f ∈ E1 := by
      rcases hfpart with hf1 | hf2
      · exact hf1
      · have hends := hE2ends f hf2
        have hab2 := hlink_end_mem hflink hends
        rcases hab2.1 with ha2 | hau
        · exact (Set.disjoint_left.1 hdisj ha1 ha2).elim
        · have haeq : a = u := by
            simpa only [Set.mem_singleton_iff] using hau
          exact (hu_not_V1 (by simpa [haeq] using ha1)).elim
    have hane : a ≠ u := by
      intro haeq
      exact hu_not_V1 (by simpa [haeq] using ha1)
    refine ⟨f, hfE1, a, u, hane, hfG, ?_⟩
    simpa [hbu] using hflink
  have hnonloop2 :
      ∃ f ∈ E2, ∃ a b : α,
        a ≠ b ∧ f ∈ G.toGraph.edgeSet ∧ G.toGraph.IsLink f a b := by
    rcases hsecond V2 (V1 ∪ {u}) hcut2_lower with
      ⟨f, hfcut, hfne⟩
    change ∃ a b, G.toGraph.IsLink f a b ∧
      a ∈ V2 ∧ b ∈ V1 ∪ {u} at hfcut
    rcases hfcut with ⟨a, b, hflink, ha2, hb⟩
    have hbu : b = u := by
      by_contra hbne
      rcases hb with hb1 | hbu
      · have ha_ne : a ≠ u := by
          intro hau
          exact hu_not_V2 (by simpa [hau] using ha2)
        have hb_ne : b ≠ u := by
          intro hbu'
          exact hu_not_V1 (by simpa [hbu'] using hb1)
        have hfdel : (deleteVertex G u).toGraph.IsLink f a b := by
          change (G.toGraph.deleteVerts ({u} : Set α)).IsLink f a b
          rw [Graph.deleteVerts_isLink]
          exact ⟨hflink,
            (by simpa only [Set.mem_singleton_iff] using ha_ne),
            (by simpa only [Set.mem_singleton_iff] using hb_ne)⟩
        have hfcut : f ∈ cutEdges (deleteVertex G u) V1 V2 := by
          change ∃ c d, (deleteVertex G u).toGraph.IsLink f c d ∧
            c ∈ V1 ∧ d ∈ V2
          exact ⟨b, a, hfdel.symm, hb1, ha2⟩
        have hf_single : f ∈ ({e} : Set β) := by
          rw [← hcut]
          exact hfcut
        have hfe : f = e := by
          simpa only [Set.mem_singleton_iff] using hf_single
        exact (hfne hfe).elim
      · have hbeq : b = u := by
          simpa only [Set.mem_singleton_iff] using hbu
        exact (hbne hbeq).elim
    have hfG : f ∈ G.toGraph.edgeSet := hflink.edge_mem
    have hfD : f ∈ G.toGraph.edgeSet \ {e} := by
      refine ⟨hfG, ?_⟩
      simpa only [Set.mem_singleton_iff] using hfne
    have hfpart : f ∈ E1 ∪ E2 := by
      rw [hEunion]
      exact hfD
    have hfE2 : f ∈ E2 := by
      rcases hfpart with hf1 | hf2
      · have hends := hE1ends f hf1
        have hab1 := hlink_end_mem hflink hends
        rcases hab1.1 with ha1 | hau
        · exact (Set.disjoint_left.1 hdisj.symm ha2 ha1).elim
        · have haeq : a = u := by
            simpa only [Set.mem_singleton_iff] using hau
          exact (hu_not_V2 (by simpa [haeq] using ha2)).elim
      · exact hf2
    have hane : a ≠ u := by
      intro haeq
      exact hu_not_V2 (by simpa [haeq] using ha2)
    refine ⟨f, hfE2, a, u, hane, hfG, ?_⟩
    simpa [hbu] using hflink
  have hE1G : ∀ d ∈ E1, d ∈ G.toGraph.edgeSet := by
    intro d hd
    have hdpart : d ∈ E1 ∪ E2 := Or.inl hd
    rw [hEunion] at hdpart
    exact hdpart.1
  have hE2G : ∀ d ∈ E2, d ∈ G.toGraph.edgeSet := by
    intro d hd
    have hdpart : d ∈ E1 ∪ E2 := Or.inr hd
    rw [hEunion] at hdpart
    exact hdpart.1
  have hcollapse_of_side :
      ∀ (A B : Set α) (EA EB : Set β),
        Disjoint A B →
          (∀ d ∈ EA,
            G.source d ∈ A ∪ {u} ∧ G.target d ∈ A ∪ {u}) →
          (∀ d ∈ EB,
            G.source d ∈ B ∪ {u} ∧ G.target d ∈ B ∪ {u}) →
          EA ∪ EB = G.toGraph.edgeSet \ {e} →
          (∀ d ∈ EA,
            identifyEndsMap G EA (G.source d) =
              identifyEndsMap G EA (G.target d)) →
          A ∪ {u} ⊆ G.toGraph.vertexSet →
          ∀ z ∈ A ∪ {u},
            identifyEndsMap G EA z = identifyEndsMap G EA u := by
    intro A B EA EB hAB hEAends' hEBends' hEunion' hqedge hAsub
    let q := identifyEndsMap G EA
    intro z hz
    change q z = q u
    by_contra hneq
    let C : Set α := {v | q v = q u}
    let X : Set α := (A ∪ {u}) \ C
    let Y : Set α := G.toGraph.vertexSet \ X
    have hzX : z ∈ X := by
      change z ∈ A ∪ {u} ∧ q z ≠ q u
      exact ⟨hz, hneq⟩
    have huY : u ∈ Y := by
      refine ⟨hu, ?_⟩
      intro huX
      exact (huX.2 rfl).elim
    have hXYdisj : Disjoint X Y := by
      rw [Set.disjoint_left]
      intro v hvX hvY
      exact hvY.2 hvX
    have hXYcover : X ∪ Y = G.toGraph.vertexSet := by
      apply Set.Subset.antisymm
      · intro v hv
        rcases hv with hv | hv
        · exact hAsub hv.1
        · exact hv.1
      · intro v hv
        by_cases hvX : v ∈ X
        · exact Or.inl hvX
        · exact Or.inr ⟨hv, hvX⟩
    have hcut_lower : 2 ≤ (cutEdges G X Y).ncard :=
      hG X Y ⟨z, hzX⟩ ⟨u, huY⟩ hXYdisj hXYcover
    have hcut_subset : cutEdges G X Y ⊆ ({e} : Set β) := by
      intro d hd
      change ∃ a b, G.toGraph.IsLink d a b ∧
        a ∈ X ∧ b ∈ Y at hd
      rcases hd with ⟨a, b, hab, haX, hbY⟩
      change a ∈ A ∪ {u} ∧ q a ≠ q u at haX
      have hdG : d ∈ G.toGraph.edgeSet := hab.edge_mem
      have hdeq : d = e := by
        by_contra hdene
        have hdD : d ∈ G.toGraph.edgeSet \ {e} := by
          refine ⟨hdG, ?_⟩
          simpa only [Set.mem_singleton_iff] using hdene
        have hdpart : d ∈ EA ∪ EB := by
          rw [hEunion']
          exact hdD
        rcases hdpart with hdEA | hdEB
        · have habA := hlink_end_mem hab (hEAends' d hdEA)
          have hqab : q a = q b := by
            rcases hab.eq_and_eq_or_eq_and_eq
                (G.isLink_source_target d hdG) with h | h
            · simpa [h.1, h.2] using hqedge d hdEA
            · simpa [h.1, h.2] using (hqedge d hdEA).symm
          have hbX : b ∈ X := by
            change b ∈ A ∪ {u} ∧ q b ≠ q u
            refine ⟨habA.2, ?_⟩
            intro hqb
            exact haX.2 (hqab.trans hqb)
          exact (hbY.2 hbX).elim
        · have habB := hlink_end_mem hab (hEBends' d hdEB)
          have ha_eq : a = u := by
            rcases haX.1 with haA | hau
            · rcases habB.1 with haB | hauB
              · exact (Set.disjoint_left.1 hAB haA haB).elim
              · simpa only [Set.mem_singleton_iff] using hauB
            · simpa only [Set.mem_singleton_iff] using hau
          exact (haX.2 (by rw [ha_eq])).elim
      simpa only [Set.mem_singleton_iff] using hdeq
    have hle : (cutEdges G X Y).ncard ≤ ({e} : Set β).ncard :=
      Set.ncard_le_ncard hcut_subset (by simp)
    have hbad : (2 : Nat) ≤ 1 := by
      calc
        2 ≤ (cutEdges G X Y).ncard := hcut_lower
        _ ≤ ({e} : Set β).ncard := hle
        _ = 1 := Set.ncard_singleton e
    omega
  have hqedge1 :
      ∀ d ∈ E1,
        identifyEndsMap G E1 (G.source d) =
          identifyEndsMap G E1 (G.target d) := by
    intro d hd
    exact identifyEndsMap_source_eq_target_of_mem G E1 d
      ⟨hE1G d hd, hd⟩
  have hqedge2 :
      ∀ d ∈ E2,
        identifyEndsMap G E2 (G.source d) =
          identifyEndsMap G E2 (G.target d) := by
    intro d hd
    exact identifyEndsMap_source_eq_target_of_mem G E2 d
      ⟨hE2G d hd, hd⟩
  have hcollapse1 :
      ∀ z ∈ V1 ∪ {u},
        identifyEndsMap G E1 z = identifyEndsMap G E1 u :=
    hcollapse_of_side V1 V2 E1 E2
      hdisj hE1ends hE2ends hEunion hqedge1 hU1G
  have hcollapse2 :
      ∀ z ∈ V2 ∪ {u},
        identifyEndsMap G E2 z = identifyEndsMap G E2 u :=
    hcollapse_of_side V2 V1 E2 E1
      hdisj.symm hE2ends hE1ends
        (by simpa [Set.union_comm] using hEunion) hqedge2 hU2G
  let w1 : (contractEdgeSet G E1).toGraph.vertexSet :=
    ⟨identifyEndsMap G E1 u, contract_vertex_mem G E1 u hu⟩
  let w2 : (contractEdgeSet G E2).toGraph.vertexSet :=
    ⟨identifyEndsMap G E2 u, contract_vertex_mem G E2 u hu⟩
  have hconn1 : IsTwoEdgeConnected (contractEdgeSet G E1) :=
    contract_isTwoEdgeConnected G E1 hG
  have hconn2 : IsTwoEdgeConnected (contractEdgeSet G E2) :=
    contract_isTwoEdgeConnected G E2 hG
  have hlt1 :
      (contractEdgeSet G E1).toGraph.vertexSet.ncard <
        G.toGraph.vertexSet.ncard :=
    contract_vertexSet_ncard_lt G E1 hnonloop1
  have hlt2 :
      (contractEdgeSet G E2).toGraph.vertexSet.ncard <
        G.toGraph.vertexSet.ncard :=
    contract_vertexSet_ncard_lt G E2 hnonloop2
  have he_not_E1 : e ∉ E1 := by
    intro he1
    have heD : e ∈ G.toGraph.edgeSet \ {e} := by
      rw [← hEunion]
      exact Or.inl he1
    exact heD.2 (by simp)
  have he_not_E2 : e ∉ E2 := by
    intro he2
    have heD : e ∈ G.toGraph.edgeSet \ {e} := by
      rw [← hEunion]
      exact Or.inr he2
    exact heD.2 (by simp)
  have heQ1 : e ∈ (contractEdgeSet G E1).toGraph.edgeSet :=
    (contractEdgeSet_edge_mem_iff G E1 e).2 ⟨heG, he_not_E1⟩
  have heQ2 : e ∈ (contractEdgeSet G E2).toGraph.edgeSet :=
    (contractEdgeSet_edge_mem_iff G E2 e).2 ⟨heG, he_not_E2⟩
  have heLink1 :
      (contractEdgeSet G E1).toGraph.IsLink e
        (identifyEndsMap G E1 (G.source e))
        (identifyEndsMap G E1 (G.target e)) :=
    contractEdgeSet_isLink_of_mem G E1 e ⟨heG, he_not_E1⟩
  have heLink2 :
      (contractEdgeSet G E2).toGraph.IsLink e
        (identifyEndsMap G E2 (G.source e))
        (identifyEndsMap G E2 (G.target e)) :=
    contractEdgeSet_isLink_of_mem G E2 e ⟨heG, he_not_E2⟩
  have heInc1 :
      e ∈ incidentEdges (contractEdgeSet G E1) w1 := by
    change ∃ z, (contractEdgeSet G E1).toGraph.IsLink e w1.1 z
    rcases heorient with h | h
    · have hs : identifyEndsMap G E1 (G.source e) = w1.1 := by
        calc
          identifyEndsMap G E1 (G.source e) =
              identifyEndsMap G E1 x := by rw [h.1]
          _ = identifyEndsMap G E1 u := hcollapse1 x (Or.inl hx1)
          _ = w1.1 := by rfl
      refine ⟨identifyEndsMap G E1 (G.target e), ?_⟩
      simpa [hs] using heLink1
    · have ht : identifyEndsMap G E1 (G.target e) = w1.1 := by
        calc
          identifyEndsMap G E1 (G.target e) =
              identifyEndsMap G E1 x := by rw [h.2]
          _ = identifyEndsMap G E1 u := hcollapse1 x (Or.inl hx1)
          _ = w1.1 := by rfl
      refine ⟨identifyEndsMap G E1 (G.source e), ?_⟩
      simpa [ht] using heLink1.symm
  have heInc2 :
      e ∈ incidentEdges (contractEdgeSet G E2) w2 := by
    change ∃ z, (contractEdgeSet G E2).toGraph.IsLink e w2.1 z
    rcases heorient with h | h
    · have ht : identifyEndsMap G E2 (G.target e) = w2.1 := by
        calc
          identifyEndsMap G E2 (G.target e) =
              identifyEndsMap G E2 y := by rw [h.2]
          _ = identifyEndsMap G E2 u := hcollapse2 y (Or.inl hy2)
          _ = w2.1 := by rfl
      refine ⟨identifyEndsMap G E2 (G.source e), ?_⟩
      simpa [ht] using heLink2.symm
    · have hs : identifyEndsMap G E2 (G.source e) = w2.1 := by
        calc
          identifyEndsMap G E2 (G.source e) =
              identifyEndsMap G E2 y := by rw [h.1]
          _ = identifyEndsMap G E2 u := hcollapse2 y (Or.inl hy2)
          _ = w2.1 := by rfl
      refine ⟨identifyEndsMap G E2 (G.target e), ?_⟩
      simpa [hs] using heLink2
  refine ⟨V1, V2, E1, E2, hV1, hV2, hdisj, hcover, hcut, heG,
    hEunion, hEdisj, hE1ends, hE2ends, ?_⟩
  refine ⟨w1, w2, rfl, rfl, hconn1, hconn2, hlt1, hlt2, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simpa [w1] using hcollapse1 z hz
  · intro z hz
    simpa [w2] using hcollapse2 z hz
  · exact ⟨heQ1, heInc1⟩
  · exact ⟨heQ2, heInc2⟩
