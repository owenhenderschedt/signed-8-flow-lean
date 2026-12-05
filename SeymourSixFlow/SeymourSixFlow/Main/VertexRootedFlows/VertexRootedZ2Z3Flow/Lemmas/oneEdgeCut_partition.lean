-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Insert
import Mathlib.Order.Disjoint
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every vertex u : α, and
every edge label e : β, if u ∈ G.toGraph.vertexSet and IsOneEdgeCut (deleteVertex G u) e, then there
exist vertex sets V₁, V₂ ⊆ α and edge-label sets E₁, E₂ ⊆ β such that V₁ and V₂ are nonempty and
disjoint, V₁ ∪ V₂ = (deleteVertex G u).toGraph.vertexSet, and cutEdges (deleteVertex G u) V₁ V₂ =
{e}; moreover e ∈ G.toGraph.edgeSet, E₁ ∪ E₂ = G.toGraph.edgeSet \ {e}, and E₁ and E₂ are disjoint.
Every edge label d ∈ E₁ has both canonical ends G.source d and G.target d in V₁ ∪ {u}, and every d ∈
E₂ has both canonical ends G.source d and G.target d in V₂ ∪ {u}. This is the orientation-agnostic
canonical GraphModel statement, so loops at u and parallel edge labels are retained; no SimpleGraph,
two-edge-connectivity, or additional connectedness assumption is made.
-/
lemma oneEdgeCut_partition {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (u : α) (e : β)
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
          G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u}) := by
  classical
  rcases he with ⟨V1, V2, hV1, hV2, hdisj, hcover, hcut⟩
  have hdel_vertex :
      (deleteVertex G u).toGraph.vertexSet = G.toGraph.vertexSet \ {u} := by
    change (G.toGraph.deleteVerts {u}).vertexSet = G.toGraph.vertexSet \ {u}
    rw [Graph.vertexSet_deleteVerts]
  have hu_not_del : u ∉ (deleteVertex G u).toGraph.vertexSet := by
    rw [hdel_vertex]
    simp
  have hu_not_V1 : u ∉ V1 := by
    intro hu1
    apply hu_not_del
    rw [← hcover]
    exact Or.inl hu1
  have hu_not_V2 : u ∉ V2 := by
    intro hu2
    apply hu_not_del
    rw [← hcover]
    exact Or.inr hu2
  have hside : ∀ {v : α}, v ∈ G.toGraph.vertexSet → v ≠ u →
      v ∈ V1 ∨ v ∈ V2 := by
    intro v hv hvu
    have hvdel : v ∈ (deleteVertex G u).toGraph.vertexSet := by
      rw [hdel_vertex]
      exact ⟨hv, by simpa only [Set.mem_singleton_iff] using hvu⟩
    have hvboth : v ∈ V1 ∪ V2 := by
      rw [hcover]
      exact hvdel
    exact hvboth
  have hdel_link : ∀ {d : β}, d ∈ G.toGraph.edgeSet →
      G.source d ≠ u → G.target d ≠ u →
      (deleteVertex G u).toGraph.IsLink d (G.source d) (G.target d) := by
    intro d hd hsource htarget
    have hd_del : d ∈ (deleteVertex G u).toGraph.edgeSet := by
      change d ∈ (G.toGraph.deleteVerts {u}).edgeSet
      rw [Graph.edgeSet_deleteVerts]
      refine ⟨G.source d, G.target d, G.isLink_source_target d hd, ?_, ?_⟩
      · simpa only [Set.mem_singleton_iff] using hsource
      · simpa only [Set.mem_singleton_iff] using htarget
    exact (deleteVertex G u).isLink_source_target d hd_del
  have hecut : e ∈ cutEdges (deleteVertex G u) V1 V2 := by
    rw [hcut]
    simp
  have heG : e ∈ G.toGraph.edgeSet := by
    change ∃ x y, (deleteVertex G u).toGraph.IsLink e x y ∧
      x ∈ V1 ∧ y ∈ V2 at hecut
    rcases hecut with ⟨x, y, hxy, _, _⟩
    have he_del : e ∈ (deleteVertex G u).toGraph.edgeSet := hxy.edge_mem
    change e ∈ (G.toGraph.deleteVerts {u}).edgeSet at he_del
    rw [Graph.edgeSet_deleteVerts] at he_del
    rcases he_del with ⟨x, y, hxy, _, _⟩
    exact hxy.edge_mem
  have hdeq_of_cross : ∀ {d : β},
      d ∈ G.toGraph.edgeSet \ {e} →
      ((G.source d ∈ V1 ∧ G.target d ∈ V2) ∨
        (G.source d ∈ V2 ∧ G.target d ∈ V1)) → d = e := by
    intro d hd hcross
    have hsource_ne : G.source d ≠ u := by
      intro hsu
      rcases hcross with h12 | h21
      · apply hu_not_V1
        simpa [hsu] using h12.1
      · apply hu_not_V2
        simpa [hsu] using h21.1
    have htarget_ne : G.target d ≠ u := by
      intro htu
      rcases hcross with h12 | h21
      · apply hu_not_V2
        simpa [htu] using h12.2
      · apply hu_not_V1
        simpa [htu] using h21.2
    have hlink := hdel_link hd.1 hsource_ne htarget_ne
    have hcutmem : d ∈ cutEdges (deleteVertex G u) V1 V2 := by
      change ∃ a b, (deleteVertex G u).toGraph.IsLink d a b ∧
        a ∈ V1 ∧ b ∈ V2
      rcases hcross with h12 | h21
      · exact ⟨G.source d, G.target d, hlink, h12.1, h12.2⟩
      · exact ⟨G.target d, G.source d, hlink.symm, h21.2, h21.1⟩
    have hsingleton : d ∈ ({e} : Set β) := by
      rw [← hcut]
      exact hcutmem
    simpa only [Set.mem_singleton_iff] using hsingleton
  have hclass : ∀ {d : β}, d ∈ G.toGraph.edgeSet \ {e} →
      ((G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u}) ∨
        (G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u})) := by
    intro d hd
    have hst := G.isLink_source_target d hd.1
    have hsource_class : G.source d = u ∨
        G.source d ∈ V1 ∨ G.source d ∈ V2 := by
      by_cases hsu : G.source d = u
      · exact Or.inl hsu
      · rcases hside hst.left_mem hsu with hs | hs
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr hs)
    have htarget_class : G.target d = u ∨
        G.target d ∈ V1 ∨ G.target d ∈ V2 := by
      by_cases htu : G.target d = u
      · exact Or.inl htu
      · rcases hside hst.right_mem htu with ht | ht
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr ht)
    have hu1 : u ∈ V1 ∪ {u} := by
      have hu_or : u ∈ G.toGraph.vertexSet ∨ u ∈ ({u} : Set α) := Or.inl hu
      rcases hu_or with hu_or | hu_or
      · exact Or.inr (by simp)
      · exact Or.inr hu_or
    have hu2 : u ∈ V2 ∪ {u} := by
      have hu_or : u ∈ G.toGraph.vertexSet ∨ u ∈ ({u} : Set α) := Or.inl hu
      rcases hu_or with hu_or | hu_or
      · exact Or.inr (by simp)
      · exact Or.inr hu_or
    rcases hsource_class with hsu | hs1 | hs2
    · have hsource_u : G.source d ∈ V1 ∪ {u} := by
        rw [hsu]
        exact hu1
      have hsource_u2 : G.source d ∈ V2 ∪ {u} := by
        rw [hsu]
        exact hu2
      rcases htarget_class with htu | ht1 | ht2
      · have htarget_u : G.target d ∈ V1 ∪ {u} := by
          rw [htu]
          exact hu1
        exact Or.inl ⟨hsource_u, htarget_u⟩
      · exact Or.inl ⟨hsource_u, Or.inl ht1⟩
      · exact Or.inr ⟨hsource_u2, Or.inl ht2⟩
    · rcases htarget_class with htu | ht1 | ht2
      · have htarget_u : G.target d ∈ V1 ∪ {u} := by
          rw [htu]
          exact hu1
        exact Or.inl ⟨Or.inl hs1, htarget_u⟩
      · exact Or.inl ⟨Or.inl hs1, Or.inl ht1⟩
      · have hfalse := hdeq_of_cross hd (Or.inl ⟨hs1, ht2⟩)
        exact (hd.2 (by simpa only [Set.mem_singleton_iff] using hfalse)).elim
    · rcases htarget_class with htu | ht1 | ht2
      · have htarget_u : G.target d ∈ V2 ∪ {u} := by
          rw [htu]
          exact hu2
        exact Or.inr ⟨Or.inl hs2, htarget_u⟩
      · have hfalse := hdeq_of_cross hd (Or.inr ⟨hs2, ht1⟩)
        exact (hd.2 (by simpa only [Set.mem_singleton_iff] using hfalse)).elim
      · exact Or.inr ⟨Or.inl hs2, Or.inl ht2⟩
  let D : Set β := G.toGraph.edgeSet \ {e}
  let E1 : Set β := {d | d ∈ D ∧
    G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u}}
  let E2 : Set β := D \ E1
  have hEunionD : E1 ∪ E2 = D := by
    apply Set.Subset.antisymm
    · intro d hd
      rcases hd with hd | hd
      · exact hd.1
      · exact hd.1
    · intro d hd
      by_cases hE1 : d ∈ E1
      · exact Or.inl hE1
      · exact Or.inr ⟨hd, hE1⟩
  have hEdisj : Disjoint E1 E2 := by
    rw [Set.disjoint_left]
    intro d hd1 hd2
    exact hd2.2 hd1
  have hE1ends : ∀ d ∈ E1,
      G.source d ∈ V1 ∪ {u} ∧ G.target d ∈ V1 ∪ {u} := by
    intro d hd
    exact hd.2
  have hE2ends : ∀ d ∈ E2,
      G.source d ∈ V2 ∪ {u} ∧ G.target d ∈ V2 ∪ {u} := by
    intro d hd
    rcases hclass hd.1 with hA | hB
    · exact (hd.2 ⟨hd.1, hA⟩).elim
    · exact hB
  refine ⟨V1, V2, E1, E2, hV1, hV2, hdisj, hcover, hcut, heG, ?_, hEdisj,
    hE1ends, hE2ends⟩
  simpa [D] using hEunionD
