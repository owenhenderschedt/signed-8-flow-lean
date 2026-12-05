import Flow8.DevosSeed.ClaimTenCircuit
import Flow8.DevosSeed.LinkageFan
import Flow8.DevosSeed.ClaimFiveLinks

/-! A degree-two vertex outside the perimeter and diagonals has an ear
joining two interior perimeter vertices. The fan is obtained by the
checked two-connectivity and finite vertex Menger. -/

namespace Flow8.SignedGraph.CrossedCore

open Flow8.Remaining.Data
open Flow8.DevosSeed

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (K : G.CrossedCore A)

theorem every_incident_of_diagonal_interior {e : E} (he : e ∈ A) (b : Bool)
    (hy : G.vertex e b = K.interior) : e ∈ K.diagonalEdges := by
  have hD := G.actual_path_degree K.diagonal K.diagonal_nodup
    (K.diagonal.edges_nodup_of_vertices_nodup K.diagonal_nodup) K.interior
  have hyD : K.interior ∈ K.diagonal.vertices := by simp [K.diagonal_vertices]
  have hDD : G.subgraphDegree K.diagonalEdges K.interior = 2 := by
    simpa [(K.interior_ne_corner 3).symm, (K.interior_ne_corner 1).symm, hyD] using hD
  exact G.endpoint_mem_of_same_subgraphDegree K.diagonal_subset he b
    (by rw [hy,hDD,K.interior_degree_two])

private theorem firstHit_path_uses_attachments
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {x t : V} (hxY : x ≠ K.interior) (ht : t ∈ K.perimeterVertices)
    (p : G.ActualWalk x t) (hN : p.vertices.Nodup)
    (hA : ∀ e ∈ p.edges, e ∈ A)
    (hFirst : ∀ w ∈ p.vertices, w ∈ K.perimeterVertices → w = t) :
    ∀ e ∈ p.edges, e ∈ K.attachmentEdges := by
  classical
  have hAvoid : K.interior ∉ p.vertices := by
    intro hy
    obtain ⟨l,r,hp⟩ := p.exists_splitAt hy
    obtain ⟨e,he,b,h0,h1⟩ := l.findsCrossing (· = K.interior) hxY rfl
    have hP : e ∈ p.edges := by rw [hp,Walk.edges_append,List.mem_append]; exact Or.inl he
    have heD := K.every_incident_of_diagonal_interior (hA e hP) (!b) h1
    have hC : G.vertex e b ∈ K.perimeterVertices := by
      rcases K.diagonal_case heD b with h|h|h
      · exact h.symm ▸ K.hcorner 3
      · exact (h0 h).elim
      · exact h.symm ▸ K.hcorner 1
    have hev := l.end_mem_vertices_of_edge he b
    have hUp : G.vertex e b ∈ p.vertices := p.end_mem_vertices_of_edge hP b
    have hEt : G.vertex e b = t := hFirst _ hUp hC
    exact h0 (l.append_common_eq_of_nodup r (hp ▸ hN) _ hev (hEt.symm ▸ r.end_mem_vertices))
  intro e he
  have heA := hA e he
  have hLoop (hEnds : ∀ b, G.vertex e b ∈ K.perimeterVertices) : False :=
    bad.loopless heA
      ((hFirst _ (p.end_mem_vertices_of_edge he false) (hEnds false)).trans
        (hFirst _ (p.end_mem_vertices_of_edge he true) (hEnds true)).symm)
  refine Finset.mem_sdiff.mpr ⟨heA,?_⟩
  intro hEl
  rcases Finset.mem_union.mp hEl with hP|hD
  · apply hLoop
    intro b
    have h := (G.mem_edgesInside.mp (K.perimeter_circuit.inside hP)).2
    cases b <;> tauto
  · rcases Finset.mem_insert.mp hD with rfl|hD
    · exact hLoop (fun b => (K.close_case b).elim
        (fun h => h.symm ▸ K.hcorner 0) (fun h => h.symm ▸ K.hcorner 2))
    · apply hLoop
      intro b
      rcases K.diagonal_case hD b with h|h|h
      · exact h.symm ▸ K.hcorner 3
      · exact (hAvoid (h ▸ p.end_mem_vertices_of_edge he b)).elim
      · exact h.symm ▸ K.hcorner 1

theorem attachment_edges_positive {e : E} (he : e ∈ K.attachmentEdges) :
    e ∈ A ∧ ¬ G.negative e := by
  refine ⟨K.attachment_subset he,fun hn => ?_⟩
  have hc := (Finset.mem_sdiff.mp he).2
  rcases (K.negatives e (K.attachment_subset he)).mp hn with rfl|rfl
  · exact hc (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  · exact hc (Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr K.second_on_diagonal)))

/-- A degree-two vertex off the perimeter and not the diagonal's middle
vertex is on a simple positive ear with distinct perimeter ends. -/
theorem exists_ear_through
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {x : V} (hx : x ∉ K.perimeterVertices) (hxY : x ≠ K.interior)
    (hxD : G.subgraphDegree A x = 2) :
    ∃ (s t : V) (p : G.ActualWalk s t), s ∈ K.perimeterVertices ∧ t ∈ K.perimeterVertices ∧
      s ≠ t ∧ p.vertices.Nodup ∧ (∀ e ∈ p.edges, e ∈ K.attachmentEdges) ∧
      x ∈ p.vertices ∧ K.interior ∉ p.vertices ∧
      (∀ v ∈ p.vertices, v ∈ K.perimeterVertices → v = s ∨ v = t) := by
  classical
  let X := G.wateringVertices A
  let H := (G.underlyingOn (↑A : Set E)).induce (↑X : Set V)
  let T : Finset ↥(↑X : Set V) := Finset.univ.filter (fun v => v.val ∈ K.perimeterVertices)
  let xx : ↥(↑X : Set V) := ⟨x,G.mem_wateringVertices.mpr (by
    rw [G.supportDegree_eq_subgraphDegree,hxD]; decide)⟩
  let k (i : Fin 4) : ↥(↑X : Set V) := ⟨K.corner i,K.corner_mem_wateringVertices i⟩
  have hT (v : ↥(↑X : Set V)) : v ∈ T ↔ v.val ∈ K.perimeterVertices := by simp [T]
  have hK (i : Fin 4) : k i ∈ T := (hT _).mpr (K.hcorner i)
  have hKi : k 0 ≠ k 1 := fun h => (by decide : (0:Fin 4) ≠ 1)
    (K.corner_injective (congrArg Subtype.val h))
  obtain ⟨F⟩ : Nonempty (Linkage.Fan H xx T 2) := by
    rcases Linkage.fan_or_small_separator H xx T (fun h => hx ((hT _).mp h)) 2 with h | ⟨C,hC,hSep⟩
    · exact h
    by_cases hCe : C.Nonempty
    · obtain ⟨c,hc⟩ := hCe
      have hEq : C = {c} := Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr hc) (by simp at *; omega) |>.symm
      have hxc : xx ≠ c := fun h => hSep.1 (h.symm ▸ hc)
      have hKp : ∃ y ∈ T, y ≠ c := by
        by_cases hy : k 0 = c
        · exact ⟨k 1,hK 1,fun he => hKi (hy.trans he.symm)⟩
        · exact ⟨k 0,hK 0,hy⟩
      obtain ⟨y,hy,hyc⟩ := hKp
      obtain ⟨p,hp⟩ := bad.active_twoConnected.avoidsOne c xx y hxc hyc
      obtain ⟨z,hz,hzC⟩ := hSep.2 y hy p
      rw [hEq,Finset.mem_singleton] at hzC
      exact (hp (hzC ▸ hz)).elim
    · have hp₀ := bad.active_twoConnected.connected xx (k 0)
      obtain ⟨p⟩ := hp₀
      obtain ⟨z,hz,hzC⟩ := hSep.2 (k 0) (hK 0) p
      exact (hCe ⟨z,hzC⟩).elim
  let incl : H →g G.underlyingOn (↑A : Set E) := ⟨Subtype.val,id⟩
  have hPath (i : Fin 2) : ∃ p : G.ActualWalk x (F.terminal i).val,
      p.vertices = (F.path i).support.map Subtype.val ∧
      ∀ e ∈ p.edges, e ∈ A := by
    obtain ⟨p,hp,_,hA⟩ := G.exists_lift_supported_walk A ((F.path i).map incl)
    exact ⟨p,hp.trans (SimpleGraph.Walk.support_map incl _),hA⟩
  choose p hp hA using hPath
  have hTV (i : Fin 2) : (F.terminal i).val ∈ K.perimeterVertices := (hT _).mp (F.terminal_mem i)
  have hN (i : Fin 2) : (p i).vertices.Nodup := by
    rw [hp i]
    exact (F.isPath i).support_nodup.map Subtype.val_injective
  have hFirst (i : Fin 2) (v : V) (hv : v ∈ (p i).vertices) (hvc : v ∈ K.perimeterVertices) :
      v = (F.terminal i).val := by
    rw [hp i] at hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact congrArg Subtype.val (F.firstHit i z hz ((hT z).mpr hvc))
  have hAt (i : Fin 2) : ∀ e ∈ (p i).edges, e ∈ K.attachmentEdges :=
    K.firstHit_path_uses_attachments bad hxY (hTV i) (p i) (hN i) (hA i) (hFirst i)
  have hMeet (v : V) (hv₀ : v ∈ (p 0).vertices) (hv₁ : v ∈ (p 1).vertices) : v = x := by
    rw [hp 0] at hv₀
    rw [hp 1] at hv₁
    obtain ⟨a,ha,haV⟩ := List.mem_map.mp hv₀
    obtain ⟨b,hb,hbV⟩ := List.mem_map.mp hv₁
    have hab : a = b := Subtype.ext (haV.trans hbV.symm)
    exact haV.symm.trans (congrArg Subtype.val
      (F.disjoint 0 1 (by decide) a ha (hab.symm ▸ hb)))
  have hne : (F.terminal 0).val ≠ (F.terminal 1).val := fun h =>
    hx ((hMeet _ (p 0).end_mem_vertices (h.symm ▸ (p 1).end_mem_vertices)) ▸ hTV 0)
  let q := (p 0).reverse.append (p 1)
  have qN : q.vertices.Nodup := (p 0).reverse.append_vertices_nodup (p 1)
    (by simpa using hN 0) (hN 1) (fun v hv hv' => hMeet v (by simpa using hv) hv')
  have qE (e : E) (he : e ∈ q.edges) : e ∈ K.attachmentEdges := by
    simp only [q,Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse] at he
    exact he.elim (hAt 0 e) (hAt 1 e)
  have qX : x ∈ q.vertices := (Walk.mem_vertices_append _ _ _).mpr (Or.inr (p 1).start_mem_vertices)
  have qY : K.interior ∉ q.vertices := by
    intro hy
    have hxR : K.attachmentGraph.Reachable x K.interior := by
      rcases (Walk.mem_vertices_append _ _ _).mp hy with h|h
      · have h' : K.interior ∈ (p 0).vertices := by simpa using h
        exact G.actual_walk_reachable_of_mem (p 0) (hAt 0) h'
      · exact G.actual_walk_reachable_of_mem (p 1) (hAt 1) h
    exact hxY (K.attachment_reach_interior_eq hxR)
  refine ⟨_,_,q,hTV 0,hTV 1,hne,qN,qE,qX,qY,?_⟩
  intro v hv hvC
  rcases (Walk.mem_vertices_append _ _ _).mp hv with h|h
  · exact Or.inl (hFirst 0 v (by simpa using h) hvC)
  · exact Or.inr (hFirst 1 v h hvC)

end Flow8.SignedGraph.CrossedCore
