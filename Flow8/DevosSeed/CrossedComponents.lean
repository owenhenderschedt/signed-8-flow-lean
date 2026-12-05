import Flow8.DevosSeed.CrossedSymmetry
import Flow8.DevosSeed.WateringClaimOneSize

/-! The off-perimeter parts in the final crossed-core configuration. -/

namespace Flow8.SignedGraph.CrossedCore

open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (K : G.CrossedCore A)

abbrev diagonalEdges : Finset E := K.diagonal.edges.toFinset

theorem diagonal_subset : K.diagonalEdges ⊆ A :=
  fun e he => K.diagonal_in e (List.mem_toFinset.mp he)

theorem close_not_perimeter : K.close ∉ K.perimeterEdges := by
  intro he
  obtain ⟨i,hi⟩ := (K.perimeter_eq_edges _).mp he
  exact (K.arc_positive i _ hi).2 ((K.negatives _ K.close_in).mpr (Or.inl rfl))

theorem diagonal_disjoint_perimeter (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0)) : Disjoint K.perimeterEdges K.diagonalEdges := by
  classical
  refine Finset.disjoint_left.mpr (fun e heC heD => ?_)
  have hD := List.mem_toFinset.mp heD
  have h1 (b : Bool) : G.vertex e b = K.corner 3 ∨ G.vertex e b = K.corner 1 := by
    have hC := (G.mem_edgesInside.mp (K.perimeter_circuit.inside heC)).2
    have hC' : G.vertex e b ∈ K.perimeterVertices := by cases b <;> tauto
    rcases K.diagonal_vertex_cases (K.diagonal.end_mem_vertices_of_edge hD b) with h|h|h
    · exact Or.inl h
    · exact (K.interior_outside (h ▸ hC')).elim
    · exact Or.inr h
  obtain ⟨i,hi⟩ := (K.perimeter_eq_edges e).mp heC
  have h2 (b : Bool) : G.vertex e b ∈ (K.arc i).vertices :=
    (K.arc i).end_mem_vertices_of_edge hi b
  have hne := bad.loopless (K.diagonal_in e hD)
  rcases h1 false with h0|h0 <;> rcases h1 true with ht|ht
  · exact hne (h0.trans ht.symm)
  · exact (by decide : ∀ i : Fin 4, ¬ ((3 = i ∨ 3 = i+1) ∧ (1 = i ∨ 1 = i+1))) i
      ⟨K.corner_on_arc i 3 (h0 ▸ h2 false), K.corner_on_arc i 1 (ht ▸ h2 true)⟩
  · exact (by decide : ∀ i : Fin 4, ¬ ((3 = i ∨ 3 = i+1) ∧ (1 = i ∨ 1 = i+1))) i
      ⟨K.corner_on_arc i 3 (ht ▸ h2 true), K.corner_on_arc i 1 (h0 ▸ h2 false)⟩
  · exact hne (h0.trans ht.symm)

/-- The attachment graph after removing the perimeter and both diagonals. -/
def attachmentEdges : Finset E := A \ (K.perimeterEdges ∪ insert K.close K.diagonalEdges)

theorem attachment_subset : K.attachmentEdges ⊆ A :=
  Finset.sdiff_subset

theorem attachment_subset_off_perimeter : K.attachmentEdges ⊆ A \ K.perimeterEdges := by
  intro e he
  simp only [attachmentEdges,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert] at he ⊢
  exact ⟨he.1,fun h => he.2 (Or.inl h)⟩

theorem diagonal_case {e : E} (he : e ∈ K.diagonalEdges) (b : Bool) :
    G.vertex e b = K.corner 3 ∨ G.vertex e b = K.interior ∨ G.vertex e b = K.corner 1 :=
  K.diagonal_vertex_cases (K.diagonal.end_mem_vertices_of_edge (List.mem_toFinset.mp he) b)

theorem close_case (b : Bool) : G.vertex K.close b = K.corner 0 ∨ G.vertex K.close b = K.corner 2 := by
  by_cases h : b = K.close_bit
  · exact Or.inl (h.symm ▸ K.close_start)
  · have h' : b = !K.close_bit := by cases hbit : K.close_bit <;> cases b <;> simp_all
    exact Or.inr (h'.symm ▸ K.close_end)

theorem corner_mem_wateringVertices (i : Fin 4) : K.corner i ∈ G.wateringVertices A := by
  have h := G.subgraphDegree_mono K.perimeter_subset (K.corner i)
  rw [K.perimeter_circuit.degree _ (K.hcorner i)] at h
  apply G.mem_wateringVertices.mpr
  rw [G.supportDegree_eq_subgraphDegree]
  omega

theorem perimeter_mem_wateringVertices {v : V} (hv : v ∈ K.perimeterVertices) :
    v ∈ G.wateringVertices A := by
  have h := G.subgraphDegree_mono K.perimeter_subset v
  rw [K.perimeter_circuit.degree _ hv] at h
  apply G.mem_wateringVertices.mpr
  rw [G.supportDegree_eq_subgraphDegree]
  omega

theorem no_attachment_at_interior {e : E} (he : e ∈ K.attachmentEdges) (b : Bool) :
    G.vertex e b ≠ K.interior := by
  intro hv
  have hD := G.actual_path_degree K.diagonal K.diagonal_nodup
    (K.diagonal.edges_nodup_of_vertices_nodup K.diagonal_nodup) K.interior
  have hyD : K.interior ∈ K.diagonal.vertices := by simp [K.diagonal_vertices]
  have hDD : G.subgraphDegree K.diagonalEdges K.interior = 2 := by
    simpa [(K.interior_ne_corner 3).symm, (K.interior_ne_corner 1).symm, hyD] using hD
  have heD := G.endpoint_mem_of_same_subgraphDegree K.diagonal_subset (K.attachment_subset he) b
    (by rw [hv,hDD,K.interior_degree_two])
  exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem heD))

theorem no_attachment_at_corner (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (i : Fin 4) {e : E} (he : e ∈ K.attachmentEdges) (b : Bool) :
    G.vertex e b ≠ K.corner i := by
  classical
  intro hv
  have hPC := K.perimeter_circuit.degree _ (K.hcorner i)
  have test (B : Finset E) (hB : B ⊆ A) (hP : Disjoint K.perimeterEdges B)
      (hex : e ∉ B) (hdegB : 1 ≤ G.subgraphDegree B (K.corner i)) : False := by
    let U := K.perimeterEdges ∪ B
    have hU : U ⊆ A := Finset.union_subset K.perimeter_subset hB
    have hL := G.subgraphDegree_mono hU (K.corner i)
    rw [G.subgraphDegree_union hP,hPC] at hL
    have hR := bad.shrubbery.subcubic (K.corner i)
    have hEq : G.subgraphDegree U (K.corner i) = G.subgraphDegree A (K.corner i) := by
      rw [G.subgraphDegree_union hP,hPC]
      omega
    have heU := G.endpoint_mem_of_same_subgraphDegree hU (K.attachment_subset he) b (hv ▸ hEq)
    exact (Finset.mem_union.mp heU).elim
      (fun h => (Finset.mem_sdiff.mp (K.attachment_subset_off_perimeter he)).2 h) hex
  have hNoC : e ≠ K.close := by
    intro hh
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl hh)))
  have hNoD : e ∉ K.diagonalEdges := fun h =>
    (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
  fin_cases i
  · apply test {K.close} (Finset.singleton_subset_iff.mpr K.close_in)
      (Finset.disjoint_singleton_right.mpr K.close_not_perimeter) (by simpa using hNoC)
    have h := G.subgraphDegree_pos_of_endpoint (Finset.mem_singleton_self K.close) K.close_bit
    rw [K.close_start] at h
    exact h
  · apply test K.diagonalEdges K.diagonal_subset (K.diagonal_disjoint_perimeter bad) hNoD
    have h := G.actual_path_degree K.diagonal K.diagonal_nodup
      (K.diagonal.edges_nodup_of_vertices_nodup K.diagonal_nodup) (K.corner 1)
    change 1 ≤ G.subgraphDegree K.diagonalEdges (K.corner 1)
    have hv1 := K.diagonal.end_mem_vertices
    have hne : K.corner 3 ≠ K.corner 1 := fun h => (by decide : (3:Fin 4) ≠ 1) (K.corner_injective h)
    rw [if_neg hne, if_pos rfl, if_pos hv1, Nat.add_zero, Nat.mul_one] at h
    exact Nat.le_of_eq (Nat.succ.inj h).symm
  · apply test {K.close} (Finset.singleton_subset_iff.mpr K.close_in)
      (Finset.disjoint_singleton_right.mpr K.close_not_perimeter) (by simpa using hNoC)
    have h := G.subgraphDegree_pos_of_endpoint (Finset.mem_singleton_self K.close) (!K.close_bit)
    rw [K.close_end] at h
    exact h
  · apply test K.diagonalEdges K.diagonal_subset (K.diagonal_disjoint_perimeter bad) hNoD
    have h := G.actual_path_degree K.diagonal K.diagonal_nodup
      (K.diagonal.edges_nodup_of_vertices_nodup K.diagonal_nodup) (K.corner 3)
    change 1 ≤ G.subgraphDegree K.diagonalEdges (K.corner 3)
    have hv3 := K.diagonal.start_mem_vertices
    have hne : K.corner 1 ≠ K.corner 3 := fun h => (by decide : (1:Fin 4) ≠ 3) (K.corner_injective h)
    rw [if_pos rfl, if_neg hne, if_pos hv3, Nat.add_zero, Nat.mul_one] at h
    exact Nat.le_of_eq (Nat.succ.inj h).symm


abbrev attachmentGraph : SimpleGraph V :=
  G.underlyingOn (↑K.attachmentEdges : Set E)

private theorem reachable_eq_of_isolated (H : SimpleGraph V) {u v : V}
    (hIso : ∀ w, ¬ H.Adj v w) (h : H.Reachable u v) : u = v := by
  obtain ⟨p⟩ := h.symm
  cases p with
  | nil => rfl
  | cons hadj _ => exact (hIso _ hadj).elim

theorem attachment_reach_corner_eq
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {u : V} {i : Fin 4} (h : K.attachmentGraph.Reachable u (K.corner i)) :
    u = K.corner i := by
  apply reachable_eq_of_isolated K.attachmentGraph _ h
  rintro v ⟨_,e,he,b,h₀,h₁⟩
  exact K.no_attachment_at_corner bad i he b h₀

theorem attachment_reach_interior_eq {u : V}
    (h : K.attachmentGraph.Reachable u K.interior) : u = K.interior := by
  apply reachable_eq_of_isolated K.attachmentGraph _ h
  rintro v ⟨_,e,he,b,h₀,h₁⟩
  exact K.no_attachment_at_interior he b h₀

theorem exists_attachment_neighbor
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {i : Fin 4} {s : V} (hs : K.ArcInterior i s) (hd : G.subgraphDegree A s = 3) :
    ∃ v, K.attachmentGraph.Adj s v := by
  classical
  let B := A \ K.perimeterEdges
  have hF := G.subgraphDegree_union (Finset.disjoint_sdiff : Disjoint K.perimeterEdges B) s
  rw [show K.perimeterEdges ∪ B = A from Finset.union_sdiff_of_subset K.perimeter_subset,
    hd, K.perimeter_circuit.degree s (K.arcInterior_on_perimeter hs)] at hF
  have hB : G.supportDegree B s = 1 := by
    rw [G.supportDegree_eq_subgraphDegree]
    exact (Nat.add_left_cancel (show 2 + 1 = 2 + G.subgraphDegree B s from hF)).symm
  obtain ⟨e,he,b,hb⟩ := G.exists_incident_of_supportDegree_pos (by rw [hB]; decide)
  obtain ⟨heA,heP⟩ := Finset.mem_sdiff.mp he
  have heAtt : e ∈ K.attachmentEdges := by
    refine Finset.mem_sdiff.mpr ⟨heA,?_⟩
    rintro hx
    rcases Finset.mem_union.mp hx with hP|hD
    · exact heP hP
    rcases Finset.mem_insert.mp hD with rfl|hD
    · rcases K.close_case b with h|h
      · exact K.arcInterior_ne_corner hs 0 (hb.symm.trans h)
      · exact K.arcInterior_ne_corner hs 2 (hb.symm.trans h)
    · rcases K.diagonal_case hD b with h|h|h
      · exact K.arcInterior_ne_corner hs 3 (hb.symm.trans h)
      · exact K.interior_outside ((hb.symm.trans h) ▸ K.arcInterior_on_perimeter hs)
      · exact K.arcInterior_ne_corner hs 1 (hb.symm.trans h)
  refine ⟨G.vertex e (!b),?_,e,heAtt,b,hb,rfl⟩
  intro h
  have hh := (bad.loopless heA)
  rw [← hb] at h
  cases b
  · exact hh h
  · exact hh h.symm

/-- A nontrivial attachment component meets the perimeter at least
twice. Otherwise its one point of attachment is a cut vertex. -/
theorem exists_second_attachment
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {i : Fin 4} {s : V} (hs : K.ArcInterior i s) (hd : G.subgraphDegree A s = 3) :
    ∃ v ∈ K.perimeterVertices, v ≠ s ∧ K.attachmentGraph.Reachable s v := by
  classical
  by_contra! hUnique
  obtain ⟨t,ht⟩ := K.exists_attachment_neighbor bad hs hd
  have htS : t ≠ s := ht.1.symm
  let X := G.wateringVertices A
  let H := (G.underlyingOn (↑A : Set E)).induce (↑X : Set V)
  let ss : ↥(↑X : Set V) := ⟨s,K.perimeter_mem_wateringVertices (K.arcInterior_on_perimeter hs)⟩
  let xx : ↥(↑X : Set V) := ⟨K.corner 0,K.corner_mem_wateringVertices 0⟩
  have htX : t ∈ X := by
    obtain ⟨_,e,he,b,h₁,h₂⟩ := ht
    rw [← h₂]
    exact G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end (K.attachment_subset he) (!b))
  let tt : ↥(↑X : Set V) := ⟨t,htX⟩
  obtain ⟨p,hp⟩ := bad.active_twoConnected.avoidsOne ss tt xx
    (fun h => htS (congrArg Subtype.val h))
    (fun h => K.arcInterior_ne_corner hs 0 (congrArg Subtype.val h).symm)
  have hind {u v : ↥(↑X : Set V)} (w : H.Walk u v) :
      ss ∉ w.support → K.attachmentGraph.Reachable s u.val →
        K.attachmentGraph.Reachable s v.val := by
    induction w with
    | nil => exact fun _ h => h
    | @cons a b c hAdj w ih =>
      intro hW hR
      apply ih (fun hp' => hW (List.mem_cons_of_mem _ hp'))
      have ha : a.val ≠ s := fun h => hW (List.mem_cons.mpr (Or.inl (Subtype.ext h.symm)))
      obtain ⟨hne,e,he,b',h₀,h₁⟩ := hAdj
      change G.vertex e b' = a.val at h₀
      change G.vertex e (!b') = b.val at h₁
      by_cases hE : e ∈ K.attachmentEdges
      · exact hR.trans (SimpleGraph.Adj.reachable ⟨hne,e,hE,b',h₀,h₁⟩)
      · exfalso
        have hEl : e ∈ K.perimeterEdges ∪ insert K.close K.diagonalEdges := by
          by_contra hNo
          exact hE (Finset.mem_sdiff.mpr ⟨he,hNo⟩)
        rcases Finset.mem_union.mp hEl with hP|hD
        · have hBoth := (G.mem_edgesInside.mp (K.perimeter_circuit.inside hP)).2
          have haC : a.val ∈ K.perimeterVertices := by
            cases b'
            · exact h₀ ▸ hBoth.1
            · exact h₀ ▸ hBoth.2
          exact hUnique a.val haC ha hR
        · have hBad (j : Fin 4) (hh : a.val = K.corner j) : False :=
            K.arcInterior_ne_corner hs j (K.attachment_reach_corner_eq bad (hh ▸ hR))
          rcases Finset.mem_insert.mp hD with rfl|hD
          · rcases K.close_case b' with h|h
            · exact hBad 0 (h₀.symm.trans h)
            · exact hBad 2 (h₀.symm.trans h)
          · rcases K.diagonal_case hD b' with h|h|h
            · exact hBad 3 (h₀.symm.trans h)
            · exact K.interior_outside
                ((K.attachment_reach_interior_eq ((h₀.symm.trans h) ▸ hR)) ▸ K.arcInterior_on_perimeter hs)
            · exact hBad 1 (h₀.symm.trans h)
  exact K.arcInterior_ne_corner hs 0 (K.attachment_reach_corner_eq bad (hind p hp ht.reachable))

/-- The first off-perimeter component is restricted to the open
sector from the fourth corner through the first corner to the second
corner. The first and fourth arcs are the only possible attachments. -/
theorem attachment_reach_perimeter_arc03
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (e : E) (b : Bool) (s : V) (he : e ∈ A) (hpos : ¬ G.negative e)
    (h0 : G.vertex e b = K.corner 0) (h1 : G.vertex e (!b) = s)
    (hs : K.ArcInterior 0 s) {v : V} (hP : v ∈ K.perimeterVertices)
    (hr : K.attachmentGraph.Reachable s v) :
    K.ArcInterior 0 v ∨ K.ArcInterior 3 v := by
  obtain ⟨j,hj⟩ := (K.perimeter_eq_vertices _).mp hP
  have hNC (k : Fin 4) : v ≠ K.corner k := fun hk =>
    K.arcInterior_ne_corner hs k (K.attachment_reach_corner_eq bad (hk ▸ hr))
  have hj' : K.ArcInterior j v := ⟨hj,hNC _,hNC _⟩
  have hs' : (G.underlyingOn (↑(A \ K.perimeterEdges) : Set E)).Reachable s v :=
    hr.mono (by
      rintro u w ⟨hne,f,hf,c,hf₀,hf₁⟩
      exact ⟨hne,f,K.attachment_subset_off_perimeter hf,c,hf₀,hf₁⟩)
  fin_cases j
  · exact Or.inl hj'
  · exact (K.no_crossed_detour bad e b s v he hpos h0 h1 hs (Or.inl hj') hs').elim
  · exact (K.no_crossed_detour bad e b s v he hpos h0 h1 hs (Or.inr hj') hs').elim
  · exact Or.inr hj'

end Flow8.SignedGraph.CrossedCore

