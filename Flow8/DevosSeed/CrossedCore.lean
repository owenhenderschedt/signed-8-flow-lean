import Flow8.DevosSeed.CrossedChord

/-! The perimeter and two diagonals obtained in Claims 9–10. A positive
replacement of the second perimeter arc yields a contradiction when a
positive chord hits that replacement. -/

namespace Flow8.SignedGraph

open scoped BigOperators
open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 550000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Cyclic order is indexed from zero: the paper's x₁,…,x₄ are
`corner 0`, …, `corner 3`. The negative diagonal closing edge can
have either incidence orientation. -/
structure CrossedCore (A : Finset E) where
  corner : Fin 4 → V
  corner_injective : Function.Injective corner
  arc (i : Fin 4) : G.ActualWalk (corner i) (corner (i + 1))
  arc_nodup : ∀ i, (arc i).vertices.Nodup
  arc_positive : ∀ i, ∀ e ∈ (arc i).edges, e ∈ A ∧ ¬ G.negative e
  corner_on_arc : ∀ i j, corner j ∈ (arc i).vertices → j = i ∨ j = i + 1
  different_arcs_meet_at_corner : ∀ {i j}, i ≠ j → ∀ v,
    v ∈ (arc i).vertices → v ∈ (arc j).vertices → ∃ k, v = corner k
  perimeterEdges : Finset E
  perimeterVertices : Finset V
  perimeter_circuit : G.CircuitOn perimeterEdges perimeterVertices
  perimeter_subset : perimeterEdges ⊆ A
  perimeter_eq_edges : ∀ e, e ∈ perimeterEdges ↔ ∃ i, e ∈ (arc i).edges
  perimeter_eq_vertices : ∀ v, v ∈ perimeterVertices ↔ ∃ i, v ∈ (arc i).vertices
  interior : V
  interior_outside : interior ∉ perimeterVertices
  interior_degree_two : G.subgraphDegree A interior = 2
  close : E
  close_bit : Bool
  close_in : close ∈ A
  close_start : G.vertex close close_bit = corner 0
  close_end : G.vertex close (!close_bit) = corner 2
  diagonal : G.ActualWalk (corner 3) (corner 1)
  diagonal_vertices : diagonal.vertices = [corner 3, interior, corner 1]
  diagonal_in : ∀ e ∈ diagonal.edges, e ∈ A
  second_negative : E
  negatives_distinct : close ≠ second_negative
  second_on_diagonal : second_negative ∈ diagonal.edges
  negatives (e : E) (he : e ∈ A) : G.negative e ↔ e = close ∨ e = second_negative

namespace CrossedCore

variable {G} {A : Finset E} (K : G.CrossedCore A)

theorem hcorner (i : Fin 4) : K.corner i ∈ K.perimeterVertices :=
  (K.perimeter_eq_vertices _).mpr ⟨i,(K.arc i).start_mem_vertices⟩

theorem interior_ne_corner (i : Fin 4) : K.interior ≠ K.corner i :=
  fun h => K.interior_outside (h.symm ▸ K.hcorner i)

theorem interior_not_arc (i : Fin 4) : K.interior ∉ (K.arc i).vertices :=
  fun h => K.interior_outside ((K.perimeter_eq_vertices _).mpr ⟨i,h⟩)

theorem diagonal_nodup : K.diagonal.vertices.Nodup := by
  rw [K.diagonal_vertices]
  have h : K.corner 3 ≠ K.corner 1 := fun h => (by decide : (3 : Fin 4) ≠ 1) (K.corner_injective h)
  simp [h, (K.interior_ne_corner 3).symm, K.interior_ne_corner 1]

theorem diagonal_vertex_cases {v : V} (hv : v ∈ K.diagonal.vertices) :
    v = K.corner 3 ∨ v = K.interior ∨ v = K.corner 1 := by
  simpa [K.diagonal_vertices] using hv

theorem corner0_not_diagonal : K.corner 0 ∉ K.diagonal.vertices := by
  intro h
  rcases K.diagonal_vertex_cases h with h | h | h
  · exact (by decide : (0 : Fin 4) ≠ 3) (K.corner_injective h)
  · exact K.interior_ne_corner 0 h.symm
  · exact (by decide : (0 : Fin 4) ≠ 1) (K.corner_injective h)

theorem corner1_not_arc3 : K.corner 1 ∉ (K.arc 3).vertices := by
  intro h
  have := K.corner_on_arc 3 1 h
  exact (by decide : ¬ ((1 : Fin 4) = 3 ∨ (1 : Fin 4) = 3 + 1)) this

theorem arc1_disjoint_arc3 {v : V} (h1 : v ∈ (K.arc 1).vertices)
    (h3 : v ∈ (K.arc 3).vertices) : False := by
  obtain ⟨i,hi⟩ := K.different_arcs_meet_at_corner (by decide : (1:Fin 4) ≠ 3) v h1 h3
  have h₁ := K.corner_on_arc 1 i (hi ▸ h1)
  have h₃ := K.corner_on_arc 3 i (hi ▸ h3)
  exact (by decide : ∀ i : Fin 4, ¬ ((i = 1 ∨ i = 1+1) ∧ (i = 3 ∨ i = 3+1))) i ⟨h₁,h₃⟩

/-- The fixed part of the candidate circuit, before adding the positive
path from x₂ to x₃ and closing along the negative edge x₁x₃. -/
abbrev stem : G.ActualWalk (K.corner 0) (K.corner 1) :=
  (K.arc 3).reverse.append K.diagonal

theorem stem_nodup : K.stem.vertices.Nodup := by
  apply Walk.append_vertices_nodup
  · simpa using K.arc_nodup 3
  · exact K.diagonal_nodup
  · intro v hv hd
    have hv' : v ∈ (K.arc 3).vertices := by simpa using hv
    rcases K.diagonal_vertex_cases hd with rfl|rfl|rfl
    · rfl
    · exact (K.interior_not_arc 3 hv').elim
    · exact (K.corner1_not_arc3 hv').elim

theorem close_not_mem_stem : K.close ∉ K.stem.edges := by
  intro h
  have hPos := (Walk.edges_append (K.arc 3).reverse K.diagonal)
  change K.close ∈ ((K.arc 3).reverse.append K.diagonal).edges at h
  rw [hPos, List.mem_append] at h
  rcases h with h|h
  · have h' : K.close ∈ (K.arc 3).edges := by simpa using h
    exact (K.arc_positive 3 _ h').2 ((K.negatives _ K.close_in).mpr (Or.inl rfl))
  · have hv := K.diagonal.end_mem_vertices_of_edge h K.close_bit
    rw [K.close_start] at hv
    exact K.corner0_not_diagonal hv

theorem interior_mem_stem : K.interior ∈ K.stem.vertices := by
  apply (Walk.mem_vertices_append _ _ _).mpr
  right
  simp [K.diagonal_vertices]

/-- Any simple positive replacement of A₂ that avoids the fixed stem
away from x₂ and gives a positive chord from x₁ leads to the required
contradiction with Claim 2(2b). -/
theorem contradict_of_positive_tail
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (tail : G.ActualWalk (K.corner 1) (K.corner 2))
    (hTV : tail.vertices.Nodup)
    (hTP : ∀ e ∈ tail.edges, e ∈ A ∧ ¬ G.negative e)
    (hTa : ∀ v ∈ tail.vertices, v ∉ (K.arc 3).vertices)
    (hTy : K.interior ∉ tail.vertices)
    (chord : E) (j : Bool) (w : V) (hch : chord ∈ A) (hP : ¬ G.negative chord)
    (h0 : G.vertex chord j = K.corner 0)
    (h1 : G.vertex chord (!j) = w) (hw : w ∈ tail.vertices) : False := by
  classical
  let s := K.stem.cast K.close_start.symm rfl
  let t := tail.cast rfl K.close_end.symm
  have hSE : s.edges = (K.arc 3).reverse.edges ++ K.diagonal.edges := by
    unfold s
    rw [Walk.edges_cast]
    exact Walk.edges_append (K.arc 3).reverse K.diagonal
  have hAL : ∀ e ∈ s.edges, e ∈ A := by
    intro e he
    rcases List.mem_append.mp (hSE ▸ he) with h|h
    · exact (K.arc_positive 3 e (by simpa using h)).1
    · exact K.diagonal_in e h
  have hTL : ∀ e ∈ t.edges, e ∈ A ∧ ¬ G.negative e := by simpa [t] using hTP
  have hTogether : ∀ v ∈ s.vertices, v ∈ t.vertices → v = K.corner 1 := by
    intro v hs ht
    have ht' : v ∈ tail.vertices := by simpa [t] using ht
    have h := (Walk.mem_vertices_append (K.arc 3).reverse K.diagonal v).mp
      (by simpa [s,stem] using hs)
    rcases h with ha|hd
    · exact (hTa v ht' (by simpa using ha)).elim
    · rcases K.diagonal_vertex_cases hd with rfl|rfl|rfl
      · exact (hTa _ ht' (K.arc 3).start_mem_vertices).elim
      · exact (hTy ht').elim
      · rfl
  have hcS : chord ∉ s.edges := by
    intro hc
    rcases List.mem_append.mp (hSE ▸ hc) with hc|hc
    · have hn := (K.arc 3).reverse.end_mem_vertices_of_edge hc (!j)
      rw [h1] at hn
      exact hTa w hw (by simpa using hn)
    · have hn := K.diagonal.end_mem_vertices_of_edge hc j
      rw [h0] at hn
      exact K.corner0_not_diagonal hn
  have hcT : chord ∉ t.edges := by
    intro hc
    have hn := t.end_mem_vertices_of_edge hc j
    rw [h0] at hn
    exact hTa _ (by simpa [t] using hn) (K.arc 3).end_mem_vertices
  have hnd : K.second_negative ∈ s.edges := by simp [s,stem,K.second_on_diagonal]
  have hct : K.close ∉ t.edges := fun h => (hTL _ h).2
    ((K.negatives _ K.close_in).mpr (Or.inl rfl))
  obtain ⟨C,X,hC,hOut,hPar⟩ := G.exists_forbidden_crossed_chord A K.close K.second_negative
      chord K.close_bit j (K.corner 1) w K.interior s t K.close_in K.negatives_distinct K.negatives hAL
      (fun e h => (hTL e h).1) hnd (fun e h => (hTL e h).2)
      (by simpa [s] using K.stem_nodup) (by simpa [t] using hTV) hTogether
      (by simpa [s] using K.close_not_mem_stem) hct
      (by simpa [s] using K.interior_mem_stem) K.interior_degree_two
      hch hP hcS hcT (h0.trans K.close_start.symm) h1 (by simpa [t] using hw)
  exact bad.no_removable_of_balanced_outside hOut hPar hC

/-- The Claim 11 obstruction at the first side: x₁ and x₂ cannot be
joined by a positive edge, in particular A₁ has a nonempty interior. -/
theorem no_positive_first_side_edge
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (e : E) (i : Bool) (he : e ∈ A) (hPos : ¬ G.negative e)
    (h0 : G.vertex e i = K.corner 0) (h1 : G.vertex e (!i) = K.corner 1) : False :=
  K.contradict_of_positive_tail bad (K.arc 1) (K.arc_nodup 1) (K.arc_positive 1)
    (fun _ h₁ h₃ => K.arc1_disjoint_arc3 h₁ h₃) (K.interior_not_arc 1)
    e i (K.corner 1) he hPos h0 h1 (K.arc 1).start_mem_vertices

end CrossedCore
end Flow8.SignedGraph
