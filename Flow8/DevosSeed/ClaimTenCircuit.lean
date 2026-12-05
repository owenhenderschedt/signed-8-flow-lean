import Flow8.DevosSeed.CrossedComponents
import Flow8.DevosSeed.StructureBalance

/-! A removable even-negative circuit through two degree-two vertices.
This is the common contradiction in both numerical and local instances
of Claims 9 and 10. -/

namespace Flow8.SignedGraph

open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E}

theorem MinimalBadWatering.no_circuit_through_two_degreeTwo_and_two_negatives
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {C : Finset E} {X : Finset V} (hC : G.CircuitOn C X) (hCA : C ⊆ A)
    {cl nd : E} (hnd : cl ≠ nd) (hc : cl ∈ C) (hn : nd ∈ C)
    (hNeg : ∀ e ∈ A, G.negative e ↔ e = cl ∨ e = nd)
    {x y : V} (hxy : x ≠ y) (hx : x ∈ X) (hy : y ∈ X)
    (hxD : G.subgraphDegree A x = 2) (hyD : G.subgraphDegree A y = 2) : False := by
  classical
  have hExact : C.filter G.negative = {cl,nd} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun ⟨he,hn⟩ => (hNeg e (hCA he)).mp hn
    · intro h
      have he : e ∈ C := h.elim (fun h => h.symm ▸ hc) (fun h => h.symm ▸ hn)
      exact ⟨he,(hNeg e (hCA he)).mpr h⟩
  have hPar : G.negativeParityOn C = 0 := by
    rw [negativeParityOn,hExact]
    simp [hnd, show (2 : ZMod 2) = 0 by decide]
  have hBal : G.BalancedOn C := by
    by_contra hUn
    have hh := hC.negativeParity_one_of_unbalanced G hUn
    rw [hPar] at hh
    exact zero_ne_one hh
  have hOut : G.BalancedOn (G.outsideSupport A X) := by
    refine ⟨fun _ => 1,fun _ => Or.inl rfl,?_⟩
    intro e he
    have hNo : ¬ G.negative e := by
      intro hn'
      have h := (hNeg e (G.outsideSupport_subset A X he)).mp hn'
      have heC : e ∈ C := h.elim (fun h => h.symm ▸ hc) (fun h => h.symm ▸ hn)
      exact (G.circuitShore_of_circuitOn hC hCA).not_mem_outside heC he
    unfold negative at hNo
    cases h0 : G.outward e false <;> cases h1 : G.outward e true <;>
      simp [compatible,sign,h0,h1] at hNo ⊢
  obtain ⟨s,hs,hcomp⟩ := hBal
  have hCard : 2 ≤ (X.filter fun v => G.subgraphDegree A v = 2).card :=
    Finset.one_lt_card.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hxD⟩,
      y,Finset.mem_filter.mpr ⟨hy,hyD⟩,hxy⟩
  have hRem : G.RemovableCircuitOn A C X :=
    ⟨hCA,hC,Or.inr ⟨s,hs,hcomp,by omega⟩⟩
  exact bad.no_removable_of_balanced_outside hOut hPar hRem

namespace CrossedCore

variable (K : G.CrossedCore A)

theorem contradict_of_degreeTwo_tail
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (tail : G.ActualWalk (K.corner 1) (K.corner 2))
    (hTV : tail.vertices.Nodup)
    (hTP : ∀ e ∈ tail.edges, e ∈ A ∧ ¬ G.negative e)
    (hTa : ∀ v ∈ tail.vertices, v ∉ (K.arc 3).vertices)
    (hTy : K.interior ∉ tail.vertices)
    {x : V} (hx : x ∈ tail.vertices) (hxD : G.subgraphDegree A x = 2) : False := by
  classical
  let s := K.stem.cast K.close_start.symm rfl
  let t := tail.cast rfl K.close_end.symm
  let p := s.append t
  let C := insert K.close p.edges.toFinset
  let X := p.vertices.toFinset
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
  have hp : p.vertices.Nodup := s.append_vertices_nodup t (by simpa [s] using K.stem_nodup)
    (by simpa [t] using hTV) hTogether
  have hpE : ∀ e ∈ p.edges, e ∈ A := by
    intro e he
    rw [show p.edges = s.edges ++ t.edges from Walk.edges_append _ _,List.mem_append] at he
    exact he.elim (hAL e) (fun h => (hTL e h).1)
  have hc : K.close ∉ p.edges := by
    have hct : K.close ∉ t.edges := fun h => (hTL _ h).2
      ((K.negatives _ K.close_in).mpr (Or.inl rfl))
    have hcs : K.close ∉ s.edges := by simpa [s] using K.close_not_mem_stem
    simp [p,hcs,hct]
  have hCA : C ⊆ A := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact K.close_in
    · exact hpE e (List.mem_toFinset.mp he)
  have hNd : K.second_negative ∈ C :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp [p,s,stem,K.second_on_diagonal]))
  have hxX : x ∈ X := List.mem_toFinset.mpr ((Walk.mem_vertices_append s t x).mpr
    (Or.inr (by simpa [t] using hx)))
  have hiX : K.interior ∈ X := List.mem_toFinset.mpr ((Walk.mem_vertices_append s t K.interior).mpr
    (Or.inl (by simpa [s] using K.interior_mem_stem)))
  exact bad.no_circuit_through_two_degreeTwo_and_two_negatives
    (G.circuitOn_close_actual_walk K.close K.close_bit p hp hc) hCA K.negatives_distinct
    (Finset.mem_insert_self _ _) hNd K.negatives (x := x) (y := K.interior)
    (fun he => hTy (he ▸ hx))
    hxX hiX hxD K.interior_degree_two

end CrossedCore
end Flow8.SignedGraph
