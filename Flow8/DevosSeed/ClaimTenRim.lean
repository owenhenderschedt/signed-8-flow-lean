import Flow8.DevosSeed.SignedRimAttachmentTransport
import Flow8.DevosSeed.ClaimTenPerimeter

/-! The quotient rim in Claim 10 transports after Claim 9's numerical
conclusion. Its ambient perimeter is cubic and counts do not change. -/

namespace Flow8.SignedGraph.PositiveFibreRim

open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A B F : Finset E}
variable (M : G.PositiveFibreRim A B F 2)
variable (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
variable {i j : Fin 2} (hij : i ≠ j) (hj : M.layout.subdivisionCount j = 1)

include bad hij hj

theorem singletonFibres_of_one_subdivision : M.layout.SingletonFibres A := by
  classical
  have hR (r : Fin M.layout.rim.n) : ∃ v, G.supportFibre B (M.layout.rim.v r) = {v} := by
    obtain ⟨v,hv,_⟩ := M.perimeter_fibre_cubic_of_one_subdivision bad hij hj r
    exact ⟨v,hv⟩
  have hLink (t : Fin 2) (x : G.supportComponent B) (hx : x ∈ (M.layout.link t).vertices)
      (h₀ : x ≠ M.layout.terminal (t,false)) (h₁ : x ≠ M.layout.terminal (t,true)) :
      ∃ v, G.supportFibre B x = {v} ∧ G.subgraphDegree A v = 2 :=
    G.singleton_supportFibre_of_degreeTwo_signedRim bad M.cover M.disjoint M.proper_edges M.fibre_bridgeless
      M.fibre_positive (by decide) M.layout M.quotient_subcubic x
      (M.layout.link_interior_degree t x hx h₀ h₁)
  refine ⟨hR,?_,?_⟩
  · intro t x hx
    by_cases h₀ : x = M.layout.terminal (t,false)
    · exact h₀.symm ▸ hR (M.layout.pos (t,false))
    · by_cases h₁ : x = M.layout.terminal (t,true)
      · exact h₁.symm ▸ hR (M.layout.pos (t,true))
      · obtain ⟨v,hv,_⟩ := hLink t x hx h₀ h₁
        exact ⟨v,hv⟩
  · intro t x hx h₀ h₁
    obtain ⟨v,hv,hd⟩ := hLink t x hx h₀ h₁
    have hv' : v ∈ G.supportFibre B x := by rw [hv]; simp
    exact (G.eq_fibreRepresentative_of_singleton (G.mem_supportFibre.mp hv') ⟨v,hv⟩) ▸ hd

noncomputable def ambientRim_of_one_subdivision : SignedRim G A 2 :=
  M.layout.transport (M.singletonFibres_of_one_subdivision bad hij hj) M.cover M.fibre_positive

theorem ambientRim_cubic_perimeter {v : V}
    (hv : v ∈ (M.ambientRim_of_one_subdivision bad hij hj).rim.vertexSupport) :
    G.subgraphDegree A v = 3 := by
  let H := M.singletonFibres_of_one_subdivision bad hij hj
  change v ∈ (M.layout.transport H M.cover M.fibre_positive).rim.vertexSupport at hv
  rw [M.layout.transport_rim H M.cover M.fibre_positive,M.layout.liftedFrame_vertexSupport H] at hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨w,hw,hd⟩ := M.perimeter_fibre_cubic_of_one_subdivision bad hij hj r
  have hw' : w ∈ G.supportFibre B (M.layout.rim.v r) := by rw [hw]; simp
  change G.subgraphDegree A (G.fibreRepresentative B (M.layout.rim.v r)) = 3
  exact (G.eq_fibreRepresentative_of_singleton (G.mem_supportFibre.mp hw') ⟨w,hw⟩) ▸ hd

@[simp] theorem ambientRim_subdivisionCount (t : Fin 2) :
    (M.ambientRim_of_one_subdivision bad hij hj).subdivisionCount t = M.layout.subdivisionCount t :=
  M.layout.transport_subdivisionCount (M.singletonFibres_of_one_subdivision bad hij hj) M.cover M.fibre_positive t

theorem ambientRim_nonInterlacing
    (hNo : Flow8.DevosSeed.CircleInterval.NonInterlacing (fun t =>
      ((G.supportQuotient B F).underlyingOn (↑(Finset.univ \ (M.layout.rim.edgeSupport ∪
        ((M.layout.link i).edges.toFinset ∪ (M.layout.link j).edges.toFinset))) : Set ↥F)).connectedComponentMk
        (M.layout.rim.v t))) :
    let S := M.ambientRim_of_one_subdivision bad hij hj
    Flow8.DevosSeed.CircleInterval.NonInterlacing (fun t =>
      (G.underlyingOn (↑(A \ (S.rim.edgeSupport ∪
        ((S.link i).edges.toFinset ∪ (S.link j).edges.toFinset))) : Set E)).connectedComponentMk
        (S.rim.v t)) :=
  M.layout.nonInterlacing_transport_twoLinks (M.singletonFibres_of_one_subdivision bad hij hj)
    M.cover M.fibre_positive M.disjoint i j hNo

end Flow8.SignedGraph.PositiveFibreRim
