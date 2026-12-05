import Flow8.DevosSeed.SignedRimSplice
import Flow8.DevosSeed.ClaimNineAvoidSingleton

/-! Claim 9 for the exact post-contraction rim certificate. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {A B F : Finset E} {k : ℕ}

/-- The post-LLZ chart retains normalized positive fibres and exact
subdivided negative paths. It does not presuppose the numerical result. -/
structure PositiveFibreRim (A B F : Finset E) (k : ℕ) where
  cover : B ∪ F = A
  disjoint : Disjoint B F
  proper_edges : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true)
  fibre_bridgeless : G.BridgelessOn B
  fibre_positive : ∀ e ∈ B, ¬ G.negative e
  quotient_subcubic : ∀ v, (G.supportQuotient B F).subgraphDegree Finset.univ v ≤ 3
  layout : SignedRim (G.supportQuotient B F) Finset.univ k

namespace PositiveFibreRim

variable {G} (M : G.PositiveFibreRim A B F k) (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))

local notation "Q" => G.supportQuotient B F

lemma all_negative_hit {X : Finset (G.supportComponent B)}
    (hX : ∀ i, ∃ b, M.layout.terminal (i,b) ∈ X) :
    ∀ f : ↥F, G.negative f.val → ∃ (e : ↥F) (b : Bool),
      (Q).SameCycleCoordinate Finset.univ f e ∧ (Q).vertex e b ∈ X := by
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  intro f hf
  obtain ⟨e,_,b,hE,hV⟩ := M.layout.hits_negative_coordinates hX f (Finset.mem_univ _) hf
  exact ⟨e,b,hE,hV⟩

include bad
/-- Perimeter plus two direct negative chords is a contradiction. -/
theorem no_two_zero_subdivision_counts {i j : Fin k} (hij : i ≠ j)
    (hi : M.layout.subdivisionCount i = 0) (hj : M.layout.subdivisionCount j = 0) : False := by
  classical
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  let C := M.layout.rim.edgeSupport
  let X := M.layout.rim.vertexSupport
  let L := traceSupport C
  obtain ⟨e,_,hEN,hE⟩ := M.layout.exists_negative_edge_of_unsubdivided hi
    (fun f _ => M.proper_edges f.val f.property)
  obtain ⟨f,_,hFN,hF⟩ := M.layout.exists_negative_edge_of_unsubdivided hj
    (fun f _ => M.proper_edges f.val f.property)
  have hCir : (G.supportQuotient B L).CircuitOn Finset.univ X := G.circuitOn_traceSupport M.layout.rim.circuit
  have hPos (d : E) (hd : d ∈ L) : ¬ G.negative d := by
    obtain ⟨v,hv,rfl⟩ := (mem_traceSupport _ _).mp hd
    exact M.layout.rim_positive v hv
  have hA : F ⊆ A := M.cover ▸ Finset.subset_union_right
  have hEx (b : Bool) : G.supportComponentOf B (G.vertex e.val b) ∈ X := by
    obtain ⟨c,h⟩ := hE b
    change (Q).vertex e b ∈ X
    rw [h]
    exact M.layout.rim.vertex_mem (M.layout.pos (i,c))
  have hFx (b : Bool) : G.supportComponentOf B (G.vertex f.val b) ∈ X := by
    obtain ⟨c,h⟩ := hF b
    change (Q).vertex f b ∈ X
    rw [h]
    exact M.layout.rim.vertex_mem (M.layout.pos (j,c))
  have hSep (b c : Bool) : G.supportComponentOf B (G.vertex e.val b) ≠ G.supportComponentOf B (G.vertex f.val c) := by
    obtain ⟨b',hb'⟩ := hE b
    obtain ⟨c',hc'⟩ := hF c
    change (Q).vertex e b ≠ (Q).vertex f c
    rw [hb',hc']
    exact fun h => hij (congrArg Prod.fst (M.layout.terminal_inj h))
  exact bad.no_two_direct_negative_perimeter_chords G M.cover M.disjoint (traceSupport_subset C)
    M.proper_edges M.fibre_bridgeless M.fibre_positive M.quotient_subcubic hCir hPos
    (M.all_negative_hit (fun i => ⟨false,M.layout.rim.vertex_mem (M.layout.pos (i,false))⟩))
    (hA e.property) (hA f.property) hEN hFN hEx hFx hSep

/-- Two subdivisions on an adjacent pair can pay for the balanced splice
of Claim 9. The entire graph left outside that lift is balanced. -/
theorem no_two_subdivisions_between_adjacent {i j : Fin k} (hk : 2 ≤ k) (hij : i ≠ j)
    (hm : 2 ≤ M.layout.subdivisionCount i + M.layout.subdivisionCount j)
    (hAdj : AdjacentLinks M.layout.pos i j) : False := by
  classical
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  obtain ⟨C,X,_,hC,hPar,hInt,hTerm⟩ := M.layout.adjacent_balanced_circuit hij hAdj M.quotient_subcubic
  let L := traceSupport C
  have hCir : (G.supportQuotient B L).CircuitOn Finset.univ X := G.circuitOn_traceSupport hC
  have hPL : G.negativeParityOn L = 0 := (G.negativeParityOn_traceSupport C).trans hPar
  let U := M.layout.interior i ∪ M.layout.interior j
  have hU : 1 < U.card := by
    change 2 ≤ U.card
    rw [Finset.card_union_of_disjoint (M.layout.interior_disjoint hij)]
    exact hm
  obtain ⟨v,hv,w,hw,hne⟩ := Finset.one_lt_card.mp hU
  have hd (z : G.supportComponent B) (hz : z ∈ U) : (Q).subgraphDegree Finset.univ z = 2 := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨h,h₀,h₁⟩ := (M.layout.mem_interior i z).mp hz
      exact M.layout.link_interior_degree i z h h₀ h₁
    · obtain ⟨h,h₀,h₁⟩ := (M.layout.mem_interior j z).mp hz
      exact M.layout.link_interior_degree j z h h₀ h₁
  have hSing (z : G.supportComponent B) (hz : z ∈ U) :=
    G.singleton_supportFibre_of_degreeTwo_signedRim bad M.cover M.disjoint M.proper_edges
      M.fibre_bridgeless M.fibre_positive hk M.layout M.quotient_subcubic z (hd z hz)
  let v' : ↥X := ⟨v,hInt v hv⟩
  let w' : ↥X := ⟨w,hInt w hw⟩
  have hne' : v' ≠ w' := fun h => hne (congrArg Subtype.val h)
  exact bad.no_two_degreeTwo_fibres_on_parity_even_circuit G M.cover M.disjoint (traceSupport_subset C)
    M.proper_edges M.fibre_bridgeless M.fibre_positive M.quotient_subcubic hCir hPL
    (M.all_negative_hit (fun i => ⟨false,hTerm (i,false)⟩)) hne' (hSing v hv) (hSing w hw)

/-- Claim 9 after the full ordered contraction is provided. -/
theorem subdivision_counts_of_bad (hk : 2 ≤ k) :
    k = 2 ∧ ∃ i, M.layout.subdivisionCount i = 1 ∧ ∀ j, j ≠ i → M.layout.subdivisionCount j = 0 := by
  rcases adjacent_or_small_counts_of_alternating M.layout.pos M.layout.pos_inj M.layout.alternate hk M.layout.subdivisionCount with
    ⟨i,j,hij,hi,hj⟩ | ⟨i,j,hij,hm,hAdj⟩ | h
  · exact (M.no_two_zero_subdivision_counts bad hij hi hj).elim
  · exact (M.no_two_subdivisions_between_adjacent bad hk hij hm hAdj).elim
  · exact h

end PositiveFibreRim

end Flow8.SignedGraph
