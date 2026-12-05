import Flow8.DevosSeed.ClaimNineRim
import Flow8.DevosSeed.SignedRimTwoSplices

/-! Claim 10 on the perimeter: each visited perimeter fibre is trivial
and its original vertex is cubic. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {A B F : Finset E}

lemma ambient_degree_of_singleton_fibre (hA : B ∪ F = A)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    {k : G.supportComponent B} {v : V} (hK : G.supportFibre B k = {v}) :
    G.subgraphDegree A v = (G.supportQuotient B F).subgraphDegree Finset.univ k := by
  have hDeg := G.supportDegree_eq_singleton_shores A v
  have hn : G.insideSupport A ({v} : Finset V) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heA,hf,ht⟩ := Finset.mem_filter.mp he
    exact hLoop e heA ((Finset.mem_singleton.mp hf).trans (Finset.mem_singleton.mp ht).symm)
  rw [G.supportDegree_eq_subgraphDegree,hn,G.borderSupport_eq_boundaryOn,← hK,
    G.card_boundary_eq_degree_of_fibre hA hF] at hDeg
  simpa using hDeg

namespace PositiveFibreRim

variable {G} (M : G.PositiveFibreRim A B F 2) (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))

local notation "Q" => G.supportQuotient B F

include bad in
/-- Any chosen perimeter vertex can be charged alongside the subdivision
vertex unless it is a singleton cubic fibre. -/
theorem perimeter_fibre_cubic_of_one_subdivision {i j : Fin 2} (hij : i ≠ j)
    (hj : M.layout.subdivisionCount j = 1) (x : Fin M.layout.rim.n) :
    ∃ v : V, G.supportFibre B (M.layout.rim.v x) = {v} ∧ G.subgraphDegree A v = 3 := by
  classical
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  let z := M.layout.rim.v x
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hj
  have hyJ : y ∈ M.layout.interior j := by rw [hy]; exact Finset.mem_singleton_self _
  obtain ⟨hyV,hy₀,hy₁⟩ := (M.layout.mem_interior j y).mp hyJ
  have hyD : (Q).subgraphDegree Finset.univ y = 2 := M.layout.link_interior_degree j y hyV hy₀ hy₁
  have hyS := G.singleton_supportFibre_of_degreeTwo_signedRim bad M.cover M.disjoint M.proper_edges
    M.fibre_bridgeless M.fibre_positive (by decide) M.layout M.quotient_subcubic y hyD
  have hYZ : y ≠ z := fun h => M.layout.link_interior_off_rim j y hyV hy₀ hy₁
    (h.symm ▸ M.layout.rim.vertex_mem x)
  obtain ⟨C,X,_,hC,hPar,hInt,hTerm,hzX⟩ := M.layout.parity_even_splice_through_rim_index hij x M.quotient_subcubic
  let L := traceSupport C
  have hCir : (G.supportQuotient B L).CircuitOn Finset.univ X := G.circuitOn_traceSupport hC
  have hPL : G.negativeParityOn L = 0 := (G.negativeParityOn_traceSupport C).trans hPar
  let y' : ↥X := ⟨y,hInt y (Finset.mem_union_right _ hyJ)⟩
  let z' : ↥X := ⟨z,hzX⟩
  have hSep : y' ≠ z' := fun h => hYZ (congrArg Subtype.val h)
  let Q' := G.supportQuotient B L
  have hBal : Q'.BalancedOn Finset.univ := by
    by_contra hn
    have hOne := hCir.negativeParity_one_of_unbalanced Q' hn
    rw [G.negativeParityOn_quotient_univ B L,hPL] at hOne
    exact zero_ne_one hOne
  obtain ⟨s,hs,hC'⟩ := hBal
  have hForbid (hr : G.LiftResource A B X s z') : False :=
    bad.no_lifted_balanced_circuit_with_resources G M.cover M.disjoint (traceSupport_subset C)
      M.proper_edges M.fibre_bridgeless M.fibre_positive M.quotient_subcubic hCir s hs
      (fun e => hC' e (Finset.mem_univ e)) hPL (M.all_negative_hit (fun j => ⟨false,hTerm (j,false)⟩))
      hSep (Or.inr (Or.inl hyS)) hr
  have hN : ¬ 2 ≤ (G.supportFibre B z).card := fun h => hForbid (Or.inl h)
  have hNZ : (Q).subgraphDegree Finset.univ z ≠ 2 := fun h => hForbid (Or.inr (Or.inl
    (G.singleton_supportFibre_of_degreeTwo_signedRim bad M.cover M.disjoint M.proper_edges
      M.fibre_bridgeless M.fibre_positive (by decide) M.layout M.quotient_subcubic z h)))
  have hDZ : (Q).subgraphDegree Finset.univ z = 3 := by
    have hLow := (Q).subgraphDegree_mono M.layout.rim_in z
    rw [M.layout.rim.circuit.degree z (M.layout.rim.vertex_mem x)] at hLow
    have hUp := M.quotient_subcubic z
    omega
  obtain ⟨v,hv⟩ := G.supportFibre_nonempty B z
  have hSing := G.supportFibre_eq_singleton_of_small (G.mem_supportFibre.mp hv) hN
  exact ⟨v,hSing,(G.ambient_degree_of_singleton_fibre M.cover M.proper_edges (fun _ he => bad.loopless he) hSing).trans hDZ⟩

end PositiveFibreRim

end Flow8.SignedGraph
