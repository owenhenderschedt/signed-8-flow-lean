import Flow8.DevosSeed.SeriesExpansion
import Flow8.DevosSeed.ClaimSixLocal
import Flow8.DevosSeed.WateringClaimOneSize
import Flow8.DevosSeed.StructureRemovable
import Flow8.DevosSeed.ClaimFiveEven

/-! Claim 6. Nontrivial series fibres have removable circuits and hence
cannot contain unbalanced thetas when a second nontrivial fibre exists. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

lemma edgesInside_supportFibre_of_series {A : Finset E} (e : E)
    (hSize : 2 ≤ (G.seriesClass A e).card) (k : G.supportComponent (A \ G.seriesClass A e)) :
    G.edgesInside A (G.supportFibre (A \ G.seriesClass A e) k) =
      G.edgesInside (A \ G.seriesClass A e) (G.supportFibre (A \ G.seriesClass A e) k) := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  apply Finset.Subset.antisymm _ (Finset.filter_subset_filter _ Finset.sdiff_subset)
  intro f hf
  obtain ⟨ha,h₀,h₁⟩ := G.mem_edgesInside.mp hf
  refine G.mem_edgesInside.mpr ⟨Finset.mem_sdiff.mpr ⟨ha,?_⟩,h₀,h₁⟩
  intro hF
  exact G.series_quotient_no_loop e hSize ⟨f,hF⟩
    ((G.mem_supportFibre.mp h₀).trans (G.mem_supportFibre.mp h₁).symm)

lemma exists_incident_of_connectedOn {A : Finset E} {X : Finset V} (h : G.ConnectedOn A X)
    (hSize : 2 ≤ X.card) {v : V} (hv : v ∈ X) : ∃ e ∈ A, ∃ b, G.vertex e b = v := by
  classical
  have hex : ∃ w ∈ X, v ≠ w := by
    by_contra! hn
    have hl := Finset.card_le_card (show X ⊆ {v} from fun w hw => Finset.mem_singleton.mpr (hn w hw).symm)
    simp at hl
    omega
  obtain ⟨w,hw,hn⟩ := hex
  obtain ⟨p⟩ := G.reachable_of_connectedOn h hv hw
  cases p with
  | nil => exact (hn rfl).elim
  | cons h _ =>
    obtain ⟨_,f,hf,b,h₀,_⟩ := h
    exact ⟨f,hf,b,h₀⟩

lemma two_le_degree_of_incident_of_bridgelessOn {A : Finset E} (h : G.BridgelessOn A)
    {e : E} (he : e ∈ A) (b : Bool) : 2 ≤ G.subgraphDegree A (G.vertex e b) := by
  classical
  obtain ⟨C,hCA,hEven,hE,_⟩ := G.exists_evenOn_of_alternate he (Finset.erase_subset e A)
    (Finset.notMem_erase e A) (h e he)
  have lo := G.subgraphDegree_pos_of_endpoint hE b
  have hd := G.subgraphDegree_mono hCA (G.vertex e b)
  have hev := hEven (G.vertex e b)
  rw [Nat.even_iff] at hev
  omega

lemma connected_loopless_two_vertices_not_balanced {A I : Finset E} {X : Finset V}
    (hShrub : G.ShrubberyOn A) (hIA : I ⊆ A) (hX : I ⊆ G.edgesInside I X)
    (hS : X.card = 2) (hConn : G.ConnectedOn I X) (hBr : G.BridgelessOn I)
    (hLoop : ∀ e ∈ I, G.vertex e false ≠ G.vertex e true) : ¬ G.BalancedOn I := by
  classical
  intro hBal
  obtain ⟨s,hs,hComp⟩ := hBal
  have hSize : 2 ≤ X.card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  obtain ⟨e,he,b,hb⟩ := G.exists_incident_of_connectedOn hConn hSize hv
  have hd := G.two_le_degree_of_incident_of_bridgelessOn hBr he b
  have hl (f : E) (hf : f ∈ I) : f ∈ G.compatibleInside A X s := by
    have hh := G.mem_edgesInside.mp (hX hf)
    exact Finset.mem_filter.mpr ⟨G.mem_edgesInside.mpr ⟨hIA hf,hh.2⟩,hComp f hf⟩
  have hh := hShrub.density I X s (fun f hf => (Finset.mem_filter.mp (hl f hf)).1)
    hConn hSize hs hComp
  have hc := Finset.card_le_card hl
  have hCard : I = {e} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr he)
    rw [Finset.card_singleton]
    omega
  rw [hCard,G.single_subgraphDegree] at hd
  cases b <;> simp [hLoop e he,Ne.symm (hLoop e he)] at hd

/-- Nontrivial fibres of the two-edge-cut decomposition are themselves
large enough to supply one of the two kinds of removable circuit. -/
theorem exists_removable_in_series_fibre {A : Finset E} (hShrub : G.ShrubberyOn A)
    (hBr : G.BridgelessOn A) (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (e : E) (hF : 2 ≤ (G.seriesClass A e).card) (k : G.supportComponent (A \ G.seriesClass A e))
    (hK : (G.supportQuotient (A \ G.seriesClass A e) (G.seriesClass A e)).subgraphDegree Finset.univ k = 2)
    (hS : 2 ≤ (G.supportFibre (A \ G.seriesClass A e) k).card) :
    let S := G.supportFibre (A \ G.seriesClass A e) k
    ∃ C Y, C ⊆ G.edgesInside A S ∧ Y ⊆ S ∧ G.RemovableCircuitOn A C Y := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  let S := G.supportFibre B k
  let I := G.edgesInside A S
  have hEq : G.edgesInside A S = G.edgesInside B S := G.edgesInside_supportFibre_of_series e hF k
  have hIS : I ⊆ G.edgesInside I S := by
    intro f hf
    exact G.mem_edgesInside.mpr ⟨hf,(G.mem_edgesInside.mp hf).2⟩
  have hConn : G.ConnectedOn I S := by
    change G.ConnectedOn (G.edgesInside A S) S
    rw [hEq]
    exact G.supportFibre_connected B k
  have hIbr : G.BridgelessOn I := by
    change G.BridgelessOn (G.edgesInside A S)
    rw [hEq]
    exact G.supportFibre_bridgeless (G.bridgelessOn_sdiff_seriesClass hBr e) k
  have hIA : I ⊆ A := Finset.filter_subset _ _
  change 2 ≤ S.card at hS
  by_cases hBal : G.BalancedOn I
  · have hS' : 3 ≤ S.card := by
      by_contra hn
      exact G.connected_loopless_two_vertices_not_balanced hShrub hIA hIS (by omega) hConn hIbr
        (fun f hf => hLoop f (hIA hf)) hBal
    have hCut := G.series_fibre_boundary_card e hF k
    change (G.boundaryOn A S).card = (G.supportQuotient B F).subgraphDegree Finset.univ k at hCut
    rw [hK] at hCut
    have hTwo := G.twoConnected_of_bridgelessOn hIS hConn hS'
      (fun v => (G.subgraphDegree_mono hIA v).trans (hShrub.subcubic v)) hIbr
    have hMin (v : V) (hv : v ∈ S) : 2 ≤ G.subgraphDegree A v := by
      obtain ⟨f,hf,b,rfl⟩ := G.exists_incident_of_connectedOn hConn hS hv
      exact (G.two_le_degree_of_incident_of_bridgelessOn hIbr hf b).trans (G.subgraphDegree_mono hIA _)
    exact G.exists_removable_of_balanced_twoCut_shore A S hShrub hS (le_of_eq hCut) hTwo hMin hBal
  · obtain ⟨C,Y,hCI,hCirc,hUn⟩ := G.exists_unbalanced_circuitOn I hBal
    refine ⟨C,Y,hCI,?_,hCI.trans hIA,hCirc,Or.inl hUn⟩
    intro v hv
    obtain ⟨f,hf,b,rfl⟩ := hCirc.incident_at G hv
    have hh := (G.mem_edgesInside.mp (hCI hf)).2
    cases b
    · exact hh.1
    · exact hh.2

end Flow8.SignedGraph
