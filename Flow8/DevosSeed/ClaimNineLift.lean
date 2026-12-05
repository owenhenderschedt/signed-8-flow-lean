import Flow8.DevosSeed.ClaimSix
import Flow8.DevosSeed.Claim4
import Flow8.DevosSeed.ClaimEightSeries

/-! Lifting circuits of a signed contraction. This module uses only
connected positive fibres and the subcubic incidence counts. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {A B F L : Finset E}

lemma boundary_eq_filter_of_fibres (hA : B ∪ F = A)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (k : G.supportComponent B) :
    G.boundaryOn A (G.supportFibre B k) = F.filter (fun e =>
      G.supportComponentOf B (G.vertex e false) = k ∨ G.supportComponentOf B (G.vertex e true) = k) := by
  classical
  ext e
  simp only [G.mem_boundaryOn, G.mem_supportFibre, ← hA, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨he,hc⟩
    refine ⟨he.resolve_left (fun hb => hc (congrArg (· = k) (G.supportComponent_edge B e hb false))),?_⟩
    by_contra! h
    exact hc (propext ⟨fun h' => (h.1 h').elim,fun h' => (h.2 h').elim⟩)
  · rintro ⟨hf,h⟩
    refine ⟨Or.inr hf,fun he => hF e hf ?_⟩
    rcases h with h | h
    · exact h.trans (he ▸ h).symm
    · exact (he.symm ▸ h).trans h.symm

lemma card_boundary_le_degree_of_fibre (hA : B ∪ F = A)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (k : G.supportComponent B) :
    (G.boundaryOn A (G.supportFibre B k)).card ≤ (G.supportQuotient B F).subgraphDegree Finset.univ k := by
  classical
  rw [← G.quotientPorts_card B F k,G.boundary_eq_filter_of_fibres hA hF k]
  apply Finset.card_le_card_of_injOn (fun e => (e,if G.supportComponentOf B (G.vertex e false) = k then false else true))
  · intro e he
    obtain ⟨hF,hq⟩ := Finset.mem_filter.mp he
    refine G.mem_quotientPorts.mpr ⟨hF,?_⟩
    by_cases h : G.supportComponentOf B (G.vertex e false) = k
    · exact (by simp only [if_pos h,atVertex]; exact h)
    · exact (by simp only [if_neg h,atVertex]; exact hq.resolve_left h)
  · intro _ _ _ _ h
    exact congrArg (fun z : Incidence E => z.1) h

lemma edgesInside_eq_of_cross_fibres (hA : B ∪ F = A)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (k : G.supportComponent B) :
    G.edgesInside A (G.supportFibre B k) = G.edgesInside B (G.supportFibre B k) := by
  apply Finset.Subset.antisymm _ (Finset.filter_subset_filter _ (hA ▸ Finset.subset_union_left))
  intro e he
  obtain ⟨he,h₀,h₁⟩ := G.mem_edgesInside.mp he
  rw [← hA] at he
  exact G.mem_edgesInside.mpr ⟨(Finset.mem_union.mp he).resolve_right
    (fun hf => hF e hf ((G.mem_supportFibre.mp h₀).trans (G.mem_supportFibre.mp h₁).symm)),h₀,h₁⟩

/-- Prescribe one ambient degree-two vertex on the route through a
nontrivial positive fibre with at most three ambient exits. -/
theorem QuotientRoute.exists_through_degreeTwo_of_positive_fibre
    {k : G.supportComponent B} (R : G.QuotientRoute B L k)
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (hA : B ∪ F = A) (hDis : Disjoint B F) (hL : L ⊆ F)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (hBBr : G.BridgelessOn B) (hBPos : ∀ e ∈ B, ¬ G.negative e)
    (hMax : (G.supportQuotient B F).subgraphDegree Finset.univ k ≤ 3)
    (hSize : 2 ≤ (G.supportFibre B k).card) :
    ∃ T : G.QuotientRoute B L k, ∃ v ∈ T.walk.vertices, G.subgraphDegree A v = 2 := by
  classical
  let S := G.supportFibre B k
  let I := G.edgesInside B S
  have hBA : B ⊆ A := hA ▸ Finset.subset_union_left
  have hFA : F ⊆ A := hA ▸ Finset.subset_union_right
  have hLDis : Disjoint B L := hDis.mono_right hL
  have hU := G.mem_supportFibre.mpr (G.mem_quotientPorts.mp R.port₀).2
  have hV := G.mem_supportFibre.mpr (G.mem_quotientPorts.mp R.port₁).2
  have hPorts := R.distinct_port_vertices G hLDis hBA (hL.trans hFA) bad.shrubbery.subcubic hSize hBBr
  have hIeq : G.edgesInside A S = I := G.edgesInside_eq_of_cross_fibres hA hF k
  have hConn : G.ConnectedOn I S := G.supportFibre_connected B k
  have hCut : (G.boundaryOn A S).card ≤ 3 := (G.card_boundary_le_degree_of_fibre hA hF k).trans hMax
  have hBal : G.BalancedOn I := G.balancedOn_of_all_positive (fun e he => hBPos e (G.mem_edgesInside.mp he).1)
  have hCross (d : Incidence E) (hd : d ∈ G.quotientPorts B L k) : G.CrossIncidence A S d.1 d.2 := by
    obtain ⟨he,hq⟩ := G.mem_quotientPorts.mp hd
    refine ⟨hFA (hL he),G.mem_supportFibre.mpr hq,?_⟩
    intro hh
    have hh' := G.mem_supportFibre.mp hh
    apply hF _ (hL he)
    rcases d with ⟨e,b⟩
    cases b
    · exact hq.trans hh'.symm
    · exact hh'.trans hq.symm
  obtain ⟨p,hV',hE,hPA,v,hv,hvD⟩ := G.exists_degreeTwo_path_of_balanced_shore bad.shrubbery bad.bridgelessOn S
    (by rw [hIeq]; exact hConn) (by rw [hIeq]; exact hBal) hCut _ _ hPorts
    ⟨R.p₀.1,R.p₀.2,hCross _ R.port₀,rfl⟩ ⟨R.p₁.1,R.p₁.2,hCross _ R.port₁,rfl⟩
  let T := R.repath G p hV' hE (fun e he => (G.mem_edgesInside.mp (hIeq ▸ hPA e he)).1)
  exact ⟨T,v,hv,hvD⟩

/-- If a retained signed edge is compatible with the quotient's switch,
its original edge is compatible with the pullback. Internal positive
edges also remain compatible. -/
theorem compatible_route_union {X : Finset (G.supportComponent B)}
    (R : ∀ k : ↥X, G.QuotientRoute B L k) (s : G.supportComponent B → ℤ)
    (hB : ∀ e ∈ B, ¬ G.negative e)
    (hL : ∀ e : ↥L, (G.supportQuotient B L).compatible s e) :
    ∀ e ∈ G.routeEdges R ∪ L, G.compatible (s ∘ G.supportComponentOf B) e := by
  intro e he
  rcases Finset.mem_union.mp he with hb | hl
  · have hb := G.routeEdges_subset R hb
    have hh : G.supportComponentOf B (G.vertex e false) = G.supportComponentOf B (G.vertex e true) :=
      G.supportComponent_edge B e hb false
    exact (G.compatible_of_ports (s ∘ G.supportComponentOf B) e (Or.inl ⟨rfl,rfl⟩)).mpr (by
      simp only [hB e hb,if_false,Function.comp_apply,hh])
  · exact hL ⟨e,hl⟩

end Flow8.SignedGraph
