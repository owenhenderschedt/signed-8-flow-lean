import Flow8.DevosSeed.ClaimSixChoice
import Flow8.DevosSeed.ClaimSixGlue

/-! Claim 6 of DeVos et al., Lemma 6.13, assembled without any
remaining graph-theoretic premises. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Two vertex-disjoint unbalanced circuits cannot occur in a minimal
bad watering. -/
theorem MinimalBadWatering.claim_six {A : Finset E} {t : Option (ZMod 2)}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A t) : G.NoDisjointUnbalancedCircuitsOn A := by
  classical
  intro C X D Y hCA hDA hC hD hCUn hDUn hXY
  cases t with
  | none => exact bad.no_removable_of_none ⟨hCA,hC,Or.inl hCUn⟩
  | some p =>
    obtain ⟨x,hx3,W,hxW,hW,hCut⟩ := bad.exists_cubic_and_two_cut_separating_circuits G hCA hDA hC hD hCUn hDUn hXY
    obtain ⟨e,f,hef,hEF⟩ := Finset.card_eq_two.mp hCut
    have eCut : e ∈ G.boundaryOn A W := by rw [hEF]; simp
    have fCut : f ∈ G.boundaryOn A W := by rw [hEF]; simp
    have eA := (G.mem_boundaryOn.mp eCut).1
    have fA := (G.mem_boundaryOn.mp fCut).1
    let F := G.seriesClass A e
    let B := A \ F
    have eF : e ∈ F := G.mem_seriesClass.mpr ⟨eA,G.sameCycleCoordinate_refl A e⟩
    have fF : f ∈ F := G.mem_seriesClass.mpr ⟨fA,G.sameCycleCoordinate_of_two_cut hef W hEF⟩
    have hFA : F ⊆ A := G.seriesClass_subset e
    have hBA : B ⊆ A := Finset.sdiff_subset
    have hDis : Disjoint B F := Finset.disjoint_left.mpr (fun g hg hn => (Finset.mem_sdiff.mp hg).2 hn)
    have hA : B ∪ F = A := Finset.sdiff_union_of_subset hFA
    have hF : 2 ≤ F.card := Finset.one_lt_card.mpr ⟨e,eF,f,fF,hef⟩
    have hCutF : G.boundaryOn A W ⊆ F := by
      rw [hEF]
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact eF
      · exact Finset.mem_singleton.mp hg ▸ fF
    have hClear : Disjoint B (G.boundaryOn A W) := hDis.mono_right hCutF
    have outside_X (v : V) (hv : v ∈ X) : v ∉ W := fun h =>
      Finset.disjoint_left.mp hW h (Finset.mem_union_left Y hv)
    have outside_Y (v : V) (hv : v ∈ Y) : v ∉ W := fun h =>
      Finset.disjoint_left.mp hW h (Finset.mem_union_right X hv)
    have circuit_kept {S : Finset E} {Z : Finset V} (hSA : S ⊆ A) (hS : G.CircuitOn S Z)
        (hAway : ∀ v ∈ Z, v ∉ W) : S ⊆ B := by
      have hNe : e ∉ S := by
        intro he
        have hh := (G.mem_edgesInside.mp (hS.inside he)).2
        exact (G.mem_boundaryOn.mp eCut).2 (propext
          ⟨fun hm => (hAway _ hh.1 hm).elim,fun hm => (hAway _ hh.2 hm).elim⟩)
      intro d hd
      exact Finset.mem_sdiff.mpr ⟨hSA hd,fun hh => hNe
        (((G.mem_seriesClass.mp hh).2 S hSA (hS.even_degrees G)).mpr hd)⟩
    have hCB := circuit_kept hCA hC outside_X
    have hDB := circuit_kept hDA hD outside_Y
    obtain ⟨r,hr,hXS,hCI,hS₀⟩ := G.circuit_in_supportFibre hCB hBA hC (fun _ h => bad.loopless h)
    obtain ⟨s,hs,hYS,hDI,hS₁⟩ := G.circuit_in_supportFibre hDB hBA hD (fun _ h => bad.loopless h)
    let q := G.supportComponentOf B
    have hxr : q x ≠ q r := fun h => outside_X r hr
      ((G.boundary_reachable_membership hBA hClear (ConnectedComponent.exact h)).mp hxW)
    have hxs : q x ≠ q s := fun h => outside_Y s hs
      ((G.boundary_reachable_membership hBA hClear (ConnectedComponent.exact h)).mp hxW)
    obtain ⟨Z,hQ⟩ := G.series_quotient_is_circuit bad.bridgelessOn e eA
    have hActive (v : V) (hv : 0 < G.subgraphDegree A v) : q v ∈ Z :=
      G.quotient_cover_active hA.symm hQ bad.connected_active eF
        (G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end eA false)) v
        (G.mem_wateringVertices.mpr (by rwa [G.supportDegree_eq_subgraphDegree]))
    let k₀ : ↥Z := ⟨q r,hActive r (by
      have hh := G.subgraphDegree_mono hCA r
      rw [hC.degree _ hr] at hh
      omega)⟩
    let k₁ : ↥Z := ⟨q s,hActive s (by
      have hh := G.subgraphDegree_mono hDA s
      rw [hD.degree _ hs] at hh
      omega)⟩
    let k₂ : ↥Z := ⟨q x,hActive x (by rw [hx3]; decide)⟩
    have h₂₀ : k₂ ≠ k₀ := fun h => hxr (congrArg Subtype.val h)
    have h₂₁ : k₂ ≠ k₁ := fun h => hxs (congrArg Subtype.val h)
    have hS₂ := G.nontrivial_fibre_of_cubic hA.symm hDis hQ (fun _ h => bad.loopless h) k₂.property hx3
    have hFib := bad.series_fibre_balanced_or_circuit G e hF hQ k₂ k₀ h₂₀ hS₂ hS₀
    have hUn₀ : ¬ G.BalancedOn (G.edgesInside B (G.supportFibre B k₀)) := by
      rintro ⟨sw,hSw,hS⟩
      exact hCUn ⟨sw,hSw,fun g hg => hS g (hCI hg)⟩
    have hC₀ := (hFib k₀).resolve_left hUn₀
    have h₁₀ : k₁ ≠ k₀ := by
      intro heq
      have hh := (hC.eq_of_subset_circuit G hC₀ hCI).2
      exact Finset.disjoint_left.mp hXY (hh.symm ▸ (heq ▸ hYS hs)) hs
    have hSel (k : ↥Z) : ∃ U : G.QuotientRoute B F k,
        (k = k₁ ∨ k = k₂) → QuotientRoute.Contributes G U A := by
      by_cases hk : k = k₁ ∨ k = k₂
      · have hSize : 2 ≤ (G.supportFibre B k).card := by rcases hk with rfl | rfl; exact hS₁; exact hS₂
        obtain ⟨U,hU⟩ := G.exists_contributing_series_route bad.shrubbery bad.bridgelessOn
          (fun _ h => bad.loopless h) e hF k (hQ.degree _ k.property) hSize (hFib k)
        exact ⟨U,fun _ => hU⟩
      · obtain ⟨U⟩ := G.exists_quotientRoute B F k (hQ.degree _ k.property)
        exact ⟨U,fun h => (hk h).elim⟩
    choose R hR using hSel
    have hFlex (q' : ZMod 2) : ∃ U : G.QuotientRoute B F k₀,
        G.negativeParityOn U.walk.edges.toFinset = q' :=
      (R k₀).exists_other_parity G hC₀ hUn₀
        ((R k₀).distinct_port_vertices G hDis hBA hFA bad.shrubbery.subcubic hS₀
          (G.bridgelessOn_sdiff_seriesClass bad.bridgelessOn e)) q'
    exact bad.contradiction_of_series_routes G R hA hDis hQ hActive hFib h₁₀ h₂₀ h₂₁.symm hFlex
      (hR _ (Or.inl rfl)) (hR _ (Or.inr rfl))

/-- Claims 6 and 7 together: the minimal bad target requires positive
parity, and the graph contains an unbalanced theta. -/
theorem MinimalBadWatering.claims_six_and_seven {A : Finset E} {t : Option (ZMod 2)}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A t) :
    G.UnbalancedThetaOn A ∧ t = some 0 :=
  bad.claim_seven G (by rintro ⟨e,he,hEnds,_⟩; exact bad.loopless he hEnds)
    (bad.claim_six G) (active_inside (G := G) (A := A))
    (le_trans (by decide) bad.three_le_active_card) bad.active_twoConnected
    (fun _ hv => bad.active_min_degree_two hv)

end Flow8.SignedGraph
