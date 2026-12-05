import Flow8.DevosSeed.ClaimSixContributions
import Flow8.DevosSeed.ClaimFiveArcs

/-! Final expansion for Claim 6. Two distinct fibres supply the free
items of a balanced removable circuit. A third fibre fixes the circuit's
sign. What remains lies in the original fibres and is balanced. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {A B F : Finset E} {X : Finset (G.supportComponent B)}

theorem balanced_outside_of_quotient_routes
    (R : ∀ k : ↥X, G.QuotientRoute B F k)
    (hA : B ∪ F = A)
    (hQ : (G.supportQuotient B F).CircuitOn Finset.univ X)
    (hActive : ∀ v, 0 < G.subgraphDegree A v → G.supportComponentOf B v ∈ X)
    (hFib : ∀ k : ↥X,
      G.BalancedOn (G.edgesInside B (G.supportFibre B k)) ∨
      G.CircuitOn (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k)) :
    G.BalancedOn (G.outsideSupport A (G.routeCarrier R)) := by
  classical
  by_contra hNo
  let W := G.routeCarrier R
  obtain ⟨C,Y,hCOut,hC,hUn⟩ := G.exists_unbalanced_circuitOn (G.outsideSupport A W) hNo
  have hCA := hCOut.trans (G.outsideSupport_subset A W)
  have hDis := Finset.disjoint_left.mp (hC.disjoint_of_subset_outsideSupport G hCOut)
  have hPort (e : E) (he : e ∈ F) : G.vertex e false ∈ W := by
    let f : ↥F := ⟨e,he⟩
    let Q := G.supportQuotient B F
    have hV := (Q.mem_edgesInside.mp (hQ.inside (Finset.mem_univ f))).2.1
    let k : ↥X := ⟨G.supportComponentOf B (G.vertex e false),hV⟩
    exact G.mem_routeCarrier.mpr
      ⟨k,(R k).port_mem_vertices (d := (e,false)) (G.mem_quotientPorts.mpr ⟨he,rfl⟩)⟩
  have hCB : C ⊆ B := by
    intro e he
    have hEF : e ∈ B ∪ F := hA.symm ▸ hCA he
    rcases Finset.mem_union.mp hEF with h | h
    · exact h
    · exact ((Finset.mem_filter.mp (hCOut he)).2.1 (hPort e h)).elim
  obtain ⟨v,hv⟩ := hC.nonempty
  have hPos : 0 < G.subgraphDegree A v := by
    have h := G.subgraphDegree_mono hCA v
    rw [hC.degree v hv] at h
    omega
  let k : ↥X := ⟨G.supportComponentOf B v,hActive v hPos⟩
  let S := G.supportFibre B k
  have hYS : Y ⊆ S := by
    intro u hu
    have hCBR := (G.reachable_of_connectedOn hC.connected hu hv).mono'
      (G.underlyingOn_mono_finite hCB)
    exact G.mem_supportFibre.mpr (ConnectedComponent.sound hCBR)
  have hCS : C ⊆ G.edgesInside B S := fun e he => by
    have hEY := (G.mem_edgesInside.mp (hC.inside he)).2
    exact G.mem_edgesInside.mpr ⟨hCB he,hYS hEY.1,hYS hEY.2⟩
  rcases hFib k with hb | hh
  · exact hUn (G.balancedOn_mono hCS hb)
  · have hYEq := (hC.eq_of_subset_circuit G hh hCS).2
    let z := G.atVertex (R k).p₀
    have hzW : z ∈ W := G.mem_routeCarrier.mpr ⟨k,(R k).walk.start_mem_vertices⟩
    have hzS : z ∈ S := G.mem_supportFibre.mpr
      ((R k).confined _ (R k).walk.start_mem_vertices)
    exact hDis hzW (hYEq.symm ▸ hzS)

theorem removable_of_two_quotient_route_contributions
    (R : ∀ k : ↥X, G.QuotientRoute B F k)
    (hA : B ∪ F = A) (hD : Disjoint B F)
    (hQ : (G.supportQuotient B F).CircuitOn Finset.univ X)
    {k₁ k₂ : ↥X} (hNe : k₁ ≠ k₂)
    (h₁ : QuotientRoute.Contributes G (R k₁) A)
    (h₂ : QuotientRoute.Contributes G (R k₂) A) :
    G.RemovableCircuitOn A (G.routeEdges R ∪ F) (G.routeCarrier R) := by
  classical
  let C := G.routeEdges R ∪ F
  let W := G.routeCarrier R
  have hCA : C ⊆ A := by
    rw [← hA]
    exact Finset.union_subset_union (G.routeEdges_subset R) (Finset.Subset.refl _)
  refine ⟨hCA,G.circuitOn_of_routes R hQ hD,?_⟩
  by_cases hb : G.BalancedOn C
  · obtain ⟨s,hs,hS⟩ := hb
    refine Or.inr ⟨s,hs,hS,?_⟩
    change 2 ≤ (G.incompatibleInside A W s).card +
      (W.filter fun v => G.subgraphDegree A v = 2).card
    have hFree (k : ↥X) (hK : QuotientRoute.Contributes G (R k) A) :
        (∃ v ∈ W.filter (fun v => G.subgraphDegree A v = 2), G.supportComponentOf B v = k) ∨
        (∃ e ∈ G.incompatibleInside A W s, G.supportComponentOf B (G.vertex e false) = k) := by
      apply (R k).contributes_free_item G hK
      · exact fun v hv => G.mem_routeCarrier.mpr ⟨k,hv⟩
      · exact fun e he => hS e (Finset.mem_union_left F (G.mem_routeEdges.mpr ⟨k,he⟩))
      · exact hs
    have different {u v : V} (hu : G.supportComponentOf B u = k₁)
        (hv : G.supportComponentOf B v = k₂) : u ≠ v := by
      intro h
      exact hNe (Subtype.ext (hu.symm.trans (h ▸ hv)))
    rcases hFree k₁ h₁ with ⟨u,hu,hu'⟩ | ⟨e,he,he'⟩ <;>
      rcases hFree k₂ h₂ with ⟨v,hv,hv'⟩ | ⟨f,hf,hf'⟩
    · have hCard := Finset.one_lt_card.mpr ⟨u,hu,v,hv,different hu' hv'⟩
      omega
    · have hU := Finset.card_pos.mpr ⟨u,hu⟩
      have hF := Finset.card_pos.mpr ⟨f,hf⟩
      omega
    · have hE := Finset.card_pos.mpr ⟨e,he⟩
      have hV := Finset.card_pos.mpr ⟨v,hv⟩
      omega
    · have hEF : e ≠ f := fun h => different he' hf' (congrArg (fun e => G.vertex e false) h)
      have hCard := Finset.one_lt_card.mpr ⟨e,he,f,hf,hEF⟩
      omega
  · exact Or.inl hb

/-- The final contradiction used by Claim 6 once its three distinct
fibres, their contributions, and its cyclic quotient have been found. -/
theorem MinimalBadWatering.contradiction_of_series_routes
    {p : ZMod 2} (h : G.MinimalBadWatering G.WateringWitnessOn A (some p))
    (R : ∀ k : ↥X, G.QuotientRoute B F k)
    (hA : B ∪ F = A) (hD : Disjoint B F)
    (hQ : (G.supportQuotient B F).CircuitOn Finset.univ X)
    (hActive : ∀ v, 0 < G.subgraphDegree A v → G.supportComponentOf B v ∈ X)
    (hFib : ∀ k : ↥X,
      G.BalancedOn (G.edgesInside B (G.supportFibre B k)) ∨
      G.CircuitOn (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k))
    {k₀ k₁ k₂ : ↥X} (h₁₀ : k₁ ≠ k₀) (h₂₀ : k₂ ≠ k₀) (h₁₂ : k₁ ≠ k₂)
    (hFlexible : ∀ q : ZMod 2, ∃ S : G.QuotientRoute B F k₀,
      G.negativeParityOn S.walk.edges.toFinset = q)
    (h₁ : QuotientRoute.Contributes G (R k₁) A)
    (h₂ : QuotientRoute.Contributes G (R k₂) A) : False := by
  obtain ⟨T,hRest,hParity⟩ := G.exists_parity_adjusted_routes R hD k₀ hFlexible p
  have h₁' : QuotientRoute.Contributes G (T k₁) A := (hRest _ h₁₀).symm ▸ h₁
  have h₂' : QuotientRoute.Contributes G (T k₂) A := (hRest _ h₂₀).symm ▸ h₂
  have hRem := G.removable_of_two_quotient_route_contributions T hA hD hQ h₁₂ h₁' h₂'
  have hBal := G.balanced_outside_of_quotient_routes T hA hQ hActive hFib
  exact h.no_removable_of_balanced_outside hBal hParity hRem

end Flow8.SignedGraph
