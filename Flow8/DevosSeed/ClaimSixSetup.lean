import Flow8.DevosSeed.ClaimSixCut
import Flow8.DevosSeed.ClaimSixContributions

/-! Claim 6 setup: both original unbalanced circuits stay inside fibres,
and the ambient cubic vertex is in a third, nontrivial fibre. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

lemma boundary_reachable_membership {A B : Finset E} {T : Finset V} {u v : V}
    (hBA : B ⊆ A) (hClear : Disjoint B (G.boundaryOn A T))
    (h : (G.underlyingOn (↑B : Set E)).Reachable u v) : u ∈ T ↔ v ∈ T := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Iff.rfl
  | cons h _ ih =>
    apply Iff.trans _ ih
    obtain ⟨_,e,he,b,h₀,h₁⟩ := h
    rw [← h₀,← h₁]
    have hh : (G.vertex e false ∈ T) = (G.vertex e true ∈ T) := by
      by_contra hn
      exact Finset.disjoint_left.mp hClear he (G.mem_boundaryOn.mpr ⟨hBA he,hn⟩)
    cases b
    · exact Iff.of_eq hh
    · exact Iff.of_eq hh.symm

lemma quotient_cover_active {A B F : Finset E} {W : Finset V} {X : Finset (G.supportComponent B)}
    (hA : A = B ∪ F) (hQ : (G.supportQuotient B F).CircuitOn Finset.univ X)
    (hConn : G.ConnectedOn A W) {e : E} (he : e ∈ F) (heW : G.vertex e false ∈ W) :
    ∀ v ∈ W, G.supportComponentOf B v ∈ X := by
  classical
  let Q := G.supportQuotient B F
  have hEnds (f : E) (hf : f ∈ F) (b : Bool) : G.supportComponentOf B (G.vertex f b) ∈ X := by
    have h := (Q.mem_edgesInside.mp (hQ.inside (Finset.mem_univ (⟨f,hf⟩ : ↥F)))).2
    cases b
    · exact h.1
    · exact h.2
  intro v hv
  obtain ⟨p⟩ := G.reachable_of_connectedOn hConn heW hv
  have follow {u v : V} (p : (G.underlyingOn (↑A : Set E)).Walk u v)
      (hu : G.supportComponentOf B u ∈ X) : G.supportComponentOf B v ∈ X := by
    induction p with
    | nil => exact hu
    | cons hadj _ ih =>
      obtain ⟨_,f,hf,b,h₀,h₁⟩ := hadj
      apply ih
      rw [← h₁]
      rw [hA] at hf
      rcases Finset.mem_union.mp hf with hf | hf
      · rw [← G.supportComponent_edge B f hf b, h₀]
        exact hu
      · exact hEnds f hf _
  exact follow p (hEnds e he false)

/-- All vertices and edges of a concrete circuit avoiding a series class
lie in one fibre. The fibre is nontrivial in a loopless graph. -/
theorem circuit_in_supportFibre {A B C : Finset E} {Y : Finset V}
    (hCB : C ⊆ B) (hBA : B ⊆ A) (hC : G.CircuitOn C Y)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) :
    ∃ r ∈ Y, let k := G.supportComponentOf B r
      Y ⊆ G.supportFibre B k ∧ C ⊆ G.edgesInside B (G.supportFibre B k) ∧
      2 ≤ (G.supportFibre B k).card := by
  classical
  obtain ⟨r,hr⟩ := hC.nonempty
  let k := G.supportComponentOf B r
  have hYS (v : V) (hv : v ∈ Y) : v ∈ G.supportFibre B k := by
    apply G.mem_supportFibre.mpr
    exact ConnectedComponent.sound ((G.reachable_of_connectedOn hC.connected hv hr).mono'
      (G.underlyingOn_mono_finite hCB))
  have hCI (e : E) (he : e ∈ C) : e ∈ G.edgesInside B (G.supportFibre B k) := by
    have hI := (G.mem_edgesInside.mp (hC.inside he)).2
    exact G.mem_edgesInside.mpr ⟨hCB he,hYS _ hI.1,hYS _ hI.2⟩
  obtain ⟨e,he,b,_⟩ := hC.incident_at G hr
  have hIn := (G.mem_edgesInside.mp (hCI e he)).2
  exact ⟨r,hr,hYS,hCI,Finset.one_lt_card.mpr
    ⟨_,hIn.1,_,hIn.2,hLoop e (hBA (hCB he))⟩⟩

theorem nontrivial_fibre_of_cubic {A B F : Finset E} {X : Finset (G.supportComponent B)}
    (hA : A = B ∪ F) (hDis : Disjoint B F)
    (hQ : (G.supportQuotient B F).CircuitOn Finset.univ X)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    {v : V} (hv : G.supportComponentOf B v ∈ X) (hv3 : G.subgraphDegree A v = 3) :
    2 ≤ (G.supportFibre B (G.supportComponentOf B v)).card := by
  classical
  obtain ⟨R⟩ := G.exists_quotientRoute B F _ (hQ.degree _ hv)
  have hF := R.degree_ports rfl
  have hLe : G.subgraphDegree F v ≤ 2 := by
    rw [hF]
    split <;> split <;> decide
  rw [hA, G.subgraphDegree_union hDis] at hv3
  have hB : 0 < G.subgraphDegree B v := by omega
  unfold subgraphDegree at hB
  rw [Finset.product_eq_sprod] at hB
  obtain ⟨⟨f,b⟩,hd⟩ := Finset.card_pos.mp hB
  obtain ⟨hfb,hfv⟩ := Finset.mem_filter.mp hd
  have hfb := (Finset.mem_product.mp hfb).1
  change G.vertex f b = v at hfv
  have hOther : G.vertex f (!b) ∈ G.supportFibre B (G.supportComponentOf B v) := by
    apply G.mem_supportFibre.mpr
    rw [← hfv]
    exact (G.supportComponent_edge B f hfb b).symm
  have hn : v ≠ G.vertex f (!b) := by
    rw [← hfv]
    have hfA : f ∈ A := hA.symm ▸ Finset.mem_union.mpr (Or.inl hfb)
    cases b
    · exact hLoop f hfA
    · exact (hLoop f hfA).symm
  exact Finset.one_lt_card.mpr ⟨v,G.mem_supportFibre.mpr rfl,_,hOther,hn⟩

end Flow8.SignedGraph
