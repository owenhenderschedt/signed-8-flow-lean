import Flow8.DevosSeed.WateringMinimalTheta
import Flow8.DevosSeed.StructureBalance
import Flow8.DevosSeed.StructureRemovable

/-! Claim 7 of DeVos et al., Lemma 6.13. Once the preceding structural
exclusion of disjoint unbalanced circuits is supplied, the only possible
minimal bad target is positive parity in the presence of an unbalanced
theta. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Pick an actual edge incidence at any vertex of a concrete circuit.
In particular this assertion includes a one-vertex circuit. -/
theorem CircuitOn.incident_at {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) {v : V} (hv : v ∈ X) :
    ∃ e ∈ C, ∃ b, G.vertex e b = v := by
  have hPos : 0 < G.subgraphDegree C v := by rw [hC.degree v hv]; decide
  obtain ⟨⟨e,b⟩, he⟩ := Finset.card_pos.mp hPos
  have h := Finset.mem_filter.mp he
  exact ⟨e, (Finset.mem_product.mp h.1).1, b, h.2⟩

theorem CircuitOn.even_degrees {C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (v : V) : Even (G.subgraphDegree C v) := by
  by_cases hv : v ∈ X
  · rw [hC.degree v hv]
    exact ⟨1, rfl⟩
  · have hZero : G.subgraphDegree C v = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      rintro ⟨e,b⟩ he hEq
      have he₀ := (Finset.mem_product.mp he).1
      have hi := G.mem_edgesInside.mp (hC.inside he₀)
      change G.vertex e b = v at hEq
      cases b
      · exact hv (hEq ▸ hi.2.1)
      · exact hv (hEq ▸ hi.2.2)
    rw [hZero]
    exact ⟨0, rfl⟩

theorem OddCircuitOn.unbalanced {C : Finset E} {X : Finset V}
    (hC : G.OddCircuitOn C X) : ¬ G.BalancedOn C :=
  G.unbalanced_of_even_support_odd_neg C (hC.1.even_degrees G) hC.2

theorem OddCircuitOn.negativeParity_one {C : Finset E} {X : Finset V}
    (hC : G.OddCircuitOn C X) : G.negativeParityOn C = 1 := by
  classical
  exact hC.2.natCast_zmod_two

/-- Two unbalanced circuits in an ambient support are not vertex-disjoint. -/
def NoDisjointUnbalancedCircuitsOn (A : Finset E) : Prop :=
  ∀ C X D Y, C ⊆ A → D ⊆ A → G.CircuitOn C X → G.CircuitOn D Y →
    ¬ G.BalancedOn C → ¬ G.BalancedOn D → Disjoint X Y → False

/-- A circuit lying wholly outside a vertex set has no vertex in that set. -/
theorem CircuitOn.disjoint_of_subset_outsideSupport {A D : Finset E} {X Y : Finset V}
    (hD : G.CircuitOn D Y) (hSub : D ⊆ G.outsideSupport A X) : Disjoint X Y := by
  apply Finset.disjoint_left.mpr
  intro v hvX hvY
  obtain ⟨e, he, b, hEq⟩ := hD.incident_at G hvY
  have hOut := (Finset.mem_filter.mp (hSub he)).2
  cases b
  · exact hOut.1 (hEq.symm ▸ hvX)
  · exact hOut.2 (hEq.symm ▸ hvX)

theorem NoDisjointUnbalancedCircuitsOn.balanced_outside {A C : Finset E} {X : Finset V}
    (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hCA : C ⊆ A) (hC : G.CircuitOn C X) (hUn : ¬ G.BalancedOn C) :
    G.BalancedOn (G.outsideSupport A X) := by
  by_contra hn
  let B := G.outsideSupport A X
  obtain ⟨D, Y, hDB, hD, hY⟩ := G.exists_unbalanced_circuitOn B hn
  exact hNo C X D Y hCA (hDB.trans (G.outsideSupport_subset A X)) hC hD hUn hY
    (hD.disjoint_of_subset_outsideSupport G hDB)

/-- Claim 7, phrased so that Claim 6 is consumed only through its stated
structural conclusion. -/
theorem MinimalBadWatering.claim_seven_of_exists_balanced_removable
    {A : Finset E} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hLoop : ¬ G.NegativeLoopOn A)
    (hNoDisj : G.NoDisjointUnbalancedCircuitsOn A)
    (hBalRem : G.BalancedOn A → ∃ C X, G.RemovableCircuitOn A C X) :
    G.UnbalancedThetaOn A ∧ t = some 0 := by
  have hTheta : G.UnbalancedThetaOn A := by
    by_contra hNoTheta
    have hSome : ∃ C X, G.RemovableCircuitOn A C X := by
      by_cases hBal : G.BalancedOn A
      · exact hBalRem hBal
      · obtain ⟨C, X, hCA, hC, hn⟩ := G.exists_unbalanced_circuitOn A hBal
        exact ⟨C, X, hCA, hC, Or.inl hn⟩
    obtain ⟨C, X, hC⟩ := hSome
    exact h.no_removable_of_no_theta_of_no_negativeLoop hNoTheta hLoop hC
  have hUn : ¬ G.BalancedOn A := by
    obtain ⟨C, _, hCA, _, hn, _⟩ := hTheta
    exact fun hA => hn (G.balancedOn_mono hCA hA)
  obtain ⟨C, hCA, X, hC⟩ := G.exists_oddCircuit_of_unbalanced A h.shrubbery.subcubic hUn
  have hn := hC.unbalanced G
  have hRem : G.RemovableCircuitOn A C X := ⟨hCA, hC.1, Or.inl hn⟩
  have hOut := hNoDisj.balanced_outside G hCA hC.1 hn
  refine ⟨hTheta, ?_⟩
  cases t with
  | none => exact (h.no_removable_of_none hRem).elim
  | some p =>
    congr 1
    by_contra hP
    have hp := two_eq_one_of_ne_zero _ hP
    exact h.no_removable_of_balanced_outside hOut
      ((hC.negativeParity_one G).trans hp.symm) hRem

/-- Structural version of Claim 7. The balanced-case removable circuit is
obtained from the shrubbery inequality and 2-connectivity. -/
theorem MinimalBadWatering.claim_seven
    {A : Finset E} {t : Option (ZMod 2)} {U : Finset V}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hLoop : ¬ G.NegativeLoopOn A)
    (hNoDisj : G.NoDisjointUnbalancedCircuitsOn A)
    (hInside : A ⊆ G.edgesInside A U) (hSize : 2 ≤ U.card)
    (hTwo : Flow8.DevosSeed.Linkage.TwoConnected
      ((G.underlyingOn (↑A : Set E)).induce (↑U : Set V)))
    (hMin : ∀ v ∈ U, 2 ≤ G.subgraphDegree A v) :
    G.UnbalancedThetaOn A ∧ t = some 0 := by
  apply h.claim_seven_of_exists_balanced_removable G hLoop hNoDisj
  intro hb
  obtain ⟨C, X, _, hr⟩ :=
    G.exists_removable_of_balanced_twoConnected A U h.shrubbery hInside hSize hTwo hMin hb
  exact ⟨C, X, hr⟩

end Flow8.SignedGraph
