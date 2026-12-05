import Flow8.DevosSeed.ClaimEightCore
import Flow8.DevosSeed.WateringClaimOne

/-! The two ports of the single-negative core and the two degree-two marks
used for the Watkins--Mesner obstruction in Claim 8. -/

namespace Flow8.SignedGraph

open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem SingleNegativeCore.two_distinct_ports {A : Finset E} {e : E} {W X : Finset V}
    (h : G.SingleNegativeCore A e W X) (hA : G.ShrubberyOn A) :
    let F := G.seriesClass A e
    let B := A \ F
    ∃ x₀ ∈ X, ∃ x₁ ∈ X, x₀ ≠ x₁ ∧
      (∀ v ∈ X, G.subgraphDegree F v = if v = x₀ ∨ v = x₁ then 1 else 0) ∧
      (∀ v, v = x₀ ∨ v = x₁ → G.subgraphDegree B v = 2 ∧ G.subgraphDegree A v = 3) ∧
      ∃ y₀ ∈ X, ∃ y₁ ∈ X, y₀ ≠ y₁ ∧
        G.subgraphDegree A y₀ = 2 ∧ G.subgraphDegree A y₁ = 2 := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  change ∃ x₀ ∈ X, ∃ x₁ ∈ X, x₀ ≠ x₁ ∧
      (∀ v ∈ X, G.subgraphDegree F v = if v = x₀ ∨ v = x₁ then 1 else 0) ∧
      (∀ v, v = x₀ ∨ v = x₁ → G.subgraphDegree B v = 2 ∧ G.subgraphDegree A v = 3) ∧
      ∃ y₀ ∈ X, ∃ y₁ ∈ X, y₀ ≠ y₁ ∧
        G.subgraphDegree A y₀ = 2 ∧ G.subgraphDegree A y₁ = 2
  have hFA : F ⊆ A := fun f hf => (G.mem_seriesClass.mp hf).1
  have hU : B ∪ F = A := Finset.sdiff_union_of_subset hFA
  have hdis : Disjoint B F := Finset.disjoint_left.mpr (fun _ hg hh => (Finset.mem_sdiff.mp hg).2 hh)
  have hDeg (v : V) : G.subgraphDegree B v + G.subgraphDegree F v = G.subgraphDegree A v := by
    rw [← G.subgraphDegree_union hdis,hU]
  have hMin (v : V) (hv : v ∈ X) : 2 ≤ G.subgraphDegree B v :=
    G.two_le_subgraphDegree_of_connected_bridgeless h.bridgeless h.connected h.nontrivial hv
  have hF (v : V) (hv : v ∈ X) : G.subgraphDegree F v = 0 ∨ G.subgraphDegree F v = 1 := by
    have := hMin v hv
    have := hDeg v
    have := hA.subcubic v
    omega
  let D := X.filter (fun v => G.subgraphDegree F v = 1)
  have hCount : D.card = 2 := by
    rw [Finset.card_filter,← h.two_ports]
    apply Finset.sum_congr rfl
    intro v hv
    rcases hF v hv with hh | hh <;> simp [hh,F]
  obtain ⟨x₀,x₁,hx,hD⟩ := Finset.card_eq_two.mp hCount
  have hPorts (v : V) : v ∈ D ↔ v = x₀ ∨ v = x₁ := by rw [hD]; simp
  have hX₀ : x₀ ∈ X := (Finset.mem_filter.mp ((hPorts _).mpr (Or.inl rfl))).1
  have hX₁ : x₁ ∈ X := (Finset.mem_filter.mp ((hPorts _).mpr (Or.inr rfl))).1
  have hDegF (v : V) (hv : v ∈ X) :
      G.subgraphDegree F v = if v = x₀ ∨ v = x₁ then 1 else 0 := by
    by_cases hT : v = x₀ ∨ v = x₁
    · simpa [hT] using (Finset.mem_filter.mp ((hPorts _).mpr hT)).2
    · rcases hF v hv with h0 | h1
      · simpa [hT] using h0
      · exact (hT ((hPorts _).mp (Finset.mem_filter.mpr ⟨hv,h1⟩))).elim
  have hTerm (v : V) (hv : v = x₀ ∨ v = x₁) :
      G.subgraphDegree B v = 2 ∧ G.subgraphDegree A v = 3 := by
    have hvX : v ∈ X := (Finset.mem_filter.mp ((hPorts _).mpr hv)).1
    have hd := hDegF v hvX
    simp only [hv,if_true] at hd
    have := hMin v hvX
    have := hDeg v
    have := hA.subcubic v
    omega
  have hS3 := G.balanced_shrubbery_degreeTwo_count B X (hA.mono G Finset.sdiff_subset)
    h.inside h.connected h.nontrivial hMin (G.balancedOn_of_all_positive h.positive)
  let Z := X.filter (fun v => G.subgraphDegree B v = 2)
  have hZ : 4 ≤ Z.card := hS3
  have hZD : D ⊆ Z := fun v hv => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hv).1,(hTerm v ((hPorts _).mp hv)).1⟩
  have hDiff := Finset.card_sdiff_of_subset hZD
  have hTwo : 2 ≤ (Z \ D).card := by omega
  obtain ⟨y₀,hy₀,y₁,hy₁,hy⟩ := Finset.one_lt_card.mp hTwo
  have mark (y : V) (hm : y ∈ Z \ D) : y ∈ X ∧ G.subgraphDegree A y = 2 := by
    obtain ⟨hY,hNot⟩ := Finset.mem_sdiff.mp hm
    obtain ⟨hyX,hyB⟩ := Finset.mem_filter.mp hY
    have hEq := hDegF y hyX
    rw [if_neg (fun q => hNot ((hPorts y).mpr q))] at hEq
    exact ⟨hyX,by simpa only [hEq,hyB,add_zero] using (hDeg y).symm⟩
  exact ⟨x₀,hX₀,x₁,hX₁,hx,hDegF,hTerm,y₀,(mark y₀ hy₀).1,y₁,(mark y₁ hy₁).1,hy,
    (mark y₀ hy₀).2,(mark y₁ hy₁).2⟩

/-- No circuit in the positive core can contain a series port and two
distinct ambient degree-two vertices. This is (i) in Claim 8. -/
theorem MinimalBadWatering.no_core_circuit_through_port_and_two_degreeTwo
    {special : Finset E → Prop} {A : Finset E} {e : E} {W X Y : Finset V} {C : Finset E}
    (h : G.MinimalBadWatering special A (some 0))
    (hCore : G.SingleNegativeCore A e W X)
    (hPos : ∀ f ∈ A, f ≠ e → ¬ G.negative f)
    (hC : C ⊆ A \ G.seriesClass A e) (hCir : G.CircuitOn C Y)
    {x y₀ y₁ : V} (hx : x ∈ Y) (hPort : G.subgraphDegree (G.seriesClass A e) x = 1)
    (hy₀ : y₀ ∈ Y) (hy₁ : y₁ ∈ Y) (hy : y₀ ≠ y₁)
    (hy₀D : G.subgraphDegree A y₀ = 2) (hy₁D : G.subgraphDegree A y₁ = 2) : False := by
  classical
  have hCpos : ∀ f ∈ C, ¬ G.negative f := fun f hf => hCore.positive f (hC hf)
  obtain ⟨s,hs,hComp⟩ := G.balancedOn_of_all_positive hCpos
  have hSize : 2 ≤ (Y.filter (fun v => G.subgraphDegree A v = 2)).card :=
    Finset.one_lt_card.mpr
      ⟨y₀,Finset.mem_filter.mpr ⟨hy₀,hy₀D⟩,y₁,Finset.mem_filter.mpr ⟨hy₁,hy₁D⟩,hy⟩
  have hRem : G.RemovableCircuitOn A C Y :=
    ⟨hC.trans Finset.sdiff_subset,hCir,Or.inr ⟨s,hs,hComp,Nat.le_add_left_of_le hSize⟩⟩
  have hPosDeg : 0 < G.supportDegree (G.seriesClass A e) x := by
    rw [G.supportDegree_eq_subgraphDegree,hPort]
    decide
  obtain ⟨f,hf,b,hbx⟩ := G.exists_incident_of_supportDegree_pos hPosDeg
  have hOut := G.balanced_outside_of_hit_single_negative_series hPos hf Y b (hbx.symm ▸ hx)
  have hParity : G.negativeParityOn C = 0 := by
    have hNone : C.filter G.negative = ∅ := Finset.filter_eq_empty_iff.mpr hCpos
    simp [negativeParityOn,hNone]
  exact h.no_removable_of_balanced_outside hOut hParity hRem

end Flow8.SignedGraph
