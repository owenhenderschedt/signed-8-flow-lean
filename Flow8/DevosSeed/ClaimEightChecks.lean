import Flow8.DevosSeed.ClaimEightChart

/-! The core and original support have the same induced edges in a
box meeting at most one terminal. Their boundary counts differ
by its omitted series incidence. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem sum_series_degree_eq_terminal_count {A : Finset E} {e : E} {X Z : Finset V}
    {x₀ x₁ : V} (hx : x₀ ≠ x₁) (hZX : Z ⊆ X)
    (hPort : ∀ v ∈ X, G.subgraphDegree (G.seriesClass A e) v = if v = x₀ ∨ v = x₁ then 1 else 0) :
    ∑ v ∈ Z, G.subgraphDegree (G.seriesClass A e) v =
      (if x₀ ∈ Z then 1 else 0) + (if x₁ ∈ Z then 1 else 0) := by
  classical
  calc
    _ = ∑ v ∈ Z, ((if v = x₀ then 1 else 0) + (if v = x₁ then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [hPort v (hZX hv)]
      by_cases h₀ : v = x₀ <;> by_cases h₁ : v = x₁ <;> simp [h₀,h₁,hx,hx.symm]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq']

theorem core_shore_count {A : Finset E} {e : E} {X Z : Finset V}
    {x₀ x₁ : V} (hx : x₀ ≠ x₁) (hZX : Z ⊆ X)
    (hPort : ∀ v ∈ X, G.subgraphDegree (G.seriesClass A e) v = if v = x₀ ∨ v = x₁ then 1 else 0)
    (hNotBoth : ¬ (x₀ ∈ Z ∧ x₁ ∈ Z)) :
    let F := G.seriesClass A e
    let B := A \ F
    G.edgesInside A Z = G.edgesInside B Z ∧
      (G.boundaryOn A Z).card = (G.boundaryOn B Z).card + (if x₀ ∈ Z then 1 else 0) +
        (if x₁ ∈ Z then 1 else 0) := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  change G.edgesInside A Z = G.edgesInside B Z ∧ _
  have hFA : F ⊆ A := fun f hf => (G.mem_seriesClass.mp hf).1
  have hU : B ∪ F = A := Finset.sdiff_union_of_subset hFA
  have hD := G.sum_subgraphDegree_eq_inside_boundary F Z
  have hT := G.sum_series_degree_eq_terminal_count hx hZX hPort
  change ∑ v ∈ Z, G.subgraphDegree F v = _ at hT
  rw [hT] at hD
  have hPortLe : (if x₀ ∈ Z then (1 : ℕ) else 0) + (if x₁ ∈ Z then 1 else 0) ≤ 1 := by
    by_cases h₀ : x₀ ∈ Z
    · have h₁ : x₁ ∉ Z := fun h => hNotBoth ⟨h₀,h⟩
      simp [h₀,h₁]
    · by_cases h₁ : x₁ ∈ Z <;> simp [h₀,h₁]
  have hi : (G.edgesInside F Z).card = 0 := by omega
  have hI : G.edgesInside F Z = ∅ := Finset.card_eq_zero.mp hi
  constructor
  · ext f
    simp only [G.mem_edgesInside]
    constructor
    · rintro ⟨hf,hf₀,hf₁⟩
      refine ⟨Finset.mem_sdiff.mpr ⟨hf,?_⟩,hf₀,hf₁⟩
      intro hfF
      have hf' := G.mem_edgesInside.mpr ⟨hfF,hf₀,hf₁⟩
      rw [hI] at hf'
      exact Finset.notMem_empty _ hf'
    · exact fun ⟨hf,hf₀,hf₁⟩ => ⟨(Finset.mem_sdiff.mp hf).1,hf₀,hf₁⟩
  · change (G.boundaryOn A Z).card = (G.boundaryOn B Z).card + (if x₀ ∈ Z then 1 else 0) +
      (if x₁ ∈ Z then 1 else 0)
    have hU' : G.boundaryOn A Z = G.boundaryOn B Z ∪ G.boundaryOn F Z := by
      ext f
      have hF : f ∈ A ↔ f ∈ B ∨ f ∈ F := by rw [← hU,Finset.mem_union]
      simp only [G.mem_boundaryOn,Finset.mem_union,hF]
      tauto
    have hdis : Disjoint (G.boundaryOn B Z) (G.boundaryOn F Z) := Finset.disjoint_left.mpr
      (fun f hfB hfF => (Finset.mem_sdiff.mp (G.mem_boundaryOn.mp hfB).1).2 (G.mem_boundaryOn.mp hfF).1)
    rw [hU',Finset.card_union_of_disjoint hdis]
    omega

/-- When one series incidence exits a shore, deleting every other cut
incidence by a circuit kills all unbalanced circuits outside. -/
theorem balanced_outside_of_cut_hit_series_core {A C : Finset E} {e : E} {Y Z : Finset V}
    (hPos : ∀ f ∈ A, f ≠ e → ¬ G.negative f)
    (hC : G.CircuitOn C Y)
    (hHit : G.boundaryOn (A \ G.seriesClass A e) Z ⊆ C)
    (hOne : ∑ v ∈ Z, G.subgraphDegree (G.seriesClass A e) v = 1) :
    G.BalancedOn (G.outsideSupport A Y) := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  have hF1 : (G.boundaryOn F Z).card = 1 := by
    have hSum := G.sum_subgraphDegree_eq_inside_boundary F Z
    change ∑ v ∈ Z, G.subgraphDegree F v = 1 at hOne
    omega
  by_contra hn
  obtain ⟨D,W,hDO,hD,hUn⟩ := G.exists_unbalanced_circuitOn _ hn
  have hDA : D ⊆ A := hDO.trans (G.outsideSupport_subset _ _)
  have heD : e ∈ D := by
    by_contra hn
    exact hUn (G.balancedOn_of_all_positive (fun f hf => hPos f (hDA hf) (fun h => hn (h ▸ hf))))
  have hFD : F ⊆ D := fun f hf =>
    ((G.mem_seriesClass.mp hf).2 D hDA (hD.even_degrees G)).mp heD
  have hEq : G.boundaryOn D Z = G.boundaryOn F Z := by
    apply Finset.Subset.antisymm _ (G.boundaryOn_mono hFD Z)
    intro f hf
    obtain ⟨hfD,hCross⟩ := G.mem_boundaryOn.mp hf
    refine G.mem_boundaryOn.mpr ⟨?_,hCross⟩
    by_contra hfF
    have hfB : f ∈ B := Finset.mem_sdiff.mpr ⟨hDA hfD,hfF⟩
    have hfC := hHit (G.mem_boundaryOn.mpr ⟨hfB,hCross⟩)
    exact (Finset.mem_filter.mp (hDO hfD)).2.1 (G.mem_edgesInside.mp (hC.inside hfC)).2.1
  have hEven := G.even_boundaryOn_of_even_support D Z (hD.even_degrees G)
  rw [hEq,hF1] at hEven
  exact (by decide : ¬ Even (1 : ℕ)) hEven

theorem MinimalBadWatering.no_positive_circuit_two_degreeTwo_of_balanced_outside
    {special : Finset E → Prop} {A C : Finset E} {Y : Finset V}
    (h : G.MinimalBadWatering special A (some 0)) (hCA : C ⊆ A)
    (hC : G.CircuitOn C Y) (hPos : ∀ f ∈ C, ¬ G.negative f)
    (hOut : G.BalancedOn (G.outsideSupport A Y))
    {u v : V} (hu : u ∈ Y) (hv : v ∈ Y) (hne : u ≠ v)
    (huD : G.subgraphDegree A u = 2) (hvD : G.subgraphDegree A v = 2) : False := by
  classical
  have hSize : 2 ≤ (Y.filter (fun v => G.subgraphDegree A v = 2)).card :=
    Finset.one_lt_card.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,huD⟩,v,Finset.mem_filter.mpr ⟨hv,hvD⟩,hne⟩
  obtain ⟨s,hs,hComp⟩ := G.balancedOn_of_all_positive hPos
  have hRem : G.RemovableCircuitOn A C Y :=
    ⟨hCA,hC,Or.inr ⟨s,hs,hComp,Nat.le_add_left_of_le hSize⟩⟩
  have hNone : C.filter G.negative = ∅ := Finset.filter_eq_empty_iff.mpr hPos
  have hParity : G.negativeParityOn C = 0 := by simp [negativeParityOn,hNone]
  exact h.no_removable_of_balanced_outside hOut hParity hRem

end Flow8.SignedGraph
