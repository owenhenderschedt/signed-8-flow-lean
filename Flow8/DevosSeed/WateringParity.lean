import Flow8.DevosSeed.SeedExtraction

/-! Negative support parity of an even edge selection is invariant under
vertex switching. A watering on a balanced subgraph therefore has even
negative support parity, the exact parity input in the minimal-counterexample
argument (Claim 2 of DeVos et al.). -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} (G : SignedGraph V E)

private local instance (K : SignedGraph V E) (e : E) : Decidable (K.negative e) :=
  inferInstanceAs (Decidable (K.outward e false = K.outward e true))

theorem negativeParityOn_eq_sum (A : Finset E) :
    G.negativeParityOn A = ∑ e ∈ A, (if G.negative e then 1 else 0 : ZMod 2) := by
  classical
  unfold negativeParityOn
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

variable [Fintype E] [DecidableEq V]

/-- Switching at one end of an edge flips its sign; switching at both
ends leaves its sign unchanged, even when the edge is a loop. -/
lemma negIndicator_switchBy (s : V → ℤ) (e : E) :
    (if (G.switchBy s).negative e then 1 else 0 : ZMod 2) =
      (if G.negative e then 1 else 0) +
      ((if s (G.vertex e false) = -1 then 1 else 0) +
        (if s (G.vertex e true) = -1 then 1 else 0)) := by
  by_cases h₀ : s (G.vertex e false) = -1 <;> by_cases h₁ : s (G.vertex e true) = -1 <;>
    cases ho₀ : G.outward e false <;> cases ho₁ : G.outward e true <;>
    simp [negative, switchBy, h₀, h₁, ho₀, ho₁] <;> decide

/-- Degree duality for assigning a binary label to each vertex. -/
lemma endpointLabels_sum [Fintype V] (A : Finset E) (b : V → ZMod 2) :
    (∑ e ∈ A, (b (G.vertex e false) + b (G.vertex e true))) =
      ∑ v, b v * (G.supportDegree A v : ZMod 2) := by
  classical
  simp only [supportDegree, incidenceDegree, Nat.cast_sum, Nat.cast_add, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem negativeParityOn_switchBy [Fintype V] (s : V → ℤ) (A : Finset E)
    (h : ∀ v, Even (G.subgraphDegree A v)) :
    (G.switchBy s).negativeParityOn A = G.negativeParityOn A := by
  rw [(G.switchBy s).negativeParityOn_eq_sum, G.negativeParityOn_eq_sum]
  simp only [G.negIndicator_switchBy, Finset.sum_add_distrib]
  let b (v : V) : ZMod 2 := if s v = -1 then 1 else 0
  have hz : ∑ v, b v * (G.supportDegree A v : ZMod 2) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [G.supportDegree_eq_subgraphDegree, (h v).natCast_zmod_two, mul_zero]
  have hEnd := G.endpointLabels_sum A b
  rw [Finset.sum_add_distrib, hz] at hEnd
  change (∑ e ∈ A, if G.negative e then (1 : ZMod 2) else 0) +
    ((∑ e ∈ A, b (G.vertex e false)) + (∑ e ∈ A, b (G.vertex e true))) = _
  rw [hEnd, add_zero]

theorem negativeParityOn_zero_of_balancedOn [Fintype V] (A : Finset E)
    (hs : G.BalancedOn A) (he : ∀ v, Even (G.subgraphDegree A v)) :
    G.negativeParityOn A = 0 := by
  obtain ⟨s, hU, hCompat⟩ := hs
  rw [← G.negativeParityOn_switchBy s A he, (G.switchBy s).negativeParityOn_eq_sum]
  apply Finset.sum_eq_zero
  intro e he
  simp [(G.compatible_iff_switchBy_positive s hU e).mp (hCompat e he)]

theorem WateringOn.even_binarySupport [DecidableEq E] {A : Finset E}
    (w : G.WateringOn A) (v : V) : Even (G.subgraphDegree w.binarySupport v) := by
  classical
  have hf : (fun e => if e ∈ w.binarySupport then (1 : ZMod 2) else 0) = w.two := by
    funext e
    by_cases h : w.two e = 0
    · have hm : e ∉ w.binarySupport := by simp [w.mem_binarySupport, h]
      simp [h,hm]
    · have hm : e ∈ w.binarySupport := (w.mem_binarySupport e).mpr h
      simp [hm, two_eq_one_of_ne_zero _ h]
  have hn := G.netTwo_indicator w.binarySupport v
  rw [hf, w.binary_conserved v, G.supportDegree_eq_subgraphDegree] at hn
  exact ZMod.natCast_eq_zero_iff_even.mp hn.symm

theorem WateringOn.negativeParityOn_zero_of_balanced [Fintype V] [DecidableEq E] {A : Finset E}
    (w : G.WateringOn A) (h : G.BalancedOn A) : G.negativeParityOn w.binarySupport = 0 := by
  apply G.negativeParityOn_zero_of_balancedOn
  · obtain ⟨s,hs,hp⟩ := h
    exact ⟨s,hs,fun e he => hp e (w.binarySupport_subset he)⟩
  · exact w.even_binarySupport G

end Flow8.SignedGraph
