import Flow8.DevosSeed.ConcretePath

/-! A cubic admissible signed graph has no positive loops. This is the
loop condition needed for the nowhere-zero-watering induction, not a
restriction on the eventual theorem for noncubic graphs. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [DecidableEq V] [Fintype E] (G : SignedGraph V E)

/-- Explicit incidence sum for signed net, with loops appearing at both ends. -/
theorem net_eq_incidence_sum (f : E → ℤ) (v : V) :
    G.net f v = ∑ a ∈ (Finset.univ.filter fun a : Incidence E => G.atVertex a = v),
      G.contrib f a.1 a.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  unfold net
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  exact add_comm _ _

lemma signs_cancel_of_not_negative (e : E) (hp : ¬ G.negative e) :
    G.sign e false + G.sign e true = 0 := by
  unfold negative at hp
  cases h₀ : G.outward e false <;> cases h₁ : G.outward e true <;> simp_all [sign]

/-- The only third incidence at a cubic vertex with a positive loop would
have zero flow. Therefore no such loop can occur on the cubic input to
DeVos's watering reduction. -/
theorem negative_of_loop_of_cubic_admissible (hC : G.Cubic) (hA : G.FlowAdmissible)
    (e : E) (he : G.vertex e false = G.vertex e true) : G.negative e := by
  classical
  by_contra hp
  obtain ⟨f,hf,hNZ⟩ := hA
  let v := G.vertex e false
  let all : Finset (Incidence E) := Finset.univ.filter (fun a => G.atVertex a = v)
  let loop : Finset (Incidence E) := {(e,false),(e,true)}
  have hl : loop ⊆ all := by
    intro a ha
    simp only [loop, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [all,atVertex,v,he]
  have hAll : all.card = 3 := hC v
  have hLoop : loop.card = 2 := by simp [loop]
  have hR : (all \ loop).card = 1 := by rw [Finset.card_sdiff_of_subset hl, hAll, hLoop]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hR
  have hDisj : Disjoint loop (all \ loop) := Finset.disjoint_sdiff
  have hu : loop ∪ (all \ loop) = all := Finset.union_sdiff_of_subset hl
  have hLoopSum : ∑ b ∈ loop, G.contrib f b.1 b.2 = 0 := by
    simp only [loop, Finset.sum_insert (by simp : (e,false) ∉ ({(e,true)} : Finset (Incidence E))),
      Finset.sum_singleton, contrib]
    rw [← add_mul, G.signs_cancel_of_not_negative e hp, zero_mul]
  have hflow := hf v
  rw [G.net_eq_incidence_sum] at hflow
  change (∑ b ∈ all, G.contrib f b.1 b.2) = 0 at hflow
  rw [← hu, Finset.sum_union hDisj, hLoopSum, ha, Finset.sum_singleton, zero_add] at hflow
  have hnSign : G.sign a.1 a.2 ≠ 0 := by rcases G.sign_eq a.1 a.2 with h | h <;> simp [h]
  exact (mul_ne_zero hnSign (hNZ a.1)) hflow

end Flow8.SignedGraph
