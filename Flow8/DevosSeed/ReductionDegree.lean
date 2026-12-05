import Flow8.DevosSeed.ReductionSplit

/-! Degree and edge counts for the edge-indexed contraction operation. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V W E : Type*} (G : SignedGraph V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
lemma degree_as_edge_sum (v : V) :
    G.degree v = ∑ e, ((if G.vertex e false = v then 1 else 0) +
      (if G.vertex e true = v then 1 else 0)) := by
  rw [G.degree_as_incidence_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  exact add_comm _ _

/-- Contracted degree is the total degree of the old vertices in that fibre
minus twice the number of removed edges there. -/
theorem degree_contractPositive (q : V → W) (A : Finset E)
    (hA : G.CollapsedEdges q A) (w : W) :
    (G.contractPositive q A).degree w + 2 * (A.filter (fun e => q (G.vertex e false) = w)).card =
      ∑ v ∈ Finset.univ.filter (fun v => q v = w), G.degree v := by
  classical
  let b (a : Incidence E) : ℕ := if q (G.atVertex a) = w then 1 else 0
  let f (e : E) := b (e,false) + b (e,true)
  let F := Finset.univ.filter (fun v => q v = w)
  have hF : (∑ v ∈ F, G.degree v) = ∑ e, f e := by
    simp only [G.degree_as_incidence_sum]
    rw [Finset.sum_comm]
    have h (a : Incidence E) :
        (∑ v ∈ F, if G.atVertex a = v then (1 : ℕ) else 0) = b a := by
      simp [b, F]
    simp_rw [h]
    rw [Fintype.sum_prod_type]
    simp [f, add_comm]
  have hkeep : (G.contractPositive q A).degree w =
      ∑ e ∈ Finset.univ.filter (fun e => e ∉ A), f e := by
    rw [degree_as_edge_sum]
    change (∑ e : RetainedEdges A, f e.val) = _
    exact (Finset.sum_subtype _ (fun e => by simp) f).symm
  have hdrop : 2 * (A.filter (fun e => q (G.vertex e false) = w)).card = ∑ e ∈ A, f e := by
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [show f e = (if q (G.vertex e false) = w then (1 : ℕ) else 0) +
      if q (G.vertex e true) = w then 1 else 0 from rfl, ← hA e he]
    split <;> decide
  change _ = ∑ v ∈ F, G.degree v
  rw [hkeep, hdrop, hF, add_comm]
  have ha : Finset.univ.filter (fun e => e ∈ A) = A := by simp
  have hs := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E) (fun e => e ∈ A) f
  rw [ha] at hs
  exact hs

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
theorem card_retainedEdges (A : Finset E) :
    Fintype.card (RetainedEdges A) = Fintype.card E - A.card := by
  simpa only [Fintype.card_coe] using Fintype.card_subtype_compl (fun e : E => e ∈ A)

end Flow8.SignedGraph
