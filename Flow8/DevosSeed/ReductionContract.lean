import Flow8.PositiveAdmissibility
import Flow8.Reduction
import Mathlib.Data.Fintype.BigOperators

/-! Edge-indexed contractions used in the cubic reduction to shrubberies.
Parallel edges and all retained loops remain separate. -/
namespace Flow8.SignedGraph

open scoped BigOperators

variable {V W E : Type*} (G : SignedGraph V E)

abbrev RetainedEdges (A : Finset E) := {e : E // e ∉ A}

/-- Contract along a vertex map, removing the edges in `A`. Each retained
edge preserves both incidence signs, also when the new endpoints coincide. -/
def contractPositive (q : V → W) (A : Finset E) :
    SignedGraph W (RetainedEdges A) where
  vertex e b := q (G.vertex e.val b)
  outward e b := G.outward e.val b

def collapseShore [DecidableEq V] (S : Finset V) (v : V) :
    Option {v // v ∉ S} :=
  if h : v ∈ S then none else some ⟨v, h⟩

lemma collapseShore_eq_none [DecidableEq V] (S : Finset V) (v : V) :
    collapseShore S v = none ↔ v ∈ S := by
  by_cases hv : v ∈ S <;> simp [collapseShore, hv]

lemma collapseShore_eq_some [DecidableEq V] (S : Finset V) (v : V) (u : {v // v ∉ S}) :
    collapseShore S v = some u ↔ v = u.val := by
  by_cases hv : v ∈ S
  · have hn : v ≠ u.val := fun h => u.property (h ▸ hv)
    simp [collapseShore, hv, hn]
  · simp [collapseShore, hv, Subtype.ext_iff]

lemma collapseShore_surjective [DecidableEq V] {S : Finset V} (hS : S.Nonempty) :
    Function.Surjective (collapseShore S) := by
  rintro (u | u)
  · obtain ⟨v,hv⟩ := hS
    exact ⟨v, (collapseShore_eq_none S v).mpr hv⟩
  · exact ⟨u.val, (collapseShore_eq_some S u.val u).mpr rfl⟩

/-- Removed edges are entirely within fibres of the quotient map. -/
def CollapsedEdges (q : V → W) (A : Finset E) : Prop :=
  ∀ e ∈ A, q (G.vertex e false) = q (G.vertex e true)

theorem contract_reachable (q : V → W) (A : Finset E) (hA : G.CollapsedEdges q A)
    {u v : V} (h : G.underlying.Reachable u v) :
    (G.contractPositive q A).underlying.Reachable (q u) (q v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | cons he _ ih =>
    apply SimpleGraph.Reachable.trans _ ih
    rcases he with ⟨_, e, b, rfl, rfl⟩
    by_cases hq : q (G.vertex e b) = q (G.vertex e (!b))
    · rw [hq]
    · have hret : e ∉ A := by
        intro ha
        apply hq
        have h := hA e ha
        cases b
        · exact h
        · exact h.symm
      exact (show (G.contractPositive q A).underlying.Adj _ _ from
        ⟨hq, ⟨e, hret⟩, b, rfl, rfl⟩).reachable

theorem connected_contract (q : V → W) (A : Finset E) (hA : G.CollapsedEdges q A)
    (hq : Function.Surjective q) (hG : G.underlying.Connected) :
    (G.contractPositive q A).underlying.Connected := by
  haveI : Nonempty W := hG.nonempty.map q
  refine ⟨?_⟩
  intro u v
  obtain ⟨u,rfl⟩ := hq u
  obtain ⟨v,rfl⟩ := hq v
  exact G.contract_reachable q A hA (hG u v)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]

/-- Summing the original conservation equations over a fibre cancels each
removed positive edge. The contracted graph's net is the resulting sum. -/
theorem net_contractPositive (q : V → W) (A : Finset E)
    (hA : G.CollapsedEdges q A) (hpos : ∀ e ∈ A, ¬ G.negative e)
    (x : E → ℤ) (w : W) :
    (G.contractPositive q A).net (fun e => x e.val) w =
      ∑ v ∈ Finset.univ.filter (fun v => q v = w), G.net x v := by
  classical
  let f (e : E) :=
    (if q (G.vertex e false) = w then G.contrib x e false else 0) +
    (if q (G.vertex e true) = w then G.contrib x e true else 0)
  have hf (e : E) (he : e ∈ A) : f e = 0 := by
    have hs : G.sign e false = - G.sign e true := by
      have ha := hpos e he
      cases h₀ : G.outward e false <;> cases h₁ : G.outward e true <;>
        simp_all [negative, sign]
    unfold f
    rw [hA e he]
    by_cases h : q (G.vertex e true) = w
    · simp [h, contrib, hs]
    · simp [h]
  have hsum := G.sum_net_eq_sum_shoreCoeff
    (Finset.univ.filter (fun v => q v = w)) (fun _ => 1) x
  simp only [one_mul, shoreCoeff, Finset.mem_filter, Finset.mem_univ, true_and,
    add_mul, ite_mul, zero_mul] at hsum
  calc
    _ = ∑ e : RetainedEdges A, f e.val := rfl
    _ = ∑ e ∈ Finset.univ.filter (fun e => e ∉ A), f e :=
      (Finset.sum_subtype _ (fun e => by simp) f).symm
    _ = ∑ e, f e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ h
      exact hf e (by simpa using h)
    _ = _ := hsum.symm

theorem flowAdmissible_contractPositive (q : V → W) (A : Finset E)
    (hA : G.CollapsedEdges q A) (hpos : ∀ e ∈ A, ¬ G.negative e)
    (hG : G.FlowAdmissible) : (G.contractPositive q A).FlowAdmissible := by
  obtain ⟨x,hx,hnz⟩ := hG
  refine ⟨fun e => x e.val, fun w => ?_, fun e => hnz e.val⟩
  rw [G.net_contractPositive q A hA hpos]
  exact Finset.sum_eq_zero (fun v _ => hx v)

end Flow8.SignedGraph
