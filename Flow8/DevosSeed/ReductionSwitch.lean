import Flow8.BalancedReduction
import Flow8.CutPieceParitySeed
import Flow8.Statements
import Mathlib.Tactic.Ring

/-! Switching preserves the negative-edge parity of a modular-six flow.
This justifies making a balanced core or removable cycle all positive
before contracting it. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

theorem flowAdmissible_switchBy_iff (s : V → ℤ) (hu : ∀ v, s v = 1 ∨ s v = -1) :
    (G.switchBy s).FlowAdmissible ↔ G.FlowAdmissible := by
  simp only [FlowAdmissible, G.isFlow_switchBy_iff s hu]

private def switchTag (s : V → ℤ) (v : V) : ℤ := if s v = -1 then 1 else 0

omit [Fintype E] [DecidableEq V] in
private theorem negative₂_switchBy (s : V → ℤ) (e : E) :
    (G.switchBy s).negative₂ e =
      G.negative₂ e + (switchTag s (G.vertex e false) : ZMod 2) +
        (switchTag s (G.vertex e true) : ZMod 2) := by
  by_cases hs₀ : s (G.vertex e false) = -1 <;>
    by_cases hs₁ : s (G.vertex e true) = -1 <;>
    cases hb₀ : G.outward e false <;> cases hb₁ : G.outward e true <;>
    simp [negative₂, switchBy, switchTag, hs₀, hs₁, hb₀, hb₁] <;> decide

omit [DecidableEq V] in
theorem balancedParity_iff_sum (x : E → ℤ) :
    (Even (Nat.card {e : E // G.negative e ∧ Odd (x e)})) ↔
      (∑ e, G.negative₂ e * (x e : ZMod 2)) = 0 := by
  classical
  have h : (Nat.card {e : E // G.negative e ∧ Odd (x e)} : ZMod 2) =
      ∑ e, G.negative₂ e * (x e : ZMod 2) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hn : G.outward e false = G.outward e true
    · by_cases ho : Odd (x e)
      · simp [negative₂, negative, hn, ho, ho.intCast_zmod_two]
      · have he : Even (x e) := Int.not_odd_iff_even.mp ho
        simp [negative₂, negative, hn, ho, he.intCast_zmod_two]
    · simp [negative₂, negative, hn]
  exact ZMod.natCast_eq_zero_iff_even.symm.trans (by rw [h])

omit [Fintype E] [DecidableEq V] in
private theorem sign_intCast_zmod2 (e : E) (b : Bool) :
    (G.sign e b : ZMod 2) = 1 := by
  rcases G.sign_eq e b with h | h <;> rw [h] <;> decide

private theorem switchTag_sum_eq_zero [Fintype V] (x : E → ℤ) (s : V → ℤ)
    (hx : ∀ v, 6 ∣ G.net x v) :
    (∑ e, ((switchTag s (G.vertex e false) : ZMod 2) +
      (switchTag s (G.vertex e true) : ZMod 2)) * (x e : ZMod 2)) = 0 := by
  classical
  have h := congrArg (fun q : ℤ => (q : ZMod 2))
    (G.sum_net_eq_sum_shoreCoeff Finset.univ (switchTag s) x)
  push_cast at h
  have hz (v : V) : (G.net x v : ZMod 2) = 0 := by
    apply ZMod.intCast_eq_zero_iff_even.mpr
    obtain ⟨k,hk⟩ := hx v
    exact ⟨3*k, by omega⟩
  simp only [Int.cast_mul, hz, mul_zero, Finset.sum_const_zero,
    shoreCoeff, Finset.mem_univ, if_true, Int.cast_add, G.sign_intCast_zmod2, mul_one] at h
  exact h.symm

theorem switchBy_preserves_modSix_balance [Fintype V] (x : E → ℤ) (s : V → ℤ)
    (hx : ∀ v, 6 ∣ G.net x v) :
    Even (Nat.card {e : E // (G.switchBy s).negative e ∧ Odd (x e)}) ↔
      Even (Nat.card {e : E // G.negative e ∧ Odd (x e)}) := by
  rw [(G.switchBy s).balancedParity_iff_sum x, G.balancedParity_iff_sum x]
  have h (e : E) :
      (G.switchBy s).negative₂ e * (x e : ZMod 2) =
        G.negative₂ e * (x e : ZMod 2) +
          ((switchTag s (G.vertex e false) : ZMod 2) +
            (switchTag s (G.vertex e true) : ZMod 2)) * (x e : ZMod 2) := by
    rw [G.negative₂_switchBy]
    ring
  simp_rw [h, Finset.sum_add_distrib]
  rw [G.switchTag_sum_eq_zero x s hx, add_zero]

theorem hasBalancedModSix_switchBy_iff [Fintype V]
    (s : V → ℤ) (hu : ∀ v, s v = 1 ∨ s v = -1) :
    (G.switchBy s).HasBalancedModSix ↔ G.HasBalancedModSix := by
  constructor
  · rintro ⟨x,hx,hn,hp⟩
    have hN (v : V) : 6 ∣ G.net x v := by
      have h := hn v
      rw [G.net_switchBy s hu] at h
      rcases hu v with h' | h' <;> simpa [h'] using h
    exact ⟨x, hx, hN, (G.switchBy_preserves_modSix_balance x s hN).mp hp⟩
  · rintro ⟨x,hx,hn,hp⟩
    refine ⟨x, hx, ?_, (G.switchBy_preserves_modSix_balance x s hn).mpr hp⟩
    intro v
    rw [G.net_switchBy s hu]
    exact dvd_mul_of_dvd_right (hn v) (s v)

end Flow8.SignedGraph
