import Flow8.Factor
import Mathlib.Data.Fintype.Prod

open scoped BigOperators

namespace Flow8.FactorNetwork

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : FactorNetwork V E)

/-- The sum of starting conservation equations counts both ends of every
edge. This converts the parity imposed on the modular data into even total
factor demand. -/
theorem even_demand_of_even_start (d : V → ℤ) (b : ℤ)
    (hbal : ∀ v, G.net v G.start + 6 * d v = 0)
    (hb : (∑ v, G.fixed v) = 2 * b)
    (heven : Even ((∑ e, G.start e) + b)) :
    Even (∑ v, d v) := by
  have hnet : (∑ v, G.net v G.start) = (∑ v, G.fixed v) + 2 * ∑ e, G.start e := by
    unfold net incidenceSum
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm]
    simp [eq_comm, two_mul]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hbal v)
  have hzero : (∑ v, G.net v G.start) + 6 * ∑ v, d v = 0 := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const_zero] using hsum
  obtain ⟨k,hk⟩ := heven
  refine ⟨(∑ v, d v) / 2, ?_⟩
  rw [hnet, hb] at hzero
  omega

variable {C : Type*} [DecidableEq C]

/-- The number of edges leaving a component for the deleted shores.
A crossing edge is counted by its unique end in the component. -/
def exits (p : V → Part C) (c : C) : Finset (E × Bool) :=
  Finset.univ.filter fun a =>
    p (G.ends a.1 a.2) = .inr c ∧
      (p (G.ends a.1 (!a.2)) = .inl false ∨ p (G.ends a.1 (!a.2)) = .inl true)

/-- Every such exit contributes at least two units to the Tutte edge weight. -/
theorem weight_ge_two_exits (p : V → Part C) (c : C)
    (hlower : ∀ e, G.start e ≤ -2) (hupper : ∀ e, 2 ≤ G.upper e) :
    2 * ((G.exits p c).card : ℤ) ≤ G.weight p c := by
  classical
  have heq : 2 * ((G.exits p c).card : ℤ) =
      ∑ e, ∑ j : Bool, if p (G.ends e j) = .inr c ∧
        (p (G.ends e (!j)) = .inl false ∨ p (G.ends e (!j)) = .inl true)
        then 2 else 0 := by
    simp only [exits, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [heq]
  unfold weight
  apply Finset.sum_le_sum
  intro e _
  apply Finset.sum_le_sum
  intro j _
  have hl := hlower e
  have hu := hupper e
  by_cases h1 : p (G.ends e j) = .inr c
  · by_cases h2 : p (G.ends e (!j)) = .inl false
    · simp [h1,h2]
      omega
    · by_cases h3 : p (G.ends e (!j)) = .inl true
      · simp [h1,h3,hu]
      · simp [h1,h2,h3]
  · simp [h1]

/-- A component having three exits pays its entire cut cost using these exits.
With two exits it needs at most the contribution of a single fixed light port. -/
theorem ordinary_component_charge (p : V → Part C) (c : C)
    (hlower : ∀ e, G.start e ≤ -2) (hupper : ∀ e, 2 ≤ G.upper e)
    (h : 3 ≤ (G.exits p c).card ∨
      2 ≤ (G.exits p c).card ∧ 2 ≤ partSum p (.inr c) G.budget) :
    6 ≤ G.weight p c + partSum p (.inr c) G.budget := by
  have hbudget : 0 ≤ partSum p (.inr c) G.budget := by
    unfold partSum budget
    apply Finset.sum_nonneg
    intro v _
    split <;> simp [abs_nonneg]
  have hweight := G.weight_ge_two_exits p c hlower hupper
  rcases h with h | h <;> omega

end Flow8.FactorNetwork
