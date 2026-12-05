import Flow8.Gluing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- A switching function on a shore is expressed in terms of incidence signs.
Multiplying each conservation equation by the switch value preserves its zero. -/
def SwitchesPositive (S : Finset V) (s : V → ℤ) : Prop :=
  (∀ v ∈ S, s v = 1 ∨ s v = -1) ∧
  (∀ e, G.vertex e false ∈ S → G.vertex e true ∈ S →
    s (G.vertex e false) * G.sign e false + s (G.vertex e true) * G.sign e true = 0)

/-- The net switched coefficient of an edge at a whole shore. -/
def shoreCoeff (S : Finset V) (s : V → ℤ) (e : E) : ℤ :=
  (if G.vertex e false ∈ S then s (G.vertex e false) * G.sign e false else 0) +
    (if G.vertex e true ∈ S then s (G.vertex e true) * G.sign e true else 0)

lemma mem_boundary_iff {S : Finset V} {e : E} :
    e ∈ G.boundary S ↔ (G.vertex e false ∈ S) ≠ (G.vertex e true ∈ S) := by
  classical
  simp [boundary]

lemma shoreCoeff_zero_of_not_mem_boundary {S : Finset V} {s : V → ℤ}
    (hs : G.SwitchesPositive S s) {e : E} (he : e ∉ G.boundary S) :
    G.shoreCoeff S s e = 0 := by
  classical
  have h : (G.vertex e false ∈ S) = (G.vertex e true ∈ S) := by
    simpa only [G.mem_boundary_iff, not_not] using he
  by_cases h₀ : G.vertex e false ∈ S
  · have h₁ : G.vertex e true ∈ S := h ▸ h₀
    simpa [shoreCoeff, h₀, h₁] using hs.2 e h₀ h₁
  · have h₁ : G.vertex e true ∉ S := h ▸ h₀
    simp [shoreCoeff, h₀, h₁]

lemma shoreCoeff_unit_of_mem_boundary {S : Finset V} {s : V → ℤ}
    (hs : G.SwitchesPositive S s) {e : E} (he : e ∈ G.boundary S) :
    G.shoreCoeff S s e = 1 ∨ G.shoreCoeff S s e = -1 := by
  classical
  rw [G.mem_boundary_iff] at he
  by_cases h₀ : G.vertex e false ∈ S <;> by_cases h₁ : G.vertex e true ∈ S
  · exact (he (propext ⟨fun _ => h₁, fun _ => h₀⟩)).elim
  · rcases hs.1 _ h₀ with h | h <;> rcases G.sign_eq e false with h' | h' <;>
      simp [shoreCoeff, h₀, h₁, h, h']
  · rcases hs.1 _ h₁ with h | h <;> rcases G.sign_eq e true with h' | h' <;>
      simp [shoreCoeff, h₀, h₁, h, h']
  · exact (he (propext ⟨fun x => (h₀ x).elim, fun x => (h₁ x).elim⟩)).elim

lemma sum_net_eq_sum_shoreCoeff (S : Finset V) (s : V → ℤ) (x : E → ℤ) :
    ∑ v ∈ S, s v * G.net x v = ∑ e, G.shoreCoeff S s e * x e := by
  classical
  simp only [net, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [shoreCoeff, mul_add, add_mul, Finset.sum_add_distrib, contrib]
  congr 1 <;>
    simp only [mul_ite, mul_zero, ← mul_assoc, Finset.sum_ite_eq, ite_mul, zero_mul]

/-- The signed cut identity. On a balanced shore the internal edges cancel. -/
theorem sum_cut_eq_zero {S : Finset V} {s : V → ℤ}
    (hs : G.SwitchesPositive S s) {x : E → ℤ} (hx : G.IsFlow x) :
    ∑ e ∈ G.boundary S, G.shoreCoeff S s e * x e = 0 := by
  classical
  calc
    _ = ∑ e, G.shoreCoeff S s e * x e := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ h
      rw [G.shoreCoeff_zero_of_not_mem_boundary hs h, zero_mul]
    _ = ∑ v ∈ S, s v * G.net x v := (G.sum_net_eq_sum_shoreCoeff S s x).symm
    _ = 0 := by simp [SignedGraph.IsFlow] at hx; simp [hx]

theorem not_switch_positive_single {S : Finset V} {e : E}
    (hcut : G.boundary S = {e}) (hA : G.FlowAdmissible) :
    ¬ ∃ s, G.SwitchesPositive S s := by
  rintro ⟨s, hs⟩
  obtain ⟨x, hx, hnz⟩ := hA
  have h := G.sum_cut_eq_zero hs hx
  rw [hcut, Finset.sum_singleton] at h
  have hmem : e ∈ G.boundary S := by rw [hcut]; simp
  rcases G.shoreCoeff_unit_of_mem_boundary hs hmem with hpos | hneg <;>
    simp_all

theorem two_cut_relation [DecidableEq E] {S : Finset V} {s : V → ℤ} {e f : E}
    (hne : e ≠ f) (hcut : G.boundary S = {e, f})
    (hs : G.SwitchesPositive S s) {x : E → ℤ} (hx : G.IsFlow x) :
    G.shoreCoeff S s e * x e + G.shoreCoeff S s f * x f = 0 := by
  have h := G.sum_cut_eq_zero hs hx
  simpa [hcut, hne] using h

end Flow8.SignedGraph
