import Flow8.ModBalancedCharges
import Flow8.BalancedReduction
import Mathlib.Tactic.FinCases

/-! Nowhere-zero waterings on edge subsets, with zero padding outside the subset. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- The number of ends of one edge at the given vertex. -/
def incidenceDegree (e : E) (v : V) : ℕ :=
  (if G.vertex e false = v then 1 else 0) + (if G.vertex e true = v then 1 else 0)

def supportDegree (A : Finset E) (v : V) : ℕ :=
  ∑ e ∈ A, G.incidenceDegree e v

theorem supportDegree_univ_eq_degree (v : V) :
    G.supportDegree Finset.univ v = G.degree v := by
  classical
  unfold supportDegree degree incidenceDegree
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, atVertex]
  apply Finset.sum_congr rfl
  intro e _
  exact add_comm _ _

theorem supportDegree_disjUnion (A B : Finset E) (h : Disjoint A B) (v : V) :
    G.supportDegree (A.disjUnion B h) v = G.supportDegree A v + G.supportDegree B v := by
  simpa [supportDegree] using Finset.sum_disjUnion (s₁ := A) (s₂ := B) h (f := fun e => G.incidenceDegree e v)

theorem supportDegree_union [DecidableEq E] (A B : Finset E) (h : Disjoint A B) (v : V) :
    G.supportDegree (A ∪ B) v = G.supportDegree A v + G.supportDegree B v := by
  classical
  exact Finset.sum_union h

theorem supportDegree_mono {A B : Finset E} (h : A ⊆ B) (v : V) :
    G.supportDegree A v ≤ G.supportDegree B v :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)

/-- Binary net ignores the signs because +1 and −1 agree in ZMod 2. -/
def netTwo (f : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e, ((if G.vertex e false = v then f e else 0) +
    (if G.vertex e true = v then f e else 0))

theorem netTwo_add (f g : E → ZMod 2) (v : V) :
    G.netTwo (fun e => f e + g e) v = G.netTwo f v + G.netTwo g v := by
  simp only [netTwo, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h₀ : G.vertex e false = v <;> by_cases h₁ : G.vertex e true = v <;>
    simp [h₀,h₁, add_assoc, add_left_comm]

theorem netTwo_indicator [DecidableEq E] (A : Finset E) (v : V) :
    G.netTwo (fun e => if e ∈ A then 1 else 0) v = (G.supportDegree A v : ZMod 2) := by
  classical
  unfold netTwo supportDegree incidenceDegree
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  let q (e : E) : ZMod 2 :=
    (if G.vertex e false = v then 1 else 0) + (if G.vertex e true = v then 1 else 0)
  change _ = ∑ e ∈ A, q e
  have hq : (∑ e ∈ A, q e) = ∑ e, if e ∈ A then q e else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hq]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ A <;> simp [he,q]

/-- At degree three (and zero), the ternary net is zero. At lower
positive degrees it is ±1, i.e. nonzero in ZMod 3. -/
def wateringTernary (degree : ℕ) (net : ZMod 3) : Prop :=
  if degree = 0 ∨ degree = 3 then net = 0 else net ≠ 0

structure WateringOn (A : Finset E) where
  two : E → ZMod 2
  three : E → ZMod 3
  zero_out : ∀ e ∉ A, two e = 0 ∧ three e = 0
  nonzero_in : ∀ e ∈ A, two e ≠ 0 ∨ three e ≠ 0
  binary_conserved : ∀ v, G.netTwo two v = 0
  ternary_conserved : ∀ v, wateringTernary (G.supportDegree A v) (G.netThree three v)

namespace WateringOn

variable {G} {A : Finset E} (w : G.WateringOn A)

def binarySupport [DecidableEq E] : Finset E :=
  Finset.univ.filter fun e => w.two e ≠ 0

theorem mem_binarySupport [DecidableEq E] (e : E) :
    e ∈ w.binarySupport ↔ w.two e ≠ 0 := by
  simp [binarySupport]

theorem binarySupport_subset [DecidableEq E] : w.binarySupport ⊆ A := by
  intro e he
  by_contra hn
  exact (w.mem_binarySupport e).mp he (w.zero_out e hn).1

end WateringOn

theorem netThree_zero_out_at (A : Finset E) (f : E → ZMod 3)
    (hf : ∀ e ∉ A, f e = 0) (v : V)
    (hv : ∀ e ∈ A, ∀ b : Bool, G.vertex e b ≠ v) :
    G.netThree f v = 0 := by
  unfold netThree
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he : e ∈ A
  · simp [hv e he]
  · simp [hf e he]

theorem netThree_switchBy (s : V → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1)
    (x : E → ZMod 3) (v : V) :
    (G.switchBy s).netThree x v = (s v : ZMod 3) * G.netThree x v := by
  unfold netThree
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change ((if G.vertex e false = v then ((G.switchBy s).sign e false : ZMod 3) * x e else 0) +
    (if G.vertex e true = v then ((G.switchBy s).sign e true : ZMod 3) * x e else 0)) = _
  simp only [G.sign_switchBy s hs, Int.cast_mul, mul_add, mul_ite, mul_zero, mul_assoc]
  split <;> split <;> simp_all

theorem wateringTernary_neg_iff (d : ℕ) (x : ZMod 3) :
    wateringTernary d (-x) ↔ wateringTernary d x := by
  unfold wateringTernary
  split <;> simp

/-- Switching vertices preserves an existing watering and its two edge maps. -/
def WateringOn.switchBy {A : Finset E} (w : G.WateringOn A) (s : V → ℤ)
    (hs : ∀ v, s v = 1 ∨ s v = -1) : (G.switchBy s).WateringOn A where
  two := w.two
  three := w.three
  zero_out := w.zero_out
  nonzero_in := w.nonzero_in
  binary_conserved := w.binary_conserved
  ternary_conserved := fun v => by
    rw [G.netThree_switchBy s hs]
    change wateringTernary (G.supportDegree A v) ((s v : ZMod 3) * G.netThree w.three v)
    rcases hs v with h | h <;>
      simpa [h, wateringTernary_neg_iff] using w.ternary_conserved v

/-- Conversely a watering found after switching has the same maps on the original graph. -/
def WateringOn.unswitchBy {A : Finset E} (s : V → ℤ) (hs : ∀ v, s v = 1 ∨ s v = -1)
    (w : (G.switchBy s).WateringOn A) : G.WateringOn A where
  two := w.two
  three := w.three
  zero_out := w.zero_out
  nonzero_in := w.nonzero_in
  binary_conserved := w.binary_conserved
  ternary_conserved := fun v => by
    have h := w.ternary_conserved v
    rw [G.netThree_switchBy s hs] at h
    change wateringTernary (G.supportDegree A v) ((s v : ZMod 3) * G.netThree w.three v) at h
    rcases hs v with hx | hx <;> simpa [hx, wateringTernary_neg_iff] using h

end Flow8.SignedGraph
