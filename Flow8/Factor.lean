import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity

open scoped BigOperators

namespace Flow8

/-- The integers are numbered by their nonzero residues, starting at residue 1. -/
def lowerRepresentative (r : Fin 5) : ℤ :=
  match r.val with
  | 0 => -5
  | 1 => -4
  | 2 => -3
  | 3 => -2
  | _ => -7

def representativeCapacity (r : Fin 5) : ℕ :=
  if r.val = 0 ∨ r.val = 4 then 2 else 1

private theorem fin5_cases {P : Fin 5 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) : ∀ r, P r := by
  rintro ⟨r, hr⟩
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h with h | h | h | h | h <;> subst r <;> assumption

theorem representative_bounds (r : Fin 5) (j : ℕ) (hj : j ≤ representativeCapacity r) :
    let x := lowerRepresentative r + 6 * (j : ℤ);
    -7 ≤ x ∧ x ≤ 7 ∧ x ≠ 0 ∧ x % 6 = (r.val : ℤ) + 1 := by
  revert r
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> intro hj <;>
    simp [lowerRepresentative, representativeCapacity] at hj ⊢ <;> omega

theorem lowerRepresentative_le (r : Fin 5) : lowerRepresentative r ≤ -2 :=
  fin5_cases (P := fun r => lowerRepresentative r ≤ -2)
    (by decide) (by decide) (by decide) (by decide) (by decide) r

theorem upperRepresentative_ge (r : Fin 5) :
    2 ≤ lowerRepresentative r + 6 * (representativeCapacity r : ℤ) :=
  fin5_cases (P := fun r => 2 ≤ lowerRepresentative r + 6 * (representativeCapacity r : ℤ))
    (by decide) (by decide) (by decide) (by decide) (by decide) r

theorem representativeCapacity_pos (r : Fin 5) : 0 < representativeCapacity r :=
  fin5_cases (P := fun r => 0 < representativeCapacity r)
    (by decide) (by decide) (by decide) (by decide) (by decide) r

/-- Network of outward incidences used in the modular-to-integer lift.
A loop has two incidences, distinguished by the Boolean index. -/
structure FactorNetwork (V E : Type*) where
  ends : E → Bool → V
  mult : E → ℕ
  start : E → ℤ
  fixed : V → ℤ

namespace FactorNetwork

variable {V E : Type*} (G : FactorNetwork V E)

/-- Largest value obtainable by adding 6 for every selected copy. -/
def upper (e : E) : ℤ := G.start e + 6 * (G.mult e : ℤ)

section Network
variable [Fintype E] [DecidableEq V]

/-- The sum at a vertex of an incidence quantity constant on each edge. -/
def incidenceSum (v : V) (w : E → ℤ) : ℤ :=
  ∑ e, ∑ b : Bool, if G.ends e b = v then w e else 0

def degree (v : V) (m : E → ℕ) : ℤ := G.incidenceSum v fun e => (m e : ℤ)

def net (v : V) (x : E → ℤ) : ℤ := G.fixed v + G.incidenceSum v x

def IsFactor (d : V → ℤ) (j : E → ℕ) : Prop :=
  (∀ e, j e ≤ G.mult e) ∧ ∀ v, G.degree v j = d v

def liftValue (j : E → ℕ) (e : E) : ℤ := G.start e + 6 * (j e : ℤ)

theorem net_liftValue (j : E → ℕ) (v : V) :
    G.net v (G.liftValue j) = G.net v G.start + 6 * G.degree v j := by
  simp only [net, liftValue, degree, incidenceSum]
  have h (e : E) (b : Bool) :
      (if G.ends e b = v then G.start e + 6 * (j e : ℤ) else 0) =
        (if G.ends e b = v then G.start e else 0) +
          6 * (if G.ends e b = v then (j e : ℤ) else 0) := by split <;> simp_all
  simp only [h, Finset.sum_add_distrib, Finset.mul_sum]
  omega

theorem lift (d : V → ℤ) (j : E → ℕ) (hj : G.IsFactor d j)
    (hbal : ∀ v, G.net v G.start + 6 * d v = 0) :
    (∀ v, G.net v (G.liftValue j) = 0) ∧
  ∀ e, G.start e ≤ G.liftValue j e ∧ G.liftValue j e ≤ G.upper e := by
  refine ⟨fun v => ?_, fun e => ?_⟩
  · rw [G.net_liftValue, hj.2, hbal]
  · have hj' : (j e : ℤ) ≤ G.mult e := Int.ofNat_le.2 (hj.1 e)
    have h0 : (0 : ℤ) ≤ j e := Int.natCast_nonneg _
    unfold liftValue upper
    omega

theorem lift_representatives (d : V → ℤ) (j : E → ℕ) (hj : G.IsFactor d j)
    (hbal : ∀ v, G.net v G.start + 6 * d v = 0) (r : E → Fin 5)
    (ha : G.start = fun e => lowerRepresentative (r e))
    (hm : G.mult = fun e => representativeCapacity (r e)) :
    ∃ x : E → ℤ, (∀ v, G.net v x = 0) ∧
      ∀ e, -7 ≤ x e ∧ x e ≤ 7 ∧ x e ≠ 0 ∧ x e % 6 = ((r e).val : ℤ) + 1 := by
  refine ⟨G.liftValue j, (G.lift d j hj hbal).1, fun e => ?_⟩
  have h := hj.1 e
  rw [hm] at h
  simpa [liftValue, ha] using representative_bounds (r e) (j e) h

end Network

/-- Booleans false and true label the two removed shores, respectively.
The other labels mark the components of the remainder. -/
abbrev Part (C : Type*) := Sum Bool C

section Profile
variable [Fintype V] [DecidableEq V] [Fintype E]
variable {C : Type*} [Fintype C] [DecidableEq C]
variable (p : V → Part C) (d : V → ℤ)

/-- The degree sum on a single cell of a partition. -/
def partSum (l : Part C) (w : V → ℤ) : ℤ :=
  ∑ v, if p v = l then w v else 0

/-- What the two deleted shores contribute to the factor criterion.
An edge with both ends in the second shore contributes its multiplicity twice. -/
def sideDegree : ℤ :=
  ∑ e, ∑ b : Bool, if p (G.ends e b) = .inl true ∧ p (G.ends e (!b)) ≠ .inl false
    then (G.mult e : ℤ) else 0

/-- Number of copies entering a component from the second shore. -/
def toSecond (c : C) : ℤ :=
  ∑ e, ∑ b : Bool, if p (G.ends e b) = .inr c ∧ p (G.ends e (!b)) = .inl true
    then (G.mult e : ℤ) else 0

/-- The parity expression deciding whether a component is counted. -/
def qTerm (c : C) : ℤ := partSum p (.inr c) d + G.toSecond p c

def q : ℤ := ∑ c, (G.qTerm p d c) % 2

def delta : ℤ :=
  partSum p (.inl false) d - partSum p (.inl true) d + G.sideDegree p - G.q p d

/-- Weighted cost of all edges from a component to either removed shore,
counting original edges once, not their copies. -/
def weight (c : C) : ℤ :=
  ∑ e, ∑ b : Bool, if p (G.ends e b) = .inr c then
    if p (G.ends e (!b)) = .inl false then -G.start e else
      if p (G.ends e (!b)) = .inl true then G.upper e else 0
    else 0

def budget (v : V) : ℤ := |G.fixed v|

/-- Equality of the two total weights, obtained by grouping original
edge incidences according to the endpoint at which they enter the cut. -/
private theorem weight_total_by_edge :
    (∑ c, G.weight p c) =
      ∑ e, ∑ b : Bool, match p (G.ends e b) with
      | .inl _ => 0
      | .inr _ => if p (G.ends e (!b)) = .inl false then -G.start e
          else if p (G.ends e (!b)) = .inl true then G.upper e else 0 := by
  classical
  unfold weight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases h : p (G.ends e b) <;> simp [h, eq_comm]

/-- Parity of a finite sum only depends on parity of the summands. -/
private theorem sum_mod_two_eq {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i % 2) % 2 = (∑ i ∈ s, f i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    omega

theorem total_degrees :
    partSum p (.inl false) d + partSum p (.inl true) d + (∑ c, partSum p (.inr c) d) =
      ∑ v, d v := by
  classical
  unfold partSum
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rcases h : p v with (b|c)
  · cases b <;> simp [h]
  · simp [h, eq_comm]

private theorem sideDegree_sub_toSecond_even :
    Even (G.sideDegree p - ∑ c, G.toSecond p c) := by
  classical
  unfold sideDegree toSecond
  rw [Finset.sum_comm (s := (Finset.univ : Finset C)) (t := (Finset.univ : Finset E)),
    ← Finset.sum_sub_distrib]
  suffices h : ∀ e : E, Even (
      (∑ b : Bool, if p (G.ends e b) = .inl true ∧ p (G.ends e (!b)) ≠ .inl false
        then (G.mult e : ℤ) else 0) -
      ∑ c, ∑ b : Bool, if p (G.ends e b) = .inr c ∧ p (G.ends e (!b)) = .inl true
        then (G.mult e : ℤ) else 0) by
    have hsum : ∀ s : Finset E, Even (∑ e ∈ s, (
      (∑ b : Bool, if p (G.ends e b) = .inl true ∧ p (G.ends e (!b)) ≠ .inl false
        then (G.mult e : ℤ) else 0) -
      ∑ c, ∑ b : Bool, if p (G.ends e b) = .inr c ∧ p (G.ends e (!b)) = .inl true
        then (G.mult e : ℤ) else 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (h a).add ih
    exact hsum Finset.univ
  intro e
  rw [Finset.sum_comm]
  simp only [Fintype.sum_bool]
  have h (b : Bool) :
      (∑ c, if p (G.ends e b) = .inr c ∧ p (G.ends e (!b)) = .inl true then
        (G.mult e : ℤ) else 0) =
      match p (G.ends e b) with
      | .inl _ => 0
      | .inr _ => if p (G.ends e (!b)) = .inl true then (G.mult e : ℤ) else 0 := by
    cases hb : p (G.ends e b) with
    | inl x => simp
    | inr x =>
      by_cases hb' : p (G.ends e (!b)) = .inl true <;> simp [hb', eq_comm]
  simp only [h, Bool.not_true, Bool.not_false]
  rcases h0 : p (G.ends e false) with (b0|c0) <;>
    rcases h1 : p (G.ends e true) with (b1|c1)
  · cases b0 <;> cases b1 <;> simp [h0,h1, Int.even_iff] <;> omega
  · cases b0 <;> simp [h0,h1]
  · cases b1 <;> simp [h0,h1]
  · simp [h0,h1]

theorem delta_parity : G.delta p d % 2 = (∑ v, d v) % 2 := by
  have hq : G.q p d % 2 = (∑ c, G.qTerm p d c) % 2 :=
    sum_mod_two_eq _ _
  have hd := total_degrees p d
  obtain ⟨k, hk⟩ := G.sideDegree_sub_toSecond_even p
  unfold qTerm at hq
  rw [Finset.sum_add_distrib] at hq
  unfold delta
  omega

private theorem partSum_incidenceSum (l : Part C) (w : E → ℤ) :
    partSum p l (fun v => G.incidenceSum v w) =
      ∑ e, ∑ b : Bool, if p (G.ends e b) = l then w e else 0 := by
  classical
  unfold partSum incidenceSum
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h (v : V) :
      (if p v = l then if G.ends e b = v then w e else 0 else 0) =
      (if G.ends e b = v then if p (G.ends e b) = l then w e else 0 else 0) := by
    by_cases heq : G.ends e b = v
    · subst v
      simp
    · simp [heq]
  simp only [h]
  simp [eq_comm]

/-- Weighted form of the factor inequality. Each loop is included twice at
its vertex. Edges crossing the two shores cancel, and edges internal to
a shore make nonnegative contributions. -/
theorem weighted_delta
    (hbal : ∀ v, G.net v G.start + 6 * d v = 0)
    (hstart : ∀ e, G.start e ≤ 0)
    (hupper : ∀ e, 0 ≤ G.upper e) :
    (∑ c, G.weight p c) - partSum p (.inl false) G.budget -
        partSum p (.inl true) G.budget - 6 * G.q p d ≤ 6 * G.delta p d := by
  classical
  let as (e : E) (b : Bool) : ℤ := if p (G.ends e b) = .inl false then G.start e else 0
  let at' (e : E) (b : Bool) : ℤ := if p (G.ends e b) = .inl true then G.start e else 0
  let dt (e : E) (b : Bool) : ℤ :=
    if p (G.ends e b) = .inl true ∧ p (G.ends e (!b)) ≠ .inl false
    then (G.mult e : ℤ) else 0
  have hsum (l : Part C) :
      6 * partSum p l d = -(partSum p l G.fixed) -
        ∑ e, ∑ b : Bool, if p (G.ends e b) = l then G.start e else 0 := by
    rw [← G.partSum_incidenceSum p]
    unfold partSum
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h := hbal v
    unfold net at h
    by_cases hv : p v = l <;> simp [hv] <;> omega
  have hs :
      6 * partSum p (.inl false) d = -(partSum p (.inl false) G.fixed) -
        ∑ e, ∑ b : Bool, as e b := hsum _
  have ht :
      6 * partSum p (.inl true) d = -(partSum p (.inl true) G.fixed) -
        ∑ e, ∑ b : Bool, at' e b := hsum _
  have hdt : G.sideDegree p = ∑ e, ∑ b : Bool, dt e b := rfl
  have hedges :
      (∑ c, G.weight p c) ≤ -(∑ e, ∑ b : Bool, as e b) +
        (∑ e, ∑ b : Bool, at' e b) + 6 * (∑ e, ∑ b : Bool, dt e b) := by
    rw [G.weight_total_by_edge p]
    simp only [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h0 := hstart e
    have h1 := hupper e
    unfold upper at h1 ⊢
    simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, as, at', dt]
    rcases ha : p (G.ends e false) with (b0|c0) <;>
      rcases hb : p (G.ends e true) with (b1|c1)
    · cases b0 <;> cases b1 <;> simp [ha,hb] <;> omega
    · cases b0 <;> simp [ha,hb] <;> omega
    · cases b1 <;> simp [ha,hb] <;> omega
    · simp [ha,hb]
  have hbs : partSum p (.inl false) G.fixed ≤ partSum p (.inl false) G.budget := by
    unfold partSum budget
    exact Finset.sum_le_sum fun v _ => by split <;> simp [le_abs_self]
  have hbt : -(partSum p (.inl true) G.budget) ≤ partSum p (.inl true) G.fixed := by
    unfold partSum budget
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => by split <;> simp [neg_abs_le]
  unfold delta
  rw [hdt]
  omega

theorem delta_nonneg_from_ten
    (heven : Even (∑ v, d v)) (hbound : -10 ≤ 6 * G.delta p d) :
    0 ≤ G.delta p d := by
  obtain ⟨k, hk⟩ := heven
  have h := G.delta_parity p d
  omega

def counted : Finset C := Finset.univ.filter fun c => G.qTerm p d c % 2 = 1

theorem q_eq_card_counted : G.q p d = ((G.counted p d).card : ℤ) := by
  unfold q counted
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  split <;> omega

theorem weight_nonneg (hstart : ∀ e, G.start e ≤ 0) (hupper : ∀ e, 0 ≤ G.upper e)
    (c : C) : 0 ≤ G.weight p c := by
  unfold weight
  exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun b _ => by
    have := hstart e
    have := hupper e
    split_ifs <;> omega

/-- The cut-piece weight argument with the exceptional free vertex omitted.
The vertexwise fixed contributions of the network may be distributed freely. -/
theorem delta_nonneg_of_counted_weights
    (hbal : ∀ v, G.net v G.start + 6 * d v = 0)
    (hstart : ∀ e, G.start e ≤ 0) (hupper : ∀ e, 0 ≤ G.upper e)
    (heven : Even (∑ v, d v))
    (hbudget : ∑ v, G.budget v ≤ 10)
    (hw : ∀ c ∈ G.counted p d, 6 ≤ G.weight p c + partSum p (.inr c) G.budget) :
    0 ≤ G.delta p d := by
  classical
  apply G.delta_nonneg_from_ten p d heven
  have h := G.weighted_delta p d hbal hstart hupper
  have hq := G.q_eq_card_counted p d
  have hw' : 6 * ((G.counted p d).card : ℤ) ≤
      (∑ c ∈ G.counted p d, G.weight p c) +
        ∑ c ∈ G.counted p d, partSum p (.inr c) G.budget := by
    rw [← Finset.sum_add_distrib]
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum hw
  have hw'' : (∑ c ∈ G.counted p d, G.weight p c) ≤ ∑ c, G.weight p c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ =>
      G.weight_nonneg p hstart hupper c
  have hb : ∀ c, 0 ≤ partSum p (.inr c) G.budget := fun c =>
    Finset.sum_nonneg fun v _ => by unfold budget; split <;> simp [abs_nonneg]
  have hb' : (∑ c ∈ G.counted p d, partSum p (.inr c) G.budget) ≤
      ∑ c, partSum p (.inr c) G.budget :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hb c
  have htotal := total_degrees p G.budget
  omega

end Profile
end FactorNetwork
end Flow8
