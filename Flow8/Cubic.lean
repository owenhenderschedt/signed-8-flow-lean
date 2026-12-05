import Flow8.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Replace each vertex by an oriented positive cycle with one vertex per
original incidence. This works with loops and parallel edges and does not
need an assumption excluding isolated vertices: those have no incidences. -/

namespace Flow8
namespace SignedGraph

open Finset
open scoped BigOperators

section Rotation

private def finNext (n : ℕ) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩
  else ⟨0, i.pos⟩

private def finPrev (n : ℕ) (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n - 1, by have := i.pos; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

private def rotate (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := finNext n
  invFun := finPrev n
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    simp only [finNext, finPrev]
    split
    · simp
    · simp
      omega
  right_inv i := by
    apply Fin.ext
    have hi := i.isLt
    simp only [finNext, finPrev]
    split <;> simp <;> (try split) <;> simp_all <;> omega

private def partialSum {n : ℕ} (b : Fin n → ℤ) (i : Fin n) : ℤ :=
  - (∑ j ∈ univ.filter (fun j : Fin n => j.val ≤ i.val), b j)

private lemma partialSum_spec {n : ℕ} (b : Fin n → ℤ) (hb : ∑ i, b i = 0)
    (i : Fin n) : b i + partialSum b i - partialSum b ((rotate n).symm i) = 0 := by
  by_cases h : i.val = 0
  · have hfirst : univ.filter (fun j : Fin n => j.val ≤ i.val) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      rw [← Fin.val_inj]
      omega
    have hlast : univ.filter (fun j : Fin n => j.val ≤ ((rotate n).symm i).val) = univ := by
      ext j
      have hj := j.isLt
      simp [rotate, finPrev, h]
      omega
    rw [partialSum, partialSum, hfirst, hlast, sum_singleton, hb]
    omega
  · have hprev : ((rotate n).symm i).val = i.val - 1 := by simp [rotate, finPrev, h]
    have hi : i ∉ univ.filter (fun j : Fin n => j.val ≤ ((rotate n).symm i).val) := by
      simp [hprev]
      omega
    have heq : univ.filter (fun j : Fin n => j.val ≤ i.val) =
        insert i (univ.filter (fun j : Fin n => j.val ≤ ((rotate n).symm i).val)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      rw [← Fin.val_inj, hprev]
      omega
    rw [partialSum, heq, sum_insert hi, partialSum]
    omega

end Rotation

variable {V E : Type*} [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

private abbrev Fibre (v : V) := {a : Incidence E // G.atVertex a = v}

private noncomputable def fibreIndex (v : V) : Fibre G v ≃ Fin (Fintype.card (Fibre G v)) :=
  Fintype.equivFin _

private noncomputable def fibreRotate (v : V) : Equiv.Perm (Fibre G v) :=
  (fibreIndex G v).trans <| (rotate _).trans (fibreIndex G v).symm

private noncomputable def next (a : Incidence E) : Incidence E :=
  (fibreRotate G (G.atVertex a) ⟨a, rfl⟩).val

private noncomputable def prev (a : Incidence E) : Incidence E :=
  ((fibreRotate G (G.atVertex a)).symm ⟨a, rfl⟩).val

private lemma next_fibre (v : V) (a : Fibre G v) :
    next G a.val = (fibreRotate G v a).val := by
  rcases a with ⟨a, ha⟩
  subst v
  rfl

private lemma prev_fibre (v : V) (a : Fibre G v) :
    prev G a.val = ((fibreRotate G v).symm a).val := by
  rcases a with ⟨a, ha⟩
  subst v
  rfl

private lemma next_prev (a : Incidence E) : next G (prev G a) = a := by
  unfold prev
  rw [next_fibre]
  simp

private lemma prev_next (a : Incidence E) : prev G (next G a) = a := by
  unfold next
  rw [prev_fibre]
  simp

private lemma next_eq (a d : Incidence E) : next G a = d ↔ a = prev G d := by
  constructor
  · intro h
    simpa [prev_next] using congrArg (prev G) h
  · rintro rfl
    exact next_prev G _

/-- The cubic expansion keeps all original edges and adds one
positively oriented edge from each incidence to its cyclic
successor around the same original vertex. -/
noncomputable def cubicExpansion : SignedGraph (Incidence E) (E ⊕ Incidence E) where
  vertex
    | .inl e, h => (e, h)
    | .inr a, false => a
    | .inr a, true => next G a
  outward
    | .inl e, h => G.outward e h
    | .inr _, h => !h

private lemma expansion_old_vertex (e : E) (h : Bool) :
    (G.cubicExpansion).atVertex (.inl e, h) = (e, h) := rfl

private lemma expansion_new_vertex_out (a : Incidence E) :
    (G.cubicExpansion).atVertex (.inr a, false) = a := rfl

private lemma expansion_new_vertex_in (a : Incidence E) :
    (G.cubicExpansion).atVertex (.inr a, true) = next G a := rfl

variable [DecidableEq E]

theorem cubicExpansion_cubic : G.cubicExpansion.Cubic := by
  intro d
  let a : Incidence (E ⊕ Incidence E) := (.inl d.1, d.2)
  let b : Incidence (E ⊕ Incidence E) := (.inr d, false)
  let c : Incidence (E ⊕ Incidence E) := (.inr (prev G d), true)
  have h : (univ.filter fun j : Incidence (E ⊕ Incidence E) =>
      G.cubicExpansion.atVertex j = d) = {a, b, c} := by
    ext i
    obtain ⟨j, h⟩ := i
    cases j with
    | inl e => simpa [a,b,c,expansion_old_vertex] using
        (Prod.ext_iff : (e, h) = d ↔ _)
    | inr i => cases h <;>
        simp [a,b,c,expansion_new_vertex_out,expansion_new_vertex_in,next_eq]
  unfold degree
  rw [h]
  have hbc : b ≠ c := by simp [b,c]
  have hab : a ≠ b := by simp [a,b]
  have hac : a ≠ c := by simp [a,c]
  rw [card_insert_of_notMem (by simp [hab,hac]), card_insert_of_notMem (by simp [hbc])]
  simp

omit [DecidableEq E] in
private lemma sum_incidence (f : Incidence E → ℤ) :
    (∑ a, f a) = ∑ e, (f (e, false) + f (e, true)) := by
  rw [Fintype.sum_prod_type]
  simp [add_comm]

omit [DecidableEq E] in
private lemma net_fibre (x : E → ℤ) (v : V) :
    G.net x v = ∑ a : Fibre G v, G.contrib x a.val.1 a.val.2 := by
  calc
    G.net x v = ∑ a : Incidence E, if G.atVertex a = v then G.contrib x a.1 a.2 else 0 := by
      unfold net
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e _
      rw [Fintype.sum_bool]
      by_cases h₀ : G.vertex e false = v <;> by_cases h₁ : G.vertex e true = v <;>
        simp [atVertex,h₀,h₁,add_comm]
    _ = _ := by
      rw [← sum_filter]
      exact Finset.sum_subtype _ (by simp) _

private lemma expansion_net (x : E ⊕ Incidence E → ℤ) (d : Incidence E) :
    G.cubicExpansion.net x d =
      G.contrib (fun e => x (.inl e)) d.1 d.2 +
        x (.inr d) - x (.inr (prev G d)) := by
  classical
  unfold net
  rw [Fintype.sum_sum_type]
  have h₁ (e : E) (k : Bool) :
      (G.cubicExpansion).contrib x (.inl e) k = G.contrib (fun e => x (.inl e)) e k := rfl
  have h₂ (a : Incidence E) :
      (G.cubicExpansion).contrib x (.inr a) false = x (.inr a) := by
    simp [cubicExpansion, contrib, sign]
  have h₃ (a : Incidence E) :
      (G.cubicExpansion).contrib x (.inr a) true = -(x (.inr a)) := by
    simp [cubicExpansion, contrib, sign]
  change (∑ e : E, (
      (if (e, false) = d then (G.cubicExpansion).contrib x (.inl e) false else 0) +
      (if (e, true) = d then (G.cubicExpansion).contrib x (.inl e) true else 0))) +
    (∑ a : Incidence E, (
      (if a = d then (G.cubicExpansion).contrib x (.inr a) false else 0) +
      (if next G a = d then (G.cubicExpansion).contrib x (.inr a) true else 0))) = _
  simp only [h₁, h₂, h₃]
  rw [← sum_incidence (fun a : Incidence E =>
      if a = d then G.contrib (fun e => x (.inl e)) a.1 a.2 else 0)]
  simp [sum_add_distrib, next_eq]
  omega

/-- Every flow on the expansion projects to a flow on the original graph. -/
theorem isFlow_of_cubicExpansion (x : E ⊕ Incidence E → ℤ)
    (hx : G.cubicExpansion.IsFlow x) :
    G.IsFlow (fun e => x (.inl e)) := by
  classical
  intro v
  rw [net_fibre]
  have h := Finset.sum_congr (s₁ := (univ : Finset (Fibre G v))) rfl
    (fun a _ => hx a.val)
  simp only [sum_const_zero, expansion_net, prev_fibre, sum_sub_distrib, sum_add_distrib] at h
  rw [Equiv.sum_comp (fibreRotate G v).symm (fun a => x (.inr a.val))] at h
  omega

/-- Modular conservation on the expanded graph projects to modular
conservation on the original graph, for any modulus. -/
theorem dvd_net_of_cubicExpansion (k : ℤ) (x : E ⊕ Incidence E → ℤ)
    (hx : ∀ d, k ∣ G.cubicExpansion.net x d) (v : V) :
    k ∣ G.net (fun e => x (.inl e)) v := by
  classical
  have hsum : (∑ a : Fibre G v, G.cubicExpansion.net x a.val) =
      G.net (fun e => x (.inl e)) v := by
    rw [G.net_fibre]
    simp only [expansion_net, prev_fibre, sum_sub_distrib, sum_add_distrib]
    rw [Equiv.sum_comp (fibreRotate G v).symm (fun a => x (.inr a.val))]
    omega
  rw [← hsum]
  exact Finset.dvd_sum (fun a _ => hx a.val)

private noncomputable def primitive (x : E → ℤ) (a : Incidence E) : ℤ :=
  let v := G.atVertex a
  let B : Fin (Fintype.card (Fibre G v)) → ℤ := fun i =>
    let b := (fibreIndex G v).symm i
    G.contrib x b.val.1 b.val.2
  partialSum B (fibreIndex G v ⟨a, rfl⟩)

omit [DecidableEq E] in
private lemma primitive_fibre (x : E → ℤ) (v : V) (a : Fibre G v) :
    primitive G x a.val =
      partialSum (fun i => let b := (fibreIndex G v).symm i; G.contrib x b.val.1 b.val.2)
        (fibreIndex G v a) := by
  rcases a with ⟨a, ha⟩
  subst v
  rfl

omit [DecidableEq E] in
private lemma primitive_spec (x : E → ℤ) (hx : G.IsFlow x) (a : Incidence E) :
    G.contrib x a.1 a.2 + primitive G x a - primitive G x (prev G a) = 0 := by
  classical
  let v := G.atVertex a
  let b : Fibre G v := ⟨a, rfl⟩
  change G.contrib x b.val.1 b.val.2 + primitive G x b.val - primitive G x (prev G b.val) = 0
  rw [prev_fibre G v b, primitive_fibre G x v b,
    primitive_fibre G x v ((fibreRotate G v).symm b)]
  let B : Fin (Fintype.card (Fibre G v)) → ℤ := fun i =>
    let z := (fibreIndex G v).symm i
    G.contrib x z.val.1 z.val.2
  have hB : ∑ i, B i = 0 := by
    calc
      _ = ∑ a : Fibre G v, G.contrib x a.val.1 a.val.2 :=
        Equiv.sum_comp (fibreIndex G v).symm (fun a => G.contrib x a.val.1 a.val.2)
      _ = _ := (G.net_fibre x v).symm.trans (hx v)
  have h := partialSum_spec B hB (fibreIndex G v b)
  simpa [B, fibreRotate] using h

/-- A nowhere-zero integer flow stays admissible under cubic expansion:
    use successive partial sums on each gadget cycle, then translate by a
    constant so that no new edge has value zero. -/
theorem flowAdmissible_cubicExpansion (h : G.FlowAdmissible) :
    G.cubicExpansion.FlowAdmissible := by
  classical
  rcases h with ⟨x, hx, hnz⟩
  let C : ℤ := ∑ a : Incidence E, (primitive G x a).natAbs
  let y : E ⊕ Incidence E → ℤ :=
    Sum.elim x (fun a => primitive G x a + C + 1)
  refine ⟨y, ?_, ?_⟩
  · intro d
    rw [expansion_net]
    change G.contrib x d.1 d.2 + (primitive G x d + C + 1) -
        (primitive G x (prev G d) + C + 1) = 0
    have hz := primitive_spec G x hx d
    omega
  · intro e
    cases e with
    | inl e => exact hnz e
    | inr a =>
        change primitive G x a + C + 1 ≠ 0
        have hC : (↑(primitive G x a).natAbs : ℤ) ≤ C :=
          single_le_sum (f := fun a => (↑(primitive G x a).natAbs : ℤ))
            (fun _ _ => Int.natCast_nonneg _) (mem_univ a)
        have ha : -primitive G x a ≤ (↑(primitive G x a).natAbs : ℤ) := by
          simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -primitive G x a))
        omega

theorem hasFlow_of_cubicExpansion {k : ℕ} (h : G.cubicExpansion.HasFlow k) : G.HasFlow k := by
  rcases h with ⟨x, hf, hr⟩
  exact ⟨fun e => x (.inl e), G.isFlow_of_cubicExpansion x hf, fun e => hr (.inl e)⟩

end SignedGraph
end Flow8
