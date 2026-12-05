import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Tauto
import Mathlib.SetTheory.Cardinal.NatCard

/-! Counting with forced zero entries. These lemmas implement the finite
inclusion-exclusion argument used in the ordinary root-pinning theorem. -/

namespace Flow8.DevosSeed

open scoped BigOperators
open Classical

private noncomputable def pattern {X E : Type*} [Fintype X]
    (p : X → Prop) (zeroAt : X → E → Prop) (Z N : Finset E) : Finset X := by
  classical
  exact Finset.univ.filter fun x => p x ∧
    (∀ e ∈ Z, zeroAt x e) ∧ (∀ e ∈ N, ¬ zeroAt x e)

private theorem mem_pattern {X E : Type*} [Fintype X]
    (p : X → Prop) (zeroAt : X → E → Prop) (Z N : Finset E) (x : X) :
    x ∈ pattern p zeroAt Z N ↔
      p x ∧ (∀ e ∈ Z, zeroAt x e) ∧ (∀ e ∈ N, ¬ zeroAt x e) := by
  classical
  simp [pattern]

private theorem pattern_count_partition {X E : Type*} [Fintype X] [DecidableEq E]
    (p : X → Prop) (zeroAt : X → E → Prop) (Z N : Finset E) (e : E) :
    (pattern p zeroAt (insert e Z) N).card +
      (pattern p zeroAt Z (insert e N)).card =
      (pattern p zeroAt Z N).card := by
  classical
  let s := pattern p zeroAt Z N
  have h₀ : pattern p zeroAt (insert e Z) N = s.filter (fun x => zeroAt x e) := by
    ext x
    simp only [s, Finset.mem_filter, mem_pattern, Finset.forall_mem_insert]
    tauto
  have h₁ : pattern p zeroAt Z (insert e N) = s.filter (fun x => ¬ zeroAt x e) := by
    ext x
    simp only [s, Finset.mem_filter, mem_pattern, Finset.forall_mem_insert]
    tauto
  rw [h₀,h₁]
  exact Finset.card_filter_add_card_filter_not _

/-- Equality of counts for every set of prescribed zeros determines the
count after imposing nonzero conditions at any other set of coordinates. -/
theorem exists_nonzero_of_zeroPatternCounts {X E : Type*} [Fintype X] [DecidableEq E]
    (p q : X → Prop) (zeroAt : X → E → Prop)
    (h : ∀ Z : Finset E,
      Nat.card {x : X // p x ∧ ∀ e ∈ Z, zeroAt x e} =
        Nat.card {x : X // q x ∧ ∀ e ∈ Z, zeroAt x e})
    (N : Finset E) :
    (∃ x, p x ∧ ∀ e ∈ N, ¬ zeroAt x e) ↔
      ∃ x, q x ∧ ∀ e ∈ N, ¬ zeroAt x e := by
  classical
  have h' (Z : Finset E) :
      (pattern p zeroAt Z ∅).card = (pattern q zeroAt Z ∅).card := by
    have hp : Nat.card {x : X // p x ∧ ∀ e ∈ Z, zeroAt x e} =
        (pattern p zeroAt Z ∅).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext x
      simp [mem_pattern]
    have hq : Nat.card {x : X // q x ∧ ∀ e ∈ Z, zeroAt x e} =
        (pattern q zeroAt Z ∅).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext x
      simp [mem_pattern]
    exact hp.symm.trans ((h Z).trans hq)
  have hNZ (N : Finset E) (Z : Finset E) :
      (pattern p zeroAt Z N).card = (pattern q zeroAt Z N).card := by
    induction N using Finset.induction_on generalizing Z with
    | empty => exact h' Z
    | insert e N he ih =>
      have hp := pattern_count_partition p zeroAt Z N e
      have hq := pattern_count_partition q zeroAt Z N e
      rw [ih (insert e Z), ih Z] at hp
      omega
  have hcard := hNZ N ∅
  constructor <;> rintro ⟨x,hx,hN⟩
  · have hn : 0 < (pattern p zeroAt ∅ N).card :=
      Finset.card_pos.mpr ⟨x, (mem_pattern p zeroAt ∅ N x).mpr ⟨hx,by simp,hN⟩⟩
    rw [hcard] at hn
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hn
    exact ⟨y, (mem_pattern q zeroAt ∅ N y).mp hy |>.1,
      (mem_pattern q zeroAt ∅ N y).mp hy |>.2.2⟩
  · have hn : 0 < (pattern q zeroAt ∅ N).card :=
      Finset.card_pos.mpr ⟨x, (mem_pattern q zeroAt ∅ N x).mpr ⟨hx,by simp,hN⟩⟩
    rw [← hcard] at hn
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hn
    exact ⟨y, (mem_pattern p zeroAt ∅ N y).mp hy |>.1,
      (mem_pattern p zeroAt ∅ N y).mp hy |>.2.2⟩

/-- A proper nonempty part of a list of at most three nonzero
group elements summing to zero cannot sum to zero itself. -/
theorem small_zero_sum_subset_iff {E A : Type*} [DecidableEq E] [AddCommGroup A]
    (T U : Finset E) (hUT : U ⊆ T) (hT : T.card ≤ 3)
    (f : E → A) (hf : ∀ e ∈ T, f e ≠ 0) (hf0 : ∑ e ∈ T, f e = 0) :
    (∑ e ∈ U, f e = 0) ↔ U = ∅ ∨ U = T := by
  constructor
  · intro hU0
    by_cases hU : U = ∅
    · exact Or.inl hU
    by_cases hEq : U = T
    · exact Or.inr hEq
    exfalso
    have huc : 0 < U.card := Nat.pos_of_ne_zero (fun h => hU (Finset.card_eq_zero.mp h))
    have hor : U.card = 1 ∨ (T \ U).card = 1 := by
      have ht := Finset.card_sdiff_add_card_eq_card hUT
      have hn : (T \ U).card ≠ 0 := by
        intro h
        apply hEq
        apply Finset.Subset.antisymm hUT
        intro e he
        by_contra hh
        have hmem : e ∈ T \ U := Finset.mem_sdiff.mpr ⟨he,hh⟩
        rw [Finset.card_eq_zero.mp h] at hmem
        exact Finset.notMem_empty _ hmem
      omega
    rcases hor with hor | hor
    · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp hor
      have he : e ∈ T := hUT (Finset.mem_singleton_self _)
      apply hf e he
      simpa using hU0
    · have hsum := Finset.sum_sdiff (f := f) hUT
      rw [hf0,hU0,add_zero] at hsum
      obtain ⟨e,he⟩ := Finset.card_eq_one.mp hor
      have hx : e ∈ T := (Finset.mem_sdiff.mp (he ▸ Finset.mem_singleton_self _)).1
      apply hf e hx
      simpa [he] using hsum
  · rintro (rfl | rfl) <;> simp [hf0]

end Flow8.DevosSeed
