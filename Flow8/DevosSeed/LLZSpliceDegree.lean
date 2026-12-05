import Flow8.DevosSeed.LLZSpliceGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! Incidence degree in a splice. Old endpoints away from the replaced
vertex preserve all their old incidences, while each local endpoint
receives its local incidences and exactly the old hinges allocated to it. -/

namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {W J U L : Type*} [DecidableEq W] [DecidableEq U] [Fintype J] [Fintype L]
variable (H : SignedGraph W J) (F : SignedGraph U L) (x : W)
variable (hinge : ∀ (e : J) (b : Bool), H.vertex e b = x → U)

/-- The concrete old incidences attached to a specified local vertex. -/
noncomputable def hingeIncidences (u : U) : Finset (Incidence J) := by
  classical
  exact Finset.univ.filter fun a => ∃ h : H.vertex a.1 a.2 = x, hinge a.1 a.2 h = u

@[simp] theorem mem_hingeIncidences (u : U) (a : Incidence J) :
    a ∈ H.hingeIncidences x hinge u ↔ ∃ h : H.vertex a.1 a.2 = x, hinge a.1 a.2 h = u := by
  classical
  simp [hingeIncidences]

private theorem degree_splice_split (v : RefinedVertices x U) :
    (H.spliceVertex F x hinge).degree v =
      (Finset.univ.filter (fun a : Incidence J => H.spliceOldEnd x hinge a.1 a.2 = v)).card +
      (Finset.univ.filter (fun a : Incidence L => Sum.inr (F.atVertex a) = v)).card := by
  classical
  let old := fun a : Incidence J => if H.spliceOldEnd x hinge a.1 a.2 = v then (1 : ℕ) else 0
  let new := fun a : Incidence L => if Sum.inr (F.atVertex a) = v then (1 : ℕ) else 0
  let all := fun a : Incidence (J ⊕ L) => if (H.spliceVertex F x hinge).atVertex a = v then
    (1 : ℕ) else 0
  simp only [degree,Finset.card_filter]
  change (∑ a, all a) = (∑ a, old a) + ∑ a, new a
  calc
    _ = ∑ a : Incidence J ⊕ Incidence L, Sum.elim old new a := by
      apply Fintype.sum_equiv (Equiv.sumProdDistrib J L Bool)
      rintro ⟨e | e,b⟩ <;> rfl
    _ = _ := Fintype.sum_sum_type _

/-- A vertex outside the selected fibre keeps its exact degree. -/
theorem spliceVertex_degree_outer (v : {w : W // w ≠ x}) :
    (H.spliceVertex F x hinge).degree (.inl v) = H.degree v.val := by
  classical
  rw [H.degree_splice_split F x hinge]
  have hNew : Finset.univ.filter (fun a : Incidence L => Sum.inr (F.atVertex a) = Sum.inl v) = ∅ := by
    simp
  rw [hNew,Finset.card_empty,add_zero]
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change H.spliceOldEnd x hinge a.1 a.2 = Sum.inl v ↔ H.vertex a.1 a.2 = v.val
  by_cases ha : H.vertex a.1 a.2 = x
  · rw [H.spliceOldEnd_inr hinge _ _ ha]
    simp [ha,Ne.symm v.property]
  · rw [H.spliceOldEnd_inl hinge _ _ ha]
    exact ⟨fun h => congrArg Subtype.val (Sum.inl.inj h),
      fun h => congrArg Sum.inl (Subtype.ext h)⟩

/-- A local vertex has its original local degree plus the number of
old incidences allocated to it, counted with their actual edge IDs. -/
theorem spliceVertex_degree_inner (u : U) :
    (H.spliceVertex F x hinge).degree (.inr u) =
      F.degree u + (H.hingeIncidences x hinge u).card := by
  classical
  rw [H.degree_splice_split F x hinge,Nat.add_comm]
  congr 1
  · apply congrArg Finset.card
    ext a
    simp [degree]
  · apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,H.mem_hingeIncidences]
    by_cases ha : H.vertex a.1 a.2 = x
    · rw [H.spliceOldEnd_inr hinge _ _ ha]
      simp [ha]
    · rw [H.spliceOldEnd_inl hinge _ _ ha]
      simp [ha]

theorem hingeIncidences_card_le_degree (u : U) :
    (H.hingeIncidences x hinge u).card ≤ H.degree x := by
  classical
  apply Finset.card_le_card
  intro a ha
  obtain ⟨h,_⟩ := (H.mem_hingeIncidences x hinge u a).mp ha
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,atVertex]
  exact h

/-- Local port allocations on distinct local vertices use at most one
old incidence per vertex. -/
theorem hingeIncidences_card_le_one
    (hInj : Function.Injective (fun a : {p : Incidence J // H.atVertex p = x} =>
      hinge a.val.1 a.val.2 a.property)) (u : U) :
    (H.hingeIncidences x hinge u).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha'⟩ := (H.mem_hingeIncidences x hinge u a).mp ha
  obtain ⟨hb,hb'⟩ := (H.mem_hingeIncidences x hinge u b).mp hb
  have hEq := hInj (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) (ha'.trans hb'.symm)
  exact congrArg Subtype.val hEq

end Flow8.SignedGraph
