-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.IsAFlow
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.reverseEdge
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.reverseFlow
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

open scoped BigOperators

/--
# lean-constellation target

Let G be a finite directed multigraph with global edge type E, let A be an additive commutative
group, let f : E → A be an A-valued edge function, and let e be an admissible selected edge of G for
the construction reverseEdge G e. If f is an A-flow on G, then the value-side update reverseFlow f e
is an A-flow on the edge-reversed graph reverseEdge G e. Equivalently, IsAFlow G f implies IsAFlow
(reverseEdge G e) (reverseFlow f e), where reverseEdge swaps the source and target of e on the same
underlying edge carrier and reverseFlow replaces f e by -f e.
-/
theorem reverseEdge_preserves_IsAFlow
    {α β A : Type*} [DecidableEq β] [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) (e : β)
    (he : e ∈ G.toGraph.edgeSet) (hf : IsAFlow G f) :
    IsAFlow (reverseEdge G e) (reverseFlow f e) := by
  unfold IsAFlow at hf ⊢
  intro v
  let O : Finset β := Set.Finite.toFinset (finite_outStar G v)
  let I : Finset β := Set.Finite.toFinset (finite_inStar G v)
  let Or : Finset β :=
    Set.Finite.toFinset (finite_outStar (reverseEdge G e) v)
  let Ir : Finset β :=
    Set.Finite.toFinset (finite_inStar (reverseEdge G e) v)
  change (∑ x ∈ Or, reverseFlow f e x) = ∑ x ∈ Ir, reverseFlow f e x
  have hflow : (∑ x ∈ O, f x) = ∑ x ∈ I, f x := by
    simpa [O, I] using hf v
  have hO_mem (x : β) :
      x ∈ O ↔ x ∈ G.toGraph.edgeSet ∧ G.source x = v := by
    dsimp [O]
    rw [Set.Finite.mem_toFinset]
    exact mem_outStar G v x
  have hI_mem (x : β) :
      x ∈ I ↔ x ∈ G.toGraph.edgeSet ∧ G.target x = v := by
    dsimp [I]
    rw [Set.Finite.mem_toFinset]
    exact mem_inStar G v x
  have hOr_mem (x : β) :
      x ∈ Or ↔
        x ∈ G.toGraph.edgeSet ∧
          (if x = e then G.target e else G.source x) = v := by
    dsimp [Or]
    rw [Set.Finite.mem_toFinset]
    simpa [reverseEdge] using (mem_outStar (reverseEdge G e) v x)
  have hIr_mem (x : β) :
      x ∈ Ir ↔
        x ∈ G.toGraph.edgeSet ∧
          (if x = e then G.source e else G.target x) = v := by
    dsimp [Ir]
    rw [Set.Finite.mem_toFinset]
    simpa [reverseEdge] using (mem_inStar (reverseEdge G e) v x)
  have hsum_mem {s : Finset β} (hes : e ∈ s) :
      (∑ x ∈ s, reverseFlow f e x) =
        (∑ x ∈ s.erase e, f x) + (-f e) := by
    calc
      (∑ x ∈ s, reverseFlow f e x) =
          (∑ x ∈ s.erase e, reverseFlow f e x) + reverseFlow f e e := by
            symm
            exact Finset.sum_erase_add s (reverseFlow f e) hes
      _ = (∑ x ∈ s.erase e, f x) + (-f e) := by
        have hsum :
            (∑ x ∈ s.erase e, reverseFlow f e x) =
              ∑ x ∈ s.erase e, f x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
          simp [reverseFlow, hxe]
        rw [hsum]
        simp [reverseFlow]
  have hsum_not_mem {s : Finset β} (hes : e ∉ s) :
      (∑ x ∈ s, reverseFlow f e x) = ∑ x ∈ s, f x := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxe : x ≠ e := by
      intro hxe
      apply hes
      simpa [hxe] using hx
    simp [reverseFlow, hxe]
  have hsum_insert {s : Finset β} (hes : e ∉ s) :
      (∑ x ∈ insert e s, reverseFlow f e x) =
        (-f e) + ∑ x ∈ s, f x := by
    calc
      (∑ x ∈ insert e s, reverseFlow f e x) =
          (∑ x ∈ (insert e s).erase e, f x) + (-f e) :=
        hsum_mem (Finset.mem_insert_self e s)
      _ = (-f e) + ∑ x ∈ s, f x := by
        simp [hes, add_comm]
  by_cases hs : G.source e = v
  · by_cases ht : G.target e = v
    · have hOe : e ∈ O := (hO_mem e).2 ⟨he, hs⟩
      have hIe : e ∈ I := (hI_mem e).2 ⟨he, ht⟩
      have hOr : Or = O := by
        apply Finset.ext
        intro x
        rw [hOr_mem x, hO_mem x]
        by_cases hxe : x = e <;> simp [hxe, hs, ht]
      have hIr : Ir = I := by
        apply Finset.ext
        intro x
        rw [hIr_mem x, hI_mem x]
        by_cases hxe : x = e <;> simp [hxe, hs, ht]
      have herase : (∑ x ∈ O.erase e, f x) = ∑ x ∈ I.erase e, f x := by
        exact add_right_cancel (b := f e) <| by
          calc
            (∑ x ∈ O.erase e, f x) + f e = ∑ x ∈ O, f x :=
              Finset.sum_erase_add O f hOe
            _ = ∑ x ∈ I, f x := hflow
            _ = (∑ x ∈ I.erase e, f x) + f e :=
              (Finset.sum_erase_add I f hIe).symm
      rw [hOr, hIr]
      calc
        (∑ x ∈ O, reverseFlow f e x) =
            (∑ x ∈ O.erase e, f x) + (-f e) := hsum_mem hOe
        _ = (∑ x ∈ I.erase e, f x) + (-f e) := by rw [herase]
        _ = ∑ x ∈ I, reverseFlow f e x := (hsum_mem hIe).symm
    · have hOe : e ∈ O := (hO_mem e).2 ⟨he, hs⟩
      have hIne : e ∉ I := by
        intro h
        exact ht ((hI_mem e).1 h).2
      have hOr : Or = O.erase e := by
        apply Finset.ext
        intro x
        rw [hOr_mem x]
        simp only [Finset.mem_erase]
        rw [hO_mem x]
        by_cases hxe : x = e <;> simp [hxe, hs, ht, he]
      have hIr : Ir = insert e I := by
        apply Finset.ext
        intro x
        rw [hIr_mem x]
        simp only [Finset.mem_insert]
        rw [hI_mem x]
        by_cases hxe : x = e <;> simp [hxe, hs, ht, he]
      have hrel : (∑ x ∈ O.erase e, f x) + f e = ∑ x ∈ I, f x := by
        calc
          (∑ x ∈ O.erase e, f x) + f e = ∑ x ∈ O, f x :=
            Finset.sum_erase_add O f hOe
          _ = ∑ x ∈ I, f x := hflow
      rw [hOr, hIr]
      calc
        (∑ x ∈ O.erase e, reverseFlow f e x) = ∑ x ∈ O.erase e, f x :=
          hsum_not_mem (by simp)
        _ = (-f e) + ∑ x ∈ I, f x := by
          rw [← hrel]
          simp [add_comm, add_left_comm]
        _ = ∑ x ∈ insert e I, reverseFlow f e x :=
          (hsum_insert hIne).symm
  · by_cases ht : G.target e = v
    · have hIee : e ∈ I := (hI_mem e).2 ⟨he, ht⟩
      have hOne : e ∉ O := by
        intro h
        exact hs ((hO_mem e).1 h).2
      have hOr : Or = insert e O := by
        apply Finset.ext
        intro x
        rw [hOr_mem x]
        simp only [Finset.mem_insert]
        rw [hO_mem x]
        by_cases hxe : x = e <;> simp [hxe, hs, ht, he]
      have hIr : Ir = I.erase e := by
        apply Finset.ext
        intro x
        rw [hIr_mem x]
        simp only [Finset.mem_erase]
        rw [hI_mem x]
        by_cases hxe : x = e <;> simp [hxe, hs, ht, he]
      have hrel : (∑ x ∈ I.erase e, f x) + f e = ∑ x ∈ O, f x := by
        calc
          (∑ x ∈ I.erase e, f x) + f e = ∑ x ∈ I, f x :=
            Finset.sum_erase_add I f hIee
          _ = ∑ x ∈ O, f x := hflow.symm
      rw [hOr, hIr]
      calc
        (∑ x ∈ insert e O, reverseFlow f e x) =
            (-f e) + ∑ x ∈ O, f x := hsum_insert hOne
        _ = ∑ x ∈ I.erase e, f x := by
          rw [← hrel]
          simp [add_comm, add_left_comm]
        _ = ∑ x ∈ I.erase e, reverseFlow f e x :=
          (hsum_not_mem (by simp)).symm
    · have hOne : e ∉ O := by
        intro h
        exact hs ((hO_mem e).1 h).2
      have hIne : e ∉ I := by
        intro h
        exact ht ((hI_mem e).1 h).2
      have hOr : Or = O := by
        apply Finset.ext
        intro x
        rw [hOr_mem x, hO_mem x]
        by_cases hxe : x = e <;> simp [hxe, hs, ht]
      have hIr : Ir = I := by
        apply Finset.ext
        intro x
        rw [hIr_mem x, hI_mem x]
        by_cases hxe : x = e <;> simp [hxe, hs, ht]
      rw [hOr, hIr]
      calc
        (∑ x ∈ O, reverseFlow f e x) = ∑ x ∈ O, f x := hsum_not_mem hOne
        _ = ∑ x ∈ I, f x := hflow
        _ = ∑ x ∈ I, reverseFlow f e x := (hsum_not_mem hIne).symm
