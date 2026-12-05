import Flow8.DevosSeed.LLZRotate
import Mathlib.Data.Fin.Tuple.Basic

/-! Insert one slot after a chosen circular index. Strict cyclic
comparisons of the original indices and their attachment labels
are preserved. -/
namespace Flow8.DevosSeed.CircleInterval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

/-- The slot following the displayed old edge. -/
abbrev insertedAfter {n : ℕ} (j : Fin n) : Fin (n+1) := j.succ

/-- An old index shifts if it is strictly after the insertion. -/
theorem val_insertedAfter_succAbove {n : ℕ} (j i : Fin n) :
    ((insertedAfter j).succAbove i).val = if i.val ≤ j.val then i.val else i.val+1 := by
  by_cases h : i.val ≤ j.val
  · exact (congrArg Fin.val (Fin.succAbove_succ_of_le j i h)).trans (if_pos h).symm
  · have hh : j < i := lt_of_not_ge h
    exact (congrArg Fin.val (Fin.succAbove_succ_of_lt j i hh)).trans (if_neg h).symm

theorem next_before_inserted {n : ℕ} (j : Fin n) :
    next ((insertedAfter j).succAbove j) = insertedAfter j := by
  apply Fin.ext
  have hj := j.isLt
  simp only [next,val_insertedAfter_succAbove,le_refl,if_true,Fin.val_succ,Fin.val_mk]
  split_ifs <;> omega

theorem next_of_inserted {n : ℕ} (j : Fin n) :
    next (insertedAfter j) = (insertedAfter j).succAbove (next j) := by
  apply Fin.ext
  have hj := j.isLt
  simp only [val_insertedAfter_succAbove,next,Fin.val_succ,Fin.val_mk]
  split_ifs <;> omega

theorem next_old_of_ne_inserted {n : ℕ} (j i : Fin n) (hne : i ≠ j) :
    next ((insertedAfter j).succAbove i) = (insertedAfter j).succAbove (next i) := by
  apply Fin.ext
  have h := fun (h : i.val = j.val) => hne (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  simp only [val_insertedAfter_succAbove,next,Fin.val_mk]
  split_ifs <;> omega

theorem NonInterlacing.congr_labels {n : ℕ} {T U : Type*}
    {L : Fin n → T} {M : Fin n → U} (h : NonInterlacing L)
    (hEq : ∀ i j, M i = M j ↔ L i = L j) : NonInterlacing M := by
  intro i j k l hij hjk hkl hik hjl
  exact (hEq i j).mpr (h i j k l hij hjk hkl ((hEq i k).mp hik) ((hEq j l).mp hjl))

/-- Inserting a fresh label is harmless when it never equals an
existing label. The existing labels need only agree up to equality. -/
theorem NonInterlacing.insert_isolated {n : ℕ} {T U : Type*}
    {L : Fin n → T} {M : Fin (n+1) → U} (h : NonInterlacing L) (r : Fin (n+1))
    (hEq : ∀ i j, M (r.succAbove i) = M (r.succAbove j) ↔ L i = L j)
    (hFresh : ∀ i, M r ≠ M (r.succAbove i)) : NonInterlacing M := by
  have keep {x y : Fin (n+1)} (hxy : x ≠ y) (hE : M x = M y) :
      x ≠ r ∧ y ≠ r := by
    constructor
    · intro hx
      subst x
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hxy.symm
      exact hFresh j (hj.symm ▸ hE)
    · intro hy
      subst y
      obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hxy
      exact hFresh i (hi.symm ▸ hE.symm)
  intro i j k l hij hjk hkl hik hjl
  have hK := keep (ne_of_lt (hij.trans hjk)) hik
  have hL := keep (ne_of_lt (hjk.trans hkl)) hjl
  obtain ⟨i',rfl⟩ := Fin.exists_succAbove_eq hK.1
  obtain ⟨j',rfl⟩ := Fin.exists_succAbove_eq hL.1
  obtain ⟨k',rfl⟩ := Fin.exists_succAbove_eq hK.2
  obtain ⟨l',rfl⟩ := Fin.exists_succAbove_eq hL.2
  exact (hEq i' j').mpr (h i' j' k' l'
    (Fin.succAbove_lt_succAbove_iff.mp hij) (Fin.succAbove_lt_succAbove_iff.mp hjk)
    (Fin.succAbove_lt_succAbove_iff.mp hkl) ((hEq i' k').mp hik) ((hEq j' l').mp hjl))

end Flow8.DevosSeed.CircleInterval

namespace Flow8.DevosSeed.LinkageObstruction

theorem inOpenCyclicArc_map_iff {n m : ℕ} {f : Fin n → Fin m}
    (hf : StrictMono f) (a b x : Fin n) :
    InOpenCyclicArc (f a) (f b) (f x) ↔ InOpenCyclicArc a b x := by
  simp only [InOpenCyclicArc,hf.lt_iff_lt]

theorem Alternating.map {k n m : ℕ} {p : Fin k × Bool → Fin n}
    (h : Alternating p) {f : Fin n → Fin m} (hf : StrictMono f) :
    Alternating (f ∘ p) := by
  intro i j hij hE
  have h₀ := inOpenCyclicArc_map_iff hf (p (i,false)) (p (i,true)) (p (j,false))
  have h₁ := inOpenCyclicArc_map_iff hf (p (i,false)) (p (i,true)) (p (j,true))
  exact h i j hij (propext (h₀.symm.trans ((Iff.of_eq hE).trans h₁)))

end Flow8.DevosSeed.LinkageObstruction
