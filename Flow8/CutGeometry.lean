import Flow8.Partition
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

/-- Boundary sizes of two disjoint parts add, except that an internal
connection between the two parts is counted twice rather than zero times. -/
theorem cut_union_card [DecidableEq E] (Y Z : Finset V) (h : Disjoint Y Z) :
    (G.boundary Y).card + (G.boundary Z).card =
    (G.boundary (Y ∪ Z)).card + 2 * ((G.boundary Y) ∩ (G.boundary Z)).card := by
  classical
  have hi : (G.boundary Y) ∩ (G.boundary Z) =
      Finset.univ.filter fun e =>
        ((G.vertex e false ∈ Y) ≠ (G.vertex e true ∈ Y)) ∧
        ((G.vertex e false ∈ Z) ≠ (G.vertex e true ∈ Z)) := by
    ext e
    simp [boundary]
  rw [hi]
  unfold boundary
  simp only [Finset.card_filter, two_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Finset.mem_union]
  have h₀ (hy : G.vertex e false ∈ Y) (hz : G.vertex e false ∈ Z) : False :=
    Finset.disjoint_left.mp h hy hz
  have h₁ (hy : G.vertex e true ∈ Y) (hz : G.vertex e true ∈ Z) : False :=
    Finset.disjoint_left.mp h hy hz
  by_cases hy₀ : G.vertex e false ∈ Y <;> by_cases hy₁ : G.vertex e true ∈ Y <;>
    by_cases hz₀ : G.vertex e false ∈ Z <;> by_cases hz₁ : G.vertex e true ∈ Z <;>
    simp_all

variable [Fintype V]

/-- Minimality means that every nonempty strict subshore has at least three
exits in the ambient connected graph. -/
theorem small_shore_strict_boundary_ge_three (hc : G.underlying.Connected)
    {P Y : Finset V} (hP : G.CutPiece P) (hY : Y.Nonempty) (hYP : Y ⊂ P) :
    3 ≤ (G.boundary Y).card := by
  have hproper : Y ≠ Finset.univ := by
    intro he
    apply hP.1.2.1
    apply Finset.eq_univ_of_forall
    intro v
    exact hYP.le (he.symm ▸ Finset.mem_univ v)
  have hpos := G.boundary_card_pos_of_connected hc hY hproper
  by_contra h
  exact hP.2 Y hYP ⟨hY, hproper, by omega⟩

/-- Removing one internal edge cannot disconnect a double cut-piece.
The two-or-more internal crossing edges are represented here as the
intersection of the original-graph cuts of the complementary shores. -/
theorem double_internal_cut_ge_two [DecidableEq E] (hc : G.underlying.Connected)
    {P Y : Finset V} (hP : G.CutPiece P) (hcut : (G.boundary P).card = 2)
    (hY : Y.Nonempty) (hYP : Y ⊂ P) :
    2 ≤ ((G.boundary Y) ∩ (G.boundary (P \ Y))).card := by
  classical
  have hZ : (P \ Y).Nonempty := Finset.sdiff_nonempty.mpr
    (fun h => (ne_of_lt hYP) (Finset.Subset.antisymm hYP.le h))
  have hZP : P \ Y ⊂ P := Finset.sdiff_ssubset hYP.le hY
  have hd : Disjoint Y (P \ Y) := Finset.disjoint_left.mpr
    (fun _ hy hz => (Finset.mem_sdiff.mp hz).2 hy)
  have hl := G.small_shore_strict_boundary_ge_three hc hP hY hYP
  have hr := G.small_shore_strict_boundary_ge_three hc hP hZ hZP
  have h := G.cut_union_card Y (P \ Y) hd
  rw [Finset.union_sdiff_of_subset hYP.le, hcut] at h
  omega

end Flow8.SignedGraph
