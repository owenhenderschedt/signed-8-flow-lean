import Flow8.DevosSeed.LLZCycle
import Flow8.DevosSeed.CrossedChord

/-! Treat the ordered boundary certificate as a concrete circuit. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval
open Flow8.SignedGraph

set_option linter.unusedSectionVars false

/-- A full turn missing the edge after `j` consists of all the other
edge indices. Its closed vertex arc is the entire circle. -/
theorem arc_around_missing_step {n : ℕ} (j i : Fin n) :
    ArcEdgeIndex (next j) j i ↔ i ≠ j := by
  rw [← Fin.val_ne_iff]
  have hj := j.isLt
  have hi := i.isLt
  by_cases h : j.val + 1 = n
  · have hn : (next j).val = 0 := by rw [next]; simp [h]
    rw [ArcEdgeIndex, hn, if_pos (Nat.zero_le _)]
    simp only [Nat.zero_le, true_and]
    have hι : i.val ≤ j.val := by omega
    exact lt_iff_le_and_ne.trans (and_iff_right hι)
  · have hn : (next j).val = j.val + 1 := by rw [next]; simp [h]
    rw [ArcEdgeIndex, hn, if_neg (by omega : ¬ j.val + 1 ≤ j.val)]
    omega

theorem vertex_around_missing_step {n : ℕ} (j i : Fin n) : ArcVertexIndex (next j) j i := by
  classical
  exact Or.imp_left (arc_around_missing_step j i).mpr (Classical.em (i = j)).symm

section

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (G : SignedGraph V E)

/-- The actual edge and vertex sets of an indexed boundary form a
concrete circuit. No ordered labels are lost in this conversion. -/
theorem circuitOn_of_circular_indices {n : ℕ} (c : Fin n → V) (eAt : Fin n → E)
    (hV : Function.Injective c) (hE : Function.Injective eAt)
    (hStep : ∀ j, ∃ b : Bool, G.vertex (eAt j) b = c j ∧ G.vertex (eAt j) (!b) = c (next j))
    (hn : 0 < n) :
    G.CircuitOn (Finset.univ.image eAt) (Finset.univ.image c) := by
  classical
  let j : Fin n := ⟨0,hn⟩
  obtain ⟨p,hp,_,hpE,hpV⟩ := exists_circular_simple_arc G c eAt hV hE hStep (next j) j
  obtain ⟨b,h₀,h₁⟩ := hStep j
  let q : G.ActualWalk (G.vertex (eAt j) b) (G.vertex (eAt j) (!b)) := p.reverse.cast h₀.symm h₁.symm
  have hqV : q.vertices.Nodup := by simpa [q] using hp
  have hqN : eAt j ∉ q.edges := by
    intro h
    obtain ⟨i,hi,heq⟩ := (hpE _).mp (by simpa [q] using h)
    exact (arc_around_missing_step j i).mp hi (hE heq)
  have h := G.circuitOn_close_actual_walk (eAt j) b q hqV hqN
  have hE' : insert (eAt j) q.edges.toFinset = Finset.univ.image eAt := by
    ext e
    simp only [Finset.mem_insert,List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and]
    have hq (e : E) : e ∈ q.edges ↔ e ∈ p.edges := by simp [q]
    rw [hq,hpE]
    constructor
    · rintro (rfl | ⟨i,_,rfl⟩)
      · exact ⟨j,rfl⟩
      · exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      by_cases he : i = j
      · exact Or.inl (congrArg eAt he)
      · exact Or.inr ⟨i,(arc_around_missing_step j i).mpr he,rfl⟩
  have hV' : q.vertices.toFinset = Finset.univ.image c := by
    ext v
    simp only [List.mem_toFinset,Finset.mem_image,Finset.mem_univ,true_and]
    have hq (v : V) : v ∈ q.vertices ↔ v ∈ p.vertices := by simp [q]
    rw [hq,hpV]
    exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,vertex_around_missing_step j i,h⟩⟩
  rwa [hE',hV'] at h

end

end Flow8.DevosSeed.LinkageObstruction
