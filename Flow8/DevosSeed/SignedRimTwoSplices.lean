import Flow8.DevosSeed.SignedRimSplice

/-! For two links, the two balanced splices jointly visit every vertex
of the perimeter, and both visit the interior of each link. -/

namespace Flow8.DevosSeed.LinkageObstruction.SignedRim

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (S : SignedRim G A 2)

private lemma two_terminals_between {i j : Fin 2} (hij : i ≠ j) (s t : Bool) (p : Fin 2 × Bool) :
    p = (i,s) ∨ p = (j,t) ∨ p = (i,!s) ∨ p = (j,!t) := by
  rcases p with ⟨h,b⟩
  have hEq : h = i ∨ h = j := by
    fin_cases h <;> fin_cases i <;> fin_cases j <;> simp_all
  rcases hEq with rfl | rfl
  · cases b <;> cases s <;> simp
  · cases b <;> cases t <;> simp

/-- A chosen perimeter vertex is on at least one of the two balanced
splices, and every terminal and subdivision vertex is on both. -/
theorem parity_even_splice_through_rim_index {i j : Fin 2} (hij : i ≠ j) (x : Fin S.rim.n)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∃ C X, C ⊆ A ∧ G.CircuitOn C X ∧ G.negativeParityOn C = 0 ∧
      (∀ v ∈ S.interior i ∪ S.interior j, v ∈ X) ∧
      (∀ t, S.terminal t ∈ X) ∧ S.rim.v x ∈ X := by
  classical
  let s := false
  have ha := S.alternate i j hij
  obtain ⟨t,hB,hD⟩ : ∃ t : Bool,
      InOpenCyclicArc (S.pos (i,s)) (S.pos (i,!s)) (S.pos (j,t)) ∧
      ¬ InOpenCyclicArc (S.pos (i,s)) (S.pos (i,!s)) (S.pos (j,!t)) := by
    by_cases hb : InOpenCyclicArc (S.pos (i,false)) (S.pos (i,true)) (S.pos (j,false))
    · exact ⟨false,hb,fun h => ha (propext (iff_of_true hb h))⟩
    · have hd : InOpenCyclicArc (S.pos (i,false)) (S.pos (i,true)) (S.pos (j,true)) := by
        by_contra hn
        exact ha (propext (iff_of_false hb hn))
      exact ⟨true,hd,hb⟩
  let a := S.pos (i,s)
  let b := S.pos (j,t)
  let c := S.pos (i,!s)
  let d := S.pos (j,!t)
  let R := rotateEquiv a
  let aa := R.symm a
  let bb := R.symm b
  let cc := R.symm c
  let dd := R.symm d
  have haa : aa.val = 0 := congrArg Fin.val (rotateEquiv_symm_start a)
  obtain ⟨hab,hbc,hcd⟩ : aa < bb ∧ bb < cc ∧ cc < dd := rotated_linear_order S.pos S.pos_inj hij s t hB hD
  have hlt₀ : aa.val < bb.val := hab
  have hlt₁ : bb.val < cc.val := hbc
  have hlt₂ : cc.val < dd.val := hcd
  have hlt₃ : ¬ dd.val ≤ aa.val := by omega
  have hop (u v w : Fin S.rim.n) : InOpenCyclicArc (R.symm u) (R.symm v) (R.symm w) ↔ InOpenCyclicArc u v w := by
    have hh := inOpenCyclicArc_rotate a (R.symm u) (R.symm v) (R.symm w)
    change InOpenCyclicArc (R (R.symm u)) (R (R.symm v)) (R (R.symm w)) ↔ _ at hh
    simpa only [Equiv.apply_symm_apply] using hh.symm
  have hclosed (u v w : Fin S.rim.n) : ArcVertexIndex (R.symm u) (R.symm v) (R.symm w) ↔ ArcVertexIndex u v w := by
    have hh := arcVertexIndex_rotate a (R.symm u) (R.symm v) (R.symm w)
    change ArcVertexIndex (R (R.symm u)) (R (R.symm v)) (R (R.symm w)) ↔ _ at hh
    simpa only [Equiv.apply_symm_apply] using hh.symm
  have hgaps (u : Fin 2 × Bool) :
      ¬ InOpenCyclicArc a b (S.pos u) ∧ ¬ InOpenCyclicArc c d (S.pos u) ∧
      ¬ InOpenCyclicArc b c (S.pos u) ∧ ¬ InOpenCyclicArc d a (S.pos u) := by
    suffices hn : ¬ InOpenCyclicArc aa bb (R.symm (S.pos u)) ∧ ¬ InOpenCyclicArc cc dd (R.symm (S.pos u)) ∧
        ¬ InOpenCyclicArc bb cc (R.symm (S.pos u)) ∧ ¬ InOpenCyclicArc dd aa (R.symm (S.pos u)) from
      ⟨fun h => hn.1 ((hop a b _).mpr h),fun h => hn.2.1 ((hop c d _).mpr h),
        fun h => hn.2.2.1 ((hop b c _).mpr h),fun h => hn.2.2.2 ((hop d a _).mpr h)⟩
    have hda : ¬ dd.val < aa.val := by omega
    have basic (z : Fin S.rim.n) (hz : z = aa ∨ z = bb ∨ z = cc ∨ z = dd) :
        ¬ InOpenCyclicArc aa bb z ∧ ¬ InOpenCyclicArc cc dd z ∧
          ¬ InOpenCyclicArc bb cc z ∧ ¬ InOpenCyclicArc dd aa z := by
      simp only [InOpenCyclicArc,Fin.lt_def,if_pos hlt₀,if_pos hlt₁,if_pos hlt₂,if_neg hda]
      rcases hz with h | h | h | h <;> have hh := congrArg Fin.val h <;> omega
    apply basic
    rcases two_terminals_between hij s t u with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hflip₀ : InOpenCyclicArc b d c := (hop b d c).mp (by
    change InOpenCyclicArc bb dd cc
    have hbd := hbc.trans hcd
    simpa only [InOpenCyclicArc,if_pos hbd] using And.intro hbc hcd)
  have hflip₁ : ¬ InOpenCyclicArc b d a := fun h => by
    have hh : InOpenCyclicArc bb dd aa := (hop b d a).mpr h
    have hbd := hbc.trans hcd
    simp only [InOpenCyclicArc,if_pos hbd] at hh
    exact not_lt_of_ge hab.le hh.1
  have hcover : (ArcVertexIndex b c x ∨ ArcVertexIndex d a x) ∨
      (ArcVertexIndex c d x ∨ ArcVertexIndex a b x) := by
    apply (or_congr (or_congr (hclosed b c x) (hclosed d a x))
      (or_congr (hclosed c d x) (hclosed a b x))).mp
    change (ArcVertexIndex bb cc (R.symm x) ∨ ArcVertexIndex dd aa (R.symm x)) ∨
      (ArcVertexIndex cc dd (R.symm x) ∨ ArcVertexIndex aa bb (R.symm x))
    simp only [ArcVertexIndex,ArcEdgeIndex,if_pos hlt₀.le,if_pos hlt₁.le,if_pos hlt₂.le,if_neg hlt₃,Fin.ext_iff]
    omega
  rcases hcover with hx | hx
  · obtain ⟨C,X,hCA,hC,hP,hIn,hTerm,hHit⟩ := S.oriented_adjacent_balanced_circuit hij s t hB hD
      (fun u => (hgaps u).1) (fun u => (hgaps u).2.1) hMax
    exact ⟨C,X,hCA,hC,hP,hIn,hTerm,hHit x hx⟩
  · have hflip₁' : ¬ InOpenCyclicArc (S.pos (j,t)) (S.pos (j,!t)) (S.pos (i,!(!s))) := by
      simpa only [Bool.not_not] using hflip₁
    have hg₁ (u : Fin 2 × Bool) : ¬ InOpenCyclicArc (S.pos (j,!t)) (S.pos (i,!(!s))) (S.pos u) := by
      simpa only [Bool.not_not] using (hgaps u).2.2.2
    obtain ⟨C,X,hCA,hC,hP,hIn,hTerm,hHit⟩ := S.oriented_adjacent_balanced_circuit hij.symm t (!s) hflip₀ hflip₁'
      (fun u => (hgaps u).2.2.1) hg₁ hMax
    refine ⟨C,X,hCA,hC,hP,fun v hv => hIn v (by simpa only [Finset.union_comm] using hv),hTerm,hHit x ?_⟩
    have hx' : ArcVertexIndex (S.pos (i,!s)) (S.pos (j,!t)) x ∨
        ArcVertexIndex (S.pos (i,!(!s))) (S.pos (j,t)) x := by simpa only [Bool.not_not] using hx
    exact hx'

end Flow8.DevosSeed.LinkageObstruction.SignedRim
