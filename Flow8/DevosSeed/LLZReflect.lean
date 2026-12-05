import Flow8.DevosSeed.LLZRotate

/-! Reflection of a concrete ordered boundary, and orientation of the
local arc between the two prescribed splice hinges. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval

private theorem prev_rev_next {n : ℕ} (i : Fin n) : prev i.rev = (next i).rev := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h : i.val + 1 = n
  · have hr : (i.rev).val = 0 := by rw [Fin.val_rev]; omega
    have hn : (next i).val = 0 := by simp [next,h]
    change (if i.rev.val = 0 then n - 1 else i.rev.val - 1) = n - ((next i).val + 1)
    rw [if_pos hr,hn]
  · have hr : (i.rev).val ≠ 0 := by rw [Fin.val_rev]; omega
    have hn : (next i).val = i.val + 1 := by simp [next,h]
    change (if i.rev.val = 0 then n - 1 else i.rev.val - 1) = n - ((next i).val + 1)
    rw [if_neg hr,hn,Fin.val_rev]
    omega

private theorem inOpenCyclicArc_reflect {n : ℕ} (a b r : Fin n) :
    InOpenCyclicArc a.rev b.rev r.rev ↔ InOpenCyclicArc b a r := by
  simp only [InOpenCyclicArc,Fin.rev_lt_rev]
  by_cases h : b < a <;> simp [h, and_comm, or_comm]

private theorem inOpenCyclicArc_opposite {n : ℕ} {a b r : Fin n}
    (hab : a ≠ b) (hra : r ≠ a) (hrb : r ≠ b) :
    InOpenCyclicArc b a r ↔ ¬ InOpenCyclicArc a b r := by
  have he : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hea : r.val ≠ a.val := fun h => hra (Fin.ext h)
  have heb : r.val ≠ b.val := fun h => hrb (Fin.ext h)
  rcases lt_or_gt_of_ne hab with h | h
  · simp only [InOpenCyclicArc, if_pos h, if_neg (not_lt_of_ge h.le)]
    omega
  · simp only [InOpenCyclicArc, if_pos h, if_neg (not_lt_of_ge h.le)]
    omega

namespace OrderedBoundary

variable {V E : Type*} {G : Flow8.SignedGraph V E} {k : ℕ} {T : PairTerminals V k}
variable (B : OrderedBoundary G T)

/-- Reverse the boundary while keeping the same concrete perimeter
and the same complementary component classes. -/
noncomputable def reflect : OrderedBoundary G T := by
  let f : Fin B.length → Fin B.length := fun i => prev i.rev
  have hInj : Function.Injective f := by
    intro i j he
    apply Fin.rev_injective
    exact (next_prev i.rev).symm.trans ((congrArg next he).trans (next_prev j.rev))
  have hSur := Finite.surjective_of_injective hInj
  have hSet : {e : E | ∀ j, B.edgeAt (f j) ≠ e} = {e : E | ∀ j, B.edgeAt j ≠ e} := by
    ext e
    constructor
    · intro h j
      obtain ⟨i,rfl⟩ := hSur j
      exact h i
    · exact fun h i => h (f i)
  refine {
    length := B.length
    vertexAt := B.vertexAt ∘ Fin.rev
    edgeAt := B.edgeAt ∘ f
    vertexDistinct := B.vertexDistinct.comp Fin.rev_injective
    edgeDistinct := B.edgeDistinct.comp hInj
    step := ?_
    position := Fin.rev ∘ B.position
    positionDistinct := Fin.rev_injective.comp B.positionDistinct
    terminalAt := ?_
    alternate := ?_
    nonInterlacing := ?_ }
  · intro i
    obtain ⟨b,hs,ht⟩ := B.step (f i)
    refine ⟨!b,?_,?_⟩
    · change G.vertex (B.edgeAt (f i)) (!b) = B.vertexAt i.rev
      exact ht.trans (congrArg B.vertexAt (next_prev i.rev))
    · change G.vertex (B.edgeAt (f i)) (!!b) = B.vertexAt (next i).rev
      rw [Bool.not_not]
      exact hs.trans (congrArg B.vertexAt (prev_rev_next i))
  · intro i
    change B.vertexAt (B.position i).rev.rev = T i
    rw [Fin.rev_rev]
    exact B.terminalAt i
  · intro i j hij he
    let a := B.position (i,false)
    let b := B.position (i,true)
    let c := B.position (j,false)
    let d := B.position (j,true)
    have hAB : a ≠ b := fun h => Bool.false_ne_true (congrArg Prod.snd (B.positionDistinct h))
    have hCA : c ≠ a := fun h => hij (congrArg Prod.fst (B.positionDistinct h)).symm
    have hCB : c ≠ b := fun h => hij (congrArg Prod.fst (B.positionDistinct h)).symm
    have hDA : d ≠ a := fun h => hij (congrArg Prod.fst (B.positionDistinct h)).symm
    have hDB : d ≠ b := fun h => hij (congrArg Prod.fst (B.positionDistinct h)).symm
    have h₁ := (inOpenCyclicArc_reflect a b c).trans (inOpenCyclicArc_opposite hAB hCA hCB)
    have h₂ := (inOpenCyclicArc_reflect a b d).trans (inOpenCyclicArc_opposite hAB hDA hDB)
    have he' : ¬ InOpenCyclicArc a b c ↔ ¬ InOpenCyclicArc a b d :=
      h₁.symm.trans ((Iff.of_eq he).trans h₂)
    have hPos : InOpenCyclicArc a b c ↔ InOpenCyclicArc a b d := by
      simpa only [not_not] using (not_congr he')
    exact B.alternate i j hij (propext hPos)
  · change NonInterlacing (fun i => (G.underlyingOn {e | ∀ j, B.edgeAt (f j) ≠ e}).connectedComponentMk
      (B.vertexAt i.rev))
    rw [hSet]
    intro i j k l hij hjk hkl hik hjl
    have he := B.nonInterlacing l.rev k.rev j.rev i.rev
      (Fin.rev_lt_rev.mpr hkl) (Fin.rev_lt_rev.mpr hjk) (Fin.rev_lt_rev.mpr hij) hjl.symm hik.symm
    exact hik.trans (he.symm.trans hjl.symm)

@[simp] theorem position_reflect (t : Fin k × Bool) :
    B.reflect.position t = (B.position t).rev := rfl

theorem inOpen_positions_rotate (start : Fin B.length) (a b r : Fin k × Bool) :
    InOpenCyclicArc ((B.rotate start).position a) ((B.rotate start).position b)
      ((B.rotate start).position r) ↔ InOpenCyclicArc (B.position a) (B.position b) (B.position r) := by
  let e := rotateEquiv start
  have h (x : Fin k × Bool) :
      CircleInterval.rotate start (e.symm (B.position x)) = B.position x := e.apply_symm_apply _
  have he := inOpenCyclicArc_rotate start (e.symm (B.position a)) (e.symm (B.position b))
    (e.symm (B.position r))
  rw [h,h,h] at he
  exact he.symm

private theorem alternate_any_bits (D : OrderedBoundary G T) {p t : Fin k} (hpt : p ≠ t)
    (pBit d : Bool) :
    InOpenCyclicArc (D.position (p,pBit)) (D.position (p,!pBit)) (D.position (t,d)) ≠
      InOpenCyclicArc (D.position (p,pBit)) (D.position (p,!pBit)) (D.position (t,!d)) := by
  have hF : InOpenCyclicArc (D.position (p,false)) (D.position (p,true)) (D.position (t,d)) ≠
      InOpenCyclicArc (D.position (p,false)) (D.position (p,true)) (D.position (t,!d)) := by
    cases d
    · exact D.alternate p t hpt
    · exact (D.alternate p t hpt).symm
  cases pBit
  · exact hF
  · intro hRev
    have hAB : D.position (p,false) ≠ D.position (p,true) :=
      fun he => Bool.false_ne_true (congrArg Prod.snd (D.positionDistinct he))
    have hNe (b c : Bool) : D.position (t,b) ≠ D.position (p,c) :=
      fun he => hpt (congrArg Prod.fst (D.positionDistinct he)).symm
    have h₁ := inOpenCyclicArc_opposite hAB (hNe d false) (hNe d true)
    have h₂ := inOpenCyclicArc_opposite hAB (hNe (!d) false) (hNe (!d) true)
    have hn := h₁.symm.trans ((Iff.of_eq hRev).trans h₂)
    apply hF
    apply propext
    simpa only [not_not] using (not_congr hn)

/-- Orient and rotate the local two-pair boundary so that the
preserved prefix runs from the first hinge to the second hinge,
contains the intended new terminal, and leaves the third hinge on
the complementary arc. -/
theorem exists_splice_orientation (B : OrderedBoundary G T) {p t : Fin k} (hpt : p ≠ t) (pBit d : Bool) :
    ∃ (C : OrderedBoundary G T) (b : Fin C.length),
      (C.position (p,pBit)).val = 0 ∧ C.position (p,!pBit) = b ∧
      0 < b.val ∧ 0 < (C.position (t,d)).val ∧
      C.position (t,d) < b ∧ b < C.position (t,!d) := by
  classical
  have hBuild (D : OrderedBoundary G T)
      (hInside : InOpenCyclicArc (D.position (p,pBit)) (D.position (p,!pBit)) (D.position (t,d))) :
      ∃ (C : OrderedBoundary G T) (b : Fin C.length),
        (C.position (p,pBit)).val = 0 ∧ C.position (p,!pBit) = b ∧
        0 < b.val ∧ 0 < (C.position (t,d)).val ∧
        C.position (t,d) < b ∧ b < C.position (t,!d) := by
    let start := (p,pBit)
    let C := D.rotate (D.position start)
    let a := C.position start
    let b := C.position (p,!pBit)
    have hA : a.val = 0 := congrArg Fin.val (D.position_rotate_self start)
    have hAb : a ≠ b := by
      intro he
      have h := congrArg Prod.snd (C.positionDistinct he)
      cases pBit <;> contradiction
    have hB : 0 < b.val := by
      have hAB : a.val ≠ b.val := fun he => hAb (Fin.ext he)
      omega
    have hab : a < b := by omega
    have hIn := (D.inOpen_positions_rotate (D.position start) start (p,!pBit) (t,d)).mpr hInside
    have hAlt : InOpenCyclicArc a b (C.position (t,d)) ≠ InOpenCyclicArc a b (C.position (t,!d)) :=
      alternate_any_bits C hpt pBit d
    have hOut : ¬ InOpenCyclicArc a b (C.position (t,!d)) := by
      intro hh
      exact hAlt (propext ⟨fun _ => hh,fun _ => hIn⟩)
    have hA' : a ≠ C.position (t,!d) := fun he => hpt (congrArg Prod.fst (C.positionDistinct he))
    have hB' : b ≠ C.position (t,!d) := fun he => hpt (congrArg Prod.fst (C.positionDistinct he))
    have heA : a.val ≠ (C.position (t,!d)).val := fun he => hA' (Fin.ext he)
    have heB : b.val ≠ (C.position (t,!d)).val := fun he => hB' (Fin.ext he)
    have hInside' : a < C.position (t,d) ∧ C.position (t,d) < b := by
      change InOpenCyclicArc a b (C.position (t,d)) at hIn
      simpa [InOpenCyclicArc,hab] using hIn
    have hOutside' : b < C.position (t,!d) := by
      simp only [InOpenCyclicArc,if_pos hab] at hOut
      omega
    exact ⟨C,b,hA,rfl,hB,by omega,hInside'.2,hOutside'⟩
  by_cases hIn : InOpenCyclicArc (B.position (p,pBit)) (B.position (p,!pBit)) (B.position (t,d))
  · exact hBuild B hIn
  · apply hBuild B.reflect
    change InOpenCyclicArc (B.position (p,pBit)).rev (B.position (p,!pBit)).rev (B.position (t,d)).rev
    apply (inOpenCyclicArc_reflect _ _ _).mpr
    apply (inOpenCyclicArc_opposite
      (fun he => by
        have h := congrArg Prod.snd (B.positionDistinct he)
        cases pBit <;> contradiction)
      (fun he => hpt (congrArg Prod.fst (B.positionDistinct he)).symm)
      (fun he => hpt (congrArg Prod.fst (B.positionDistinct he)).symm)).mpr
    exact hIn

/-- If the splice ports belong to different prescribed pairs, the two
other marks can be placed together in the preserved arc. -/
theorem exists_splice_orientation_two_pairs (B : OrderedBoundary G T)
    {p t : Fin k} (hpt : p ≠ t) (pBit tBit : Bool) :
    ∃ (C : OrderedBoundary G T) (b : Fin C.length),
      (C.position (p,pBit)).val = 0 ∧ C.position (t,tBit) = b ∧
      0 < b.val ∧ C.position (p,!pBit) < b ∧ C.position (t,!tBit) < b := by
  classical
  have hBuild (D : OrderedBoundary G T)
      (hIn : InOpenCyclicArc (D.position (p,pBit)) (D.position (t,tBit)) (D.position (p,!pBit))) :
      ∃ (C : OrderedBoundary G T) (b : Fin C.length),
        (C.position (p,pBit)).val = 0 ∧ C.position (t,tBit) = b ∧
        0 < b.val ∧ C.position (p,!pBit) < b ∧ C.position (t,!tBit) < b := by
    let start := (p,pBit)
    let C := D.rotate (D.position start)
    let a := C.position start
    let b := C.position (t,tBit)
    let q := C.position (p,!pBit)
    let r := C.position (t,!tBit)
    have hA : a.val = 0 := congrArg Fin.val (D.position_rotate_self start)
    have hAB : a ≠ b := fun he => hpt (congrArg Prod.fst (C.positionDistinct he))
    have hB : 0 < b.val := by
      have hNe : a.val ≠ b.val := fun e => hAB (Fin.ext e)
      omega
    have hAB' : a < b := by omega
    have hIn' : InOpenCyclicArc a b q :=
      (D.inOpen_positions_rotate (D.position start) start (t,tBit) (p,!pBit)).mpr hIn
    have hQ : a < q ∧ q < b := by simpa [InOpenCyclicArc,hAB'] using hIn'
    have hAlt : InOpenCyclicArc a q b ≠ InOpenCyclicArc a q r :=
      alternate_any_bits C hpt pBit tBit
    have hn : ¬ InOpenCyclicArc a q b := by
      simp only [InOpenCyclicArc,if_pos hQ.1]
      omega
    have hr : InOpenCyclicArc a q r := by
      by_contra hNo
      exact hAlt (propext ⟨fun h => (hn h).elim,fun h => (hNo h).elim⟩)
    have hR : a < r ∧ r < q := by simpa [InOpenCyclicArc,hQ.1] using hr
    exact ⟨C,b,hA,rfl,hB,hQ.2,hR.2.trans hQ.2⟩
  by_cases hIn : InOpenCyclicArc (B.position (p,pBit)) (B.position (t,tBit)) (B.position (p,!pBit))
  · exact hBuild B hIn
  · apply hBuild B.reflect
    change InOpenCyclicArc (B.position (p,pBit)).rev (B.position (t,tBit)).rev (B.position (p,!pBit)).rev
    apply (inOpenCyclicArc_reflect _ _ _).mpr
    refine (inOpenCyclicArc_opposite ?_ ?_ ?_).mpr hIn
    · exact fun he => hpt (congrArg Prod.fst (B.positionDistinct he))
    · intro he
      have h := congrArg Prod.snd (B.positionDistinct he)
      cases pBit <;> contradiction
    · exact fun he => hpt (congrArg Prod.fst (B.positionDistinct he))

end OrderedBoundary
end Flow8.DevosSeed.LinkageObstruction
