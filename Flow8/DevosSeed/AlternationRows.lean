import Flow8.DevosSeed.LLZRotate
import Mathlib.Data.Finset.Sort

/-! Alternating terminal pairs form two copies of the same finite
order after rotating the boundary to any marked start. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000

private theorem openArc_swap_of_ne {n : ℕ} {a b x : Fin n}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    InOpenCyclicArc a b x ↔ ¬ InOpenCyclicArc b a x := by
  have h₀ : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h₁ : x.val ≠ a.val := fun h => hxa (Fin.ext h)
  have h₂ : x.val ≠ b.val := fun h => hxb (Fin.ext h)
  simp only [InOpenCyclicArc,Fin.lt_def]
  split_ifs <;> omega

theorem Alternating.reorient {k n : ℕ} {p : Fin k × Bool → Fin n}
    (h : Alternating p) (hp : Function.Injective p) {i j : Fin k} (hij : i ≠ j)
    (a b : Bool) :
    InOpenCyclicArc (p (i,a)) (p (i,!a)) (p (j,b)) ≠
      InOpenCyclicArc (p (i,a)) (p (i,!a)) (p (j,!b)) := by
  have hi : p (i,false) ≠ p (i,true) := fun e => Bool.false_ne_true (congrArg Prod.snd (hp e))
  have hn (b : Bool) : p (j,b) ≠ p (i,false) ∧ p (j,b) ≠ p (i,true) :=
    ⟨fun e => hij (congrArg Prod.fst (hp e)).symm,
      fun e => hij (congrArg Prod.fst (hp e)).symm⟩
  have flip₀ := openArc_swap_of_ne hi (hn false).1 (hn false).2
  have flip₁ := openArc_swap_of_ne hi (hn true).1 (hn true).2
  cases a <;> cases b
  · exact h i j hij
  · exact (h i j hij).symm
  · intro e
    apply h i j hij
    exact propext (flip₀.trans (((Iff.of_eq e).not).trans flip₁.symm))
  · intro e
    apply h i j hij
    exact propext (flip₀.trans (((Iff.of_eq e.symm).not).trans flip₁.symm))

/-- The pairs in circular order, with consistent orientations in two
disjoint sorted rows. The permutation is rank-to-original-link. -/
structure TerminalRows {k n : ℕ} (p : Fin k × Bool → Fin n) where
  perm : Fin k ≃ Fin k
  bit : Fin k → Bool
  firstMono : StrictMono (fun i => p (perm i, bit (perm i)))
  secondMono : StrictMono (fun i => p (perm i, !(bit (perm i))))
  separated : ∀ i j, p (perm i, bit (perm i)) < p (perm j, !(bit (perm j)))

noncomputable def terminalRows_of_anchor_zero {k n : ℕ} {p : Fin k × Bool → Fin n}
    (hp : Function.Injective p) (hAlt : Alternating p)
    (r : Fin k) (hR : (p (r,false)).val = 0) : TerminalRows p := by
  classical
  let bit (i : Fin k) : Bool := decide (p (i,true) < p (i,false))
  let l (i : Fin k) := p (i,bit i)
  let u (i : Fin k) := p (i,!bit i)
  have hPosNe (i : Fin k) : p (i,false) ≠ p (i,true) :=
    fun he => Bool.false_ne_true (congrArg Prod.snd (hp he))
  have hLU (i : Fin k) : l i < u i := by
    by_cases h : p (i,true) < p (i,false)
    · simpa [l,u,bit,h] using h
    · have h' := lt_of_le_of_ne (le_of_not_gt h) (hPosNe i)
      simpa [l,u,bit,h] using h'
  have hLr : l r = p (r,false) := by
    have h : ¬ p (r,true) < p (r,false) := by
      change ¬ (p (r,true)).val < (p (r,false)).val
      rw [hR]
      exact Nat.not_lt_zero _
    simp [l,bit,h]
  have hUr : u r = p (r,true) := by
    have h : ¬ p (r,true) < p (r,false) := by
      change ¬ (p (r,true)).val < (p (r,false)).val
      rw [hR]
      exact Nat.not_lt_zero _
    simp [u,bit,h]
  have hL (i : Fin k) : l i < u r := by
    by_cases hi : i = r
    · rw [hi]; exact hLU r
    have hZ : l r < l i := by
      change (l r).val < (l i).val
      rw [hLr,hR]
      apply Nat.pos_of_ne_zero
      intro h
      have hEq : l i = p (r,false) := Fin.ext (h.trans hR.symm)
      exact hi (congrArg Prod.fst (hp hEq))
    have hF : InOpenCyclicArc (l r) (u r) (l i) ≠ InOpenCyclicArc (l r) (u r) (u i) :=
      hAlt.reorient hp (Ne.symm hi) (bit r) (bit i)
    simp only [InOpenCyclicArc,if_pos (hLU r),hZ,true_and,
      hZ.trans (hLU i)] at hF
    by_contra h
    exact hF (propext ⟨fun h' => (h h').elim,
      fun h' => (h ((hLU i).trans h')).elim⟩)
  have hU (i : Fin k) : u r ≤ u i := by
    by_cases hi : i = r
    · rw [hi]
    have hZ : l r < l i := by
      change (l r).val < (l i).val
      rw [hLr,hR]
      apply Nat.pos_of_ne_zero
      intro h
      have hEq : l i = p (r,false) := Fin.ext (h.trans hR.symm)
      exact hi (congrArg Prod.fst (hp hEq))
    have hF : InOpenCyclicArc (l r) (u r) (l i) ≠ InOpenCyclicArc (l r) (u r) (u i) :=
      hAlt.reorient hp (Ne.symm hi) (bit r) (bit i)
    simp only [InOpenCyclicArc,if_pos (hLU r),hZ,true_and,
      hZ.trans (hLU i)] at hF
    exact le_of_not_gt (fun he => hF (propext ⟨fun _ => he,fun _ => hL i⟩))
  have hSep (i j : Fin k) : l i < u j := (hL i).trans_le (hU j)
  have hLInj : Function.Injective l := fun _ _ h => congrArg Prod.fst (hp h)
  have hUInj : Function.Injective u := fun _ _ h => congrArg Prod.fst (hp h)
  have hSync {i j : Fin k} (h : l i < l j) : u i < u j := by
    have hij : i ≠ j := fun eq => (ne_of_lt h) (congrArg l eq)
    have hF : InOpenCyclicArc (l i) (u i) (l j) ≠ InOpenCyclicArc (l i) (u i) (u j) :=
      hAlt.reorient hp hij (bit i) (bit j)
    simp only [InOpenCyclicArc,if_pos (hLU i),h,hSep j i,hSep i j,true_and] at hF
    have hN : ¬ u j < u i := fun hj => hF (propext ⟨fun _ => hj,fun _ => trivial⟩)
    exact lt_of_le_of_ne (le_of_not_gt hN) (fun he => hij (hUInj he))
  let L := Finset.univ.image l
  have hCard : L.card = k := by
    rw [Finset.card_image_of_injective _ hLInj,Finset.card_univ,Fintype.card_fin]
  let f := L.orderEmbOfFin hCard
  have hf (i : Fin k) : ∃ j, l j = f i := by
    have hM : f i ∈ L := L.orderEmbOfFin_mem hCard i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hM
    exact ⟨j,hj⟩
  let g (i : Fin k) := Classical.choose (hf i)
  have hg (i : Fin k) : l (g i) = f i := Classical.choose_spec (hf i)
  have hG : Function.Injective g := fun i j he => f.injective
    ((hg i).symm.trans ((congrArg l he).trans (hg j)))
  let π : Fin k ≃ Fin k := Equiv.ofBijective g ⟨hG,Finite.surjective_of_injective hG⟩
  have hM : StrictMono (l ∘ π) := by
    intro i j hi
    change l (g i) < l (g j)
    rw [hg,hg]
    exact f.strictMono hi
  exact ⟨π,bit,hM,fun _ _ hh => hSync (hM hh),fun i j => hSep (π i) (π j)⟩

end Flow8.DevosSeed.LinkageObstruction
