import Flow8.DevosSeed.CrossedFinalInterval
import Flow8.DevosSeed.LLZRotate

/-! Derive the exact sector certificate from the cyclic boundary
returned by a linkage obstruction, independently of its first index. -/

namespace Flow8.SignedGraph.CrossedCore

open Flow8.DevosSeed.CircleInterval
open Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (K : G.CrossedCore A)

private theorem arcVertexIndex_nonwrap {n : ℕ} {a b i : Fin n} (hab : a ≤ b) :
    ArcVertexIndex a b i ↔ a ≤ i ∧ i ≤ b := by
  have hv : a.val ≤ b.val := hab
  simp only [ArcVertexIndex,ArcEdgeIndex,if_pos hv]
  constructor
  · rintro (⟨ha,hb⟩|rfl)
    · exact ⟨ha,(show i < b from hb).le⟩
    · exact ⟨hab,le_rfl⟩
  · rintro ⟨ha,hb⟩
    rcases lt_or_eq_of_le hb with hlt|hEq
    · exact Or.inl ⟨ha,hlt⟩
    · exact Or.inr hEq

/-- The final-step data follow from a circularly indexed peripheral
circuit, itself equipped with exact arc subwalks and noninterlacing. -/
noncomputable def OrderedAttachments.ofCyclic {n : ℕ}
    (c : Fin n → V) (edge : Fin n → E) (hc : Function.Injective c)
    (hv : ∀ v, v ∈ K.perimeterVertices ↔ ∃ i, c i = v)
    (he : ∀ e, e ∈ K.perimeterEdges ↔ ∃ i, edge i = e)
    (hStep : ∀ i, ∃ b : Bool, G.vertex (edge i) b = c i ∧ G.vertex (edge i) (!b) = c (next i))
    (p : Fin 4 → Fin n) (hp : Function.Injective p) (hAt : ∀ i, c (p i) = K.corner i)
    (hBetween : InOpenCyclicArc (p 3) (p 1) (p 0))
    (hOpposite : ¬ InOpenCyclicArc (p 3) (p 1) (p 2))
    (hArc : ∀ i v, v ∈ (K.arc i).vertices →
      ∃ j, ArcVertexIndex (p i) (p (i+1)) j ∧ c j = v)
    (hNo : NonInterlacing (K.attachmentClass ∘ c)) : K.OrderedAttachments := by
  let start := p 3
  let R := rotateEquiv start
  let P := R.symm ∘ p
  let C := c ∘ R
  let D := edge ∘ R
  have hR (i : Fin 4) : rotate start (P i) = p i := R.apply_symm_apply _
  have hV (i : Fin 4) : C (P i) = K.corner i := by
    change c (R (R.symm (p i))) = K.corner i
    simpa using hAt i
  have hPi : Function.Injective P := R.symm.injective.comp hp
  have hP3 : P 3 = ⟨0,Nat.zero_lt_of_lt start.isLt⟩ := rotateEquiv_symm_start start
  have hP1 : P 3 < P 1 := by
    change (P 3).val < (P 1).val
    rw [hP3]
    apply Nat.pos_of_ne_zero
    intro h
    exact (by decide : (1 : Fin 4) ≠ 3) (hPi (by rw [hP3]; exact Fin.ext h))
  have hP0 : P 3 < P 0 ∧ P 0 < P 1 := by
    have ht : InOpenCyclicArc (P 3) (P 1) (P 0) := by
      apply (inOpenCyclicArc_rotate start _ _ _).mp
      rw [hR,hR,hR]
      exact hBetween
    simpa only [InOpenCyclicArc,if_pos hP1] using ht
  have hP2 : P 1 < P 2 := by
    have hNt : ¬ InOpenCyclicArc (P 3) (P 1) (P 2) := by
      intro h
      apply hOpposite
      have ht := (inOpenCyclicArc_rotate start _ _ _).mpr h
      rw [hR,hR,hR] at ht
      exact ht
    simp only [InOpenCyclicArc,if_pos hP1] at hNt
    have hLt32 : P 3 < P 2 := by
      change (P 3).val < (P 2).val
      rw [hP3]
      apply Nat.pos_of_ne_zero
      intro h
      exact (by decide : (2 : Fin 4) ≠ 3) (hPi (by rw [hP3]; exact Fin.ext h))
    exact lt_of_le_of_ne (le_of_not_gt (fun h => hNt ⟨hLt32,h⟩))
      (fun h => (by decide : (1 : Fin 4) ≠ 2) (hPi h))
  have hArc' (i : Fin 4) (k : Fin n) (hk : C k ∈ (K.arc i).vertices) :
      ArcVertexIndex (P i) (P (i+1)) k := by
    obtain ⟨j,hj,hEq⟩ := hArc i _ hk
    have hr : j = rotate start k := hc hEq
    apply (arcVertexIndex_rotate start _ _ _).mp
    rw [hR,hR, ← hr]
    exact hj
  refine {
    length := n
    vertexAt := C
    edgeAt := D
    vertex_inj := hc.comp R.injective
    vertex_exact := ?_
    edge_exact := ?_
    step := ?_
    sectorEnd := P 1
    sector_contains := ?_
    sector_excludes := ?_
    nonInterlacing := hNo.rotate start }
  · intro v
    rw [hv]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨R.symm i,?_⟩
      change c (R (R.symm i)) = v
      simpa using hi
    · rintro ⟨i,hi⟩
      exact ⟨R i,hi⟩
  · intro e
    rw [he]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨R.symm i,?_⟩
      change edge (R (R.symm i)) = e
      simpa using hi
    · rintro ⟨i,hi⟩
      exact ⟨R i,hi⟩
  · intro i
    obtain ⟨b,h₀,h₁⟩ := hStep (R i)
    refine ⟨b,h₀,?_⟩
    change G.vertex (edge (rotate start i)) (!b) = c (rotate start (next i))
    rw [rotate_next]
    exact h₁
  · intro i hi
    have H (j : Fin 4) (hj : K.ArcInterior j (C i)) :
        i ≠ P j ∧ i ≠ P (j+1) :=
      ⟨fun he => hj.2.1 ((congrArg C he).trans (hV j)),
        fun he => hj.2.2 ((congrArg C he).trans (hV (j+1)))⟩
    have hFrom3 (h : P 3 < i) : 0 < i.val := by
      change (P 3).val < i.val at h
      rw [hP3] at h
      exact h
    rcases hi with hp₀|hp₃
    · have hiN := H 0 hp₀
      have hiK : P 0 ≤ i ∧ i ≤ P 1 := (arcVertexIndex_nonwrap hP0.2.le).mp
        (hArc' 0 i hp₀.1)
      exact ⟨hFrom3 (hP0.1.trans_le hiK.1),lt_of_le_of_ne hiK.2 hiN.2⟩
    · have hiN := H 3 hp₃
      have hiK : P 3 ≤ i ∧ i ≤ P 0 := (arcVertexIndex_nonwrap hP0.1.le).mp
        (hArc' 3 i hp₃.1)
      exact ⟨hFrom3 (lt_of_le_of_ne hiK.1 hiN.1.symm),hiK.2.trans_lt hP0.2⟩
  · intro i hi hLt
    have hImp (j : Fin 4) (he : C i = K.corner j) : i = P j :=
      (hc.comp R.injective) (he.trans (hV j).symm)
    refine ⟨fun h => (ne_of_lt hLt) (hImp 1 h), ?_, ?_⟩
    · intro h
      have hi' : i = P 2 := hImp 2 h
      exact (not_lt_of_ge hP2.le) (hi' ▸ hLt)
    · intro h
      have hi' : i = P 3 := hImp 3 h
      rw [hi',hP3] at hi
      exact (Nat.lt_irrefl 0 hi)

end Flow8.SignedGraph.CrossedCore
