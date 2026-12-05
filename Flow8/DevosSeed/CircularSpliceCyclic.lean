import Flow8.DevosSeed.CircularCrossings
import Flow8.DevosSeed.LLZRotate

/-! Use the crossed-link splice starting at any index, even when an arc wraps. -/

namespace Flow8.DevosSeed.LinkageObstruction.CircularFrame

open Flow8.DevosSeed.CircleInterval
open Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {G : SignedGraph V E} (C : CircularFrame G)

noncomputable def rotate (start : Fin C.n) : CircularFrame G where
  n := C.n
  count := C.count
  v := C.v ∘ rotateEquiv start
  e := C.e ∘ rotateEquiv start
  inj_v := C.inj_v.comp (rotateEquiv start).injective
  inj_e := C.inj_e.comp (rotateEquiv start).injective
  step := by
    intro i
    obtain ⟨b,h₀,h₁⟩ := C.step (rotateEquiv start i)
    refine ⟨b,h₀,?_⟩
    change G.vertex (C.e (CircleInterval.rotate start i)) (!b) = C.v (CircleInterval.rotate start (next i))
    rwa [rotate_next]

@[simp] lemma rotate_edgeSupport (start : Fin C.n) : (C.rotate start).edgeSupport = C.edgeSupport := by
  classical
  ext e
  simp only [edgeSupport,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨i,h⟩ => ⟨rotateEquiv start i,h⟩,
    fun ⟨i,h⟩ => ⟨(rotateEquiv start).symm i, by simpa [rotate] using h⟩⟩

lemma cast_rotated_vertices (start i : Fin C.n) :
    (C.rotate start).v ((rotateEquiv start).symm i) = C.v i := by
  change C.v (rotateEquiv start ((rotateEquiv start).symm i)) = C.v i
  simp

/-- A pair of alternating links and any index permit the crossed splice
in the given cyclic direction. -/
theorem splice_crossed_links_cyclic {A : Finset E} {a b c d : Fin C.n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (hB : InOpenCyclicArc a c b) (hD : ¬ InOpenCyclicArc a c d)
    (p : G.ActualWalk (C.v a) (C.v c)) (q : G.ActualWalk (C.v b) (C.v d))
    (hp : p.edges.Nodup) (hq : q.edges.Nodup)
    (hC : C.edgeSupport ⊆ A) (hpA : ∀ e ∈ p.edges, e ∈ A) (hqA : ∀ e ∈ q.edges, e ∈ A)
    (hpC : ∀ e ∈ p.edges, e ∉ C.edgeSupport) (hqC : ∀ e ∈ q.edges, e ∉ C.edgeSupport)
    (hpq : List.Disjoint p.edges q.edges)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∃ (E' : Finset E) (X : Finset V), E' ⊆ A ∧ G.CircuitOn E' X ∧
      (∀ e, e ∈ E' ↔ e ∈ p.edges ∨ e ∈ q.edges ∨
        (∃ i, (ArcEdgeIndex b c i ∨ ArcEdgeIndex d a i) ∧ C.e i = e)) ∧
      (∀ v, v ∈ X ↔ v ∈ p.vertices ∨ v ∈ q.vertices ∨
        (∃ i, (ArcVertexIndex b c i ∨ ArcVertexIndex d a i) ∧ C.v i = v)) := by
  classical
  let R := rotateEquiv a
  let D := C.rotate a
  let a' := R.symm a
  let b' := R.symm b
  let c' := R.symm c
  let d' := R.symm d
  have ha : a'.val = 0 := congrArg Fin.val (rotateEquiv_symm_start a)
  have hb : a' < b' := by
    have hh := R.symm.injective.ne hab
    change a'.val < b'.val
    have hh' : a'.val ≠ b'.val := fun h => hh (Fin.ext h)
    omega
  have hc : a' < c' := by
    have hh := R.symm.injective.ne hac
    change a'.val < c'.val
    have hh' : a'.val ≠ c'.val := fun h => hh (Fin.ext h)
    omega
  have hd : a' < d' := by
    have hh := R.symm.injective.ne had
    change a'.val < d'.val
    have hh' : a'.val ≠ d'.val := fun h => hh (Fin.ext h)
    omega
  have hArc' (x : Fin C.n) : InOpenCyclicArc a' c' (R.symm x) ↔ InOpenCyclicArc a c x := by
    have h := inOpenCyclicArc_rotate a a' c' (R.symm x)
    change InOpenCyclicArc (R a') (R c') (R (R.symm x)) ↔ _ at h
    simpa only [a',c',Equiv.apply_symm_apply] using h.symm
  have hbC : b' < c' := by
    have h := (hArc' b).mpr hB
    simp only [InOpenCyclicArc, if_pos hc] at h
    exact h.2
  have hcD : c' < d' := by
    have hn := fun h => hD ((hArc' d).mp h)
    have hne := R.symm.injective.ne hcd
    change ¬ InOpenCyclicArc a' c' d' at hn
    simp only [InOpenCyclicArc,if_pos hc,hd,true_and] at hn
    exact lt_of_le_of_ne (le_of_not_gt hn) hne
  let p' := p.cast (C.cast_rotated_vertices a a).symm (C.cast_rotated_vertices a c).symm
  let q' := q.cast (C.cast_rotated_vertices a b).symm (C.cast_rotated_vertices a d).symm
  obtain ⟨U,W,hUA,hCir,hEU,hVW⟩ := D.splice_crossed_links hb hbC hcD hd p' q'
    (by simpa [p'] using hp) (by simpa [q'] using hq) (by simpa [D] using hC)
    (by simpa [p'] using hpA) (by simpa [q'] using hqA) (by simpa [p',D] using hpC)
    (by simpa [q',D] using hqC) (by simpa [p',q'] using hpq) hMax
  have curve (x y z : Fin C.n) : ArcEdgeIndex (R.symm x) (R.symm y) (R.symm z) ↔ ArcEdgeIndex x y z := by
    have h := arcEdgeIndex_rotate a (R.symm x) (R.symm y) (R.symm z)
    change ArcEdgeIndex (R (R.symm x)) (R (R.symm y)) (R (R.symm z)) ↔ _ at h
    simpa only [Equiv.apply_symm_apply] using h.symm
  have verts (x y z : Fin C.n) : ArcVertexIndex (R.symm x) (R.symm y) (R.symm z) ↔ ArcVertexIndex x y z := by
    have h := arcVertexIndex_rotate a (R.symm x) (R.symm y) (R.symm z)
    change ArcVertexIndex (R (R.symm x)) (R (R.symm y)) (R (R.symm z)) ↔ _ at h
    simpa only [Equiv.apply_symm_apply] using h.symm
  refine ⟨U,W,hUA,hCir,?_,?_⟩
  · intro e
    rw [hEU]
    simp only [p',q',Flow8.Remaining.Data.Walk.edges_cast]
    apply or_congr Iff.rfl (or_congr Iff.rfl ?_)
    have C1 (i : Fin C.n) : (ArcEdgeIndex b' c' i ∨ ArcEdgeIndex d' a' i) ↔
        (ArcEdgeIndex b c (R i) ∨ ArcEdgeIndex d a (R i)) := by
      simpa only [b',c',d',a',Equiv.symm_apply_apply] using
        or_congr (curve b c (R i)) (curve d a (R i))
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨R i,(C1 i).mp hi,he⟩
    · rintro ⟨i,hi,he⟩
      refine ⟨R.symm i,(C1 _).mpr (by simpa using hi),?_⟩
      change C.e (R (R.symm i)) = e
      simpa using he
  · intro v
    rw [hVW]
    simp only [p',q',Flow8.Remaining.Data.Walk.vertices_cast]
    apply or_congr Iff.rfl (or_congr Iff.rfl ?_)
    have C1 (i : Fin C.n) : (ArcVertexIndex b' c' i ∨ ArcVertexIndex d' a' i) ↔
        (ArcVertexIndex b c (R i) ∨ ArcVertexIndex d a (R i)) := by
      simpa only [b',c',d',a',Equiv.symm_apply_apply] using
        or_congr (verts b c (R i)) (verts d a (R i))
    constructor
    · rintro ⟨i,hi,he⟩
      exact ⟨R i,(C1 i).mp hi,he⟩
    · rintro ⟨i,hi,he⟩
      refine ⟨R.symm i,(C1 _).mpr (by simpa using hi),?_⟩
      change C.v (R (R.symm i)) = v
      simpa using he

end Flow8.DevosSeed.LinkageObstruction.CircularFrame
