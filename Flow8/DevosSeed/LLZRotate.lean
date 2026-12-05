import Flow8.DevosSeed.LLZCycle
import Flow8.DevosSeed.CircleRotation

/-! Rotate the distinguished boundary from any of its marked positions,
without changing the concrete circular arcs or component ordering. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

theorem arcEdgeIndex_rotate {n : ℕ} (start a b i : Fin n) :
    ArcEdgeIndex (rotate start a) (rotate start b) (rotate start i) ↔ ArcEdgeIndex a b i := by
  have hs := start.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hi := i.isLt
  simp only [ArcEdgeIndex,rotate,Fin.val_mk]
  split_ifs <;> omega

theorem arcVertexIndex_rotate {n : ℕ} (start a b i : Fin n) :
    ArcVertexIndex (rotate start a) (rotate start b) (rotate start i) ↔ ArcVertexIndex a b i := by
  unfold ArcVertexIndex
  rw [arcEdgeIndex_rotate, (rotate_injective start).eq_iff]

theorem inOpenCyclicArc_rotate {n : ℕ} (start a b i : Fin n) :
    InOpenCyclicArc (rotate start a) (rotate start b) (rotate start i) ↔ InOpenCyclicArc a b i := by
  have hs := start.isLt
  have ha := a.isLt
  have hb := b.isLt
  have hi := i.isLt
  simp only [InOpenCyclicArc,rotate,Fin.lt_def,Fin.val_mk]
  split_ifs <;> omega

noncomputable def rotateEquiv {n : ℕ} (start : Fin n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (rotate start) ⟨rotate_injective start,rotate_surjective start⟩

@[simp] theorem rotateEquiv_apply {n : ℕ} (start i : Fin n) :
    rotateEquiv start i = rotate start i := rfl

theorem rotateEquiv_symm_start {n : ℕ} (start : Fin n) :
    (rotateEquiv start).symm start = ⟨0, Nat.zero_lt_of_lt start.isLt⟩ := by
  apply (rotateEquiv start).injective
  rw [Equiv.apply_symm_apply,rotateEquiv_apply,rotate_zero]

theorem arcVertexIndex_from_zero {n : ℕ} (b i : Fin n) :
    ArcVertexIndex ⟨0,Nat.zero_lt_of_lt b.isLt⟩ b i ↔ i ≤ b := by
  simp only [ArcVertexIndex,ArcEdgeIndex,Fin.val_mk,Nat.zero_le,if_true,true_and]
  exact ⟨fun h => h.elim (fun h => (show i < b from h).le) Eq.le,
    fun h => (lt_or_eq_of_le h).elim Or.inl Or.inr⟩

theorem arcVertexIndex_to_zero {n : ℕ} (a i : Fin n) (ha : 0 < a.val) :
    ArcVertexIndex a ⟨0,Nat.zero_lt_of_lt a.isLt⟩ i ↔ a ≤ i ∨ i.val = 0 := by
  have h0 : ¬ a.val ≤ 0 := by omega
  simp only [ArcVertexIndex,ArcEdgeIndex,Fin.val_mk,h0,if_false,Nat.not_lt_zero,or_false]
  exact or_congr Iff.rfl ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩

namespace OrderedBoundary

variable {W J : Type*} {H : Flow8.SignedGraph W J} {k : ℕ} {T : PairTerminals W k}
    (B : OrderedBoundary H T)

noncomputable def rotate (start : Fin B.length) : OrderedBoundary H T := by
  let R := rotateEquiv start
  have hSet : {e : J | ∀ j : Fin B.length, B.edgeAt (R j) ≠ e} =
      {e : J | ∀ j : Fin B.length, B.edgeAt j ≠ e} := by
    ext e
    simp only [Set.mem_setOf_eq]
    exact ⟨fun h j => by simpa using h (R.symm j),fun h j => h (R j)⟩
  refine {
    length := B.length
    vertexAt := B.vertexAt ∘ R
    edgeAt := B.edgeAt ∘ R
    vertexDistinct := B.vertexDistinct.comp R.injective
    edgeDistinct := B.edgeDistinct.comp R.injective
    step := ?_
    position := R.symm ∘ B.position
    positionDistinct := R.symm.injective.comp B.positionDistinct
    terminalAt := ?_
    alternate := ?_
    nonInterlacing := ?_ }
  · intro i
    obtain ⟨b,h₀,h₁⟩ := B.step (R i)
    refine ⟨b,h₀,?_⟩
    change H.vertex (B.edgeAt (CircleInterval.rotate start i)) (!b) =
      B.vertexAt (CircleInterval.rotate start (next i))
    rw [rotate_next]
    exact h₁
  · intro i
    change B.vertexAt (R (R.symm (B.position i))) = T i
    simpa using B.terminalAt i
  · intro i j hij hEq
    have hI (q : Fin k × Bool) : CircleInterval.rotate start (R.symm (B.position q)) = B.position q :=
      R.apply_symm_apply _
    have hE₀ := inOpenCyclicArc_rotate start (R.symm (B.position (i,false)))
      (R.symm (B.position (i,true))) (R.symm (B.position (j,false)))
    have hE₁ := inOpenCyclicArc_rotate start (R.symm (B.position (i,false)))
      (R.symm (B.position (i,true))) (R.symm (B.position (j,true)))
    rw [hI,hI,hI] at hE₀ hE₁
    exact B.alternate i j hij (propext (hE₀.trans ((Iff.of_eq hEq).trans hE₁.symm)))
  · change NonInterlacing
      (fun i => (H.underlyingOn {e | ∀ j : Fin B.length, B.edgeAt (R j) ≠ e}).connectedComponentMk
        (B.vertexAt (R i)))
    rw [hSet]
    exact B.nonInterlacing.rotate start

@[simp] theorem length_rotate (start : Fin B.length) : (B.rotate start).length = B.length := rfl

@[simp] theorem vertexAt_rotate (start i : Fin B.length) :
    (B.rotate start).vertexAt i = B.vertexAt (CircleInterval.rotate start i) := rfl

@[simp] theorem edgeAt_rotate (start i : Fin B.length) :
    (B.rotate start).edgeAt i = B.edgeAt (CircleInterval.rotate start i) := rfl

@[simp] theorem position_rotate (start : Fin B.length) (i : Fin k × Bool) :
    (B.rotate start).position i = (rotateEquiv start).symm (B.position i) := rfl

theorem position_rotate_self (i : Fin k × Bool) :
    (B.rotate (B.position i)).position i = ⟨0, Nat.zero_lt_of_lt (B.position i).isLt⟩ :=
  rotateEquiv_symm_start _

end OrderedBoundary

end Flow8.DevosSeed.LinkageObstruction
