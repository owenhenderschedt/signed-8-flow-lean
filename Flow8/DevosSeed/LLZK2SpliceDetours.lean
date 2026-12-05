import Flow8.DevosSeed.LLZK2SpliceFrame

/-! The marked subdivision vertex has an isolated detour label.
Everything else inherits the old detour labels by removing that one
position from the start of the enlarged circular order. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {W J U L : Type*} [DecidableEq W] [DecidableEq U]
variable {H : SignedGraph W J} {F : SignedGraph U L} {k : ℕ} {T : PairTerminals W k}

namespace OrderedBoundary

variable (B : OrderedBoundary H T) (hB : 2 ≤ B.length)
variable (e : L) (b : Bool) (hNe : F.vertex e b ≠ F.vertex e (!b))

private def twoSpliceCompress (i : Fin (1+B.length)) : Fin B.length :=
  ⟨i.val-1,by have := i.isLt; omega⟩

/-- Detours after a single-edge insertion all avoid its sole local
edge; the old detour connections continue at one of the two new
vertices, leaving the other immediately adjacent vertex isolated. -/
theorem twoSplice_nonInterlacing
    (hOnly : ∀ a : L, a = e) (keepRight : Bool)
    (hinge : ∀ (a : J) (s : Bool), H.vertex a s = B.vertexAt (B.origin (by omega)) → U)
    (hHinge : ∀ a, (∀ i, B.edgeAt i ≠ a) → ∀ s
      (h : H.vertex a s = B.vertexAt (B.origin (by omega))),
      hinge a s h = F.vertex e (if keepRight then !b else b)) :
    NonInterlacing (fun i =>
      ((H.spliceVertex F _ hinge).underlyingOn
        {a | ∀ j, B.twoSpliceEdgeAt e b hNe j ≠ a}).connectedComponentMk
        (B.twoSpliceVertexAt hB e b hNe i)) := by
  classical
  let x := B.vertexAt (B.origin (by omega : 0 < B.length))
  let u := F.vertex e (if keepRight then !b else b)
  let v := F.vertex e (if keepRight then b else !b)
  let P : Set J := {a | ∀ i, B.edgeAt i ≠ a}
  let Q : Set L := ∅
  let f : U → Option U := fun z => if z = u then none else some z
  let mark : ℕ := if keepRight then 0 else 1
  have hMark : mark ≤ 1 := by cases keepRight <;> decide
  have hUV : v ≠ u := by cases keepRight <;> first | exact hNe | exact hNe.symm
  have hf : Function.Injective f := by
    intro a b h
    by_cases ha : a = u <;> by_cases hb : b = u <;> simp_all [f]
  have hQEq (a b : U) : (F.underlyingOn Q).Reachable a b ↔ a = b := by
    constructor
    · rintro ⟨p⟩
      cases p with
      | nil => rfl
      | cons h _ =>
        obtain ⟨_,_,he,_,_,_⟩ := h
        exact he.elim
    · rintro rfl
      exact .refl _
  have hF (a b : U) : f a = f b ↔ (F.underlyingOn Q).Reachable a b :=
    hf.eq_iff.trans (hQEq a b).symm
  have hu : f u = none := if_pos rfl
  let K := H.spliceVertex F x hinge
  let lab := H.spliceDetourLabel x P f
  have hExact (a c : RefinedVertices x U) :
      lab a = lab c ↔ (K.underlyingOn {z | ∀ j, B.twoSpliceEdgeAt e b hNe j ≠ z}).Reachable a c := by
    rw [B.twoSplice_detour_set e b hNe hOnly]
    exact H.splice_detour_exact F x hinge f hu hF
      (fun a hA s h => (congrArg f (hHinge a hA s h)).trans hu) a c
  let vAt := B.twoSpliceVertexAt hB e b hNe
  let old := B.twoSpliceCompress hB
  let expected (i : Fin (1+B.length)) : (H.underlyingOn P).ConnectedComponent ⊕ U :=
    if i.val = mark then .inr v else .inl ((H.underlyingOn P).connectedComponentMk (B.vertexAt (old i)))
  have hLabels (i : Fin (1+B.length)) : lab (vAt i) = expected i := by
    by_cases h0 : i.val = 0
    · let z : Fin (1+B.length) := ⟨0,by omega⟩
      have hi : i = z := Fin.ext h0
      have hGo (hh : lab (vAt z) = expected z) : lab (vAt i) = expected i :=
        Eq.mp (congrArg (fun j => lab (vAt j) = expected j) hi.symm) hh
      apply hGo
      have hP := B.twoSpliceVertexAt_first hB e b hNe
      change lab (B.twoSpliceVertexAt hB e b hNe ⟨0,by omega⟩) = _
      rw [hP]
      cases keepRight
      · simp [expected,mark,z,lab,spliceDetourLabel,f,u,old,twoSpliceCompress,x,origin]
      · have hne : F.vertex e b ≠ u := hUV
        simp [expected,mark,z,lab,spliceDetourLabel,f,u,v,hNe]
    · by_cases h1 : i.val = 1
      · let z : Fin (1+B.length) := ⟨1,by omega⟩
        have hi : i = z := Fin.ext h1
        have hGo (hh : lab (vAt z) = expected z) : lab (vAt i) = expected i :=
          Eq.mp (congrArg (fun j => lab (vAt j) = expected j) hi.symm) hh
        apply hGo
        have hP := B.twoSpliceVertexAt_second hB e b hNe
        change lab (B.twoSpliceVertexAt hB e b hNe ⟨1,by omega⟩) = _
        rw [hP]
        cases keepRight
        · simp [expected,mark,z,lab,spliceDetourLabel,f,u,v,hNe.symm]
        · simp [expected,mark,z,lab,spliceDetourLabel,f,u,old,twoSpliceCompress,x,origin]
      · have hi : 1 < i.val := by omega
        have hn : old i ≠ B.origin (by omega : 0 < B.length) := by
          intro h
          have he := congrArg Fin.val h
          change i.val - 1 = 0 at he
          omega
        have hIdx : B.twoSpliceOldPos (old i) = i := by
          apply Fin.ext
          change 1 + (i.val - 1) = i.val
          omega
        have he : vAt i = .inl ⟨B.vertexAt (old i),fun h => hn (B.vertexDistinct h)⟩ :=
          (congrArg vAt hIdx).symm.trans (B.twoSpliceVertexAt_old hB e b hNe (old i) hn)
        rw [he,show expected i = .inl _ from if_neg (by omega : i.val ≠ mark)]
        rfl
  have hConn (i j : Fin (1+B.length)) :
      (K.underlyingOn {z | ∀ j, B.twoSpliceEdgeAt e b hNe j ≠ z}).connectedComponentMk (vAt i) =
        (K.underlyingOn {z | ∀ j, B.twoSpliceEdgeAt e b hNe j ≠ z}).connectedComponentMk (vAt j) ↔
      expected i = expected j := by
    rw [← hLabels i,← hLabels j,hExact]
    exact ⟨ConnectedComponent.exact,ConnectedComponent.sound⟩
  have hAway (i j : Fin (1+B.length)) (hn : i ≠ j) (he : expected i = expected j) :
      i.val ≠ mark ∧ j.val ≠ mark := by
    by_cases hi : i.val = mark <;> by_cases hj : j.val = mark
    · exact (hn (Fin.ext (hi.trans hj.symm))).elim
    · simp [expected,hi,hj] at he
    · simp [expected,hi,hj] at he
    · exact ⟨hi,hj⟩
  have hLt {i j : Fin (1+B.length)} (hi : i.val ≠ mark) (hj : j.val ≠ mark) (hij : i < j) :
      old i < old j := by
    change i.val - 1 < j.val - 1
    change i.val < j.val at hij
    omega
  intro i j r s hij hjr hrs hir hjs
  have h₁ := (hConn i r).mp hir
  have h₂ := (hConn j s).mp hjs
  have hA := hAway i r (hij.trans hjr).ne h₁
  have hB' := hAway j s (hjr.trans hrs).ne h₂
  have heq₁ : (H.underlyingOn P).connectedComponentMk (B.vertexAt (old i)) = (H.underlyingOn P).connectedComponentMk (B.vertexAt (old r)) :=
    Sum.inl.inj (by simpa only [expected,if_neg hA.1,if_neg hA.2] using h₁)
  have heq₂ : (H.underlyingOn P).connectedComponentMk (B.vertexAt (old j)) = (H.underlyingOn P).connectedComponentMk (B.vertexAt (old s)) :=
    Sum.inl.inj (by simpa only [expected,if_neg hB'.1,if_neg hB'.2] using h₂)
  have h := B.nonInterlacing (old i) (old j) (old r) (old s)
    (hLt hA.1 hB'.1 hij) (hLt hB'.1 hA.2 hjr) (hLt hA.2 hB'.2 hrs) heq₁ heq₂
  apply (hConn i j).mpr
  simp only [expected,if_neg hA.1,if_neg hB'.1]
  exact congrArg Sum.inl h

end OrderedBoundary
end Flow8.DevosSeed.LinkageObstruction
