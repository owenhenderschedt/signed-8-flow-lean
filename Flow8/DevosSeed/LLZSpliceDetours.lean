import Flow8.DevosSeed.LLZSpliceGraph
import Flow8.DevosSeed.LLZSpliceOrder

/-! Component labels across a vertex splice. Detour edges incident to
the old replaced vertex attach to a single marked local component.
The new labels are exactly the old labels plus the unmarked local ones. -/

namespace Flow8.SignedGraph

open SimpleGraph

variable {W J U L K : Type*} [DecidableEq W]
variable (H : SignedGraph W J) (F : SignedGraph U L) (x : W)
variable (hinge : ∀ (e : J) (b : Bool), H.vertex e b = x → U)

def spliceAllowed (P : Set J) (Q : Set L) : Set (J ⊕ L) :=
  Sum.elim (· ∈ P) (· ∈ Q)

theorem reachable_step_on_set {V E : Type*} (G : SignedGraph V E)
    (A : Set E) (e : E) (he : e ∈ A) (b : Bool) :
    (G.underlyingOn A).Reachable (G.vertex e b) (G.vertex e (!b)) := by
  by_cases hn : G.vertex e b = G.vertex e (!b)
  · rw [hn]
  · exact (show (G.underlyingOn A).Adj (G.vertex e b) (G.vertex e (!b)) from
      ⟨hn,e,he,b,rfl,rfl⟩).reachable

/-- The local detour graph embeds into the spliced detour graph. -/
def spliceInnerHom (P : Set J) (Q : Set L) :
    F.underlyingOn Q →g (H.spliceVertex F x hinge).underlyingOn (spliceAllowed P Q) where
  toFun := Sum.inr
  map_rel' := by
    intro a b ha
    obtain ⟨hn,e,he,d,hs,ht⟩ := ha
    exact ⟨fun h => hn (Sum.inr.inj h),.inr e,he,d,congrArg Sum.inr hs,congrArg Sum.inr ht⟩

/-- Represent an old vertex in the spliced graph, with a chosen local
vertex representing the removed vertex. -/
def splicedRepresentative (u0 : U) (v : W) : RefinedVertices x U :=
  if h : v = x then .inr u0 else .inl ⟨v,h⟩

/-- Old detour connectivity lifts after the splice, provided the
attaching hinges can reach the marked local component. -/
theorem lift_old_detour {P : Set J} {Q : Set L} {u0 : U}
    (hHinge : ∀ e ∈ P, ∀ b (h : H.vertex e b = x),
      (F.underlyingOn Q).Reachable (hinge e b h) u0) :
    ∀ {u v : W}, (H.underlyingOn P).Reachable u v →
      ((H.spliceVertex F x hinge).underlyingOn (spliceAllowed P Q)).Reachable
        (splicedRepresentative x u0 u) (splicedRepresentative x u0 v) := by
  intro u v hv
  obtain ⟨p⟩ := hv
  let G := H.spliceVertex F x hinge
  let R := G.underlyingOn (spliceAllowed P Q)
  induction p with
  | nil => exact .refl _
  | cons hAdj p ih =>
    obtain ⟨_,e,he,b,hf,ht⟩ := hAdj
    have hA (d : Bool) :
        R.Reachable (splicedRepresentative x u0 (H.vertex e d)) (G.vertex (.inl e) d) := by
      by_cases hh : H.vertex e d = x
      · change R.Reachable (splicedRepresentative x u0 (H.vertex e d))
          (H.spliceOldEnd x hinge e d)
        rw [spliceOldEnd_inr _ _ _ _ hh,splicedRepresentative,dif_pos hh]
        exact ((hHinge e he d hh).map (H.spliceInnerHom F x hinge P Q)).symm
      · change R.Reachable (splicedRepresentative x u0 (H.vertex e d))
          (H.spliceOldEnd x hinge e d)
        rw [spliceOldEnd_inl _ _ _ _ hh,splicedRepresentative,dif_neg hh]
    have hStep : R.Reachable (G.vertex (.inl e) b) (G.vertex (.inl e) (!b)) :=
      G.reachable_step_on_set _ _ he b
    have hR := (hA b).trans (hStep.trans (hA (!b)).symm)
    rw [hf,ht] at hR
    exact hR.trans ih

/-- Marked local vertices and outside vertices carry old component
labels. All other local vertices retain their own component labels. -/
def spliceDetourLabel (P : Set J) (f : U → Option K) : RefinedVertices x U →
    (H.underlyingOn P).ConnectedComponent ⊕ K
  | .inl v => .inl ((H.underlyingOn P).connectedComponentMk v.val)
  | .inr u => (f u).elim (.inl ((H.underlyingOn P).connectedComponentMk x)) Sum.inr

theorem splice_detour_exact {P : Set J} {Q : Set L} (f : U → Option K) {u0 : U}
    (hMark : f u0 = none)
    (hLocal : ∀ u v, f u = f v ↔ (F.underlyingOn Q).Reachable u v)
    (hHinge : ∀ e ∈ P, ∀ b (h : H.vertex e b = x), f (hinge e b h) = none)
    (a b : RefinedVertices x U) :
    H.spliceDetourLabel x P f a = H.spliceDetourLabel x P f b ↔
      ((H.spliceVertex F x hinge).underlyingOn (spliceAllowed P Q)).Reachable a b := by
  let G := H.spliceVertex F x hinge
  let R := G.underlyingOn (spliceAllowed P Q)
  let lab := H.spliceDetourLabel x P f
  have hHingeReach (e : J) (he : e ∈ P) (d : Bool) (h : H.vertex e d = x) :
      (F.underlyingOn Q).Reachable (hinge e d h) u0 :=
    (hLocal _ _).mp ((hHinge e he d h).trans hMark.symm)
  have hRel : ∀ {u v : W}, (H.underlyingOn P).Reachable u v →
      R.Reachable (splicedRepresentative x u0 u) (splicedRepresentative x u0 v) :=
    H.lift_old_detour F x hinge hHingeReach
  have hOutside (u : {v : W // v ≠ x}) :
      splicedRepresentative x u0 u.val = (Sum.inl u : RefinedVertices x U) :=
    dif_neg u.property
  have hInside : splicedRepresentative x u0 x = (Sum.inr u0 : RefinedVertices x U) := dif_pos rfl
  have hInnerReach {a b : U} (h : f a = f b) :
      R.Reachable (.inr a) (.inr b) :=
    ((hLocal _ _).mp h).map (H.spliceInnerHom F x hinge P Q)
  constructor
  · intro eq
    change lab a = lab b at eq
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have heq := Sum.inl.inj eq
        simpa only [hOutside] using hRel (ConnectedComponent.exact heq)
      | inr b =>
        cases hB : f b with
        | none =>
          have heq : (H.underlyingOn P).connectedComponentMk a.val =
              (H.underlyingOn P).connectedComponentMk x := by
            apply Sum.inl.inj (β := K)
            simpa [lab,spliceDetourLabel,hB] using eq
          have hR := hRel (ConnectedComponent.exact heq)
          rw [hOutside,hInside] at hR
          exact hR.trans (hInnerReach (hMark.trans hB.symm))
        | some k => simp [lab,spliceDetourLabel,hB] at eq
    | inr a =>
      cases b with
      | inl b =>
        cases hA : f a with
        | none =>
          have heq : (H.underlyingOn P).connectedComponentMk x =
              (H.underlyingOn P).connectedComponentMk b.val := by
            apply Sum.inl.inj (β := K)
            simpa [lab,spliceDetourLabel,hA] using eq
          have hR := hRel (ConnectedComponent.exact heq)
          rw [hInside,hOutside] at hR
          exact (hInnerReach (hA.trans hMark.symm)).trans hR
        | some k => simp [lab,spliceDetourLabel,hA] at eq
      | inr b =>
        have hInj : Function.Injective
            (fun v : Option K => v.elim (Sum.inl ((H.underlyingOn P).connectedComponentMk x)) Sum.inr) := by
          intro u v h
          cases u <;> cases v <;> simp_all
        exact hInnerReach (hInj eq)
  · rintro ⟨p⟩
    have hStep {a b : RefinedVertices x U} (he : R.Adj a b) : lab a = lab b := by
      obtain ⟨_,(e | e),he,d,hs,ht⟩ := he
      · have hEq (b : Bool) : lab (G.vertex (.inl e) b) =
            Sum.inl ((H.underlyingOn P).connectedComponentMk (H.vertex e b)) := by
          by_cases hh : H.vertex e b = x
          · change lab (H.spliceOldEnd x hinge e b) = _
            rw [H.spliceOldEnd_inr hinge _ _ hh]
            simp [lab,spliceDetourLabel,hHinge e he b hh,hh]
          · change lab (H.spliceOldEnd x hinge e b) = _
            rw [H.spliceOldEnd_inl hinge _ _ hh]
            rfl
        rw [← hs,← ht,hEq,hEq]
        exact congrArg Sum.inl (ConnectedComponent.sound (H.reachable_step_on_set P e he d))
      · have hEq := (hLocal _ _).mpr (F.reachable_step_on_set Q e he d)
        rw [← hs,← ht]
        exact congrArg (fun o : Option K => o.elim
          (Sum.inl ((H.underlyingOn P).connectedComponentMk x)) Sum.inr) hEq
    induction p with
    | nil => rfl
    | cons h p ih => exact (hStep h).trans ih

end Flow8.SignedGraph
