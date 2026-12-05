import Flow8.DevosSeed.LLZSpliceScore
import Flow8.DevosSeed.LLZReflect
import Flow8.DevosSeed.LLZLocalDegree

/-! The large-fiber replacement in LLZ Claim 6.6. A local ordered
four-terminal minor produces a genuinely larger partial-boundary score. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}

namespace OrderedBoundary

/-- Only the two immediate perimeter edges have a boundary incidence at
the displayed origin. -/
theorem index_of_incidence_at_origin {W J : Type*} {H : SignedGraph W J}
    {k : ℕ} {T : PairTerminals W k} (B : OrderedBoundary H T)
    (hn : 0 < B.length) {j : Fin B.length} {d : Bool}
    (he : H.vertex (B.edgeAt j) d = B.vertexAt (B.origin hn)) :
    j = B.origin hn ∨ j = prev (B.origin hn) := by
  obtain ⟨d',h₁,h₂⟩ := B.step j
  have h : d = d' ∨ d = !d' := by cases d <;> cases d' <;> simp
  rcases h with rfl | rfl
  · exact Or.inl (B.vertexDistinct (h₁.symm.trans he))
  · right
    have hN := congrArg Fin.val (B.vertexDistinct (h₂.symm.trans he))
    change (next j).val = 0 at hN
    have hJ : j.val + 1 = B.length := by
      by_contra hNo
      have hNext : (next j).val = j.val + 1 := by simp [next,hNo]
      omega
    apply Fin.ext
    have hz : (B.origin hn).val = 0 := rfl
    have hr : (prev (B.origin hn)).val = B.length - 1 := by simp [prev,hz]
    rw [hr]
    omega

end OrderedBoundary

namespace PartialPairMinor.LastExteriorArms

variable {M : PartialPairMinor G A T} {d : Bool}
variable (D : M.LastExteriorArms d) (hB : 2 ≤ M.boundary.length)

/-- View local pair marks in the fibre indexed by the displayed
boundary origin. -/
def terminalsAtSpliceOrigin (hx : D.oldOwner = M.spliceOrigin hB) :
    PairTerminals (OwnerFiber M.owner (M.spliceOrigin hB)) 2 :=
  fun t => ⟨(D.localPairTerminals t).val,(D.localPairTerminals t).property.trans hx⟩

private def rimCode (t : Bool) : Incidence (↥M.retained) :=
  if t then (D.toOldTrue.edge,D.toOldTrue.bit) else (D.toOldFalse.edge,D.toOldFalse.bit)

private def armCode (t : Fin 2 × Bool) : Incidence (↥M.retained) :=
  if t.1 = 0 then (D.toMate.edge,D.toMate.bit) else D.rimCode t.2

private theorem rimCode_rim (t : Bool) : (D.rimCode t).1 ∈ M.boundary.perimeterEdges := by
  cases t
  · exact D.oldFalse_rim
  · exact D.oldTrue_rim

private theorem rimCode_at (t : Bool) : M.H.atVertex (D.rimCode t) = D.oldOwner := by
  cases t
  · exact D.toOldFalse.starts
  · exact D.toOldTrue.starts

private theorem rimCode_swap_ne (t : Bool) : (D.rimCode t).1 ≠ (D.rimCode (!t)).1 := by
  have h := D.toOldFalse.edge_ne_of_disjoint_tails D.toOldTrue D.false_true_disjoint
  cases t
  · exact h
  · exact h.symm

private theorem armCode_at (t : Fin 2 × Bool) :
    M.H.atVertex (D.armCode t) = D.oldOwner := by
  by_cases h : t.1 = 0
  · simp only [armCode,h,if_true]
    exact D.toMate.starts
  · simpa [armCode,h] using D.rimCode_at t.2

private theorem armCode_hinge {U : Type*} (hx : D.oldOwner = M.spliceOrigin hB)
    (label : OwnerFiber M.owner (M.spliceOrigin hB) → U)
    (t : Fin 2 × Bool) (h : t ≠ (0,false)) (e : ↥M.retained) (s : Bool)
    (he : (e,s) = D.armCode t) (hv : M.H.vertex e s = M.spliceOrigin hB) :
    refinementHinge (G := G) (M.spliceOrigin hB) label e s hv = label (D.terminalsAtSpliceOrigin hB hx t) := by
  obtain ⟨i,b⟩ := t
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  subst e
  subst s
  fin_cases i <;> cases b
  · exact (h rfl).elim
  · rfl
  · rfl
  · rfl

private theorem code_of_attached (h₃ : M.H.degree D.oldOwner = 3)
    {e : ↥M.retained} {d : Bool} (he : M.H.vertex e d = D.oldOwner) :
    ∃ t : Fin 2 × Bool, t ≠ (0,false) ∧ (e,d) = D.armCode t := by
  have h : (e,d) ∈ Finset.univ.filter (fun a : Incidence (↥M.retained) =>
      M.H.atVertex a = D.oldOwner) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  rw [D.incidence_exhaustion h₃] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h | h | h
  · exact ⟨(0,true),by decide,h⟩
  · exact ⟨(1,false),by decide,h⟩
  · exact ⟨(1,true),by decide,h⟩

private theorem rimCode_seam (hx : D.oldOwner = M.spliceOrigin hB) :
    ∃ t : Bool, (D.rimCode t).1 = M.boundary.edgeAt (prev (M.boundary.origin (by omega))) ∧
      (D.rimCode (!t)).1 = M.boundary.edgeAt (M.boundary.origin (by omega)) := by
  let B := M.boundary
  have hN : 0 < B.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) hB
  let z := B.origin hN
  have hEdges (t : Bool) : (D.rimCode t).1 = B.edgeAt z ∨ (D.rimCode t).1 = B.edgeAt (prev z) := by
    obtain ⟨i,hi⟩ := (B.mem_perimeterEdges _).mp (D.rimCode_rim t)
    have hV : M.H.vertex (B.edgeAt i) (D.rimCode t).2 = B.vertexAt z := by
      rw [hi]
      exact (D.rimCode_at t).trans hx
    exact (B.index_of_incidence_at_origin hN hV).imp
      (fun h => hi.symm.trans (congrArg B.edgeAt h)) (fun h => hi.symm.trans (congrArg B.edgeAt h))
  rcases hEdges false with h₀ | h₀ <;> rcases hEdges true with h₁ | h₁
  · exact (D.rimCode_swap_ne false (h₀.trans h₁.symm)).elim
  · exact ⟨true,h₁,h₀⟩
  · exact ⟨false,h₀,h₁⟩
  · exact (D.rimCode_swap_ne false (h₀.trans h₁.symm)).elim

private theorem rimCode_bit_unique (hx : D.oldOwner = M.spliceOrigin hB) (t : Bool)
    {e : ↥M.retained} {s : Bool} (he : e = (D.rimCode t).1)
    (hv : M.H.vertex e s = M.spliceOrigin hB) :
    (e,s) = D.rimCode t := by
  cases t
  · change e = D.toOldFalse.edge at he
    subst e
    have hBit : s = D.toOldFalse.bit := by
      by_contra h
      have he := Bool.eq_not_of_ne h
      have hX : M.owner (G.vertex D.toOldFalse.edge.val (!D.toOldFalse.bit)) = D.oldOwner := by
        rw [← he]
        exact hv.trans hx.symm
      exact D.toOldFalse.avoids
        (Eq.mp (congrArg (fun v => v ∈ D.toOldFalse.tail.vertices) hX) D.toOldFalse.tail.start_mem_vertices)
    exact Prod.ext rfl hBit
  · change e = D.toOldTrue.edge at he
    subst e
    have hBit : s = D.toOldTrue.bit := by
      by_contra h
      have he := Bool.eq_not_of_ne h
      have hX : M.owner (G.vertex D.toOldTrue.edge.val (!D.toOldTrue.bit)) = D.oldOwner := by
        rw [← he]
        exact hv.trans hx.symm
      exact D.toOldTrue.avoids
        (Eq.mp (congrArg (fun v => v ∈ D.toOldTrue.tail.vertices) hX) D.toOldTrue.tail.start_mem_vertices)
    exact Prod.ext rfl hBit

/-- If a degree-three last endpoint's original fibre has the local
two-pair ordered minor, splice it in and increase the score. -/
theorem exists_better_of_local_minor
    (hx : D.oldOwner = M.spliceOrigin hB)
    (h₃ : M.H.degree D.oldOwner = 3)
    (hInj : Function.Injective (M.owner ∘ T))
    (hNo : ¬ HasWeakTwoLinks G A T)
    (K : OrderedPairMinor (M.spliceFiber hB) Finset.univ (D.terminalsAtSpliceOrigin hB hx)) :
    ∃ N : PartialPairMinor G A T, M.score < N.score := by
  classical
  let X := M.spliceOrigin hB
  let F := M.spliceLocalGraph hB K.owner K.retained
  let label := K.owner
  let u := label ∘ D.terminalsAtSpliceOrigin hB hx
  let hinge := refinementHinge (G := G) (R := M.retained) X label
  let Q := M.splicedGraph hB label K.retained
  let B := M.boundary
  have hB₀ : 0 < B.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) hB
  let z := B.origin hB₀
  obtain ⟨s0,hEntry,hExit⟩ := D.rimCode_seam hB hx
  obtain ⟨C,b,hZero,hAtB,hb,hZ0,hZb,hOff⟩ :=
    K.boundary.exists_splice_orientation (by decide : (1 : Fin 2) ≠ 0) s0 false
  have hC₀ : 0 < C.length := Nat.zero_lt_of_lt b.isLt
  have hU : Function.Injective u := by
    intro a b h
    exact C.positionDistinct (C.vertexDistinct ((C.terminalAt a).trans (h.trans (C.terminalAt b).symm)))
  have hOrigin : C.vertexAt (C.origin hC₀) = u (1,s0) := by
    have heq : C.origin hC₀ = C.position (1,s0) := Fin.ext hZero.symm
    rw [heq]
    exact C.terminalAt _
  have hEnd : C.vertexAt b = u (1,!s0) := by
    rw [← hAtB]
    exact C.terminalAt _
  have hCode {e : ↥M.retained} {s : Bool} (he : M.H.vertex e s = X) :
      ∃ t, t ≠ (0,false) ∧ (e,s) = D.armCode t ∧ hinge e s he = u t := by
    obtain ⟨t,ht,heq⟩ := D.code_of_attached h₃ (he.trans hx.symm)
    exact ⟨t,ht,heq,D.armCode_hinge hB hx label t ht e s heq he⟩
  have enterHinge (s : Bool) (hs : M.H.vertex (B.edgeAt (prev z)) s = X) :
      hinge (B.edgeAt (prev z)) s hs = C.vertexAt (C.origin hC₀) := by
    have heq := D.rimCode_bit_unique hB hx s0 hEntry.symm hs
    have ht : ((1 : Fin 2),s0) ≠ (0,false) := fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h)
    have h := D.armCode_hinge hB hx label (1,s0) ht _ _ (by simpa [armCode] using heq) hs
    exact h.trans hOrigin.symm
  have exitHinge (s : Bool) (hs : M.H.vertex (B.edgeAt z) s = X) :
      hinge (B.edgeAt z) s hs = C.vertexAt b := by
    have heq := D.rimCode_bit_unique hB hx (!s0) hExit.symm hs
    have ht : ((1 : Fin 2),!s0) ≠ (0,false) := fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h)
    have h := D.armCode_hinge hB hx label (1,!s0) ht _ _ (by simpa [armCode] using heq) hs
    exact h.trans hEnd.symm
  have hDet (e : ↥M.retained) (he : e ∈ B.fullDetourSet) (s : Bool) (hs : M.H.vertex e s = X) :
      C.prefixDetourLabel b (hinge e s hs) = none := by
    obtain ⟨t,ht,heq,hh⟩ := hCode hs
    have ht0 : t.1 = 0 := by
      by_contra ht0
      have hR : (D.armCode t).1 ∈ B.perimeterEdges := by simpa [armCode,ht0] using D.rimCode_rim t.2
      have he' : e = (D.armCode t).1 := congrArg Prod.fst heq
      have hE : e ∈ B.perimeterEdges := by rw [he']; exact hR
      obtain ⟨i,hi⟩ := (B.mem_perimeterEdges e).mp hE
      exact he i hi
    have hTag : t = (0,true) := by
      obtain ⟨a,c⟩ := t
      change a = 0 at ht0
      subst a
      cases c
      · exact (ht rfl).elim
      · rfl
    rw [hh,hTag]
    apply C.prefixDetourLabel_eq_none_of_complement
    exact ⟨C.position (0,true),Or.inr (by simpa using hOff.le),C.terminalAt _⟩
  have hAttInject : Function.Injective
      (fun a : {p : Incidence (↥M.retained) // M.H.atVertex p = X} =>
        hinge a.val.1 a.val.2 a.property) := by
    intro a b he
    obtain ⟨t,_,ht,ht'⟩ := hCode a.property
    obtain ⟨v,_,hv,hv'⟩ := hCode b.property
    have hEq := hU (ht'.symm.trans (he.trans hv'))
    exact Subtype.ext (ht.trans ((congrArg D.armCode hEq).trans hv.symm))
  have hInnerDegree (a : Fin K.vertexCount) :
      Q.degree (.inr a) = if a = u (0,false) then 2 else 3 := by
    let P := M.H.hingeIncidences X hinge a
    have hD : Q.degree (.inr a) = F.degree a + P.card := M.H.spliceVertex_degree_inner F X hinge a
    by_cases ht : ∃ j, u j = a
    · obtain ⟨j,rfl⟩ := ht
      have hDeg : F.degree (u j) = 2 := K.terminalDegree j
      rw [hD,hDeg]
      by_cases hJ : j = (0,false)
      · subst j
        have h0 : P.card = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨h,hh⟩ := (M.H.mem_hingeIncidences X hinge _ e).mp he
          obtain ⟨t,ht,_,hEq⟩ := hCode h
          exact ht (hU (hEq.symm.trans hh))
        simp [h0]
      · have hCard : P.card = 1 := by
          apply le_antisymm (M.H.hingeIncidences_card_le_one X hinge hAttInject _)
          apply Finset.card_pos.mpr
          let e := D.armCode j
          have h := (D.armCode_at j).trans hx
          exact ⟨e,(M.H.mem_hingeIncidences X hinge _ e).mpr
            ⟨h,D.armCode_hinge hB hx label j hJ _ _ rfl h⟩⟩
        have hNe : u j ≠ u (0,false) := fun he => hJ (hU he)
        simp [hCard,hNe]
    · have hDeg : F.degree a = 3 := K.otherDegree a (fun j h => ht ⟨j,h⟩)
      have h0 : P.card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨h,hh⟩ := (M.H.mem_hingeIncidences X hinge _ e).mp he
        obtain ⟨t,_,_,hEq⟩ := hCode h
        exact ht ⟨t,hEq.symm.trans hh⟩
      have hNe : a ≠ u (0,false) := fun he => ht ⟨(0,false),he.symm⟩
      rw [hD,hDeg,h0]
      simp [hNe]
  have hNewOrig : refinedOwner label (T (Fin.last m,d)) = .inr (u (0,false)) :=
    refinedOwner_pos label hx
  have hOldNe (a : Fin m × Bool) : M.owner (initialPairs T a) ≠ X := by
    intro he
    have h := hInj (he.trans hx.symm)
    exact (Fin.castSucc_lt_last a.1).ne (congrArg Prod.fst h)
  have hDegreeMax (a : RefinedVertices X (Fin K.vertexCount)) : Q.degree a ≤ 3 := by
    cases a with
    | inl a => exact (M.H.spliceVertex_degree_outer F X hinge a).le.trans (M.subcubic a.val)
    | inr a => rw [hInnerDegree]; split <;> omega
  have hMarkD (a : Fin m × Bool) : Q.degree (refinedOwner label (initialPairs T a)) = 2 := by
    rw [refinedOwner_neg label (hOldNe a),M.H.spliceVertex_degree_outer F X hinge]
    exact M.initialDegree a
  have hOther (a : RefinedVertices X (Fin K.vertexCount)) (hn : ∀ t, refinedOwner label (T t) ≠ a) :
      Q.degree a = 3 := by
    cases a with
    | inl a =>
      rw [M.H.spliceVertex_degree_outer F X hinge]
      apply M.unmarkedDegree
      intro j h
      have hNe : M.owner (T j) ≠ X := h.symm ▸ a.property
      exact hn j ((refinedOwner_neg label hNe).trans (congrArg Sum.inl (Subtype.ext h)))
    | inr a =>
      have hNe : a ≠ u (0,false) := fun he => hn (Fin.last m,d) (he.symm ▸ hNewOrig)
      rw [hInnerDegree,if_neg hNe]
  have hArmOut (t : Bool) : M.H.vertex (D.rimCode t).1 (!(D.rimCode t).2) ≠ X := by
    intro he
    have he' := he.trans hx.symm
    cases t
    · exact D.toOldFalse.avoids
        (Eq.mp (congrArg (fun v => v ∈ D.toOldFalse.tail.vertices) he') D.toOldFalse.tail.start_mem_vertices)
    · exact D.toOldTrue.avoids
        (Eq.mp (congrArg (fun v => v ∈ D.toOldTrue.tail.vertices) he') D.toOldTrue.tail.start_mem_vertices)
  have hConn : Linkage.TwoConnected Q.underlying := by
    have hF₀ : M.H.vertex (D.rimCode false).1 (D.rimCode false).2 = X := (D.rimCode_at false).trans hx
    have hF₁ : M.H.vertex (D.rimCode true).1 (D.rimCode true).2 = X := (D.rimCode_at true).trans hx
    apply M.H.spliceVertex_twoConnected F X hinge M.twoConnected K.twoConnected
      (D.rimCode false).1 (D.rimCode true).1 (D.rimCode false).2 (D.rimCode true).2
      hF₀ hF₁ (hArmOut false) (hArmOut true)
    have h₀ := D.armCode_hinge hB hx label (1,false) (by decide) _ _ rfl hF₀
    have h₁ := D.armCode_hinge hB hx label (1,true) (by decide) _ _ rfl hF₁
    exact fun eq => (by decide : ((1 : Fin 2),false) ≠ (1,true)) (hU (h₀.symm.trans (eq.trans h₁)))
  let positions := fun a : Fin m × Bool => B.oldSplicePos b (B.position a)
  have hPos : Function.Injective positions := by
    intro a b' he
    apply B.positionDistinct
    apply Fin.ext
    have hh := congrArg Fin.val he
    change b.val + (B.position a).val = b.val + (B.position b').val at hh
    omega
  have hMarked (a : Fin m × Bool) : B.spliceVertexAt C hB₀ b (positions a) =
      refinedOwner label (initialPairs T a) := by
    have hZ : B.position a ≠ z := fun he => hOldNe a ((B.terminalAt a).symm.trans (congrArg B.vertexAt he))
    rw [show positions a = B.oldSplicePos b (B.position a) from rfl,
      B.spliceVertexAt_old C hB₀ b _ hZ,refinedOwner_neg label (hOldNe a)]
    exact congrArg Sum.inl (Subtype.ext (B.terminalAt a))
  let P := M.buildSplice hB label K.retained K.ownerOnto
    ⟨K.retainedSub,K.deletedInternal,K.connectedFiber⟩ C b hb exitHinge enterHinge hDet hConn
    hDegreeMax hMarkD hOther positions hPos hMarked hNo
  have hGood := P.good_interior (u (0,false)) ⟨(Fin.last m,d),hNewOrig⟩
    (by rw [hInnerDegree,if_pos rfl]) ⟨C.position (0,false),hZb.le,C.terminalAt _⟩
  have hOld : X ∉ M.goodVertices := by
    intro hh
    have := ((M.mem_goodVertices_iff X).mp hh).2.1
    have hdeg : M.H.degree X = 3 := by
      change M.H.degree (M.spliceOrigin hB) = 3
      rw [← hx]
      exact h₃
    omega
  refine ⟨P.minor,P.score_lt_of_local_good {u (0,false)} ?_ ?_⟩
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact hGood
  · simpa [hOld]

end PartialPairMinor.LastExteriorArms
end Flow8.DevosSeed.LinkageObstruction
