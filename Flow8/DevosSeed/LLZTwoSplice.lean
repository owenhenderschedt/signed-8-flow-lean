import Flow8.DevosSeed.LLZTwoExterior
import Flow8.DevosSeed.LLZThreeSplice
import Flow8.DevosSeed.LinkageFiberBridge

/-! The large-fiber replacement in LLZ Claim 6.4. A local ordered
four-terminal minor separates the fused marks and increases the score. -/

namespace Flow8.DevosSeed.LinkageObstruction.PartialPairMinor.FusedExterior

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open OrderedBoundary

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable {M : PartialPairMinor G A T} {j : Fin m} {c d : Bool}
variable (D : M.FusedExterior j c d) (hB : 2 ≤ M.boundary.length)

def terminalsAtSpliceOrigin (hx : D.origin = M.spliceOrigin hB) :
    PairTerminals (OwnerFiber M.owner (M.spliceOrigin hB)) 2 :=
  fun t => ⟨(D.localTerminals t).val,(D.localTerminals t).property.trans hx⟩

def code (s : Bool) : Incidence (↥M.retained) :=
  if s then (D.toOld,D.oldBit) else (D.toNew,D.newBit)

private def tag (s : Bool) : Fin 2 := if s then 1 else 0

theorem code_at (s : Bool) : M.H.atVertex (D.code s) = D.origin := by
  cases s
  · exact D.newInside
  · exact D.oldInside

theorem code_outside (s : Bool) : M.H.vertex (D.code s).1 (!(D.code s).2) ≠ D.origin := by
  cases s
  · exact D.newOutside
  · exact D.oldOutside

theorem code_exhaustion (h₂ : M.H.degree D.origin = 2) {e : ↥M.retained} {b : Bool}
    (he : M.H.vertex e b = D.origin) : ∃ s, (e,b) = D.code s := by
  classical
  let C := Finset.univ.filter (fun a : Incidence (↥M.retained) => M.H.atVertex a = D.origin)
  have hC : C.card = 2 := h₂
  have heq : ({D.code false,D.code true} : Finset (Incidence (↥M.retained))) = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.code_at false⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.code_at true⟩
    · rw [hC]
      exact le_of_eq (Finset.card_eq_two.mpr ⟨D.code false,D.code true,
        fun he => D.distinct (congrArg Prod.fst he),rfl⟩).symm
  have hmm : (e,b) ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
  rw [← heq,Finset.mem_insert,Finset.mem_singleton] at hmm
  exact hmm.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

theorem code_hinge {U : Type*} (hx : D.origin = M.spliceOrigin hB)
    (label : OwnerFiber M.owner (M.spliceOrigin hB) → U)
    (s : Bool) (e : ↥M.retained) (b : Bool)
    (he : (e,b) = D.code s) (hv : M.H.vertex e b = M.spliceOrigin hB) :
    refinementHinge (G := G) (M.spliceOrigin hB) label e b hv =
      label (D.terminalsAtSpliceOrigin hB hx (tag s,true)) := by
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  subst e
  subst b
  cases s <;> rfl

theorem code_of_seam (hx : D.origin = M.spliceOrigin hB)
    (h₂ : M.H.degree D.origin = 2) :
    ∃ s : Bool, (D.code s).1 = M.boundary.edgeAt (prev (M.boundary.origin (by omega))) ∧
      (D.code (!s)).1 = M.boundary.edgeAt (M.boundary.origin (by omega)) := by
  let B := M.boundary
  have hB₀ : 0 < B.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) hB
  let z := B.origin hB₀
  obtain ⟨i,_,hi⟩ := B.step (prev z)
  have hi' : M.H.vertex (B.edgeAt (prev z)) (!i) = D.origin :=
    hi.trans ((congrArg B.vertexAt (next_prev z)).trans hx.symm)
  obtain ⟨o,ho,_⟩ := B.step z
  obtain ⟨s,hs⟩ := D.code_exhaustion h₂ hi'
  obtain ⟨t,ht⟩ := D.code_exhaustion h₂ (ho.trans hx.symm)
  have hNe : prev z ≠ z := by
    intro he
    exact next_ne_self_of_two hB z ((congrArg next he).symm.trans (next_prev z))
  have hTag : t ≠ s := by
    intro he
    apply hNe
    apply B.edgeDistinct
    exact (congrArg Prod.fst hs).trans ((congrArg (fun r => (D.code r).1) he).symm.trans
      (congrArg Prod.fst ht).symm)
  have hT : t = !s := Bool.eq_not_of_ne hTag
  exact ⟨s,(congrArg Prod.fst hs).symm,by rw [← hT]; exact (congrArg Prod.fst ht).symm⟩

theorem code_bit_unique (hx : D.origin = M.spliceOrigin hB) (s : Bool)
    {e : ↥M.retained} {b : Bool} (he : e = (D.code s).1)
    (hv : M.H.vertex e b = M.spliceOrigin hB) :
    (e,b) = D.code s := by
  subst e
  apply Prod.ext
  · rfl
  by_contra h
  have hb : b = !(D.code s).2 := Bool.eq_not_of_ne h
  exact D.code_outside s (by rw [← hb]; exact hv.trans hx.symm)

/-- A local two-pair ordered minor restores both fused marks on the
boundary, strictly increasing its maximality score. -/
theorem exists_better_of_local_minor
    (hx : D.origin = M.spliceOrigin hB)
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
  let old : Fin m × Bool := (j,c)
  have hOldAt : (M.owner ∘ initialPairs T) old = X := D.fused.trans hx
  have h₂ : M.H.degree D.origin = 2 := by
    change M.H.degree (M.owner (T (Fin.last m,d))) = 2
    rw [← D.fused]
    exact M.initialDegree old
  obtain ⟨s0,hEntry,hExit⟩ := D.code_of_seam hB hx h₂
  have hTag : tag s0 ≠ tag (!s0) := by cases s0 <;> decide
  obtain ⟨C,b,hZero,hAtB,hb,hP₀,hP₁⟩ :=
    K.boundary.exists_splice_orientation_two_pairs hTag true true
  have hC₀ : 0 < C.length := Nat.zero_lt_of_lt b.isLt
  have hU : Function.Injective u := by
    intro a b h
    exact C.positionDistinct (C.vertexDistinct ((C.terminalAt a).trans (h.trans (C.terminalAt b).symm)))
  have hOrigin : C.vertexAt (C.origin hC₀) = u (tag s0,true) := by
    have heq : C.origin hC₀ = C.position (tag s0,true) := Fin.ext hZero.symm
    rw [heq]
    exact C.terminalAt _
  have hEnd : C.vertexAt b = u (tag (!s0),true) := by
    rw [← hAtB]
    exact C.terminalAt _
  have hNewRim : C.position (0,false) < b := by
    cases s0
    · exact hP₀
    · exact hP₁
  have hOldRim : C.position (1,false) < b := by
    cases s0
    · exact hP₁
    · exact hP₀
  have hCode {e : ↥M.retained} {s : Bool} (he : M.H.vertex e s = X) :
      ∃ t, (e,s) = D.code t ∧ hinge e s he = u (tag t,true) := by
    obtain ⟨t,heq⟩ := D.code_exhaustion h₂ (he.trans hx.symm)
    exact ⟨t,heq,D.code_hinge hB hx label t e s heq he⟩
  have enterHinge (s : Bool) (hs : M.H.vertex (B.edgeAt (prev z)) s = X) :
      hinge (B.edgeAt (prev z)) s hs = C.vertexAt (C.origin hC₀) := by
    have heq := D.code_bit_unique hB hx s0 hEntry.symm hs
    exact (D.code_hinge hB hx label s0 _ _ heq hs).trans hOrigin.symm
  have exitHinge (s : Bool) (hs : M.H.vertex (B.edgeAt z) s = X) :
      hinge (B.edgeAt z) s hs = C.vertexAt b := by
    have heq := D.code_bit_unique hB hx (!s0) hExit.symm hs
    exact (D.code_hinge hB hx label (!s0) _ _ heq hs).trans hEnd.symm
  have hDet (e : ↥M.retained) (he : e ∈ B.fullDetourSet) (s : Bool) (hs : M.H.vertex e s = X) :
      C.prefixDetourLabel b (hinge e s hs) = none := by
    obtain ⟨t,heq,_⟩ := hCode hs
    have heq' : e = (D.code t).1 := congrArg Prod.fst heq
    by_cases h : t = s0
    · exact (he (prev z) ((heq'.trans ((congrArg (fun x => (D.code x).1) h).trans hEntry)).symm)).elim
    · have h' : t = !s0 := Bool.eq_not_of_ne h
      exact (he z ((heq'.trans ((congrArg (fun x => (D.code x).1) h').trans hExit)).symm)).elim
  have hAtt : Function.Injective
      (fun a : {p : Incidence (↥M.retained) // M.H.atVertex p = X} =>
        hinge a.val.1 a.val.2 a.property) := by
    intro a b he
    obtain ⟨s,hs,hs'⟩ := hCode a.property
    obtain ⟨t,ht,ht'⟩ := hCode b.property
    have hEq := congrArg Prod.fst (hU (hs'.symm.trans (he.trans ht')))
    have hST : s = t := by cases s <;> cases t <;> simp_all [tag]
    exact Subtype.ext (hs.trans ((congrArg D.code hST).trans ht.symm))
  have hInnerD (a : Fin K.vertexCount) :
      Q.degree (.inr a) = if a = u (0,false) ∨ a = u (1,false) then 2 else 3 := by
    let P := M.H.hingeIncidences X hinge a
    have hD : Q.degree (.inr a) = F.degree a + P.card := M.H.spliceVertex_degree_inner F X hinge a
    by_cases ht : ∃ p, u p = a
    · obtain ⟨p,rfl⟩ := ht
      have hDeg : F.degree (u p) = 2 := K.terminalDegree p
      rw [hD,hDeg]
      by_cases hp : p.2 = false
      · have h0 : P.card = 0 := by
          apply Finset.card_eq_zero.mpr
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨h,hh⟩ := (M.H.mem_hingeIncidences X hinge _ e).mp he
          obtain ⟨t,_,hEq⟩ := hCode h
          have he' := congrArg Prod.snd (hU (hEq.symm.trans hh))
          simpa [hp] using he'
        have hp' : u p = u (0,false) ∨ u p = u (1,false) := by
          obtain ⟨i,c⟩ := p
          change c = false at hp
          subst c
          fin_cases i <;> simp
        simp [h0,hp']
      · have hp' : p.2 = true := Bool.eq_true_of_not_eq_false hp
        have hCard : P.card = 1 := by
          apply le_antisymm (M.H.hingeIncidences_card_le_one X hinge hAtt _)
          apply Finset.card_pos.mpr
          obtain ⟨i,c⟩ := p
          change c = true at hp'
          subst c
          let s := if i = 0 then false else true
          have hs : tag s = i := by fin_cases i <;> decide
          let e := D.code s
          have h := (D.code_at s).trans hx
          refine ⟨e,(M.H.mem_hingeIncidences X hinge _ e).mpr ⟨h,?_⟩⟩
          exact (D.code_hinge hB hx label s _ _ rfl h).trans (congrArg (fun k => u (k,true)) hs)
        have hNe₀ : u p ≠ u (0,false) := fun he => hp (congrArg Prod.snd (hU he))
        have hNe₁ : u p ≠ u (1,false) := fun he => hp (congrArg Prod.snd (hU he))
        simp [hCard,hNe₀,hNe₁]
    · have hDeg : F.degree a = 3 := K.otherDegree a (fun j h => ht ⟨j,h⟩)
      have h0 : P.card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨h,hh⟩ := (M.H.mem_hingeIncidences X hinge _ e).mp he
        obtain ⟨t,_,hEq⟩ := hCode h
        exact ht ⟨(tag t,true),hEq.symm.trans hh⟩
      have hNe₀ : a ≠ u (0,false) := fun he => ht ⟨(0,false),he.symm⟩
      have hNe₁ : a ≠ u (1,false) := fun he => ht ⟨(1,false),he.symm⟩
      rw [hD,hDeg,h0]
      simp [hNe₀,hNe₁]
  have hNewOrig : refinedOwner label (T (Fin.last m,d)) = .inr (u (0,false)) :=
    refinedOwner_pos label hx
  have hOldOrig : refinedOwner label (initialPairs T old) = .inr (u (1,false)) :=
    refinedOwner_pos label hOldAt
  have hOldInj : Function.Injective (M.owner ∘ initialPairs T) := by
    intro a b he
    exact B.positionDistinct (B.vertexDistinct ((B.terminalAt a).trans (he.trans (B.terminalAt b).symm)))
  have hOldNe {a : Fin m × Bool} (ha : a ≠ old) : M.owner (initialPairs T a) ≠ X :=
    fun h => ha (hOldInj (h.trans hOldAt.symm))
  have hMax (a : RefinedVertices X (Fin K.vertexCount)) : Q.degree a ≤ 3 := by
    cases a with
    | inl a => exact (M.H.spliceVertex_degree_outer F X hinge a).le.trans (M.subcubic a.val)
    | inr a => rw [hInnerD]; split <;> omega
  have h2Old (a : Fin m × Bool) : Q.degree (refinedOwner label (initialPairs T a)) = 2 := by
    by_cases h : a = old
    · rw [h,hOldOrig,hInnerD,if_pos (Or.inr rfl)]
    · rw [refinedOwner_neg label (hOldNe h),M.H.spliceVertex_degree_outer F X hinge]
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
      have hN₀ : a ≠ u (0,false) := fun he => hn (Fin.last m,d) (he.symm ▸ hNewOrig)
      have hN₁ : a ≠ u (1,false) := fun he => hn (j.castSucc,c) (he.symm ▸ hOldOrig)
      rw [hInnerD,if_neg (not_or.mpr ⟨hN₀,hN₁⟩)]
  have hConn : Linkage.TwoConnected Q.underlying := by
    have hF₀ : M.H.vertex (D.code false).1 (D.code false).2 = X := (D.code_at false).trans hx
    have hF₁ : M.H.vertex (D.code true).1 (D.code true).2 = X := (D.code_at true).trans hx
    apply M.H.spliceVertex_twoConnected F X hinge M.twoConnected K.twoConnected
      (D.code false).1 (D.code true).1 (D.code false).2 (D.code true).2
      hF₀ hF₁ (fun he => D.code_outside false (he.trans hx.symm))
      (fun he => D.code_outside true (he.trans hx.symm))
    have h₀ := D.code_hinge hB hx label false _ _ rfl hF₀
    have h₁ := D.code_hinge hB hx label true _ _ rfl hF₁
    exact fun eq => (by decide : ((0 : Fin 2),true) ≠ (1,true)) (hU (h₀.symm.trans (eq.trans h₁)))
  let positions := fun a : Fin m × Bool => if a = old then
    B.localSplicePos hB₀ b (C.position (1,false)) hOldRim.le
    else B.oldSplicePos b (B.position a)
  have hOrig {a : Fin m × Bool} (ha : a ≠ old) : B.position a ≠ z :=
    fun he => hOldNe ha ((B.terminalAt a).symm.trans (congrArg B.vertexAt he))
  have hOldVal {a : Fin m × Bool} (ha : a ≠ old) : 0 < (B.position a).val := by
    apply Nat.pos_of_ne_zero
    exact fun h => hOrig ha (Fin.ext h)
  have hPos : Function.Injective positions := by
    intro a b' he
    by_cases ha : a = old <;> by_cases hb : b' = old
    · exact ha.trans hb.symm
    · have h := congrArg Fin.val he
      have h0 := hOldVal hb
      simp [positions,ha,hb,oldSplicePos,localSplicePos] at h
      omega
    · have h := congrArg Fin.val he
      have h0 := hOldVal ha
      simp [positions,ha,hb,oldSplicePos,localSplicePos] at h
      omega
    · apply B.positionDistinct
      apply Fin.ext
      have h := congrArg Fin.val he
      simp [positions,ha,hb,oldSplicePos] at h
      exact h
  have hMarks (a : Fin m × Bool) : B.spliceVertexAt C hB₀ b (positions a) =
      refinedOwner label (initialPairs T a) := by
    by_cases ha : a = old
    · rw [show positions a = B.localSplicePos hB₀ b (C.position (1,false)) hOldRim.le by simp [positions,ha],
        B.spliceVertexAt_local C hB₀ b,ha,hOldOrig]
      exact congrArg Sum.inr (C.terminalAt _)
    · rw [show positions a = B.oldSplicePos b (B.position a) by simp [positions,ha],
        B.spliceVertexAt_old C hB₀ b _ (hOrig ha),refinedOwner_neg label (hOldNe ha)]
      exact congrArg Sum.inl (Subtype.ext (B.terminalAt a))
  let P := M.buildSplice hB label K.retained K.ownerOnto
    ⟨K.retainedSub,K.deletedInternal,K.connectedFiber⟩ C b hb exitHinge enterHinge hDet hConn
    hMax h2Old hOther positions hPos hMarks hNo
  have hGood₀ := P.good_interior (u (0,false)) ⟨(Fin.last m,d),hNewOrig⟩
    (by rw [hInnerD,if_pos (Or.inl rfl)]) ⟨C.position (0,false),hNewRim.le,C.terminalAt _⟩
  have hGood₁ := P.good_interior (u (1,false)) ⟨(j.castSucc,c),hOldOrig⟩
    (by rw [hInnerD,if_pos (Or.inr rfl)]) ⟨C.position (1,false),hOldRim.le,C.terminalAt _⟩
  have hUl : u (0,false) ≠ u (1,false) := fun h =>
    (by decide : ((0 : Fin 2),false) ≠ (1,false)) (hU h)
  refine ⟨P.minor,P.score_lt_of_local_good {u (0,false),u (1,false)} ?_ ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hGood₀
    · obtain rfl := Finset.mem_singleton.mp ha
      exact hGood₁
  · have hN : ({u (0,false),u (1,false)} : Finset (Fin K.vertexCount)).card = 2 :=
      Finset.card_eq_two.mpr ⟨_,_,hUl,rfl⟩
    rw [hN]
    split <;> omega

theorem degree_origin : M.H.degree D.origin = 2 := by
  change M.H.degree (M.owner (T (Fin.last m,d))) = 2
  rw [← D.fused]
  exact M.initialDegree (j,c)

def fiberShore : Finset V := Finset.univ.filter (fun v => M.owner v = D.origin)

@[simp] theorem mem_fiberShore (v : V) : v ∈ D.fiberShore ↔ M.owner v = D.origin := by
  simp [fiberShore]

theorem other_owner_ne {e : ↥M.retained} {s : Bool} (hs : M.H.vertex e s = D.origin) :
    M.H.vertex e (!s) ≠ D.origin := by
  obtain ⟨t,h⟩ := D.code_exhaustion D.degree_origin hs
  have he := congrArg (fun a : Incidence (↥M.retained) => M.H.vertex a.1 (!a.2)) h
  exact fun hf => D.code_outside t (he.symm.trans hf)

theorem fiberEdges_eq_inside : G.fiberEdges M.contraction D.origin = G.edgesInside A D.fiberShore := by
  classical
  ext e
  simp only [G.mem_fiberEdges,G.mem_edgesInside,D.mem_fiberShore]
  constructor
  · rintro ⟨ha,hR,hf⟩
    exact ⟨ha,hf,(M.contraction.deletedInternal e ha hR).symm.trans hf⟩
  · rintro ⟨ha,hf,ht⟩
    refine ⟨ha,fun he => ?_,hf⟩
    exact D.other_owner_ne (e := ⟨e,he⟩) (s := false) hf ht

theorem boundaryOn_fiberShore_eq :
    G.boundaryOn A D.fiberShore = {D.toNew.val,D.toOld.val} := by
  classical
  ext e
  simp only [G.mem_boundaryOn,D.mem_fiberShore,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨he,hc⟩
    have heR : e ∈ M.retained := by
      by_contra h
      have hh := M.contraction.deletedInternal e he h
      exact hc (by rw [hh])
    have hbit : ∃ b, M.owner (G.vertex e b) = D.origin := by
      by_cases h : M.owner (G.vertex e false) = D.origin
      · exact ⟨false,h⟩
      · by_cases h' : M.owner (G.vertex e true) = D.origin
        · exact ⟨true,h'⟩
        · exact (hc (propext ⟨fun hh => (h hh).elim,fun hh => (h' hh).elim⟩)).elim
    obtain ⟨s,hs⟩ := hbit
    obtain ⟨t,ht⟩ := D.code_exhaustion D.degree_origin (e := ⟨e,heR⟩) (b := s) hs
    have h := congrArg (fun a : Incidence (↥M.retained) => a.1.val) ht
    cases t
    · exact Or.inl h
    · exact Or.inr h
  · have get (t : Bool) : (D.code t).1.val ∈ A ∧
        (M.owner (G.vertex (D.code t).1.val false) = D.origin) ≠
          (M.owner (G.vertex (D.code t).1.val true) = D.origin) := by
      refine ⟨M.contraction.retained_subset (D.code t).1.property,?_⟩
      intro h
      have hI := D.code_at t
      have hO := D.code_outside t
      cases hb : (D.code t).2
      · change (D.code t).2 = false at hb
        exact hO (by
          change M.owner (G.vertex (D.code t).1.val (!(D.code t).2)) = D.origin
          change M.owner (G.vertex (D.code t).1.val (D.code t).2) = D.origin at hI
          simp only [hb,Bool.not_false] at hI ⊢
          exact h ▸ hI)
      · change (D.code t).2 = true at hb
        exact hO (by
          change M.owner (G.vertex (D.code t).1.val (!(D.code t).2)) = D.origin
          change M.owner (G.vertex (D.code t).1.val (D.code t).2) = D.origin at hI
          simp only [hb,Bool.not_true] at hI ⊢
          exact h.symm ▸ hI)
    rintro (rfl | rfl)
    · exact get false
    · exact get true

theorem boundary_card_fiberShore : (G.boundaryOn A D.fiberShore).card = 2 := by
  classical
  rw [D.boundaryOn_fiberShore_eq]
  exact Finset.card_eq_two.mpr ⟨_,_,fun h => D.distinct (Subtype.ext h),rfl⟩

theorem fiberShore_connected : G.ConnectedOn (G.edgesInside A D.fiberShore) D.fiberShore := by
  classical
  letI : Nonempty (↥D.fiberShore) := ⟨⟨T (Fin.last m,d),(D.mem_fiberShore _).mpr rfl⟩⟩
  refine ⟨fun u v => ?_⟩
  have hu := (D.mem_fiberShore u.val).mp u.property
  have hv := (D.mem_fiberShore v.val).mp v.property
  obtain ⟨p,hp⟩ := M.contraction.connectedFiber u.val v.val (hu.trans hv.symm)
  have hV (z : V) (hz : z ∈ p.vertices) : z ∈ D.fiberShore :=
    (D.mem_fiberShore z).mpr ((M.contraction.fiber_walk_footprint p hp z hz).trans hu)
  have hE (f : E) (hf : f ∈ p.edges) : f ∈ G.edgesInside A D.fiberShore :=
    G.mem_edgesInside.mpr ⟨(hp f hf).1,hV _ (p.end_mem_vertices_of_edge hf false),
      hV _ (p.end_mem_vertices_of_edge hf true)⟩
  exact G.actual_walk_reachable_inside p _ _ hE hV v.val p.end_mem_vertices

/-- Before complete distinctness is known, the fibre of the fused
old/new labels contains exactly those two marked indices. -/
theorem only_labels_in_fiber (hMate : M.owner (T (Fin.last m,!d)) ≠ D.origin)
    (t : Fin (m + 1) × Bool) (ht : T t ∈ D.fiberShore) :
    t = (Fin.last m,d) ∨ t = (j.castSucc,c) := by
  have hOld : Function.Injective (M.owner ∘ initialPairs T) := by
    intro a b h
    exact M.boundary.positionDistinct (M.boundary.vertexDistinct
      ((M.boundary.terminalAt a).trans (h.trans (M.boundary.terminalAt b).symm)))
  obtain ⟨i,s⟩ := t
  refine Fin.lastCases (motive := fun i => T (i,s) ∈ D.fiberShore →
    (i,s) = (Fin.last m,d) ∨ (i,s) = (j.castSucc,c)) ?_ ?_ i ht
  · intro h
    by_cases he : s = d
    · exact Or.inl (congrArg (fun t => (Fin.last m,t)) he)
    · have hs : s = !d := Bool.eq_not_of_ne he
      exact (hMate (hs ▸ (D.mem_fiberShore _).mp h)).elim
  · intro i hi
    apply Or.inr
    have he : (i,s) = (j,c) := hOld
      (show (M.owner ∘ initialPairs T) (i,s) = (M.owner ∘ initialPairs T) (j,c) from
        ((D.mem_fiberShore _).mp hi).trans D.fused.symm)
    exact congrArg (fun a : Fin m × Bool => (a.1.castSucc,a.2)) he

/-- The non-bridgeless branch in Claim 6.4 is an actual single edge
between the two fused original terminals. -/
theorem bridge_case_is_K2 (hMate : M.owner (T (Fin.last m,!d)) ≠ D.origin)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hRich : TerminalRichTwoCuts G A T)
    (hLower : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 2 ≤ (G.boundaryOn A X).card)
    (hBr : ¬ G.BridgelessOn (G.fiberEdges M.contraction D.origin)) :
    ∃ e, G.fiberEdges M.contraction D.origin = {e} ∧
      D.fiberShore = {T (Fin.last m,d),T (j.castSucc,c)} := by
  classical
  have hProper : D.fiberShore ≠ Finset.univ := by
    intro h
    exact hMate ((D.mem_fiberShore _).mp (h.symm ▸ Finset.mem_univ _))
  rw [D.fiberEdges_eq_inside] at hBr
  unfold BridgelessOn at hBr
  push Not at hBr
  obtain ⟨e,he,hn⟩ := hBr
  obtain ⟨P⟩ := G.exists_fiberBridgeSplit D.fiberShore_connected he hn
  have hAtMost (a b c' : Fin (m + 1) × Bool) (ha : T a ∈ D.fiberShore)
      (hb : T b ∈ D.fiberShore) (hc : T c' ∈ D.fiberShore) :
      a = b ∨ a = c' ∨ b = c' := by
    have hA := D.only_labels_in_fiber hMate a ha
    have hB := D.only_labels_in_fiber hMate b hb
    have hC := D.only_labels_in_fiber hMate c' hc
    rcases hA with ha' | ha' <;> rcases hB with hb' | hb'
    · exact Or.inl (ha'.trans hb'.symm)
    · exact hC.elim (fun hc' => Or.inr (Or.inl (ha'.trans hc'.symm)))
        (fun hc' => Or.inr (Or.inr (hb'.trans hc'.symm)))
    · exact hC.elim (fun hc' => Or.inr (Or.inr (hb'.trans hc'.symm)))
        (fun hc' => Or.inr (Or.inl (ha'.trans hc'.symm)))
    · exact Or.inl (ha'.trans hb'.symm)
  obtain ⟨a,b,hab,ha,hb⟩ := P.twoCut_marked_singletons G hRich hLower hProper
    D.boundary_card_fiberShore hAtMost
  have ha' : T a ∈ D.fiberShore := P.left_subset G (ha.symm ▸ Finset.mem_singleton_self _)
  have hb' : T b ∈ D.fiberShore := P.right_subset G (hb.symm ▸ Finset.mem_singleton_self _)
  have hS : D.fiberShore = {T a,T b} := by rw [← P.cover,ha,hb]; simp
  refine ⟨e,D.fiberEdges_eq_inside.trans (P.edges_eq_singleton_of_two_singletons G hLoop ha hb),?_⟩
  rcases D.only_labels_in_fiber hMate a ha' with ha₀ | ha₀ <;>
    rcases D.only_labels_in_fiber hMate b hb' with hb₀ | hb₀
  · exact (hab (ha₀.trans hb₀.symm)).elim
  · simpa [ha₀,hb₀] using hS
  · simpa [ha₀,hb₀,Finset.pair_comm] using hS
  · exact (hab (ha₀.trans hb₀.symm)).elim

end Flow8.DevosSeed.LinkageObstruction.PartialPairMinor.FusedExterior
