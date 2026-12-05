import Flow8.DevosSeed.LLZFuseSolution
import Flow8.DevosSeed.LLZK2SpliceDetours
import Flow8.DevosSeed.LLZOpenSpliceMinor
import Flow8.DevosSeed.LLZSpliceIdentityDegree

/-! The single-edge exception in LLZ Claim 6.4. Restoring the actual
edge puts both fused original marks on the perimeter at degree two. -/

namespace Flow8.DevosSeed.LinkageObstruction.PartialPairMinor

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}

theorem fusedK2_improves (M : PartialPairMinor G A T)
    (hTD : ∀ a, G.subgraphDegree A (T a) = 2)
    (hNo : ¬ HasWeakTwoLinks G A T) : M.FusedK2Improves := by
  classical
  intro j c d D hB hx hK2
  obtain ⟨f,hFibre,hShore⟩ := hK2
  let X := M.spliceOrigin hB
  let U := OwnerFiber M.owner X
  let L := ↥(G.fiberEdges M.contraction X)
  let S : Finset L := Finset.univ
  let label : U → U := id
  let F := M.spliceLocalGraph hB label S
  let hinge := refinementHinge (G := G) (R := M.retained) X label
  let Q := M.splicedGraph hB label S
  let B := M.boundary
  have hB₀ : 0 < B.length := Nat.lt_of_lt_of_le (by decide : 0 < 2) hB
  let z := B.origin hB₀
  let old : Fin m × Bool := (j,c)
  have hOldAt : (M.owner ∘ initialPairs T) old = X := D.fused.trans hx
  obtain ⟨s0,hEntry,hExit⟩ := D.code_of_seam hB hx D.degree_origin
  let port : Bool → U := fun s =>
    ⟨G.vertex (D.code s).1.val (D.code s).2,(D.code_at s).trans hx⟩
  have hPN : port false ≠ port true := fun he =>
    D.portsDistinct (congrArg (fun v : U => v.val) he)
  have hPortInj : Function.Injective port := by
    intro a b he
    cases a <;> cases b <;> first | rfl | exact (hPN he).elim | exact (hPN he.symm).elim
  have hVals (v : U) : v.val = T (Fin.last m,d) ∨ v.val = T (j.castSucc,c) := by
    have hV := (D.mem_fiberShore v.val).mpr (v.property.trans hx.symm)
    rw [hShore,Finset.mem_insert,Finset.mem_singleton] at hV
    exact hV
  have hPorts (v : U) : v = port false ∨ v = port true := by
    rcases hVals (port false) with h₀ | h₀ <;> rcases hVals (port true) with h₁ | h₁
    · exact (hPN (Subtype.ext (h₀.trans h₁.symm))).elim
    · exact (hVals v).imp (fun h => Subtype.ext (h.trans h₀.symm)) (fun h => Subtype.ext (h.trans h₁.symm))
    · exact (hVals v).symm.imp (fun h => Subtype.ext (h.trans h₀.symm)) (fun h => Subtype.ext (h.trans h₁.symm))
    · exact (hPN (Subtype.ext (h₀.trans h₁.symm))).elim
  have hPort (v : U) : v = port s0 ∨ v = port (!s0) := by
    cases s0
    · exact hPorts v
    · exact (hPorts v).symm
  have hPortNe : port s0 ≠ port (!s0) := by
    cases s0
    · exact hPN
    · exact hPN.symm
  have hFibre' : G.fiberEdges M.contraction X = {f} := by
    change G.fiberEdges M.contraction (M.spliceOrigin hB) = {f}
    rw [← hx]
    exact hFibre
  let e₀ : L := ⟨f,hFibre'.symm ▸ Finset.mem_singleton_self f⟩
  let e : ↥S := ⟨e₀,Finset.mem_univ _⟩
  have hOnly (a : ↥S) : a = e := by
    apply Subtype.ext
    apply Subtype.ext
    have h := a.val.property
    change a.val.val ∈ G.fiberEdges M.contraction X at h
    have h' : a.val.val ∈ ({f} : Finset E) :=
      Eq.mp (congrArg (fun S : Finset E => a.val.val ∈ S) hFibre') h
    change a.val.val = f
    exact Finset.mem_singleton.mp h' 
  have hEnds : ∃ b : Bool, F.vertex e b = port s0 ∧ F.vertex e (!b) = port (!s0) := by
    let a := port s0
    let b := port (!s0)
    obtain ⟨p,hp⟩ := M.contraction.connectedFiber a.val b.val (a.property.trans b.property.symm)
    have hNe : a.val ≠ b.val := fun eq => hPortNe (Subtype.ext eq)
    obtain ⟨g,hg,s,hOut,hIn⟩ := p.findsCrossing (· = b.val) hNe rfl
    have hgA := hp g hg
    have hAT := M.contraction.fiber_walk_footprint p hp _ (p.end_mem_vertices_of_edge hg false)
    have hgF := (G.mem_fiberEdges M.contraction X g).mpr ⟨hgA.1,hgA.2,hAT.trans a.property⟩
    rw [hFibre'] at hgF
    have he : g = f := Finset.mem_singleton.mp hgF
    subst g
    refine ⟨s,?_,Subtype.ext hIn⟩
    exact (hPort (F.vertex e s)).resolve_right (fun eq => hOut (congrArg (fun a : U => a.val) eq))
  obtain ⟨b,hFirst,hSecond⟩ := hEnds
  have hNe : F.vertex e b ≠ F.vertex e (!b) := fun he =>
    hPortNe (hFirst.symm.trans (he.trans hSecond))
  have hCode {e : ↥M.retained} {s : Bool} (he : M.H.vertex e s = X) :
      ∃ t, (e,s) = D.code t ∧ hinge e s he = port t := by
    obtain ⟨t,ht⟩ := D.code_exhaustion D.degree_origin (he.trans hx.symm)
    refine ⟨t,ht,?_⟩
    apply Subtype.ext
    exact congrArg (fun a : Incidence (↥M.retained) => G.vertex a.1.val a.2) ht
  have hHingeEq {e : ↥M.retained} {s t : Bool} (he : M.H.vertex e s = X) (ht : (e,s) = D.code t) :
      hinge e s he = port t := by
    apply Subtype.ext
    exact congrArg (fun a : Incidence (↥M.retained) => G.vertex a.1.val a.2) ht
  have entryHinge (s : Bool) (hs : M.H.vertex (B.edgeAt (prev z)) s = X) :
      hinge (B.edgeAt (prev z)) s hs = F.vertex e b :=
    (hHingeEq hs (D.code_bit_unique hB hx s0 hEntry.symm hs)).trans hFirst.symm
  have exitHinge (s : Bool) (hs : M.H.vertex (B.edgeAt z) s = X) :
      hinge (B.edgeAt z) s hs = F.vertex e (!b) :=
    (hHingeEq hs (D.code_bit_unique hB hx (!s0) hExit.symm hs)).trans hSecond.symm
  have hDet (a : ↥M.retained) (ha : ∀ i, B.edgeAt i ≠ a)
      (s : Bool) (hs : M.H.vertex a s = X) :
      hinge a s hs = F.vertex e b := by
    obtain ⟨t,heq,_⟩ := hCode hs
    have heq' : a = (D.code t).1 := congrArg Prod.fst heq
    by_cases h : t = s0
    · exact (ha (prev z) ((heq'.trans ((congrArg (fun x => (D.code x).1) h).trans hEntry)).symm)).elim
    · have h' : t = !s0 := Bool.eq_not_of_ne h
      exact (ha z ((heq'.trans ((congrArg (fun x => (D.code x).1) h').trans hExit)).symm)).elim
  have hInnerD (v : U) : Q.degree (.inr v) = 2 := by
    have hEq : Q.degree (.inr v) = G.subgraphDegree A v.val :=
      M.splicedGraph_degree_inner_identity_univ hB v
    rw [hEq]
    rcases hVals v with hv | hv
    · rw [hv]
      exact hTD (Fin.last m,d)
    · rw [hv]
      exact hTD (j.castSucc,c)
  have hMax (a : RefinedVertices X U) : Q.degree a ≤ 3 := by
    cases a with
    | inl a => exact (M.H.spliceVertex_degree_outer F X hinge a).le.trans (M.subcubic a.val)
    | inr a => rw [hInnerD]; decide
  have hTerm (v : U) : ∃ t, refinedOwner label (T t) = Sum.inr v := by
    rcases hVals v with hv | hv
    · have hV : M.owner (T (Fin.last m,d)) = X := hx
      exact ⟨(Fin.last m,d),(refinedOwner_pos label hV).trans
        (congrArg Sum.inr (Subtype.ext hv.symm))⟩
    · exact ⟨(j.castSucc,c),(refinedOwner_pos label hOldAt).trans
        (congrArg Sum.inr (Subtype.ext hv.symm))⟩
  let vOld : U := ⟨initialPairs T old,hOldAt⟩
  have hOldOrig : refinedOwner label (initialPairs T old) = .inr vOld := refinedOwner_pos label hOldAt
  have hOldInj : Function.Injective (M.owner ∘ initialPairs T) := by
    intro a b he
    exact B.positionDistinct (B.vertexDistinct ((B.terminalAt a).trans (he.trans (B.terminalAt b).symm)))
  have hOldNe {a : Fin m × Bool} (ha : a ≠ old) : M.owner (initialPairs T a) ≠ X :=
    fun h => ha (hOldInj (h.trans hOldAt.symm))
  have h2Old (a : Fin m × Bool) : Q.degree (refinedOwner label (initialPairs T a)) = 2 := by
    by_cases h : a = old
    · rw [h,hOldOrig,hInnerD]
    · rw [refinedOwner_neg label (hOldNe h),M.H.spliceVertex_degree_outer F X hinge]
      exact M.initialDegree a
  have hOther (a : RefinedVertices X U) (hn : ∀ t, refinedOwner label (T t) ≠ a) :
      Q.degree a = 3 := by
    cases a with
    | inl a =>
      rw [M.H.spliceVertex_degree_outer F X hinge]
      apply M.unmarkedDegree
      intro j h
      have hNe : M.owner (T j) ≠ X := h.symm ▸ a.property
      exact hn j ((refinedOwner_neg label hNe).trans (congrArg Sum.inl (Subtype.ext h)))
    | inr a =>
      obtain ⟨t,ht⟩ := hTerm a
      exact (hn t ht).elim
  have hFAdj : F.underlying.Adj (port s0) (port (!s0)) := ⟨hPortNe,e,b,hFirst,hSecond⟩
  have hFConn : F.underlying.Preconnected := by
    intro a b
    rcases hPort a with rfl | rfl <;> rcases hPort b with rfl | rfl
    · exact .refl _
    · exact hFAdj.reachable
    · exact hFAdj.reachable.symm
    · exact .refl _
  have hFSize : Fintype.card U ≤ 2 := by
    have hEq : (Finset.univ : Finset U) = {port s0,port (!s0)} := by
      apply (Finset.eq_univ_of_forall _).symm
      intro v
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hPort v
    have hC := congrArg Finset.card hEq
    rw [Finset.card_univ,show ({port s0,port (!s0)} : Finset U).card = 2 from
      Finset.card_eq_two.mpr ⟨_,_,hPortNe,rfl⟩] at hC
    omega
  have hConn : Linkage.TwoConnected Q.underlying := by
    have hF₀ : M.H.vertex (D.code false).1 (D.code false).2 = X := (D.code_at false).trans hx
    have hF₁ : M.H.vertex (D.code true).1 (D.code true).2 = X := (D.code_at true).trans hx
    apply M.H.spliceVertex_twoConnected_of_local F X hinge M.twoConnected hFConn
      (Linkage.avoidsOne_of_card_le_two F.underlying hFSize)
      (D.code false).1 (D.code true).1 (D.code false).2 (D.code true).2
      hF₀ hF₁ (fun he => D.code_outside false (he.trans hx.symm))
      (fun he => D.code_outside true (he.trans hx.symm))
    exact fun eq => hPN ((hHingeEq hF₀ rfl).symm.trans (eq.trans (hHingeEq hF₁ rfl)))
  let vAt := B.twoSpliceVertexAt hB e b hNe
  let eAt := B.twoSpliceEdgeAt e b hNe
  have hRim (u : U) : ∃ i : Fin (1+B.length), i.val ≤ 1 ∧ vAt i = .inr u := by
    rcases hPort u with rfl | rfl
    · exact ⟨⟨0,by omega⟩,Nat.zero_le 1,(B.twoSpliceVertexAt_first hB e b hNe).trans (congrArg Sum.inr hFirst)⟩
    · exact ⟨⟨1,by omega⟩,le_rfl,(B.twoSpliceVertexAt_second hB e b hNe).trans (congrArg Sum.inr hSecond)⟩
  obtain ⟨pOld,hPval,hPlace⟩ := hRim vOld
  let positions := fun a : Fin m × Bool => if a = old then pOld else B.twoSpliceOldPos (B.position a)
  have hOrig {a : Fin m × Bool} (ha : a ≠ old) : B.position a ≠ z :=
    fun he => hOldNe ha ((B.terminalAt a).symm.trans (congrArg B.vertexAt he))
  have hOldVal {a : Fin m × Bool} (ha : a ≠ old) : 0 < (B.position a).val := by
    apply Nat.pos_of_ne_zero
    exact fun h => hOrig ha (Fin.ext h)
  have hShift (i : Fin B.length) : (B.twoSpliceOldPos i).val = 1 + i.val := rfl
  have hPos : Function.Injective positions := by
    intro a b' he
    by_cases ha : a = old <;> by_cases hb : b' = old
    · exact ha.trans hb.symm
    · have h := congrArg Fin.val he
      have h0 := hOldVal hb
      simp [positions,ha,hb,hShift] at h
      omega
    · have h := congrArg Fin.val he
      have h0 := hOldVal ha
      simp [positions,ha,hb,hShift] at h
      omega
    · apply B.positionDistinct
      apply Fin.ext
      have h := congrArg Fin.val he
      simpa [positions,ha,hb,hShift] using h
  have hMarks (a : Fin m × Bool) : vAt (positions a) = refinedOwner label (initialPairs T a) := by
    by_cases ha : a = old
    · rw [show positions a = pOld by simp [positions,ha],hPlace,ha,hOldOrig]
    · rw [show positions a = B.twoSpliceOldPos (B.position a) by simp [positions,ha]]
      change B.twoSpliceVertexAt hB e b hNe _ = _
      rw [B.twoSpliceVertexAt_old hB e b hNe _ (hOrig ha),refinedOwner_neg label (hOldNe ha)]
      exact congrArg Sum.inl (Subtype.ext (B.terminalAt a))
  have hLoc : (M.spliceFiber hB).SupportContraction Finset.univ label S := by
    refine ⟨Finset.Subset.refl _,fun e _ h => (h (Finset.mem_univ _)).elim,?_⟩
    intro a b h
    have he : a = b := h
    subst b
    exact ⟨.nil _,fun e he => (List.not_mem_nil he).elim⟩
  let P := M.buildSpliceFromFrame hB label S (fun a => ⟨a,rfl⟩) hLoc vAt eAt
    (B.twoSpliceVertexAt_injective hB e b hNe) (B.twoSpliceEdgeAt_injective e b hNe)
    (B.twoSplice_step hB e b hNe hinge exitHinge entryHinge)
    (B.twoSplice_nonInterlacing hB e b hNe hOnly false hinge hDet)
    hConn hMax h2Old hOther positions hPos hMarks hNo
  refine ⟨P.minor,P.score_lt_of_local_good {port s0,port (!s0)} ?_ ?_ ?_⟩
  · intro j hj
    exact ⟨B.twoSpliceOldPos j,B.twoSpliceVertexAt_old hB e b hNe j
      (fun he => hj (congrArg B.vertexAt he))⟩
  · intro u _
    obtain ⟨i,_,hi⟩ := hRim u
    exact P.good_interior u (hTerm u) (hInnerD u) ⟨i,hi⟩
  · have hC : ({port s0,port (!s0)} : Finset U).card = 2 :=
      Finset.card_eq_two.mpr ⟨_,_,hPortNe,rfl⟩
    rw [hC]
    split <;> omega

end Flow8.DevosSeed.LinkageObstruction.PartialPairMinor
