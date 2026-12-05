import Flow8.DevosSeed.LLZK2SpliceDetours
import Flow8.DevosSeed.LLZOpenSpliceMinor
import Flow8.DevosSeed.LLZLocalFiberBoundary

/-! The exceptional two-vertex fibre in LLZ 6.6 can be inserted
literally along the old perimeter, increasing the score by its mark. -/

namespace Flow8.DevosSeed.LinkageObstruction.PartialPairMinor.LastExteriorArms

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval
open SimpleGraph

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable {M : PartialPairMinor G A T} {d : Bool} (D : M.LastExteriorArms d)
variable (hB : 2 ≤ M.boundary.length)

/-- An exceptional two-vertex marked fibre admits the actual
one-edge subdivision refinement, and its perimeter mark raises the
score. -/
theorem exists_better_of_localK2
    (hx : D.oldOwner = M.spliceOrigin hB) (h₃ : M.H.degree D.oldOwner = 3)
    (hInj : Function.Injective (M.owner ∘ T)) (hNo : ¬ HasWeakTwoLinks G A T)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hMark : G.subgraphDegree A D.originalMark = 2)
    (hCard : Fintype.card (OwnerFiber M.owner D.oldOwner) = 2)
    (hLocal : D.localGraph.degree (⟨D.originalMark,rfl⟩ : OwnerFiber M.owner D.oldOwner) = 1)
    (hSingle : (G.fiberEdges M.contraction D.oldOwner).card = 1) :
    ∃ N : PartialPairMinor G A T, M.score < N.score := by
  classical
  let x := M.spliceOrigin hB
  let U := OwnerFiber M.owner x
  let mark : U := ⟨D.originalMark,hx⟩
  let keep : U := ⟨D.toMate.port,D.toMate.starts.trans hx⟩
  let left : U := ⟨D.toOldFalse.port,D.toOldFalse.starts.trans hx⟩
  let right : U := ⟨D.toOldTrue.port,D.toOldTrue.starts.trans hx⟩
  let P : Finset (↥(G.fiberEdges M.contraction x)) := Finset.univ
  let F := M.spliceLocalGraph hB (id : U → U) P
  let Q := M.splicedGraph hB (id : U → U) P
  let hinge := refinementHinge (G := G) (R := M.retained) x (id : U → U)
  let C := M.boundary
  let z := C.origin ((by decide : 0 < 2).trans_le (show 2 ≤ C.length from hB))
  have hx' : D.oldOwner = x := hx
  have hCardU : Fintype.card U = 2 := by
    change Fintype.card (OwnerFiber M.owner x) = 2
    rw [← hx']
    exact hCard
  have hCardP : (G.fiberEdges M.contraction x).card = 1 := by
    rw [← hx']; exact hSingle
  obtain ⟨hmk,hPort⟩ := D.localK2_mark_at_one_rim_port hNo h₃ hCard hMark hLocal
  have hmkval : keep.val ≠ mark.val := hmk
  have hmk' : keep ≠ mark := fun h => hmk (congrArg Subtype.val h)
  have hAll (u : U) : u = mark ∨ u = keep := by
    by_contra! hn
    have hC : ({u,mark,keep} : Finset U).card = 3 := by
      simp [Finset.card_insert_of_notMem,hn.1,hn.2,hmk'.symm]
    have hLe := Finset.card_le_univ (s := ({u,mark,keep} : Finset U))
    omega
  have hRimPorts : left = mark ∧ right = keep ∨ left = keep ∧ right = mark := by
    rcases hPort with ⟨hF,hT⟩ | ⟨hT,hF⟩
    · exact Or.inl ⟨Subtype.ext hF,(hAll right).resolve_left (fun h => hT (congrArg Subtype.val h))⟩
    · exact Or.inr ⟨(hAll left).resolve_left (fun h => hF (congrArg Subtype.val h)),Subtype.ext hT⟩
  have hLR : left ≠ right := by
    intro h
    rcases hRimPorts with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact hmk' (h₂.symm.trans (h.symm.trans h₁))
    · exact hmk' (h₁.symm.trans (h.trans h₂))
  let ca : Incidence (↥M.retained) := (D.toMate.edge,D.toMate.bit)
  let cb : Incidence (↥M.retained) := (D.toOldFalse.edge,D.toOldFalse.bit)
  let cc : Incidence (↥M.retained) := (D.toOldTrue.edge,D.toOldTrue.bit)
  have hCA : ca ≠ cb := fun h => D.toMate.edge_ne_of_disjoint_tails D.toOldFalse
    D.mate_false_disjoint (congrArg Prod.fst h)
  have hCB : ca ≠ cc := fun h => D.toMate.edge_ne_of_disjoint_tails D.toOldTrue
    D.mate_true_disjoint (congrArg Prod.fst h)
  have hCC : cb ≠ cc := fun h => D.toOldFalse.edge_ne_of_disjoint_tails D.toOldTrue
    D.false_true_disjoint (congrArg Prod.fst h)
  have hSlots : (Finset.univ.filter (fun a : Incidence (↥M.retained) => M.H.atVertex a = x)) =
      {ca,cb,cc} := by rw [← hx']; exact D.incidence_exhaustion h₃
  have slot (e : ↥M.retained) (b : Bool) (he : M.H.vertex e b = x) :
      (e,b) = ca ∨ (e,b) = cb ∨ (e,b) = cc := by
    have hh : (e,b) ∈ Finset.univ.filter (fun a : Incidence (↥M.retained) => M.H.atVertex a = x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    simpa [hSlots] using hh
  have hCode {e : ↥M.retained} {b : Bool} {v : U} (he : M.H.vertex e b = x)
      {a : Incidence (↥M.retained)} (h : (e,b) = a)
      (hV : G.vertex a.1.val a.2 = v.val) :
      hinge e b he = v := by
    apply Subtype.ext
    exact (congrArg (fun q : Incidence (↥M.retained) => G.vertex q.1.val q.2) h).trans hV
  have hDet (e : ↥M.retained) (he : ∀ j, C.edgeAt j ≠ e) (b : Bool)
      (hs : M.H.vertex e b = x) : hinge e b hs = keep := by
    have hn : e ∉ C.perimeterEdges := fun h =>
      let ⟨j,h⟩ := (C.mem_perimeterEdges e).mp h
      he j h
    rcases slot e b hs with h | h | h
    · exact hCode (v := keep) hs h rfl
    · have heq : e = D.toOldFalse.edge := congrArg Prod.fst h
      have hr : D.toOldFalse.edge ∈ C.perimeterEdges := D.oldFalse_rim
      exact (hn (Eq.mp (congrArg (fun q : ↥M.retained => q ∈ C.perimeterEdges) heq.symm) hr)).elim
    · have heq : e = D.toOldTrue.edge := congrArg Prod.fst h
      have hr : D.toOldTrue.edge ∈ C.perimeterEdges := D.oldTrue_rim
      exact (hn (Eq.mp (congrArg (fun q : ↥M.retained => q ∈ C.perimeterEdges) heq.symm) hr)).elim
  have rimSlot (e : ↥M.retained) (he : e ∈ C.perimeterEdges) (b : Bool)
      (hs : M.H.vertex e b = x) :
      ((e,b) = cb ∧ hinge e b hs = left) ∨ ((e,b) = cc ∧ hinge e b hs = right) := by
    rcases slot e b hs with h | h | h
    · have heq : e = D.toMate.edge := congrArg Prod.fst h
      exact (D.mate_nonrim (Eq.mp (congrArg (fun q : ↥M.retained => q ∈ C.perimeterEdges) heq) he)).elim
    · exact Or.inl ⟨h,hCode (v := left) hs h rfl⟩
    · exact Or.inr ⟨h,hCode (v := right) hs h rfl⟩
  obtain ⟨s,hs,_⟩ := C.step z
  obtain ⟨t,_,ht'⟩ := C.step (prev z)
  have ht : M.H.vertex (C.edgeAt (prev z)) (!t) = x :=
    ht'.trans (congrArg C.vertexAt (next_prev z))
  let enter := hinge (C.edgeAt (prev z)) (!t) ht
  let exit := hinge (C.edgeAt z) s hs
  have hOldEdges : C.edgeAt (prev z) ≠ C.edgeAt z := by
    intro h
    have hz := C.edgeDistinct h
    exact next_ne_self_of_two hB z ((congrArg next hz).symm.trans (next_prev z))
  have hPorts : enter ≠ exit := by
    intro he
    have hp₀ : C.edgeAt (prev z) ∈ C.perimeterEdges :=
      (C.mem_perimeterEdges _).mpr ⟨prev z,rfl⟩
    have hp₁ : C.edgeAt z ∈ C.perimeterEdges := (C.mem_perimeterEdges _).mpr ⟨z,rfl⟩
    rcases rimSlot _ hp₀ _ ht with ⟨h₀,k₀⟩ | ⟨h₀,k₀⟩ <;>
      rcases rimSlot _ hp₁ _ hs with ⟨h₁,k₁⟩ | ⟨h₁,k₁⟩
    · exact hOldEdges (congrArg Prod.fst (h₀.trans h₁.symm))
    · exact hLR (k₀.symm.trans (he.trans k₁))
    · exact hLR (k₁.symm.trans (he.symm.trans k₀))
    · exact hOldEdges (congrArg Prod.fst (h₀.trans h₁.symm))
  have hBitUnique (e : ↥M.retained) (b c : Bool)
      (he : M.H.vertex e b = x) (hf : M.H.vertex e c = x) : b = c := by
    by_contra hn
    have hEq := Bool.eq_not_of_ne (Ne.symm hn)
    have hOpp : M.owner (G.vertex e.val (!b)) = D.oldOwner := by
      rw [← hEq]
      exact hf.trans hx'.symm
    exact D.other_owner_ne_of_retained_incidence h₃ e b (he.trans hx'.symm) hOpp
  have hSize : Fintype.card (↥P) = 1 := by
    rw [Fintype.card_coe]
    change (Finset.univ : Finset ↥(G.fiberEdges M.contraction x)).card = 1
    rw [Finset.card_univ,Fintype.card_coe,hCardP]
  letI : Nonempty (↥P) := Fintype.card_pos_iff.mp (by omega)
  let e : ↥P := Classical.choice (inferInstance : Nonempty (↥P))
  have hOnly (a : ↥P) : a = e := (Fintype.card_le_one_iff.mp hSize.le) a e
  have hSide : F.vertex e false ≠ F.vertex e true :=
    fun h => hLoop e.val.val ((G.mem_fiberEdges M.contraction x e.val.val).mp e.val.property).1
      (congrArg Subtype.val h)
  have hAllEnds (u : U) : u = F.vertex e false ∨ u = F.vertex e true := by
    by_contra! hn
    have hThree : ({u,F.vertex e false,F.vertex e true} : Finset U).card = 3 := by
      simp [Finset.card_insert_of_notMem,hn.1,hn.2,hSide]
    have hLe := Finset.card_le_univ (s := ({u,F.vertex e false,F.vertex e true} : Finset U))
    omega
  obtain ⟨b,hEnter,hExit⟩ : ∃ b : Bool, F.vertex e b = enter ∧ F.vertex e (!b) = exit := by
    rcases hAllEnds enter with hE | hE <;> rcases hAllEnds exit with hX | hX
    · exact (hPorts (hE.trans hX.symm)).elim
    · exact ⟨false,hE.symm,hX.symm⟩
    · exact ⟨true,hE.symm,hX.symm⟩
    · exact (hPorts (hE.trans hX.symm)).elim
  have hBNe : F.vertex e b ≠ F.vertex e (!b) := fun h =>
    hPorts (hEnter.symm.trans (h.trans hExit))
  have hSeamIn (u : Bool) (hu : M.H.vertex (C.edgeAt (prev z)) u = x) :
      hinge (C.edgeAt (prev z)) u hu = F.vertex e b := by
    have h := hBitUnique (C.edgeAt (prev z)) u (!t) hu ht
    subst u
    exact hEnter.symm
  have hSeamOut (u : Bool) (hu : M.H.vertex (C.edgeAt z) u = x) :
      hinge (C.edgeAt z) u hu = F.vertex e (!b) := by
    have h := hBitUnique (C.edgeAt z) u s hu hs
    subst u
    exact hExit.symm
  obtain ⟨keepRight,hKeep⟩ : ∃ k : Bool, F.vertex e (if k then !b else b) = keep := by
    cases b
    · rcases hAllEnds keep with h | h
      · exact ⟨false,h.symm⟩
      · exact ⟨true,h.symm⟩
    · rcases hAllEnds keep with h | h
      · exact ⟨true,h.symm⟩
      · exact ⟨false,h.symm⟩
  have hStep := C.twoSplice_step hB e b hBNe hinge hSeamOut hSeamIn
  have hNon := C.twoSplice_nonInterlacing hB e b hBNe hOnly keepRight hinge
    (fun e he s hs => (hDet e he s hs).trans hKeep.symm)
  have hTwo : Linkage.TwoConnected Q.underlying := by
    have hLocalPre : F.underlying.Preconnected := by
      intro a b
      rcases hAllEnds a with rfl | rfl <;> rcases hAllEnds b with rfl | rfl
      · exact .refl _
      · exact (show F.underlying.Adj (F.vertex e false) (F.vertex e true) from
          ⟨hSide,e,false,rfl,rfl⟩).reachable
      · exact (show F.underlying.Adj (F.vertex e false) (F.vertex e true) from
          ⟨hSide,e,false,rfl,rfl⟩).reachable.symm
      · exact .refl _
    have hExitOut : M.H.vertex (C.edgeAt z) (!s) ≠ x := by
      intro h
      exact D.other_owner_ne_of_retained_incidence h₃ _ _ (hs.trans hx'.symm) (h.trans hx'.symm)
    have hEnterOut : M.H.vertex (C.edgeAt (prev z)) (!(!t)) ≠ x := by
      intro h
      exact D.other_owner_ne_of_retained_incidence h₃ _ _ (ht.trans hx'.symm) (h.trans hx'.symm)
    exact M.H.spliceVertex_twoConnected_of_local F x hinge M.twoConnected hLocalPre
      (Linkage.avoidsOne_of_card_le_two F.underlying hCardU.le)
      _ _ _ _ ht hs hEnterOut hExitOut hPorts
  have hFdegree (u : U) : F.degree u = 1 := by
    have hUniv : (Finset.univ : Finset ↥P) = {e} :=
      Finset.eq_univ_of_forall (fun a => Finset.mem_singleton.mpr (hOnly a)) |>.symm
    rw [← F.subgraphDegree_univ,hUniv,F.single_subgraphDegree]
    rcases hAllEnds u with rfl | rfl
    · simp [Ne.symm hSide]
    · simp [hSide]
  have hHingeDegree (u : U) : (M.H.hingeIncidences x hinge u).card = if u = mark then 1 else 2 := by
    have hFilter : M.H.hingeIncidences x hinge u =
      ({ca,cb,cc} : Finset (Incidence (↥M.retained))).filter
        (fun a => G.vertex a.1.val a.2 = u.val) := by
      ext a
      rw [M.H.mem_hingeIncidences]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha,hEq⟩
        refine ⟨?_,congrArg Subtype.val hEq⟩
        rw [← hSlots]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
      · rintro ⟨ha,hEq⟩
        rw [← hSlots] at ha
        exact ⟨(Finset.mem_filter.mp ha).2,Subtype.ext hEq⟩
    rw [hFilter]
    rcases hAll u with rfl | rfl <;> rcases hRimPorts with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · have hf : G.vertex cb.1.val cb.2 = mark.val := congrArg Subtype.val hl
      have ht : G.vertex cc.1.val cc.2 = keep.val := congrArg Subtype.val hr
      have hm : G.vertex ca.1.val ca.2 ≠ mark.val := hmk
      have hn : G.vertex cc.1.val cc.2 ≠ mark.val := fun h => hmk (ht.symm.trans h)
      simp [Finset.filter_insert,Finset.filter_singleton,hmkval,hmkval.symm,hf,hm,hn]
    · have ht : G.vertex cc.1.val cc.2 = mark.val := congrArg Subtype.val hr
      have hf : G.vertex cb.1.val cb.2 = keep.val := congrArg Subtype.val hl
      have hm : G.vertex ca.1.val ca.2 ≠ mark.val := hmk
      have hn : G.vertex cb.1.val cb.2 ≠ mark.val := fun h => hmk (hf.symm.trans h)
      simp [Finset.filter_insert,Finset.filter_singleton,hmkval,hmkval.symm,ht,hm,hn]
    · have hf : G.vertex cb.1.val cb.2 = mark.val := congrArg Subtype.val hl
      have ht : G.vertex cc.1.val cc.2 = keep.val := congrArg Subtype.val hr
      have hn : G.vertex cb.1.val cb.2 ≠ keep.val := fun h => hmk (h.symm.trans hf)
      have hm : G.vertex ca.1.val ca.2 = keep.val := rfl
      simp [Finset.filter_insert,Finset.filter_singleton,hmkval,hmkval.symm,hf,ht,hm,hn,hmk',hCB,Finset.card_insert_of_notMem]
    · have ht : G.vertex cc.1.val cc.2 = mark.val := congrArg Subtype.val hr
      have hf : G.vertex cb.1.val cb.2 = keep.val := congrArg Subtype.val hl
      have hn : G.vertex cc.1.val cc.2 ≠ keep.val := fun h => hmk (h.symm.trans ht)
      have hm : G.vertex ca.1.val ca.2 = keep.val := rfl
      simp [Finset.filter_insert,Finset.filter_singleton,hmkval,hmkval.symm,hf,ht,hm,hn,hmk',hCA,Finset.card_insert_of_notMem]
  have hInnerDegree (a : U) : Q.degree (.inr a) = if a = mark then 2 else 3 := by
    have hh : Q.degree (.inr a) = F.degree a + (M.H.hingeIncidences x hinge a).card :=
      M.H.spliceVertex_degree_inner F x hinge a
    rw [hh,hFdegree,hHingeDegree]
    split <;> rfl
  have hOldNe (a : Fin m × Bool) : M.owner (initialPairs T a) ≠ x := by
    intro he
    have h := hInj (he.trans hx'.symm)
    exact (Fin.castSucc_lt_last a.1).ne (congrArg Prod.fst h)
  have hDmax (a : RefinedVertices x U) : Q.degree a ≤ 3 := by
    cases a with
    | inl a => exact (M.H.spliceVertex_degree_outer F x hinge a).le.trans (M.subcubic a.val)
    | inr a => rw [hInnerDegree]; split <;> omega
  have hTD (a : Fin m × Bool) : Q.degree (refinedOwner (id : U → U) (initialPairs T a)) = 2 := by
    rw [refinedOwner_neg _ (hOldNe a),M.H.spliceVertex_degree_outer F x hinge]
    exact M.initialDegree a
  have hNewMark : refinedOwner (id : U → U) (T (Fin.last m,d)) = .inr mark :=
    refinedOwner_pos (id : U → U) (show M.owner (T (Fin.last m,d)) = x from hx)
  have hUD (a : RefinedVertices x U) (hn : ∀ j, refinedOwner (id : U → U) (T j) ≠ a) :
      Q.degree a = 3 := by
    cases a with
    | inl a =>
      rw [M.H.spliceVertex_degree_outer F x hinge]
      apply M.unmarkedDegree
      intro j h
      have hNe : M.owner (T j) ≠ x := h.symm ▸ a.property
      exact hn j ((refinedOwner_neg _ hNe).trans (congrArg Sum.inl (Subtype.ext h)))
    | inr a =>
      have hNe : a ≠ mark := fun he => hn (Fin.last m,d) (hNewMark.trans (congrArg Sum.inr he.symm))
      rw [hInnerDegree,if_neg hNe]
  let positions := fun a : Fin m × Bool => C.twoSpliceOldPos (C.position a)
  have hPos : Function.Injective positions := by
    intro a b' he
    apply C.positionDistinct
    apply Fin.ext
    have hh := congrArg Fin.val he
    change 1 + (C.position a).val = 1 + (C.position b').val at hh
    omega
  have hPM (a : Fin m × Bool) : C.twoSpliceVertexAt hB e b hBNe (positions a) =
      refinedOwner (id : U → U) (initialPairs T a) := by
    have hZ : C.position a ≠ z := fun he => hOldNe a ((C.terminalAt a).symm.trans (congrArg C.vertexAt he))
    rw [show positions a = C.twoSpliceOldPos (C.position a) from rfl,
      C.twoSpliceVertexAt_old hB e b hBNe _ hZ,refinedOwner_neg _ (hOldNe a)]
    exact congrArg Sum.inl (Subtype.ext (C.terminalAt a))
  have hCLoc : (M.spliceFiber hB).SupportContraction Finset.univ (id : U → U) P := by
    refine ⟨Finset.Subset.rfl,fun a ha hn => (hn ha).elim,?_⟩
    intro a b h
    have he : a = b := h
    subst b
    exact ⟨.nil _,fun a ha => (List.not_mem_nil ha).elim⟩
  let R := M.buildSpliceFromFrame hB (id : U → U) P Function.surjective_id hCLoc
    (C.twoSpliceVertexAt hB e b hBNe) (C.twoSpliceEdgeAt e b hBNe)
    (C.twoSpliceVertexAt_injective hB e b hBNe) (C.twoSpliceEdgeAt_injective e b hBNe)
    hStep hNon hTwo hDmax hTD hUD positions hPos hPM hNo
  have hOldFrame (j : Fin C.length) (hj : C.vertexAt j ≠ x) :
      ∃ k, C.twoSpliceVertexAt hB e b hBNe k = .inl ⟨C.vertexAt j,hj⟩ :=
    ⟨C.twoSpliceOldPos j,C.twoSpliceVertexAt_old hB e b hBNe j (fun h => hj (congrArg C.vertexAt h))⟩
  have hLocalFrame : ∃ k, C.twoSpliceVertexAt hB e b hBNe k = .inr mark := by
    have hLen : 2 ≤ C.length := hB
    cases b
    · rcases hAllEnds mark with h | h
      · exact ⟨⟨0,by omega⟩,(C.twoSpliceVertexAt_first hB e false hBNe).trans (congrArg Sum.inr h.symm)⟩
      · exact ⟨⟨1,by omega⟩,(C.twoSpliceVertexAt_second hB e false hBNe).trans (congrArg Sum.inr h.symm)⟩
    · rcases hAllEnds mark with h | h
      · exact ⟨⟨1,by omega⟩,(C.twoSpliceVertexAt_second hB e true hBNe).trans (congrArg Sum.inr h.symm)⟩
      · exact ⟨⟨0,by omega⟩,(C.twoSpliceVertexAt_first hB e true hBNe).trans (congrArg Sum.inr h.symm)⟩
  have hGood := R.good_interior mark ⟨(Fin.last m,d),hNewMark⟩
    (by rw [hInnerDegree,if_pos rfl]) hLocalFrame
  have hOldBad : x ∉ M.goodVertices := by
    intro h
    have hh := ((M.mem_goodVertices_iff x).mp h).2.1
    have hh' : M.H.degree x = 3 := hx' ▸ h₃
    omega
  refine ⟨R.minor,R.score_lt_of_local_good {mark} hOldFrame ?_ ?_⟩
  · intro u hu
    obtain rfl := Finset.mem_singleton.mp hu
    exact hGood
  · change (if x ∈ M.goodVertices then 1 else 0) < ({mark} : Finset U).card
    simp [hOldBad]

end Flow8.DevosSeed.LinkageObstruction.PartialPairMinor.LastExteriorArms
