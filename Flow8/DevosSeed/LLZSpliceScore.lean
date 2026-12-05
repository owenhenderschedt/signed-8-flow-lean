import Flow8.DevosSeed.LLZSpliceMinor

/-! A splice preserves every exterior good mark. If the inserted local
arc supplies more good marks than the old replaced vertex contributed,
the finite LLZ score increases strictly. -/

namespace Flow8.DevosSeed.LinkageObstruction.PartialPairMinor

open Flow8.SignedGraph

variable {V E U : Type*} {G : SignedGraph V E}
variable [Fintype U] [DecidableEq U] [DecidableEq E]
variable {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable {M : PartialPairMinor G A T} {hB : 2 ≤ M.boundary.length}

theorem mem_goodVertices_iff (M : PartialPairMinor G A T) (v : Fin M.vertexCount) :
    v ∈ M.goodVertices ↔
      (∃ a, M.owner (T a) = v) ∧ M.H.degree v = 2 ∧ ∃ j, M.boundary.vertexAt j = v := by
  classical
  simp [goodVertices,markedImage,Function.comp_def]

/-- Changing the starting point changes none of the good vertices. -/
noncomputable def rotateBoundary (M : PartialPairMinor G A T)
    (start : Fin M.boundary.length) : PartialPairMinor G A T :=
  { M with boundary := M.boundary.rotate start }

theorem score_rotateBoundary (M : PartialPairMinor G A T) (start : Fin M.boundary.length) :
    (M.rotateBoundary start).score = M.score := by
  classical
  unfold score
  apply congrArg Finset.card
  ext z
  have hA := (M.rotateBoundary start).mem_goodVertices_iff z
  have hB := M.mem_goodVertices_iff (show Fin M.vertexCount from z)
  refine hA.trans (Iff.trans ?_ hB.symm)
  change ((∃ a, M.owner (T a) = z) ∧ M.H.degree z = 2 ∧
    ∃ i, (M.boundary.rotate start).vertexAt i = z) ↔
    ((∃ a, M.owner (T a) = z) ∧ M.H.degree z = 2 ∧ ∃ i, M.boundary.vertexAt i = z)
  apply and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨Flow8.DevosSeed.CircleInterval.rotate start i,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨(rotateEquiv start).symm i,?_⟩
    change M.boundary.vertexAt ((rotateEquiv start) ((rotateEquiv start).symm i)) = z
    rwa [Equiv.apply_symm_apply]

variable {label : OwnerFiber M.owner (M.spliceOrigin hB) → U}
variable {D : Finset (↥(G.fiberEdges M.contraction (M.spliceOrigin hB)))}
variable {q : ℕ} {S : PairTerminals U q}
variable {C : OrderedBoundary (M.spliceLocalGraph hB label D) S} {b : Fin C.length}
variable (P : M.SpliceResult hB label D C b)

theorem SpliceResult.good_exterior (v : Fin M.vertexCount) (hv : v ∈ M.goodVertices)
    (hx : v ≠ M.spliceOrigin hB) :
    P.renumber (.inl ⟨v,hx⟩) ∈ P.minor.goodVertices := by
  obtain ⟨⟨a,ha⟩,hD,⟨j,hj⟩⟩ := (M.mem_goodVertices_iff v).mp hv
  apply (P.minor.mem_goodVertices_iff _).mpr
  have hA : M.owner (T a) ≠ M.spliceOrigin hB := ha.symm ▸ hx
  have hPos : j ≠ M.boundary.origin (by omega) := by
    intro he
    exact hx (hj.symm.trans (congrArg M.boundary.vertexAt he))
  refine ⟨⟨a,?_⟩,?_,?_⟩
  · rw [P.owner_eq,Function.comp_apply,refinedOwner_neg _ hA]
    exact congrArg P.renumber (congrArg Sum.inl (Subtype.ext ha))
  · rw [P.degree_eq]
    exact (M.H.spliceVertex_degree_outer (M.spliceLocalGraph hB label D)
      (M.spliceOrigin hB) (refinementHinge (G := G) (M.spliceOrigin hB) label) ⟨v,hx⟩).trans hD
  · obtain ⟨i,hi⟩ := P.has_perimeter (M.boundary.oldSplicePos b j)
    have he := M.boundary.spliceVertexAt_old C (by omega) b j hPos
    rw [he] at hi
    exact ⟨i,hi.trans (congrArg P.renumber (congrArg Sum.inl (Subtype.ext hj)))⟩

theorem SpliceResult.good_interior (u : U)
    (hTerm : ∃ a, refinedOwner label (T a) = Sum.inr u)
    (hDeg : (M.splicedGraph hB label D).degree (.inr u) = 2)
    (hRim : ∃ j : Fin C.length, j ≤ b ∧ C.vertexAt j = u) :
    P.renumber (.inr u) ∈ P.minor.goodVertices := by
  obtain ⟨a,ha⟩ := hTerm
  obtain ⟨j,hj,hu⟩ := hRim
  apply (P.minor.mem_goodVertices_iff _).mpr
  refine ⟨⟨a,?_⟩,(P.degree_eq _).trans hDeg,?_⟩
  · rw [P.owner_eq,Function.comp_apply,ha]
  · obtain ⟨i,hi⟩ := P.has_perimeter (M.boundary.localSplicePos (by omega) b j hj)
    rw [M.boundary.spliceVertexAt_local C (by omega) b j hj,hu] at hi
    exact ⟨i,hi⟩

/-- The strict score comparison used in Claims 6.4 and 6.6. -/
theorem SpliceResult.score_lt_of_local_good (Q : Finset U)
    (hGood : ∀ u ∈ Q, P.renumber (.inr u) ∈ P.minor.goodVertices)
    (hSize : (if M.spliceOrigin hB ∈ M.goodVertices then 1 else 0) < Q.card) :
    M.score < P.minor.score := by
  classical
  let x := M.spliceOrigin hB
  let A := M.goodVertices.erase x
  have hEx (a : ↥A) : a.val ≠ x := (Finset.mem_erase.mp a.property).1
  let f : ↥A ↪ Fin P.minor.vertexCount := ⟨fun a => P.renumber (.inl ⟨a.val,hEx a⟩),by
    intro a d eq
    have hm : (⟨a.val,hEx a⟩ : {v : Fin M.vertexCount // v ≠ x}) = ⟨d.val,hEx d⟩ :=
      Sum.inl.inj (P.renumber.injective eq)
    exact Subtype.ext (congrArg (fun v : {v : Fin M.vertexCount // v ≠ x} => v.val) hm)⟩
  let g : U ↪ Fin P.minor.vertexCount :=
    ⟨fun u => P.renumber (.inr u),fun u v eq => Sum.inr.inj (P.renumber.injective eq)⟩
  let out := A.attach.map f
  let inside := Q.map g
  have hDis : Disjoint out inside := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨u,_,heq⟩ := Finset.mem_map.mp hz'
    have e := P.renumber.injective heq
    cases e
  have hOut : out ⊆ P.minor.goodVertices := by
    intro u hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hu
    exact P.good_exterior a.val (Finset.mem_erase.mp a.property).2 (hEx a)
  have hIn : inside ⊆ P.minor.goodVertices := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hu
    exact hGood a ha
  have hLe := Finset.card_le_card (Finset.union_subset hOut hIn)
  rw [Finset.card_union_of_disjoint hDis] at hLe
  have h₀ : out.card = A.card := by simp [out]
  have h₁ : inside.card = Q.card := by simp [inside]
  have h₂ : M.score = A.card + (if x ∈ M.goodVertices then 1 else 0) := by
    unfold score
    by_cases hx : x ∈ M.goodVertices
    · simp only [if_pos hx]
      exact (Finset.card_erase_add_one hx).symm
    · simp [A,hx,Finset.erase_eq_of_notMem]
  rw [h₀,h₁] at hLe
  change A.card + Q.card ≤ P.minor.score at hLe
  rw [h₂]
  change (if x ∈ M.goodVertices then 1 else 0) < Q.card at hSize
  omega

end Flow8.DevosSeed.LinkageObstruction.PartialPairMinor
