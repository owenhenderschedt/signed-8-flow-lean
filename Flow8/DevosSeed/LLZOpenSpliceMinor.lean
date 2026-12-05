import Flow8.DevosSeed.LLZSpliceScore

/-! Package a refined indexed frame without requiring the local prefix
to extend to a closed local circuit. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

private theorem frame_perimeter_cast {V E : Type*} {H Q : SignedGraph V E} {k : ℕ}
    {T : PairTerminals V k} (eq : H = Q) (B : OrderedBoundary H T) (z : V) :
    (∃ i, (eq ▸ B : OrderedBoundary Q T).vertexAt i = z) ↔
      ∃ i, B.vertexAt i = z := by cases eq; rfl

namespace PartialPairMinor

variable {V E U : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype U] [DecidableEq U] {G : SignedGraph V E}
variable {A : Finset E} {m : ℕ} {T : PairTerminals V (m + 1)}
variable (M : PartialPairMinor G A T) (hB : 2 ≤ M.boundary.length)
variable (label : OwnerFiber M.owner (M.spliceOrigin hB) → U)
variable (D : Finset (↥(G.fiberEdges M.contraction (M.spliceOrigin hB))))
variable {n : ℕ}

/-- Identity, degree, and perimeter after assembling an explicitly
indexed frame. -/
structure FrameSpliceResult (vAt : Fin n → RefinedVertices (M.spliceOrigin hB) U) where
  minor : PartialPairMinor G A T
  renumber : RefinedVertices (M.spliceOrigin hB) U ≃ Fin minor.vertexCount
  owner_eq : minor.owner = renumber ∘ refinedOwner label
  degree_eq : ∀ z, minor.H.degree (renumber z) = (M.splicedGraph hB label D).degree z
  has_perimeter : ∀ i, ∃ j, minor.boundary.vertexAt j = renumber (vAt i)

/-- Assemble a refined minor from an exact original-support splice and
its indexed circular frame. -/
noncomputable def buildSpliceFromFrame
    (labelOnto : Function.Surjective label)
    (hLoc : (M.spliceFiber hB).SupportContraction Finset.univ label D)
    (vAt : Fin n → RefinedVertices (M.spliceOrigin hB) U)
    (eAt : Fin n → (↥M.retained ⊕ ↥D))
    (hVAt : Function.Injective vAt) (hEAt : Function.Injective eAt)
    (hStep : ∀ i, ∃ b : Bool, (M.splicedGraph hB label D).vertex (eAt i) b = vAt i ∧
      (M.splicedGraph hB label D).vertex (eAt i) (!b) = vAt (next i))
    (hNon : NonInterlacing (fun i => ((M.splicedGraph hB label D).underlyingOn
      {e | ∀ j, eAt j ≠ e}).connectedComponentMk (vAt i)))
    (hTwo : Linkage.TwoConnected (M.splicedGraph hB label D).underlying)
    (hD : ∀ z, (M.splicedGraph hB label D).degree z ≤ 3)
    (hTD : ∀ a, (M.splicedGraph hB label D).degree (refinedOwner label (initialPairs T a)) = 2)
    (hUD : ∀ z, (∀ a, refinedOwner label (T a) ≠ z) → (M.splicedGraph hB label D).degree z = 3)
    (positions : Fin m × Bool → Fin n) (hPos : Function.Injective positions)
    (hMark : ∀ a, vAt (positions a) = refinedOwner label (initialPairs T a))
    (hNo : ¬ HasWeakTwoLinks G A T) : M.FrameSpliceResult hB label D vAt := by
  classical
  let x := M.spliceOrigin hB
  let G₀ := M.splicedGraph hB label D
  let R₀ := M.retained ∪ SupportContraction.flattenRetained D
  let owner₀ := refinedOwner label
  let H₀ := quotientBy G owner₀ R₀
  let e := refinementEdgeEquiv M.contraction x D
  let r := Fintype.equivFin (RefinedVertices x U)
  let H₁ := quotientBy G (r ∘ owner₀) R₀
  have hRC : G.SupportContraction A owner₀ R₀ :=
    M.contraction.refineFiber (FiberRefinement.ofSupportContraction M.contraction x hLoc)
  have hCN : G.SupportContraction A (r ∘ owner₀) R₀ := by
    exact ⟨hRC.retained_subset,fun e he hn => congrArg r (hRC.deletedInternal e he hn),
      fun u v huv => hRC.connectedFiber u v (r.injective huv)⟩
  have hEq : G₀.reindex r e = H₁ := G.refinement_reindex M.contraction x label D r
  have hEq₀ : G₀.reindex (Equiv.refl _) e = H₀ :=
    G.refinement_reindex M.contraction x label D (Equiv.refl _)
  have hinj : Function.Injective (owner₀ ∘ initialPairs T) := by
    intro a b he
    exact hPos ((hVAt) ((hMark a).trans (he.trans (hMark b).symm)))
  have hNo' : ¬ HasWeakTwoLinks G₀ Finset.univ (owner₀ ∘ initialPairs T) := by
    intro hl
    have hV := vertexDisjointTwoLinks_of_weakLinks G₀ hinj
      (fun z => by rw [G₀.subgraphDegree_univ_structure]; exact hD z)
      (fun a => by rw [G₀.subgraphDegree_univ_structure]; exact (hTD a).le) hl
    have hV' := vertexDisjointTwoLinks_reindex (Equiv.refl _) e hV
    rw [hEq₀] at hV'
    exact no_initial_weakLinks G hNo
      (SupportContraction.weakLinks_of_vertexDisjointTwoLinks G hRC hV')
  let B₀ : OrderedBoundary G₀ (owner₀ ∘ initialPairs T) := {
    length := n
    vertexAt := vAt
    edgeAt := eAt
    vertexDistinct := hVAt
    edgeDistinct := hEAt
    step := hStep
    position := positions
    positionDistinct := hPos
    terminalAt := hMark
    alternate := by
      apply alternating_of_common_circle_no_weakLinks G₀ Finset.univ
        vAt eAt positions hEAt hPos (fun _ => Finset.mem_univ _) hStep
      have hE : vAt ∘ positions = owner₀ ∘ initialPairs T := funext hMark
      rwa [hE]
    nonInterlacing := hNon
  }
  let B₁ : OrderedBoundary H₁ ((r ∘ owner₀) ∘ initialPairs T) :=
    hEq ▸ B₀.reindex r e
  let N : PartialPairMinor G A T := {
    vertexCount := Fintype.card (RefinedVertices x U)
    owner := r ∘ owner₀
    ownerOnto := r.surjective.comp (refinedOwner_onto label M.ownerOnto labelOnto)
    retained := R₀
    contraction := hCN
    twoConnected := by
      change Linkage.TwoConnected H₁.underlying
      rw [← hEq]
      exact G₀.twoConnected_reindex r e hTwo
    initialDegree := by
      intro a
      change H₁.degree (r (owner₀ (initialPairs T a))) = 2
      rw [← hEq,G₀.degree_reindex r e]
      exact hTD a
    subcubic := by
      intro z
      obtain ⟨u,rfl⟩ := r.surjective z
      change H₁.degree (r u) ≤ 3
      rw [← hEq,G₀.degree_reindex r e]
      exact hD u
    unmarkedDegree := by
      intro z hU
      obtain ⟨u,rfl⟩ := r.surjective z
      change H₁.degree (r u) = 3
      rw [← hEq,G₀.degree_reindex r e]
      exact hUD u (fun a hu => hU a (congrArg r hu))
    boundary := B₁
  }
  refine ⟨N,r,rfl,?_,?_⟩
  · intro z
    change H₁.degree (r z) = G₀.degree z
    rw [← hEq,G₀.degree_reindex r e]
  · intro i
    change ∃ j, B₁.vertexAt j = r (vAt i)
    exact (frame_perimeter_cast hEq (B₀.reindex r e) _).mpr ⟨i,rfl⟩

section Score
variable {M hB label D} {vAt : Fin n → RefinedVertices (M.spliceOrigin hB) U}
variable (P : M.FrameSpliceResult hB label D vAt)

theorem FrameSpliceResult.good_exterior (v : Fin M.vertexCount) (hv : v ∈ M.goodVertices)
    (hx : v ≠ M.spliceOrigin hB)
    (hOld : ∀ j : Fin M.boundary.length, ∀ hj : M.boundary.vertexAt j ≠ M.spliceOrigin hB,
      ∃ k : Fin n, vAt k = .inl ⟨M.boundary.vertexAt j,hj⟩) :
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
  · have hNe : M.boundary.vertexAt j ≠ M.spliceOrigin hB := hj.symm ▸ hx
    obtain ⟨k,hk⟩ := hOld j hNe
    obtain ⟨i,hi⟩ := P.has_perimeter k
    rw [hk] at hi
    exact ⟨i,hi.trans (congrArg P.renumber (congrArg Sum.inl (Subtype.ext hj)))⟩

theorem FrameSpliceResult.good_interior (u : U)
    (hTerm : ∃ a, refinedOwner label (T a) = Sum.inr u)
    (hDeg : (M.splicedGraph hB label D).degree (.inr u) = 2)
    (hRim : ∃ j : Fin n, vAt j = .inr u) :
    P.renumber (.inr u) ∈ P.minor.goodVertices := by
  obtain ⟨a,ha⟩ := hTerm
  obtain ⟨j,hu⟩ := hRim
  apply (P.minor.mem_goodVertices_iff _).mpr
  refine ⟨⟨a,?_⟩,(P.degree_eq _).trans hDeg,?_⟩
  · rw [P.owner_eq,Function.comp_apply,ha]
  · obtain ⟨i,hi⟩ := P.has_perimeter j
    rw [hu] at hi
    exact ⟨i,hi⟩

/-- The strict score comparison used in Claims 6.4 and 6.6. -/
theorem FrameSpliceResult.score_lt_of_local_good (Q : Finset U)
    (hOld : ∀ j : Fin M.boundary.length, ∀ hj : M.boundary.vertexAt j ≠ M.spliceOrigin hB,
      ∃ k : Fin n, vAt k = .inl ⟨M.boundary.vertexAt j,hj⟩)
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
    exact P.good_exterior a.val (Finset.mem_erase.mp a.property).2 (hEx a) hOld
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

end Score

end PartialPairMinor
end Flow8.DevosSeed.LinkageObstruction
