import Flow8.DevosSeed.LLZSignedRim

/-! The restored signed quotient and the positive minor have exactly the
same attachment-component identities after removing the displayed
rim and negative links. Bridge steps are collapsed by a retraction. -/

namespace Flow8.SignedGraph.PositiveBridgeReduction

open Flow8.DevosSeed.LinkageObstruction
open Flow8.DevosSeed.CircleInterval
open SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)

section Retraction

variable {k : ℕ} {T : PairTerminals (↥Q.core) k}
variable (M : OrderedPairMinor Q.quotient Q.PosEdges T)

noncomputable def attachmentRetract (d₀ : Fin M.vertexCount)
    (v : G.supportComponent (Q.contracted M)) : Fin M.vertexCount :=
  match Q.componentEquiv M v with
  | .inl i => i
  | .inr w => if hw : w.val ∈ G.wateringVertices A then M.owner (Q.owner ⟨w.val,hw⟩) else d₀

@[simp] theorem attachmentRetract_minorVertex (d₀ : Fin M.vertexCount) (v : Fin M.vertexCount) :
    Q.attachmentRetract M d₀ (Q.minorVertex M v) = v := by
  simp [attachmentRetract,minorVertex]

theorem attachmentRetract_componentOf_active (d₀ : Fin M.vertexCount)
    (v : V) (hv : v ∈ G.wateringVertices A) :
    Q.attachmentRetract M d₀ (G.supportComponentOf (Q.contracted M) v) =
      M.owner (Q.owner ⟨v,hv⟩) := by
  unfold attachmentRetract
  rw [Q.componentEquiv_mk]
  by_cases h : v ∈ Q.core
  · rw [show Q.liftedOwner M v = Sum.inl (M.owner ⟨v,h⟩) from Q.liftedOwner_core M ⟨v,h⟩]
    have ht : Q.owner ⟨v,hv⟩ = ⟨v,h⟩ := Q.fixes_core ⟨v,h⟩
    rw [ht]
  · rw [Q.liftedOwner_outside M h]
    simp [hv]

private abbrev positiveMinorOffRim (M : OrderedPairMinor Q.quotient Q.PosEdges T) :
    Set ↥M.retained := {e | ∀ i : Fin M.boundary.length, M.boundary.edgeAt i ≠ e}

theorem attachment_retracts_reachable (d₀ : Fin M.vertexCount)
    (D : Finset ↥(Q.retained M))
    (hPos : ∀ e ∈ D, ¬ G.negative e.val)
    (hRim : ∀ i : Fin M.boundary.length, Q.rimEdgeAt M i ∉ D)
    {v w : G.supportComponent (Q.contracted M)}
    (h : ((G.supportQuotient (Q.contracted M) (Q.retained M)).underlyingOn
      (↑D : Set ↥(Q.retained M))).Reachable v w) :
    ((quotientBy Q.quotient M.owner M.retained).underlyingOn
      (positiveMinorOffRim Q M)).Reachable (Q.attachmentRetract M d₀ v) (Q.attachmentRetract M d₀ w) := by
  classical
  let B := Q.contracted M
  let F := Q.retained M
  let H := G.supportQuotient B F
  let K := quotientBy Q.quotient M.owner M.retained
  let J := K.underlyingOn (positiveMinorOffRim Q M)
  let R := Q.attachmentRetract M d₀
  have step (e : ↥F) (he : e ∈ D) (b : Bool) :
      J.Reachable (R (H.vertex e b)) (R (H.vertex e (!b))) := by
    have heA : e.val ∈ A := (Finset.mem_sdiff.mp e.property).1
    have heP : e.val ∈ G.positiveOn A := G.mem_positiveOn.mpr ⟨heA,hPos e he⟩
    by_cases heBr : e.val ∈ G.positiveBridges A
    · have hEq (b : Bool) :
          R (H.vertex e b) =
            M.owner (Q.owner ⟨G.vertex e.val b,G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end heA b)⟩) :=
        Q.attachmentRetract_componentOf_active M d₀ _ _
      rw [hEq b,hEq (!b)]
      have hO := (Q.owner_eq_iff
        ⟨G.vertex e.val b,G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end heA b)⟩
        ⟨G.vertex e.val (!b),G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end heA (!b))⟩).mpr
          (G.reachable_step_of_mem (G.positiveBridges A) e.val heBr b)
      rw [hO]
    · have heC : e.val ∈ G.positiveCycleCore A := by
        apply G.mem_positiveCycleCore.mpr
        refine ⟨heP,?_⟩
        by_contra h
        exact heBr (G.mem_positiveBridges.mpr ⟨heP,h⟩)
      have heK : e.val ∈ Q.minorKept M := by
        by_contra h
        exact (Finset.mem_sdiff.mp e.property).2 (Finset.mem_sdiff.mpr ⟨heC,h⟩)
      obtain ⟨f,hf,hEq⟩ := (Q.mem_minorKept M).mp heK
      let g : ↥M.retained := ⟨f,hf⟩
      have hge : Q.minorEdge M g = e := Subtype.ext hEq
      have hg : g ∈ positiveMinorOffRim Q M := by
        intro i hi
        have hEq : Q.rimEdgeAt M i = e := (congrArg (Q.minorEdge M) hi).trans hge
        exact hRim i (hEq.symm ▸ he)
      have hV (j : Bool) : R (H.vertex e j) = K.vertex g j := by
        rw [← hge,Q.minorEdge_vertex]
        exact Q.attachmentRetract_minorVertex M d₀ _
      rw [hV b,hV (!b)]
      by_cases hEq : K.vertex g b = K.vertex g (!b)
      · rw [hEq]
      · exact (show J.Adj _ _ from ⟨hEq,g,hg,b,rfl,rfl⟩).reachable
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | cons h p ih =>
    obtain ⟨_,e,he,b,h₀,h₁⟩ := h
    exact (h₀ ▸ h₁ ▸ step e he b).trans ih

theorem attachment_minor_lifts_reachable
    (D : Finset ↥(Q.retained M))
    (hD : ∀ e ∈ positiveMinorOffRim Q M, Q.minorEdge M e ∈ D)
    {v w : Fin M.vertexCount}
    (h : ((quotientBy Q.quotient M.owner M.retained).underlyingOn
      (positiveMinorOffRim Q M)).Reachable v w) :
    ((G.supportQuotient (Q.contracted M) (Q.retained M)).underlyingOn
      (↑D : Set ↥(Q.retained M))).Reachable (Q.minorVertex M v) (Q.minorVertex M w) := by
  let f : ((quotientBy Q.quotient M.owner M.retained).underlyingOn (positiveMinorOffRim Q M)) →g
      ((G.supportQuotient (Q.contracted M) (Q.retained M)).underlyingOn
        (↑D : Set ↥(Q.retained M))) :=
    { toFun := Q.minorVertex M
      map_rel' := by
        rintro u w ⟨hn,e,he,b,h₀,h₁⟩
        exact ⟨fun h => hn (Q.minorVertex_injective M h),Q.minorEdge M e,hD e he,b,
          (Q.minorEdge_vertex M e b).trans (congrArg (Q.minorVertex M) h₀),
          (Q.minorEdge_vertex M e (!b)).trans (congrArg (Q.minorVertex M) h₁)⟩ }
  exact h.map f

theorem nonInterlacing_final_of_attachment_support (d₀ : Fin M.vertexCount)
    (D : Finset ↥(Q.retained M))
    (hPos : ∀ e ∈ D, ¬ G.negative e.val)
    (hRim : ∀ i : Fin M.boundary.length, Q.rimEdgeAt M i ∉ D)
    (hD : ∀ e ∈ positiveMinorOffRim Q M, Q.minorEdge M e ∈ D) :
    NonInterlacing (fun i => ((G.supportQuotient (Q.contracted M) (Q.retained M)).underlyingOn
      (↑D : Set ↥(Q.retained M))).connectedComponentMk (Q.rimVertexAt M i)) := by
  let H := (G.supportQuotient (Q.contracted M) (Q.retained M)).underlyingOn (↑D : Set ↥(Q.retained M))
  let K := (quotientBy Q.quotient M.owner M.retained).underlyingOn (positiveMinorOffRim Q M)
  have eq (i j : Fin M.boundary.length) :
      K.connectedComponentMk (M.boundary.vertexAt i) =
        K.connectedComponentMk (M.boundary.vertexAt j) ↔
      H.connectedComponentMk (Q.rimVertexAt M i) = H.connectedComponentMk (Q.rimVertexAt M j) := by
    constructor
    · intro h
      exact ConnectedComponent.sound (Q.attachment_minor_lifts_reachable M D hD (ConnectedComponent.exact h))
    · intro h
      have hh := Q.attachment_retracts_reachable M d₀ D hPos hRim (ConnectedComponent.exact h)
      change K.Reachable (Q.attachmentRetract M d₀ (Q.minorVertex M _))
        (Q.attachmentRetract M d₀ (Q.minorVertex M _)) at hh
      simp only [Q.attachmentRetract_minorVertex] at hh
      exact ConnectedComponent.sound hh
  intro a b c d hab hbc hcd hac hbd
  exact (eq a b).mp (M.boundary.nonInterlacing a b c d hab hbc hcd ((eq a c).mpr hac) ((eq b d).mpr hbd))

end Retraction

section Signed

variable {k : ℕ} (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val)
variable (M : OrderedPairMinor Q.quotient Q.PosEdges (Q.terminals F hNeg))

theorem signedRim_link_edges_map
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hk : 2 ≤ k) (hF : Function.Injective F)
    (hAll : ∀ e : ↥A, G.negative e.val → ∃ i, F i = e) (i : Fin k) :
    ((Q.signedRim F hNeg M bad hk hF hAll).link i).edges.map Subtype.val =
      (Q.negativeLink F hNeg i).edges :=
  (Q.exists_restored_walk F hNeg M i).choose_spec.1

theorem signedRim_nonInterlacing_of_all_links
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hk : 2 ≤ k) (hF : Function.Injective F)
    (hAll : ∀ e : ↥A, G.negative e.val → ∃ i, F i = e)
    {i j : Fin k} (hIJ : ∀ r, r = i ∨ r = j) :
    let S := Q.signedRim F hNeg M bad hk hF hAll
    NonInterlacing (fun a =>
      ((G.supportQuotient (Q.contracted M) (Q.retained M)).underlyingOn
        (↑(Finset.univ \ (S.rim.edgeSupport ∪ ((S.link i).edges.toFinset ∪
          (S.link j).edges.toFinset))) : Set ↥(Q.retained M))).connectedComponentMk (S.rim.v a)) := by
  classical
  letI : Fintype (G.supportComponent (Q.contracted M)) := Fintype.ofFinite _
  let S := Q.signedRim F hNeg M bad hk hF hAll
  let D := Finset.univ \ (S.rim.edgeSupport ∪ ((S.link i).edges.toFinset ∪ (S.link j).edges.toFinset))
  have hPos (e : ↥(Q.retained M)) (he : e ∈ D) : ¬ G.negative e.val := by
    intro hNegE
    obtain ⟨r,hr⟩ := S.negative_covered e (Finset.mem_univ _) hNegE
    apply (Finset.mem_sdiff.mp he).2
    apply Finset.mem_union_right
    rcases hIJ r with rfl | rfl
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hr)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hr)
  have hRim (r : Fin M.boundary.length) : Q.rimEdgeAt M r ∉ D := by
    intro he
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ (S.rim.edge_mem r))
  have hD (e : ↥M.retained) (he : e ∈ positiveMinorOffRim Q M) : Q.minorEdge M e ∈ D := by
    have hP : (Q.minorEdge M e).val ∈ G.positiveCycleCore A :=
      Q.minorKept_subset M ((Q.mem_minorKept M).mpr ⟨e.val,e.property,rfl⟩)
    have hNoR : Q.minorEdge M e ∉ S.rim.edgeSupport := by
      intro hR
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hR
      have heq : Q.minorEdge M (M.boundary.edgeAt a) = Q.minorEdge M e := ha
      exact he a (Q.minorEdge_injective M heq)
    have hNoLink (r : Fin k) : Q.minorEdge M e ∉ (S.link r).edges := by
      intro hL
      have hL' := List.mem_map_of_mem (f := Subtype.val) hL
      rw [Q.signedRim_link_edges_map F hNeg M bad hk hF hAll r] at hL'
      rcases Q.negativeLink_edge_cases F hNeg r _ hL' with hN | hB
      · exact (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp hP).1).2 (hN.symm ▸ hNeg r)
      · exact (G.mem_positiveBridges.mp hB).2 (G.mem_positiveCycleCore.mp hP).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hNoR h
    · rcases Finset.mem_union.mp h with h | h
      · exact hNoLink i (List.mem_toFinset.mp h)
      · exact hNoLink j (List.mem_toFinset.mp h)
  let d₀ := M.boundary.vertexAt (M.boundary.position (i,false))
  exact Q.nonInterlacing_final_of_attachment_support M d₀ D hPos hRim hD

end Signed

end Flow8.SignedGraph.PositiveBridgeReduction
