import Flow8.DevosSeed.LLZRestoreWalks

/-! Assemble the exact signed-rim witness in the restored quotient. -/
namespace Flow8.SignedGraph.PositiveBridgeReduction

open Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data.Walk
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)
variable {k : ℕ} (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val)
variable (M : OrderedPairMinor Q.quotient Q.PosEdges (Q.terminals F hNeg))

noncomputable def signedRim
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hk : 2 ≤ k) (hF : Function.Injective F)
    (hAll : ∀ e : ↥A, G.negative e.val → ∃ i, F i = e) :
    SignedRim (G.supportQuotient (Q.contracted M) (Q.retained M)) Finset.univ k := by
  classical
  let B := Q.contracted M
  let R := Q.retained M
  let H := G.supportQuotient B R
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  let q := G.supportComponentOf B
  let c : CircularFrame H :=
    { n := M.boundary.length
      count := by
        have h := (M.boundary.position (⟨0,by omega⟩,false)).isLt
        omega
      v := Q.rimVertexAt M
      e := Q.rimEdgeAt M
      inj_v := Q.rimVertexAt_injective M
      inj_e := Q.rimEdgeAt_injective M
      step := Q.rim_step M }
  let hExists (i : Fin k) := Q.exists_restored_walk F hNeg M i
  let p (i : Fin k) : H.ActualWalk (c.v (M.boundary.position (i,false)))
      (c.v (M.boundary.position (i,true))) := (hExists i).choose
  have hE (i : Fin k) : (p i).edges.map Subtype.val = (Q.negativeLink F hNeg i).edges :=
    (hExists i).choose_spec.1
  have hV (i : Fin k) : (p i).vertices = (Q.negativeLink F hNeg i).vertices.map q :=
    (hExists i).choose_spec.2
  have hMemV (i : Fin k) (v : G.supportComponent B) (hv : v ∈ (p i).vertices) :
      ∃ x ∈ (Q.negativeLink F hNeg i).vertices, q x = v := List.mem_map.mp (hV i ▸ hv)
  have hMemE (i : Fin k) (e : ↥R) (he : e ∈ (p i).edges) :
      e.val ∈ (Q.negativeLink F hNeg i).edges := hE i ▸ List.mem_map_of_mem he
  have hLinkVDis (i j : Fin k) (hij : i ≠ j) (v : G.supportComponent B) (hv : v ∈ (p i).vertices) :
      v ∉ (p j).vertices := by
    intro hvj
    obtain ⟨x,hx,hqx⟩ := hMemV i v hv
    obtain ⟨y,hy,hqy⟩ := hMemV j v hvj
    exact hij (Q.negativeLinks_separated F hNeg M hF i j hx hy (hqx.trans hqy.symm)).1
  have hInt (i : Fin k) (v : G.supportComponent B) (hv : v ∈ (p i).vertices)
      (hf : v ≠ c.v (M.boundary.position (i,false)))
      (ht : v ≠ c.v (M.boundary.position (i,true))) :
      ∃ x ∈ (Q.negativeLink F hNeg i).vertices, x ∉ Q.core ∧ q x = v := by
    obtain ⟨x,hx,hqx⟩ := hMemV i v hv
    refine ⟨x,hx,?_,hqx⟩
    intro hxU
    obtain ⟨b,hxb⟩ := Q.negativeLink_vertex_cases F hNeg i x hx
    have he : x = (Q.terminals F hNeg (i,b)).val :=
      Arm.core_unique Q (Q.negativeArm F i b) hxb hxU
    have h := hqx.symm.trans ((congrArg q he).trans (Q.componentOf_terminal F hNeg M (i,b)))
    cases b
    · exact hf h
    · exact ht h
  have hRim (e : ↥R) (he : e ∈ c.edgeSupport) : e.val ∈ G.positiveCycleCore A := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact (Q.mem_posEdges_iff (M.boundary.edgeAt i).val).mp
      (M.retainedSub (M.boundary.edgeAt i).property)
  refine
    { rim := c
      pos := M.boundary.position
      pos_inj := M.boundary.positionDistinct
      alternate := M.boundary.alternate
      rim_in := Finset.subset_univ _
      rim_positive := fun e he => (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp (hRim e he)).1).2
      link := p
      link_simple := ?_
      link_in := fun _ _ _ => Finset.mem_univ _
      link_off_rim := ?_
      link_disjoint := ?_
      link_interior_off_rim := ?_
      link_interior_disjoint := hLinkVDis
      link_interior_degree := ?_
      link_negative := ?_
      negative_covered := ?_ }
  · intro i
    rw [hV]
    exact List.Nodup.map_on (fun x hx y hy h =>
      (Q.negativeLinks_separated F hNeg M hF i i hx hy h).2) (Q.negativeLink_simple F hNeg hF i)
  · intro i e he heR
    rcases Q.negativeLink_edge_cases F hNeg i e.val (hMemE i e he) with h | h
    · exact (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp (hRim e heR)).1).2 (h.symm ▸ hNeg i)
    · exact (Finset.mem_sdiff.mp h).2 (hRim e heR)
  · intro i j hij
    apply List.disjoint_left.mpr
    intro e hi hj
    exact hLinkVDis i j hij (H.vertex e false) ((p i).end_mem_vertices_of_edge hi false)
      ((p j).end_mem_vertices_of_edge hj false)
  · intro i v hv hf ht hr
    obtain ⟨x,_,hxU,hqx⟩ := hInt i v hv hf ht
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hr
    have hEq : Q.liftedOwner M x = Sum.inl (M.boundary.vertexAt r) := by
      have e := congrArg (Q.componentEquiv M) (hqx.trans hr.symm)
      exact e.trans (Equiv.apply_symm_apply (Q.componentEquiv M) _)
    rw [Q.liftedOwner_outside M hxU] at hEq
    cases hEq
  · intro i v hv hf ht
    obtain ⟨x,hx,hxU,hqx⟩ := hInt i v hv hf ht
    obtain ⟨b,hxb⟩ := Q.negativeLink_vertex_cases F hNeg i x hx
    obtain ⟨hxW,_⟩ := (Q.negativeArm F i b).fibre x hxb
    change H.subgraphDegree Finset.univ v = 2
    rw [← hqx,H.subgraphDegree_univ,Q.degree_restored_outside F hNeg M hxU]
    have hmin := bad.active_min_degree_two hxW
    have hmax := bad.shrubbery.subcubic x
    have hnot : G.subgraphDegree A x ≠ 3 := fun h => hxU (Q.core_has_cubics x h)
    omega
  · intro i
    have hHit : (F i).val ∈ (p i).edges.map Subtype.val :=
      (hE i).symm ▸ Q.negativeLink_has_negative F hNeg i
    obtain ⟨e,he,hv⟩ := List.mem_map.mp hHit
    have heN : H.negative e := by
      change G.negative e.val
      exact hv.symm ▸ hNeg i
    refine ⟨e,he,heN,?_⟩
    intro f hf hfN
    rcases Q.negativeLink_edge_cases F hNeg i f.val (hMemE i f hf) with h | h
    · exact Subtype.ext (h.trans hv.symm)
    · exact ((G.mem_positiveOn.mp (G.mem_positiveBridges.mp h).1).2 hfN).elim
  · intro e _ he
    have eA : e.val ∈ A := (Finset.mem_sdiff.mp e.property).1
    obtain ⟨i,hi⟩ := hAll ⟨e.val,eA⟩ he
    have hHit : (F i).val ∈ (p i).edges.map Subtype.val :=
      (hE i).symm ▸ Q.negativeLink_has_negative F hNeg i
    obtain ⟨f,hf,hval⟩ := List.mem_map.mp hHit
    have hEq : f = e := Subtype.ext (hval.trans (congrArg Subtype.val hi))
    exact ⟨i,hEq ▸ hf⟩

end Flow8.SignedGraph.PositiveBridgeReduction
