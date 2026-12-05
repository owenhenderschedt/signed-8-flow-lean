import Flow8.DevosSeed.LLZAttachmentRetraction
import Flow8.DevosSeed.LLZNegativeEnumeration
import Flow8.DevosSeed.LLZPositiveFibreRim

/-! The initial signed quotient inherits noninterlacing after every
negative link and the positive rim have been deleted, for any k. -/
namespace Flow8.SignedGraph.PositiveBridgeReduction

open Flow8.DevosSeed.LinkageObstruction
open Flow8.DevosSeed.CircleInterval
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)
variable {k : ℕ} (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val)
variable (M : OrderedPairMinor Q.quotient Q.PosEdges (Q.terminals F hNeg))

theorem signedRim_nonInterlacing_attachments
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hk : 2 ≤ k) (hF : Function.Injective F)
    (hAll : ∀ e : ↥A, G.negative e.val → ∃ i, F i = e) :
    let S := Q.signedRim F hNeg M bad hk hF hAll
    NonInterlacing (fun a =>
      ((G.supportQuotient (Q.contracted M) (Q.retained M)).underlyingOn
        (↑(Finset.univ \ (S.rim.edgeSupport ∪
          (Finset.univ.biUnion (fun i => (S.link i).edges.toFinset)))) :
          Set ↥(Q.retained M))).connectedComponentMk (S.rim.v a)) := by
  classical
  letI : Fintype (G.supportComponent (Q.contracted M)) := Fintype.ofFinite _
  let S := Q.signedRim F hNeg M bad hk hF hAll
  let L := Finset.univ.biUnion (fun i => (S.link i).edges.toFinset)
  let D := Finset.univ \ (S.rim.edgeSupport ∪ L)
  have hPos (e : ↥(Q.retained M)) (he : e ∈ D) : ¬ G.negative e.val := by
    intro hNegE
    obtain ⟨r,hr⟩ := S.negative_covered e (Finset.mem_univ _) hNegE
    apply (Finset.mem_sdiff.mp he).2
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,List.mem_toFinset.mpr hr⟩)
  have hRim (r : Fin M.boundary.length) : Q.rimEdgeAt M r ∉ D := by
    intro he
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ (S.rim.edge_mem r))
  have hD (e : ↥M.retained) (he : e ∈ {e : ↥M.retained | ∀ i : Fin M.boundary.length, M.boundary.edgeAt i ≠ e}) : Q.minorEdge M e ∈ D := by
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
    · obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp h
      exact hNoLink r (List.mem_toFinset.mp hr)
  let i : Fin k := ⟨0,by omega⟩
  let d₀ := M.boundary.vertexAt (M.boundary.position (i,false))
  exact Q.nonInterlacing_final_of_attachment_support M d₀ D hPos hRim hD

end Flow8.SignedGraph.PositiveBridgeReduction
