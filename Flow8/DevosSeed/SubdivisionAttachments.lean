import Flow8.DevosSeed.SubdivisionSignedRim
import Flow8.DevosSeed.RimSupport

/-! On removing the rim and all links, subdividing the graph either
subdivides one surviving attachment edge or adds an isolated vertex.
The noninterlacing relation transports in both cases. -/
namespace Flow8.SignedGraph.EdgeSubdivision

open Flow8.DevosSeed.LinkageObstruction
open Flow8.DevosSeed.CircleInterval
open Flow8.Remaining.Data.Walk
set_option linter.unusedSectionVars false
set_option maxHeartbeats 720000
variable {V E W J : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype J]
variable [DecidableEq E] [DecidableEq V] [DecidableEq W] [DecidableEq J]
variable {G : SignedGraph V E} {H : SignedGraph W J} (S : G.EdgeSubdivision H)
variable {k : ℕ} (D : SignedRim G Finset.univ k) (L : S.FrameLift D.rim)

private theorem mem_lifted_rim_mapped (e : E) :
    S.edge e ∈ (S.liftSignedRimWith D L).rim.edgeSupport ↔ e ∈ D.rim.edgeSupport := by
  refine ⟨?_,?_⟩
  · intro h
    rcases (S.mem_frameLift_edges D L _).mp h with ⟨f,hf,he⟩ | ⟨_,he⟩
    · exact (S.edge.injective he) ▸ hf
    · exact (S.extra_fresh e he).elim
  · intro h
    exact (S.mem_frameLift_edges D L _).mpr (Or.inl ⟨e,h,rfl⟩)

private theorem mem_lifted_rim_extra :
    S.extra ∈ (S.liftSignedRimWith D L).rim.edgeSupport ↔ S.cut ∈ D.rim.edgeSupport := by
  refine ⟨?_,?_⟩
  · intro h
    rcases (S.mem_frameLift_edges D L _).mp h with ⟨f,_,he⟩ | ⟨hf,_⟩
    · exact (S.extra_fresh f he).elim
    · exact hf
  · intro h
    exact (S.mem_frameLift_edges D L _).mpr (Or.inr ⟨h,rfl⟩)

private theorem mem_lifted_link_mapped (i : Fin k) (e : E) :
    S.edge e ∈ ((S.liftSignedRimWith D L).link i).edges ↔ e ∈ (D.link i).edges := by
  refine ⟨?_,?_⟩
  · intro h
    rcases (S.mem_rimLink_edges D L i _).mp h with ⟨f,hf,he⟩ | ⟨_,he⟩
    · exact (S.edge.injective he) ▸ hf
    · exact (S.extra_fresh e he).elim
  · intro h
    exact (S.mem_rimLink_edges D L i _).mpr (Or.inl ⟨e,h,rfl⟩)

private theorem mem_lifted_link_extra (i : Fin k) :
    S.extra ∈ ((S.liftSignedRimWith D L).link i).edges ↔ S.cut ∈ (D.link i).edges := by
  refine ⟨?_,?_⟩
  · intro h
    rcases (S.mem_rimLink_edges D L i _).mp h with ⟨f,_,he⟩ | ⟨hf,_⟩
    · exact (S.extra_fresh f he).elim
    · exact hf
  · intro h
    exact (S.mem_rimLink_edges D L i _).mpr (Or.inr ⟨h,rfl⟩)

theorem attachmentSupport_liftSignedRimWith :
    (↑((S.liftSignedRimWith D L).attachmentSupport) : Set J) =
      S.mapAllowed (↑D.attachmentSupport : Set E) := by
  classical
  ext e
  rcases S.edge_cover e with rfl | ⟨f,rfl⟩
  · simp only [Finset.mem_coe,S.mapAllowed_extra,SignedRim.mem_attachmentSupport,
      Finset.mem_univ,true_and,S.mem_lifted_rim_extra D L,S.mem_lifted_link_extra D L]
  · simp only [Finset.mem_coe,S.mapAllowed_edge,SignedRim.mem_attachmentSupport,
      Finset.mem_univ,true_and,S.mem_lifted_rim_mapped D L,S.mem_lifted_link_mapped D L]

theorem nonInterlacingAttachments_liftSignedRimWith
    (h : D.NonInterlacingAttachments) :
    (S.liftSignedRimWith D L).NonInterlacingAttachments := by
  unfold SignedRim.NonInterlacingAttachments
  rw [S.attachmentSupport_liftSignedRimWith D L]
  exact L.nonInterlacingOn (↑D.attachmentSupport : Set E)
    (fun hr ha => ((D.mem_attachmentSupport S.cut).mp ha).2.1 hr) h

theorem nonInterlacingAttachments_liftSignedRim (h : D.NonInterlacingAttachments) :
    (S.liftSignedRim D).NonInterlacingAttachments :=
  S.nonInterlacingAttachments_liftSignedRimWith D (S.lift_frame D.rim) h

end Flow8.SignedGraph.EdgeSubdivision
