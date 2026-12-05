import Flow8.DevosSeed.SubdivisionWalk
import Flow8.DevosSeed.CircularFrameSubdivision

/-! Undoing a fibre bridge subdivides a concrete edge of the quotient.
The entire signed rim survives, including either insertion in the
positive rim or an extra degree-two vertex in a negative link. -/
namespace Flow8.SignedGraph.EdgeSubdivision

open Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data.Walk
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
variable {V E W J : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype J]
variable [DecidableEq E] [DecidableEq V] [DecidableEq W] [DecidableEq J]
variable {G : SignedGraph V E} {H : SignedGraph W J} (S : G.EdgeSubdivision H)
variable {k : ℕ} (D : SignedRim G Finset.univ k)

theorem mem_frameLift_edges (L : S.FrameLift D.rim) (e : J) :
    e ∈ L.frame.edgeSupport ↔
      (∃ f ∈ D.rim.edgeSupport, S.edge f = e) ∨ (S.cut ∈ D.rim.edgeSupport ∧ e = S.extra) := by
  classical
  by_cases hCut : S.cut ∈ D.rim.edgeSupport
  · rw [L.edgeSupport_eq,if_pos hCut]
    simp only [Finset.mem_insert,Finset.mem_map,true_and,hCut]
    exact or_comm
  · rw [L.edgeSupport_eq,if_neg hCut]
    simp [Finset.mem_map,hCut]

theorem mem_frameLift_vertices (L : S.FrameLift D.rim) (v : W) :
    v ∈ L.frame.vertexSupport ↔
      (∃ u ∈ D.rim.vertexSupport, S.vert u = v) ∨ (S.cut ∈ D.rim.edgeSupport ∧ v = S.mid) := by
  classical
  by_cases hCut : S.cut ∈ D.rim.edgeSupport
  · rw [L.vertexSupport_eq,if_pos hCut]
    simp only [Finset.mem_insert,Finset.mem_map,true_and,hCut]
    exact or_comm
  · rw [L.vertexSupport_eq,if_neg hCut]
    simp [Finset.mem_map,hCut]

noncomputable def rimLink (L : S.FrameLift D.rim) (i : Fin k) :
    H.ActualWalk (L.frame.v (L.index (D.pos (i,false)))) (L.frame.v (L.index (D.pos (i,true)))) :=
  (S.liftWalk (D.link i)).cast (L.vertex_eq (D.pos (i,false))).symm (L.vertex_eq (D.pos (i,true))).symm

theorem mem_rimLink_edges (L : S.FrameLift D.rim) (i : Fin k) (d : J) :
    d ∈ (S.rimLink D L i).edges ↔
      (∃ f ∈ (D.link i).edges, S.edge f = d) ∨ (S.cut ∈ (D.link i).edges ∧ d = S.extra) := by
  change d ∈ ((S.liftWalk (D.link i)).cast _ _).edges ↔ _
  rw [edges_cast,S.mem_liftWalk_edges]

theorem mem_rimLink_vertices (L : S.FrameLift D.rim) (i : Fin k) (w : W) :
    w ∈ (S.rimLink D L i).vertices ↔
      (∃ v ∈ (D.link i).vertices, S.vert v = w) ∨ (S.cut ∈ (D.link i).edges ∧ w = S.mid) := by
  change w ∈ ((S.liftWalk (D.link i)).cast _ _).vertices ↔ _
  rw [vertices_cast,S.mem_liftWalk_vertices]

/-- Transport all signed-rim fields through the subdivision, using a
frame lift that records the unsplit original cyclic labels. -/
noncomputable def liftSignedRimWith (L : S.FrameLift D.rim) : SignedRim H Finset.univ k := by
  classical
  refine
    { rim := L.frame
      pos := L.index ∘ D.pos
      pos_inj := L.index.injective.comp D.pos_inj
      alternate := D.alternate.map L.index.strictMono
      rim_in := Finset.subset_univ _
      rim_positive := ?_
      link := S.rimLink D L
      link_simple := ?_
      link_in := fun _ _ _ => Finset.mem_univ _
      link_off_rim := ?_
      link_disjoint := ?_
      link_interior_off_rim := ?_
      link_interior_disjoint := ?_
      link_interior_degree := ?_
      link_negative := ?_
      negative_covered := ?_ }
  · intro d hd
    rcases (S.mem_frameLift_edges D L d).mp hd with ⟨e,he,rfl⟩ | ⟨_,rfl⟩
    · exact fun h => D.rim_positive e he ((S.negative_edge e).mp h)
    · exact S.extra_positive
  · intro i
    change ((S.liftWalk (D.link i)).cast _ _).vertices.Nodup
    rw [vertices_cast]
    exact S.liftWalk_vertices_nodup (D.link i) (D.link_simple i)
  · intro i d hd hR
    rcases (S.mem_rimLink_edges D L i d).mp hd with ⟨e,he,heq⟩ | ⟨eCut,heq⟩ <;>
      rcases (S.mem_frameLift_edges D L d).mp hR with ⟨f,hf,hfq⟩ | ⟨hCut,hfq⟩
    · exact D.link_off_rim i e he ((S.edge.injective (hfq.trans heq.symm)) ▸ hf)
    · exact S.extra_fresh e (heq.trans hfq)
    · exact S.extra_fresh f (hfq.trans heq)
    · exact D.link_off_rim i S.cut eCut hCut
  · intro i j hij d hi hj
    rcases (S.mem_rimLink_edges D L i d).mp hi with ⟨e,he,heq⟩ | ⟨eCut,heq⟩ <;>
      rcases (S.mem_rimLink_edges D L j d).mp hj with ⟨f,hf,hfq⟩ | ⟨fCut,hfq⟩
    · exact D.link_disjoint i j hij he ((S.edge.injective (hfq.trans heq.symm)) ▸ hf)
    · exact S.extra_fresh e (heq.trans hfq)
    · exact S.extra_fresh f (hfq.trans heq)
    · exact D.link_disjoint i j hij eCut fCut
  · intro i w hw hf ht hR
    rcases (S.mem_rimLink_vertices D L i w).mp hw with ⟨v,hv,hve⟩ | ⟨c1,hm⟩ <;>
      rcases (S.mem_frameLift_vertices D L w).mp hR with ⟨u,hu,hue⟩ | ⟨c2,hu⟩
    · have hf' : v ≠ D.terminal (i,false) := fun h =>
        hf (hve.symm.trans ((congrArg S.vert h).trans (L.vertex_eq _).symm))
      have ht' : v ≠ D.terminal (i,true) := fun h =>
        ht (hve.symm.trans ((congrArg S.vert h).trans (L.vertex_eq _).symm))
      exact D.link_interior_off_rim i v hv hf' ht' ((S.vert.injective (hue.trans hve.symm)) ▸ hu)
    · exact S.mid_fresh v (hve.trans hu)
    · exact S.mid_fresh u (hue.trans hm)
    · exact D.link_off_rim i S.cut c1 c2
  · intro i j hij w hi hj
    rcases (S.mem_rimLink_vertices D L i w).mp hi with ⟨v,hv,hve⟩ | ⟨c1,hm⟩ <;>
      rcases (S.mem_rimLink_vertices D L j w).mp hj with ⟨u,hu,hue⟩ | ⟨c2,hu⟩
    · exact D.link_interior_disjoint i j hij v hv ((S.vert.injective (hue.trans hve.symm)) ▸ hu)
    · exact S.mid_fresh v (hve.trans hu)
    · exact S.mid_fresh u (hue.trans hm)
    · exact D.link_disjoint i j hij c1 c2
  · intro i w hw hf ht
    rcases (S.mem_rimLink_vertices D L i w).mp hw with ⟨v,hv,rfl⟩ | ⟨_,rfl⟩
    · have hf' : v ≠ D.terminal (i,false) := fun h =>
        hf ((congrArg S.vert h).trans (L.vertex_eq _).symm)
      have ht' : v ≠ D.terminal (i,true) := fun h =>
        ht ((congrArg S.vert h).trans (L.vertex_eq _).symm)
      rw [H.subgraphDegree_univ,S.degree_keep,← G.subgraphDegree_univ]
      exact D.link_interior_degree i v hv hf' ht'
    · rw [H.subgraphDegree_univ]
      exact S.degree_mid
  · intro i
    obtain ⟨e,he,hneg,hUnique⟩ := D.link_negative i
    refine ⟨S.edge e,(S.mem_rimLink_edges D L i _).mpr (Or.inl ⟨e,he,rfl⟩),
      (S.negative_edge e).mpr hneg,?_⟩
    intro d hd hdN
    rcases (S.mem_rimLink_edges D L i d).mp hd with ⟨f,hf,rfl⟩ | ⟨_,rfl⟩
    · exact congrArg S.edge (hUnique f hf ((S.negative_edge f).mp hdN))
    · exact (S.extra_positive hdN).elim
  · intro d _ hdN
    rcases S.edge_cover d with rfl | ⟨f,rfl⟩
    · exact (S.extra_positive hdN).elim
    · obtain ⟨i,hi⟩ := D.negative_covered f (Finset.mem_univ _) ((S.negative_edge f).mp hdN)
      exact ⟨i,(S.mem_rimLink_edges D L i _).mpr (Or.inl ⟨f,hi,rfl⟩)⟩

noncomputable def liftSignedRim : SignedRim H Finset.univ k :=
  S.liftSignedRimWith D (S.lift_frame D.rim)

@[simp] theorem liftSignedRimWith_terminal (L : S.FrameLift D.rim) (a : Fin k × Bool) :
    (S.liftSignedRimWith D L).terminal a = S.vert (D.terminal a) :=
  L.vertex_eq _

end Flow8.SignedGraph.EdgeSubdivision
