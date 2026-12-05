import Flow8.DevosSeed.EdgeSubdivision

/-! Lifting a concrete directed walk through one subdivided edge. -/

namespace Flow8.SignedGraph.EdgeSubdivision

open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

variable {V E W J : Type*} [Fintype E] [Fintype J]
variable [DecidableEq E] [DecidableEq V] [DecidableEq W]
variable {G : SignedGraph V E} {H : SignedGraph W J} (S : G.EdgeSubdivision H)

structure StepLift (f : E) (b : Bool) where
  walk : H.ActualWalk (S.vert (G.vertex f b)) (S.vert (G.vertex f (!b)))
  mem_edges : ∀ d, d ∈ walk.edges ↔ d = S.edge f ∨ (f = S.cut ∧ d = S.extra)
  mem_vertices : ∀ w, w ∈ walk.vertices ↔
    w = S.vert (G.vertex f b) ∨ w = S.vert (G.vertex f (!b)) ∨ (f = S.cut ∧ w = S.mid)
  nodup_edges : walk.edges.Nodup
  nodup_vertices : G.vertex f b ≠ G.vertex f (!b) → walk.vertices.Nodup

private def oneStep (d : J) (b : Bool) : H.ActualWalk (H.vertex d b) (H.vertex d (!b)) := .cons d b (.nil _)

private lemma oneStep_edges (d : J) (b : Bool) : (oneStep (H := H) d b).edges = [d] := rfl

private lemma oneStep_vertices (d : J) (b : Bool) :
    (oneStep (H := H) d b).vertices = [H.vertex d b,H.vertex d (!b)] := rfl

private theorem stepLift_nonempty (f : E) (b : Bool) : Nonempty (S.StepLift f b) := by
  classical
  let u := S.vert (G.vertex f b)
  let v := S.vert (G.vertex f (!b))
  by_cases hF : f = S.cut
  · by_cases hB : b = S.side
    · have hu : H.vertex S.extra S.extraSide = u := by simpa only [u,hF,hB] using S.extra_end_old
      have hv : H.vertex (S.edge f) (!b) = v := by
        have hn : (!b) ≠ S.side := by rw [← hB]; cases b <;> decide
        rw [S.old_end,if_neg (fun h => hn h.2)]
      have hM : H.vertex (S.edge f) b = S.mid := by simp [S.old_end,hF,hB]
      let p : H.ActualWalk u S.mid := (oneStep S.extra S.extraSide).cast hu S.extra_end_mid
      let q : H.ActualWalk S.mid v := (oneStep (S.edge f) b).cast hM hv
      let r := p.append q
      have hE : r.edges = [S.extra,S.edge f] := by simp [r,p,q,oneStep_edges]
      have hV : r.vertices = [u,S.mid,v] := by
        have h := vertices_append_step_cast (S.edge f) b p hM hv
        simpa [r,p,q,oneStep,vertices,hu,S.extra_end_mid] using h
      refine ⟨⟨r,?_,?_,?_,?_⟩⟩
      · intro d; simp [hE,hF,or_comm]
      · intro w; simp [hV,hF,u,v,or_left_comm,or_comm]
      · simp [hE,Ne.symm (S.extra_fresh f)]
      · intro hn
        simp [hV,u,v,S.mid_fresh,Ne.symm (S.mid_fresh (G.vertex f (!b))),S.vert.injective.ne hn]
    · have hb : (!b) = S.side := by cases b <;> cases he : S.side <;> simp_all
      have hu : H.vertex (S.edge f) b = u := by simp [S.old_end,hB,u]
      have hv : H.vertex S.extra (!(!S.extraSide)) = v := by simpa only [Bool.not_not,v,hF,hb] using S.extra_end_old
      have hM : H.vertex (S.edge f) (!b) = S.mid := by simp [S.old_end,hF,hb]
      let p : H.ActualWalk u S.mid := (oneStep (S.edge f) b).cast hu hM
      let q : H.ActualWalk S.mid v := (oneStep S.extra (!S.extraSide)).cast S.extra_end_mid hv
      let r := p.append q
      have hE : r.edges = [S.edge f,S.extra] := by simp [r,p,q,oneStep_edges]
      have hV : r.vertices = [u,S.mid,v] := by
        have h := vertices_append_step_cast S.extra (!S.extraSide) p S.extra_end_mid hv
        simpa [r,p,q,oneStep,vertices,hu,hM] using h
      refine ⟨⟨r,?_,?_,?_,?_⟩⟩
      · intro d; simp only [hE,List.mem_cons,List.not_mem_nil,or_false,hF,true_and]
      · intro w; simp [hV,hF,u,v,or_left_comm,or_comm]
      · simp [hE,S.extra_fresh]
      · intro hn
        simp [hV,u,v,S.mid_fresh,Ne.symm (S.mid_fresh (G.vertex f (!b))),S.vert.injective.ne hn]
  · have h₀ : H.vertex (S.edge f) b = u := by simp [S.old_end,hF,u]
    have h₁ : H.vertex (S.edge f) (!b) = v := by simp [S.old_end,hF,v]
    let p := (oneStep (H := H) (S.edge f) b).cast h₀ h₁
    have hE : p.edges = [S.edge f] := by simp [p,oneStep_edges]
    have hV : p.vertices = [u,v] := by simp [p,oneStep_vertices,h₀,h₁]
    refine ⟨⟨p,?_,?_,?_,?_⟩⟩
    · intro d; simp [hE,hF]
    · intro w; simp [hV,hF,u,v]
    · simp [hE]
    · intro hn; simp [hV,u,v,S.vert.injective.ne hn]

noncomputable def stepLift (f : E) (b : Bool) : S.StepLift f b := Classical.choice (S.stepLift_nonempty f b)

/-- The entire walk is lifted by replacing exactly the occurrences of
the split edge with their two-edge walks. -/
noncomputable def liftWalk {u v : V} : G.ActualWalk u v → H.ActualWalk (S.vert u) (S.vert v)
  | .nil _ => .nil _
  | .cons f b p => (S.stepLift f b).walk.append (liftWalk p)

theorem mem_liftWalk_edges {u v : V} (p : G.ActualWalk u v) (d : J) :
    d ∈ (S.liftWalk p).edges ↔ (∃ f ∈ p.edges, S.edge f = d) ∨ (S.cut ∈ p.edges ∧ d = S.extra) := by
  induction p with
  | nil => simp [liftWalk,edges]
  | cons f b p ih =>
    simp only [liftWalk,edges_append,List.mem_append,(S.stepLift f b).mem_edges,ih,edges,List.mem_cons]
    constructor
    · rintro ((he | ⟨hf,he⟩) | (⟨g,hg,he⟩ | ⟨hf,he⟩))
      · exact Or.inl ⟨f,Or.inl rfl,he.symm⟩
      · exact Or.inr ⟨Or.inl hf.symm,he⟩
      · exact Or.inl ⟨g,Or.inr hg,he⟩
      · exact Or.inr ⟨Or.inr hf,he⟩
    · rintro (⟨g,h | h,he⟩ | ⟨h | h,he⟩)
      · subst g; exact Or.inl (Or.inl he.symm)
      · exact Or.inr (Or.inl ⟨g,h,he⟩)
      · exact Or.inl (Or.inr ⟨h.symm,he⟩)
      · exact Or.inr (Or.inr ⟨h,he⟩)

theorem mem_liftWalk_vertices {u v : V} (p : G.ActualWalk u v) (w : W) :
    w ∈ (S.liftWalk p).vertices ↔ (∃ z ∈ p.vertices, S.vert z = w) ∨ (S.cut ∈ p.edges ∧ w = S.mid) := by
  induction p with
  | nil v =>
    simp only [liftWalk,edges,vertices,List.mem_singleton,List.not_mem_nil,false_and,false_or,or_false]
    exact ⟨fun h => ⟨v,rfl,h.symm⟩,fun ⟨z,h,he⟩ => h ▸ he.symm⟩
  | cons f b p ih =>
    simp only [liftWalk,mem_vertices_append_iff,(S.stepLift f b).mem_vertices,ih,vertices,edges,List.mem_cons]
    constructor
    · rintro ((hw | hw | ⟨hf,hw⟩) | (⟨z,hz,hw⟩ | ⟨hf,hw⟩))
      · exact Or.inl ⟨_,Or.inl rfl,hw.symm⟩
      · exact Or.inl ⟨_,Or.inr p.start_mem_vertices,hw.symm⟩
      · exact Or.inr ⟨Or.inl hf.symm,hw⟩
      · exact Or.inl ⟨z,Or.inr hz,hw⟩
      · exact Or.inr ⟨Or.inr hf,hw⟩
    · rintro (⟨z,h | h,hw⟩ | ⟨h | h,hw⟩)
      · subst z; exact Or.inl (Or.inl hw.symm)
      · exact Or.inr (Or.inl ⟨z,h,hw⟩)
      · exact Or.inl (Or.inr (Or.inr ⟨h.symm,hw⟩))
      · exact Or.inr (Or.inr ⟨h,hw⟩)

/-- The replacement preserves simplicity of actual paths. -/
theorem liftWalk_vertices_nodup {u v : V} (p : G.ActualWalk u v) (hp : p.vertices.Nodup) :
    (S.liftWalk p).vertices.Nodup := by
  induction p with
  | nil => simp [liftWalk,vertices]
  | cons f b p ih =>
    have hN := List.nodup_cons.mp hp
    have hEnd : G.vertex f b ≠ G.vertex f (!b) := fun h => hN.1 (h.symm ▸ p.start_mem_vertices)
    have hE := List.nodup_cons.mp ((Flow8.Remaining.Data.Walk.cons f b p).edges_nodup_of_vertices_nodup hp)
    apply (S.stepLift f b).walk.append_vertices_nodup _ ((S.stepLift f b).nodup_vertices hEnd) (ih hN.2)
    intro w hw hw'
    rcases ((S.stepLift f b).mem_vertices w).mp hw with h | h | ⟨hf,h⟩
    · subst w
      rcases (S.mem_liftWalk_vertices p _).mp hw' with ⟨z,hz,hz'⟩ | ⟨_,hm⟩
      · exact (hN.1 (S.vert.injective hz' ▸ hz)).elim
      · exact (S.mid_fresh _ hm).elim
    · exact h
    · subst w
      rcases (S.mem_liftWalk_vertices p _).mp hw' with ⟨z,_,hz⟩ | ⟨hP,_⟩
      · exact (S.mid_fresh z hz).elim
      · exact (hE.1 (hf.symm ▸ hP)).elim

@[simp] theorem negative_edge (f : E) : H.negative (S.edge f) ↔ G.negative f := by
  simp only [negative,S.old_sign]

end Flow8.SignedGraph.EdgeSubdivision
