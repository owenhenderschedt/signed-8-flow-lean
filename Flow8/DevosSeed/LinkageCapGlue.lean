import Flow8.DevosSeed.LinkageCapCycles

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- A circuit through any two specified degree-two vertices of a
loopless subcubic support whose nontrivial cuts all have size at least two. -/
theorem exists_circuit_through_two_degreeTwo_vertices
    {W : Finset V} {A : Finset E}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 2 ≤ (G.boundaryOn A X).card)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    {x y : V} (hx : G.subgraphDegree A x = 2) (hy : G.subgraphDegree A y = 2) :
    ∃ C ⊆ A, ∃ X, G.CircuitOn C X ∧ x ∈ X ∧ y ∈ X := by
  obtain ⟨a⟩ := G.exists_degreeTwoIncidence hLoop hx
  obtain ⟨b⟩ := G.exists_degreeTwoIncidence hLoop hy
  obtain ⟨C,hC,X,hX,he,hf⟩ :=
    G.exists_circuit_through_two_edges hEnds hCut hLoop hDeg a.fst_mem b.fst_mem
  exact ⟨C,hC,X,hX,a.fst_at ▸ hX.vertex_mem_of_incident G he a.fst_end,
    b.fst_at ▸ hX.vertex_mem_of_incident G hf b.fst_end⟩

/-- Two circuits through the roots of opposite caps lift to a single
circuit preserving all vertices which are not the artificial roots. -/
theorem BoundaryPair.glue_cap_circuits
    {W S : Finset V} {A : Finset E} (d : G.BoundaryPair A S)
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    {C D : Finset E} {X Y : Finset (Option V)}
    (hC : (G.capGraph S).CircuitOn C X) (hCS : C ⊆ G.capSupport A S) (hx : none ∈ X)
    (hD : (G.capGraph (W \ S)).CircuitOn D Y)
    (hDS : D ⊆ G.capSupport A (W \ S)) (hy : none ∈ Y) :
    ∃ B ⊆ A, ∃ Z, G.CircuitOn B Z ∧ ∀ v, some v ∈ X ∨ some v ∈ Y → v ∈ Z := by
  classical
  obtain ⟨p,hpE,hpS,hpV⟩ := d.path_of_cap_circuit G hLoop hC hCS hx
  obtain ⟨q',hq'E,hq'S,hq'V⟩ := (d.flip G hEnds).path_of_cap_circuit G hLoop hD hDS hy
  let q : G.ActualWalk (G.vertex d.first (!d.fst_end)) (G.vertex d.second (!d.snd_end)) :=
    q'.reversePath
  let r : G.ActualWalk (G.vertex d.first d.fst_end) (G.vertex d.first (!d.fst_end)) :=
    .cons d.first d.fst_end (.nil _)
  let s : G.ActualWalk (G.vertex d.second (!d.snd_end)) (G.vertex d.second d.snd_end) :=
    (Remaining.Data.Walk.cons (ends := G.vertex) d.second (!d.snd_end) (.nil _)).cast rfl (by simp)
  let w := ((p.append r).append q).append s
  have hSplit : w.edges = p.edges ++ [d.first] ++ q.edges ++ [d.second] := by
    simp only [w,r,s,Remaining.Data.Walk.edges_append,Remaining.Data.Walk.edges_cast,
      Remaining.Data.Walk.edges]
  have hqS (e : E) (he : e ∈ q.edges) : e ∈ G.edgesInside A (W \ S) :=
    hq'S e (by
      change e ∈ q'.reversePath.edges at he
      simpa only [Remaining.Data.Walk.edges_reversePath,List.mem_reverse] using he)
  have hqE : q.edges.Nodup := by
    change q'.reversePath.edges.Nodup
    simpa only [Remaining.Data.Walk.edges_reversePath,List.nodup_reverse] using hq'E
  have hPR : p.edges.Disjoint [d.first] := by
    intro e he hf
    have hf' := List.mem_singleton.mp hf
    subst e
    have h := (G.mem_edgesInside.mp (hpS d.first he)).2
    exact d.fst_out (by cases d.fst_end; exact h.2; exact h.1)
  have hPQ : p.edges.Disjoint q.edges := by
    intro e h₁ h₂
    exact (Finset.mem_sdiff.mp (G.mem_edgesInside.mp (hqS e h₂)).2.1).2
      (G.mem_edgesInside.mp (hpS e h₁)).2.1
  have hPS : p.edges.Disjoint [d.second] := by
    intro e he hf
    have hf' := List.mem_singleton.mp hf
    subst e
    have h := (G.mem_edgesInside.mp (hpS d.second he)).2
    exact d.snd_out (by cases d.snd_end; exact h.2; exact h.1)
  have hRQ : [d.first].Disjoint q.edges := by
    intro e he hf
    have he' := List.mem_singleton.mp he
    subst e
    have h := (G.mem_edgesInside.mp (hqS d.first hf)).2
    exact (Finset.mem_sdiff.mp (by cases d.fst_end; exact h.1; exact h.2)).2 d.fst_in
  have hRS : [d.first].Disjoint [d.second] := by
    intro e he hf
    exact d.ne ((List.mem_singleton.mp he).symm.trans (List.mem_singleton.mp hf))
  have hQS : q.edges.Disjoint [d.second] := by
    intro e he hf
    have hf' := List.mem_singleton.mp hf
    subst e
    have h := (G.mem_edgesInside.mp (hqS d.second he)).2
    exact (Finset.mem_sdiff.mp (by cases d.snd_end; exact h.1; exact h.2)).2 d.snd_in
  have hwE : w.edges.Nodup := by
    rw [hSplit]
    simp only [List.nodup_append',List.disjoint_append_left,List.nodup_singleton,true_and]
    tauto
  have hNon : w.edges ≠ [] := by simp [hSplit]
  have hwA (e : E) (he : e ∈ w.edges) : e ∈ A := by
    rw [hSplit] at he
    simp only [List.mem_append,List.mem_singleton,or_assoc] at he
    rcases he with he | rfl | he | rfl
    · exact (G.mem_edgesInside.mp (hpS e he)).1
    · exact d.fst_mem
    · exact (G.mem_edgesInside.mp (hqS e he)).1
    · exact d.snd_mem
  refine ⟨w.edges.toFinset,fun e he => hwA e (List.mem_toFinset.mp he),w.vertices.toFinset,
    G.circuitOn_of_nonempty_closed_trail_subcubic w hNon hwE hwA hDeg,?_⟩
  intro v hv
  apply List.mem_toFinset.mpr
  simp only [w,Remaining.Data.Walk.mem_vertices_append_iff]
  rcases hv with hv | hv
  · exact Or.inl (Or.inl (Or.inl (hpV _ hv)))
  · have hV : v ∈ q.vertices := by
      change v ∈ q'.reversePath.vertices
      simpa only [Remaining.Data.Walk.vertices_reversePath,List.mem_reverse] using hq'V _ hv
    exact Or.inl (Or.inr hV)

/-- A two-edge cap containing at most one of the three marked vertices
can always provide the other half of a marked cycle. -/
theorem exists_cap_circuit_with_marks_on_single_mark_side
    {W S : Finset V} {A : Finset E} (t : Fin 3 → V)
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 2 ≤ (G.boundaryOn A X).card)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    (hTwo : ∀ j, G.subgraphDegree A (t j) = 2)
    (hS : S ⊂ W) (hTwoCut : (G.boundaryOn A S).card = 2)
    (hOne : ∀ i j, t i ∈ S → t j ∈ S → i = j) :
    ∃ C ⊆ G.capSupport A S, ∃ X, (G.capGraph S).CircuitOn C X ∧
      none ∈ X ∧ ∀ j, t j ∈ S → some (t j) ∈ X := by
  classical
  let H := G.capGraph S
  let F := G.capSupport A S
  have hRoot : H.subgraphDegree F none = 2 :=
    (G.subgraphDegree_capGraph_none A S).trans hTwoCut
  have choose_circle {v : Option V} (hv : H.subgraphDegree F v = 2) :
      ∃ C ⊆ F, ∃ X, H.CircuitOn C X ∧ none ∈ X ∧ v ∈ X :=
    H.exists_circuit_through_two_degreeTwo_vertices
      (fun e _ b => G.capGraph_support_ends S e b)
      (G.capGraph_cut_ge_two hEnds hS hCut)
      (G.capGraph_loopless S hLoop) (G.capGraph_subcubic hDeg (by omega)) hRoot hv
  by_cases h : ∃ j, t j ∈ S
  · obtain ⟨j,hj⟩ := h
    have hD : H.subgraphDegree F (some (t j)) = 2 :=
      (G.subgraphDegree_capGraph_some A S (t j) hj).trans (hTwo j)
    obtain ⟨C,hC,X,hX,hx,hjX⟩ := choose_circle hD
    exact ⟨C,hC,X,hX,hx,fun i hi => (hOne j i hj hi) ▸ hjX⟩
  · obtain ⟨C,hC,X,hX,hx,_⟩ := choose_circle hRoot
    exact ⟨C,hC,X,hX,hx,fun j hj => (h ⟨j,hj⟩).elim⟩

end Flow8.SignedGraph
