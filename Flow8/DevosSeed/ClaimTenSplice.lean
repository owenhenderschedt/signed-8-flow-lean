import Flow8.DevosSeed.ClaimTenEar

/-! Splicing a positive ear into the crossed perimeter. Each component
of the new path has a specified intersection with the other two. -/

namespace Flow8.SignedGraph.CrossedCore

open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (K : G.CrossedCore A)

private theorem append_assoc_aux {u v w z : V} (p : G.ActualWalk u v)
    (q : G.ActualWalk v w) (r : G.ActualWalk w z) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e b t ih => exact congrArg (Walk.cons e b) (ih q)

private theorem contradict_with_legs
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {s t x : V} (p : G.ActualWalk s t)
    (hpN : p.vertices.Nodup) (hpP : ∀ e ∈ p.edges, e ∈ A ∧ ¬ G.negative e)
    (hpX : x ∈ p.vertices) (hxD : G.subgraphDegree A x = 2)
    (hpY : K.interior ∉ p.vertices)
    (hpF : ∀ v ∈ p.vertices, v ∈ K.perimeterVertices → v = s ∨ v = t)
    (s₃ : s ∉ (K.arc 3).vertices) (t₃ : t ∉ (K.arc 3).vertices)
    (l : G.ActualWalk (K.corner 1) s) (r : G.ActualWalk t (K.corner 2))
    (hlN : l.vertices.Nodup) (hrN : r.vertices.Nodup)
    (hlP : ∀ e ∈ l.edges, e ∈ A ∧ ¬ G.negative e)
    (hrP : ∀ e ∈ r.edges, e ∈ A ∧ ¬ G.negative e)
    (hlTop : ∀ v ∈ l.vertices, v ∈ K.perimeterVertices ∧ v ∉ (K.arc 3).vertices)
    (hrTop : ∀ v ∈ r.vertices, v ∈ K.perimeterVertices ∧ v ∉ (K.arc 3).vertices)
    (hlr : ∀ v ∈ l.vertices, v ∉ r.vertices) : False := by
  let lp := l.append p
  let q := lp.append r
  have hLp : lp.vertices.Nodup := l.append_vertices_nodup p hlN hpN (fun v hl hp => by
    rcases hpF v hp (hlTop v hl).1 with rfl|rfl
    · rfl
    · exact (hlr _ hl r.start_mem_vertices).elim)
  have hQ : q.vertices.Nodup := lp.append_vertices_nodup r hLp hrN (fun v hlp hr => by
    rcases (Walk.mem_vertices_append l p v).mp hlp with hl|hp
    · exact (hlr v hl hr).elim
    · rcases hpF v hp (hrTop v hr).1 with rfl|rfl
      · exact (hlr _ l.end_mem_vertices hr).elim
      · rfl)
  have hQP : ∀ e ∈ q.edges, e ∈ A ∧ ¬ G.negative e := by
    intro e he
    simp only [q,lp,Walk.edges_append,List.mem_append] at he
    exact he.elim (fun h => h.elim (hlP e) (hpP e)) (hrP e)
  have hQ3 : ∀ v ∈ q.vertices, v ∉ (K.arc 3).vertices := by
    intro v hv
    rcases (Walk.mem_vertices_append lp r v).mp hv with hlp|hr
    · rcases (Walk.mem_vertices_append l p v).mp hlp with hl|hp
      · exact (hlTop v hl).2
      · intro h3
        rcases hpF v hp ((K.perimeter_eq_vertices v).mpr ⟨3,h3⟩) with rfl|rfl
        · exact s₃ h3
        · exact t₃ h3
    · exact (hrTop v hr).2
  have hQY : K.interior ∉ q.vertices := by
    intro hy
    rcases (Walk.mem_vertices_append lp r K.interior).mp hy with hlp|hr
    · rcases (Walk.mem_vertices_append l p K.interior).mp hlp with hl|hp
      · exact K.interior_outside (hlTop _ hl).1
      · exact hpY hp
    · exact K.interior_outside (hrTop _ hr).1
  have hQx : x ∈ q.vertices := (Walk.mem_vertices_append lp r x).mpr
    (Or.inl ((Walk.mem_vertices_append l p x).mpr (Or.inr hpX)))
  exact K.contradict_of_degreeTwo_tail bad q hQ hQP hQ3 hQY hQx hxD

private structure ArcLeg (i k : Fin 4) (s : V) where
  walk : G.ActualWalk (K.corner k) s
  nodup : walk.vertices.Nodup
  inArc : ∀ v ∈ walk.vertices, v ∈ (K.arc i).vertices
  positive : ∀ e ∈ walk.edges, e ∈ A ∧ ¬ G.negative e
  onlyCorner : ∀ j, K.corner j ∈ walk.vertices → j = k

private theorem exists_arc_prefix (i : Fin 4) {s : V} (hs : K.ArcInterior i s) :
    Nonempty (K.ArcLeg i i s) := by
  obtain ⟨l,r,h⟩ := (K.arc i).exists_splitAt hs.1
  have hN : (l.append r).vertices.Nodup := h ▸ K.arc_nodup i
  have hSub (v : V) (hv : v ∈ l.vertices) : v ∈ (K.arc i).vertices :=
    h.symm ▸ (Walk.mem_vertices_append l r v).mpr (Or.inl hv)
  refine ⟨⟨l,l.append_left_vertices_nodup r hN,hSub,?_,?_⟩⟩
  · intro e he
    apply K.arc_positive i e
    rw [h,Walk.edges_append,List.mem_append]
    exact .inl he
  · intro j hj
    rcases K.corner_on_arc i j (hSub _ hj) with rfl|rfl
    · rfl
    · exact (hs.2.2 (l.append_common_eq_of_nodup r hN _ hj r.end_mem_vertices).symm).elim

private theorem exists_arc_suffix_rev (i : Fin 4) {s : V} (hs : K.ArcInterior i s) :
    Nonempty (K.ArcLeg i (i+1) s) := by
  obtain ⟨l,r,h⟩ := (K.arc i).exists_splitAt hs.1
  have hN : (l.append r).vertices.Nodup := h ▸ K.arc_nodup i
  have hSub (v : V) (hv : v ∈ r.reverse.vertices) : v ∈ (K.arc i).vertices :=
    h.symm ▸ (Walk.mem_vertices_append l r v).mpr (Or.inr (by simpa using hv))
  refine ⟨⟨r.reverse,by simpa using l.append_right_vertices_nodup r hN,hSub,?_,?_⟩⟩
  · intro e he
    apply K.arc_positive i e
    rw [h,Walk.edges_append,List.mem_append]
    exact .inr (by simpa using he)
  · intro j hj
    rcases K.corner_on_arc i j (hSub _ hj) with rfl|rfl
    · exact (hs.2.1 (l.append_common_eq_of_nodup r hN _ l.start_mem_vertices
        (by simpa using hj)).symm).elim
    · rfl

private theorem exists_left_leg {i : Fin 4} (hi : i = 0 ∨ i = 1) {s : V}
    (hs : K.ArcInterior i s) : Nonempty (K.ArcLeg i 1 s) := by
  rcases hi with rfl|rfl
  · exact K.exists_arc_suffix_rev 0 hs
  · exact K.exists_arc_prefix 1 hs

private theorem exists_right_leg {i : Fin 4} (hi : i = 1 ∨ i = 2) {s : V}
    (hs : K.ArcInterior i s) : Nonempty (K.ArcLeg i 2 s) := by
  rcases hi with rfl|rfl
  · exact K.exists_arc_suffix_rev 1 hs
  · exact K.exists_arc_prefix 2 hs

private theorem leg_excludes_arc3 {i k : Fin 4} {s : V} (p : K.ArcLeg i k s)
    (hi : i ≠ 3) (hk : k ≠ 3 ∧ k ≠ 0) {v : V} (hv : v ∈ p.walk.vertices) :
    v ∉ (K.arc 3).vertices := by
  intro h3
  obtain ⟨j,hj⟩ := K.different_arcs_meet_at_corner hi v (p.inArc v hv) h3
  have hjk := p.onlyCorner j (hj ▸ hv)
  have hj' := K.corner_on_arc 3 j (hj ▸ h3)
  have h30 : (3 : Fin 4) + 1 = 0 := by decide
  rw [hjk,h30] at hj'
  exact hj'.elim hk.1 hk.2

private theorem contradict_ear_distinct_legs
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {s t x : V} (p : G.ActualWalk s t)
    (hpN : p.vertices.Nodup) (hpP : ∀ e ∈ p.edges, e ∈ A ∧ ¬ G.negative e)
    (hpX : x ∈ p.vertices) (hxD : G.subgraphDegree A x = 2)
    (hpY : K.interior ∉ p.vertices)
    (hpF : ∀ v ∈ p.vertices, v ∈ K.perimeterVertices → v = s ∨ v = t)
    (i j : Fin 4) (hij : i < j) (hj : j < 3)
    (hs : K.ArcInterior i s) (ht : K.ArcInterior j t) : False := by
  have hI : i = 0 ∨ i = 1 := by omega
  have hJ : j = 1 ∨ j = 2 := by omega
  have hn : i ≠ j := ne_of_lt hij
  have hnI : i ≠ 3 := by omega
  have hnJ : j ≠ 3 := ne_of_lt hj
  obtain ⟨l⟩ := K.exists_left_leg hI hs
  obtain ⟨r⟩ := K.exists_right_leg hJ ht
  refine K.contradict_with_legs bad p hpN hpP hpX hxD hpY hpF
    (K.arcInterior_not_other_arc hnI hs) (K.arcInterior_not_other_arc hnJ ht)
    l.walk r.walk.reverse l.nodup (by simpa using r.nodup)
    l.positive (fun e he => r.positive e (by simpa using he)) ?_ ?_ ?_
  · intro v hv
    exact ⟨(K.perimeter_eq_vertices v).mpr ⟨i,l.inArc v hv⟩,
      K.leg_excludes_arc3 l hnI (by decide) hv⟩
  · intro v hv
    have hv' : v ∈ r.walk.vertices := by simpa using hv
    exact ⟨(K.perimeter_eq_vertices v).mpr ⟨j,r.inArc v hv'⟩,
      K.leg_excludes_arc3 r hnJ (by decide) hv'⟩
  · intro v hl hr
    have hr' : v ∈ r.walk.vertices := by simpa using hr
    obtain ⟨k,hk⟩ := K.different_arcs_meet_at_corner hn v (l.inArc v hl) (r.inArc v hr')
    exact (by decide : (1 : Fin 4) ≠ 2)
      ((l.onlyCorner k (hk ▸ hl)).symm.trans (r.onlyCorner k (hk ▸ hr')))

/-- When both ends lie on the same side, remove the segment between
them, then paste the ear into the two remaining pieces. -/
private theorem contradict_ear_same_leg
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {s t x : V} (p : G.ActualWalk s t) (hst : s ≠ t)
    (hpN : p.vertices.Nodup) (hpP : ∀ e ∈ p.edges, e ∈ A ∧ ¬ G.negative e)
    (hpX : x ∈ p.vertices) (hxD : G.subgraphDegree A x = 2)
    (hpY : K.interior ∉ p.vertices)
    (hpF : ∀ v ∈ p.vertices, v ∈ K.perimeterVertices → v = s ∨ v = t)
    (hs : K.ArcInterior 1 s) (ht : K.ArcInterior 1 t) : False := by
  have assemble {s' t' : V} (q : G.ActualWalk s' t')
      (hN : q.vertices.Nodup) (hP : ∀ e ∈ q.edges, e ∈ A ∧ ¬ G.negative e)
      (hX : x ∈ q.vertices) (hY : K.interior ∉ q.vertices)
      (hF : ∀ v ∈ q.vertices, v ∈ K.perimeterVertices → v = s' ∨ v = t')
      (l : G.ActualWalk (K.corner 1) s') (m : G.ActualWalk s' t')
      (r : G.ActualWalk t' (K.corner 2))
      (he : K.arc 1 = l.append (m.append r)) (hNe : s' ≠ t') : False := by
    have hFull : (l.append (m.append r)).vertices.Nodup := he ▸ K.arc_nodup 1
    have hMR := l.append_right_vertices_nodup _ hFull
    have hL := l.append_left_vertices_nodup _ hFull
    have hR := m.append_right_vertices_nodup r hMR
    have hvL (v : V) (hv : v ∈ l.vertices) : v ∈ (K.arc 1).vertices :=
      he.symm ▸ (Walk.mem_vertices_append _ _ _).mpr (.inl hv)
    have hvR (v : V) (hv : v ∈ r.vertices) : v ∈ (K.arc 1).vertices :=
      he.symm ▸ (Walk.mem_vertices_append _ _ _).mpr (.inr
        ((Walk.mem_vertices_append m r v).mpr (.inr hv)))
    have hsR : s' ∉ r.vertices := fun h => hNe
      (m.append_common_eq_of_nodup r hMR _ m.start_mem_vertices h)
    refine K.contradict_with_legs bad q hN hP hX hxD hY hF
      (fun h => K.arc1_disjoint_arc3 (hvL _ l.end_mem_vertices) h)
      (fun h => K.arc1_disjoint_arc3 (hvR _ r.start_mem_vertices) h)
      l r hL hR ?_ ?_ ?_ ?_ ?_
    · intro e hh
      have hsE : e ∈ (l.append (m.append r)).edges := by
        rw [Walk.edges_append,List.mem_append]
        exact Or.inl hh
      exact K.arc_positive 1 e ((congrArg (fun q : G.ActualWalk (K.corner 1) (K.corner 2) =>
        q.edges) he).symm ▸ hsE)
    · intro e hh
      have hsE : e ∈ (l.append (m.append r)).edges := by
        rw [Walk.edges_append,List.mem_append]
        exact Or.inr (by rw [Walk.edges_append,List.mem_append]; exact Or.inr hh)
      exact K.arc_positive 1 e ((congrArg (fun q : G.ActualWalk (K.corner 1) (K.corner 2) =>
        q.edges) he).symm ▸ hsE)
    · exact fun v h => ⟨(K.perimeter_eq_vertices _).mpr ⟨1,hvL v h⟩,
        K.arc1_disjoint_arc3 (hvL v h)⟩
    · exact fun v h => ⟨(K.perimeter_eq_vertices _).mpr ⟨1,hvR v h⟩,
        K.arc1_disjoint_arc3 (hvR v h)⟩
    · intro v hl hr
      have hv := l.append_common_eq_of_nodup _ hFull v hl
        ((Walk.mem_vertices_append m r v).mpr (.inr hr))
      exact hsR (hv ▸ hr)
  obtain ⟨l,r,he⟩ := (K.arc 1).exists_splitAt hs.1
  have htV : t ∈ (l.append r).vertices := he ▸ ht.1
  rcases (Walk.mem_vertices_append l r t).mp htV with hl|hr
  · obtain ⟨ll,m,he'⟩ := l.exists_splitAt hl
    have heQ : K.arc 1 = ll.append (m.append r) := by
      exact he.trans ((congrArg (fun q => q.append r) he').trans (append_assoc_aux ll m r))
    refine assemble p.reverse (by simpa using hpN)
      (fun e he => hpP e (by simpa using he)) (by simpa using hpX)
      (by simpa using hpY) (fun v hv hc => (hpF v (by simpa using hv) hc).symm)
      ll m r heQ hst.symm
  · obtain ⟨m,rr,he'⟩ := r.exists_splitAt hr
    exact assemble p hpN hpP hpX hpY hpF l m rr (he.trans (congrArg (fun q => l.append q) he')) hst

private theorem arc_pair_normalizes (i j : Fin 4) :
    ∃ r a b : Fin 4, ((a = 1 ∧ b = 1) ∨ (a < b ∧ b < 3)) ∧
      ((arcIndexRelabel r a = i ∧ arcIndexRelabel r b = j) ∨
       (arcIndexRelabel r a = j ∧ arcIndexRelabel r b = i)) :=
  by revert i j; decide

/-- Any positive ear with an additional degree-two vertex is forbidden. -/
theorem no_positive_degreeTwo_ear
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    {s t x : V} (p : G.ActualWalk s t) (hst : s ≠ t)
    (hpN : p.vertices.Nodup) (hpP : ∀ e ∈ p.edges, e ∈ A ∧ ¬ G.negative e)
    (hpX : x ∈ p.vertices) (hxD : G.subgraphDegree A x = 2)
    (hpY : K.interior ∉ p.vertices)
    (hpF : ∀ v ∈ p.vertices, v ∈ K.perimeterVertices → v = s ∨ v = t)
    {i j : Fin 4} (hs : K.ArcInterior i s) (ht : K.ArcInterior j t) : False := by
  obtain ⟨r,a,b,hOrd,hRel⟩ := arc_pair_normalizes i j
  let L := K.relabel r
  have apply_path {s' t' : V} (q : G.ActualWalk s' t')
      (hn : s' ≠ t') (hN : q.vertices.Nodup)
      (hP : ∀ e ∈ q.edges, e ∈ A ∧ ¬ G.negative e)
      (hX : x ∈ q.vertices) (hY : K.interior ∉ q.vertices)
      (hF : ∀ v ∈ q.vertices, v ∈ K.perimeterVertices → v = s' ∨ v = t')
      (ha : L.ArcInterior a s') (hb : L.ArcInterior b t') : False := by
    have hF' : ∀ v ∈ q.vertices, v ∈ L.perimeterVertices → v = s' ∨ v = t' := by
      simpa [L] using hF
    have hY' : L.interior ∉ q.vertices := by simpa [L] using hY
    rcases hOrd with ⟨rfl,rfl⟩|⟨hLt,hCut⟩
    · exact L.contradict_ear_same_leg bad q hn hN hP hX hxD hY' hF' ha hb
    · exact L.contradict_ear_distinct_legs bad q hN hP hX hxD hY' hF' a b hLt hCut ha hb
  rcases hRel with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact apply_path p hst hpN hpP hpX hpY hpF ((K.arcInterior_relabel_iff r a s).mpr (ha.symm ▸ hs))
      ((K.arcInterior_relabel_iff r b t).mpr (hb.symm ▸ ht))
  · refine apply_path p.reverse hst.symm (by simpa using hpN)
      (fun e he => hpP e (by simpa using he)) (by simpa using hpX)
      (by simpa using hpY) (fun v hv hc => (hpF v (by simpa using hv) hc).symm)
      ((K.arcInterior_relabel_iff r a t).mpr (ha.symm ▸ ht))
      ((K.arcInterior_relabel_iff r b s).mpr (hb.symm ▸ hs))


/-- Claim 10. After the perimeter fibres have been made trivial and
cubic, the middle vertex of the subdivided diagonal is the only
ambient degree-two vertex. -/
theorem degree_two_eq_interior
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (hPer : ∀ v ∈ K.perimeterVertices, G.subgraphDegree A v = 3)
    {x : V} (hxD : G.subgraphDegree A x = 2) : x = K.interior := by
  by_contra hxY
  have hx : x ∉ K.perimeterVertices := by
    intro hx
    have h := hPer x hx
    omega
  obtain ⟨s,t,p,hs,ht,hne,hN,hE,hX,hY,hF⟩ := K.exists_ear_through bad hx hxY hxD
  have hReach := G.actual_walk_reachable_of_mem p hE p.end_mem_vertices
  have hNoS (i : Fin 4) : s ≠ K.corner i := by
    intro h
    have hn := K.attachment_reach_corner_eq bad (h ▸ hReach.symm)
    exact hne (h.trans hn.symm)
  have hNoT (i : Fin 4) : t ≠ K.corner i := by
    intro h
    have hn := K.attachment_reach_corner_eq bad (h ▸ hReach)
    exact hne (hn.trans h.symm)
  obtain ⟨i,hsi⟩ := (K.perimeter_eq_vertices s).mp hs
  obtain ⟨j,htj⟩ := (K.perimeter_eq_vertices t).mp ht
  exact K.no_positive_degreeTwo_ear bad p hne hN
    (fun e he => K.attachment_edges_positive (hE e he)) hX hxD hY hF
    (i := i) (j := j) ⟨hsi,hNoS _,hNoS _⟩ ⟨htj,hNoT _,hNoT _⟩

end Flow8.SignedGraph.CrossedCore
