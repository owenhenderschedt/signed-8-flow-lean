import Flow8.DevosSeed.LinkageK23Base

namespace Flow8.Remaining.Data.Walk

variable {V W E : Type*} {ends : E → Bool → V} {ends' : E → Bool → W}

/-- Relabel the vertices of a concrete walk without relabeling any of its
actual edge IDs. Only the edges used by the walk need to be respected. -/
theorem exists_transport {u v : V} (p : Walk ends u v) (f : V → W)
    (h : ∀ e ∈ p.edges, ∀ b, f (ends e b) = ends' e b) :
    ∃ q : Walk ends' (f u) (f v), q.edges = p.edges ∧ q.vertices = p.vertices.map f := by
  induction p with
  | nil u => exact ⟨.nil _,rfl,rfl⟩
  | @cons e b w r ih =>
    obtain ⟨q,hE,hV⟩ := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have he (j : Bool) := h e List.mem_cons_self j
    let q' := ((Walk.cons e b (q.cast (he (!b)) rfl)).cast (he b).symm rfl)
    refine ⟨q',?_,?_⟩
    · simp only [q',edges_cast,edges,hE]
    · simp only [q',vertices_cast,vertices,hV,List.map_cons,he]

/-- Expose the first edge without dependent elimination on named edge
endpoints. -/
theorem exists_first_step {u v : V} (p : Walk ends u v) (hn : p.edges ≠ []) :
    ∃ (e : E) (b : Bool) (q : Walk ends (ends e (!b)) v),
      ends e b = u ∧ p.edges = e :: q.edges ∧ p.vertices = u :: q.vertices := by
  cases p with
  | nil => exact (hn rfl).elim
  | cons e b q => exact ⟨e,b,q,rfl,rfl,rfl⟩

end Flow8.Remaining.Data.Walk

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Write a selected circuit as a nonempty closed actual trail. -/
theorem CircuitOn.exists_closed_actual {C : Finset E} {X : Finset V} (hC : G.CircuitOn C X) :
    ∃ u, ∃ p : G.ActualWalk u u, p.edges ≠ [] ∧ p.edges.Nodup ∧
      p.edges.toFinset = C ∧ p.vertices.toFinset = X := by
  classical
  obtain ⟨v,hv⟩ := hC.nonempty
  obtain ⟨e,he,_,_⟩ := hC.incident_at G hv
  obtain ⟨q,_,hqE,hq,hqV⟩ := hC.exists_open_path_any G he true
  let p : G.ActualWalk (G.vertex e false) (G.vertex e false) :=
    Remaining.Data.Walk.cons e false q
  have hNo : e ∉ q.edges := fun h => (Finset.notMem_erase e C) (hq ▸ List.mem_toFinset.mpr h)
  refine ⟨_,p,by simp [p,Remaining.Data.Walk.edges],?_,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨hNo,hqE⟩
  · change (e :: q.edges).toFinset = C
    rw [List.toFinset_cons,hq,Finset.insert_erase he]
  · have hEnd : G.vertex e false ∈ q.vertices.toFinset := List.mem_toFinset.mpr q.end_mem_vertices
    change (G.vertex e false :: q.vertices).toFinset = X
    rw [List.toFinset_cons,Finset.insert_eq_of_mem hEnd,hqV]

/-- Remove the two edges through a degree-two vertex of a circuit, and
keep the concrete simple path from one free end to the other. -/
theorem CircuitOn.exists_path_without_degree_two_vertex
    {A C : Finset E} {X : Finset V} {v : V}
    (hC : G.CircuitOn C X) (hCA : C ⊆ A) (hv : v ∈ X)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (h₂ : G.subgraphDegree A v = 2) (d : G.DegreeTwoIncidence A v) :
    ∃ p : G.ActualWalk (G.vertex d.second (!d.snd_end)) (G.vertex d.first (!d.fst_end)),
      p.vertices.Nodup ∧ p.edges.Nodup ∧ p.edges.toFinset = (C.erase d.first).erase d.second ∧
        p.vertices.toFinset = X.erase v := by
  classical
  have he : d.first ∈ C := hC.mem_edge_at_degree_two G hCA d.fst_mem d.fst_end
    (d.fst_at.symm ▸ hv) (d.fst_at.symm ▸ h₂)
  have hf : d.second ∈ C := hC.mem_edge_at_degree_two G hCA d.snd_mem d.snd_end
    (d.snd_at.symm ▸ hv) (d.snd_at.symm ▸ h₂)
  obtain ⟨q,hqV,hqE,hq,hqVS⟩ := hC.exists_open_path_any G he d.fst_end
  have hfq : d.second ∈ q.edges := List.mem_toFinset.mp
    (hq.symm ▸ Finset.mem_erase.mpr ⟨d.ne.symm,hf⟩)
  have hn : q.edges ≠ [] := fun h => by simp [h] at hfq
  obtain ⟨e,b,p,hb,hSplit,hSplitV⟩ := q.exists_first_step hn
  have heq : e ∈ q.edges := hSplit.symm ▸ List.mem_cons_self
  have heC : e ∈ C.erase d.first := hq ▸ List.mem_toFinset.mpr heq
  have hAt : G.vertex e b = v := hb.trans d.fst_at
  have hID : e = d.second := (d.only e (hCA (Finset.mem_of_mem_erase heC)) b hAt).resolve_left
    (Finset.ne_of_mem_erase heC)
  subst e
  have hBit : b = d.snd_end := by
    by_contra hh
    have hBad : G.vertex d.second b = G.vertex d.second (!b) :=
      (hAt.trans d.snd_at.symm).trans
        (congrArg (G.vertex d.second) (Bool.eq_not_of_ne (Ne.symm hh)))
    exact hLoop d.second d.snd_mem (by cases b; exact hBad; exact hBad.symm)
  subst b
  rw [hSplitV,d.fst_at] at hqV hqVS
  have hpV := (List.nodup_cons.mp hqV).2
  have hNoV : v ∉ p.vertices := (List.nodup_cons.mp hqV).1
  have hAll : (d.second :: p.edges).Nodup := hSplit ▸ hqE
  have hNo := (List.nodup_cons.mp hAll).1
  have hEq : insert d.second p.edges.toFinset = C.erase d.first := by
    rw [hSplit,List.toFinset_cons] at hq
    exact hq
  refine ⟨p,hpV,(List.nodup_cons.mp hAll).2,?_,?_⟩
  · rw [← hEq,Finset.erase_insert (by simpa using hNo)]
  · rw [← hqVS,List.toFinset_cons,Finset.erase_insert (by simpa using hNoV)]

end Flow8.SignedGraph
