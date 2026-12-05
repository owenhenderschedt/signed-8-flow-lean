import Flow8.DevosSeed.LinkageCap
import Flow8.DevosSeed.LinkageWalkTransport

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- The two concrete boundary edges, oriented at their retained ends. -/
structure BoundaryPair (A : Finset E) (S : Finset V) where
  first : E
  second : E
  fst_mem : first ∈ A
  snd_mem : second ∈ A
  fst_end : Bool
  snd_end : Bool
  fst_in : G.vertex first fst_end ∈ S
  snd_in : G.vertex second snd_end ∈ S
  fst_out : G.vertex first (!fst_end) ∉ S
  snd_out : G.vertex second (!snd_end) ∉ S
  ne : first ≠ second
  boundary : G.boundaryOn A S = {first,second}

theorem exists_boundaryPair {A : Finset E} {S : Finset V}
    (h : (G.boundaryOn A S).card = 2) : Nonempty (G.BoundaryPair A S) := by
  classical
  obtain ⟨e,f,hef,hEq⟩ := Finset.card_eq_two.mp h
  have he : e ∈ G.boundaryOn A S := by simp [hEq]
  have hf : f ∈ G.boundaryOn A S := by simp [hEq]
  have get (e : E) (he : e ∈ G.boundaryOn A S) :
      e ∈ A ∧ ∃ b : Bool, G.vertex e b ∈ S ∧ G.vertex e (!b) ∉ S := by
    obtain ⟨ha,hd⟩ := G.mem_boundaryOn.mp he
    refine ⟨ha,?_⟩
    by_cases h₀ : G.vertex e false ∈ S
    · exact ⟨false,h₀,fun h₁ => hd (propext ⟨fun _ => h₁,fun _ => h₀⟩)⟩
    · have h₁ : G.vertex e true ∈ S := by
        by_contra hn
        exact hd (propext ⟨fun hh => (h₀ hh).elim,fun hh => (hn hh).elim⟩)
      exact ⟨true,h₁,h₀⟩
  obtain ⟨heA,b,hb,hb'⟩ := get _ he
  obtain ⟨hfA,c,hc,hc'⟩ := get _ hf
  exact ⟨⟨e,f,heA,hfA,b,c,hb,hc,hb',hc',hef,hEq⟩⟩

def BoundaryPair.flip {A : Finset E} {W S : Finset V}
    (d : G.BoundaryPair A S) (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W) :
    G.BoundaryPair A (W \ S) where
  first := d.first
  second := d.second
  fst_mem := d.fst_mem
  snd_mem := d.snd_mem
  fst_end := !d.fst_end
  snd_end := !d.snd_end
  fst_in := Finset.mem_sdiff.mpr ⟨hEnds _ d.fst_mem _,d.fst_out⟩
  snd_in := Finset.mem_sdiff.mpr ⟨hEnds _ d.snd_mem _,d.snd_out⟩
  fst_out := fun h => (Finset.mem_sdiff.mp h).2 (by simpa using d.fst_in)
  snd_out := fun h => (Finset.mem_sdiff.mp h).2 (by simpa using d.snd_in)
  ne := d.ne
  boundary := (G.boundaryOn_complement_on hEnds).trans d.boundary

/-- A cap edge has an incidence at its root exactly when the original
edge crosses the selected shore. -/
theorem capSupport_root_iff {A : Finset E} {S : Finset V} {e : E} :
    (e ∈ G.capSupport A S ∧ ∃ b, (G.capGraph S).vertex e b = none) ↔ e ∈ G.boundaryOn A S := by
  classical
  simp only [G.mem_capSupport,G.vertex_capGraph,capVertex_eq_none,G.mem_boundaryOn]
  constructor
  · rintro ⟨⟨he,hSide⟩,b,hb⟩
    refine ⟨he,?_⟩
    cases b
    · exact fun h => hb (h.symm ▸ hSide.resolve_left hb)
    · exact fun h => hb (h ▸ hSide.resolve_right hb)
  · rintro ⟨he,hd⟩
    by_cases hf : G.vertex e false ∈ S
    · exact ⟨⟨he,Or.inl hf⟩,true,fun ht => hd (propext ⟨fun _ => ht,fun _ => hf⟩)⟩
    · have ht : G.vertex e true ∈ S := by
        by_contra hn
        exact hd (propext ⟨fun h => (hf h).elim,fun h => (hn h).elim⟩)
      exact ⟨⟨he,Or.inr ht⟩,false,hf⟩

def BoundaryPair.cap_degreeTwoIncidence {A : Finset E} {S : Finset V}
    (d : G.BoundaryPair A S) :
    (G.capGraph S).DegreeTwoIncidence (G.capSupport A S) none where
  first := d.first
  second := d.second
  fst_mem := (G.capSupport_root_iff.mpr (d.boundary.symm ▸ Finset.mem_insert_self _ _)).1
  snd_mem := (G.capSupport_root_iff.mpr (d.boundary.symm ▸ by simp)).1
  fst_end := !d.fst_end
  snd_end := !d.snd_end
  fst_at := capVertex_eq_none.mpr d.fst_out
  snd_at := capVertex_eq_none.mpr d.snd_out
  ne := d.ne
  only := fun e he b hb => by
    have h := G.capSupport_root_iff.mp ⟨he,b,hb⟩
    simpa [d.boundary] using h

/-- Lift a walk consisting only of internal edges back from a cap to the
parent, preserving every edge and each original vertex visited. -/
theorem exists_uncap_walk {A : Finset E} {S : Finset V} {x y : V}
    (p : (G.capGraph S).ActualWalk (some x) (some y))
    (h : ∀ e ∈ p.edges, e ∈ G.edgesInside A S) :
    ∃ q : G.ActualWalk x y, q.edges = p.edges ∧
      ∀ v, some v ∈ p.vertices → v ∈ q.vertices := by
  let f : Option V → V := fun z => z.getD x
  obtain ⟨q,hE,hV⟩ := p.exists_transport f (ends' := G.vertex) (by
    intro e he b
    have hh := (G.mem_edgesInside.mp (h e he)).2
    change f (capVertex S (G.vertex e b)) = G.vertex e b
    have hm : G.vertex e b ∈ S := by cases b; exact hh.1; exact hh.2
    rw [capVertex_eq_some.mpr ⟨rfl,hm⟩]
    rfl)
  refine ⟨q,hE,?_⟩
  intro v hv
  have hh := List.mem_map_of_mem (f := f) hv
  rw [← hV] at hh
  exact hh

/-- A cap circuit through the cap's new vertex leaves a port-to-port path
on the original retained shore, through every other vertex of that
circuit. -/
theorem BoundaryPair.path_of_cap_circuit {A : Finset E} {S : Finset V}
    (d : G.BoundaryPair A S) (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    {C : Finset E} {X : Finset (Option V)} (hC : (G.capGraph S).CircuitOn C X)
    (hCS : C ⊆ G.capSupport A S) (hx : none ∈ X) :
    ∃ p : G.ActualWalk (G.vertex d.second d.snd_end) (G.vertex d.first d.fst_end),
      p.edges.Nodup ∧ (∀ e ∈ p.edges, e ∈ G.edgesInside A S) ∧
      (∀ v, some v ∈ X → v ∈ p.vertices) := by
  let H := G.capGraph S
  let F := G.capSupport A S
  let w := d.cap_degreeTwoIncidence G
  have hRoot : H.subgraphDegree F none = 2 := by
    rw [G.subgraphDegree_capGraph_none A S,d.boundary]
    simp [d.ne,Finset.card_insert_of_notMem]
  obtain ⟨p',_,hpE,hp,hpV⟩ := hC.exists_path_without_degree_two_vertex H hCS hx
    (G.capGraph_loopless S hLoop) hRoot w
  have hStart : H.vertex w.second (!w.snd_end) = some (G.vertex d.second d.snd_end) := by
    change capVertex S (G.vertex d.second (!(!d.snd_end))) = _
    rw [Bool.not_not,capVertex_eq_some]
    exact ⟨rfl,d.snd_in⟩
  have hEnd : H.vertex w.first (!w.fst_end) = some (G.vertex d.first d.fst_end) := by
    change capVertex S (G.vertex d.first (!(!d.fst_end))) = _
    rw [Bool.not_not,capVertex_eq_some]
    exact ⟨rfl,d.fst_in⟩
  let p := p'.cast hStart hEnd
  have hpIn (e : E) (he : e ∈ p.edges) : e ∈ G.edgesInside A S := by
    have he' : e ∈ p'.edges := by simpa [p] using he
    have hMem : e ∈ (C.erase d.first).erase d.second := hp ▸ List.mem_toFinset.mpr he'
    obtain ⟨hne2,hM⟩ := Finset.mem_erase.mp hMem
    obtain ⟨hne1,hM'⟩ := Finset.mem_erase.mp hM
    have heF := hCS hM'
    have hSS (b : Bool) : G.vertex e b ∈ S := by
      by_contra hn
      have hh := G.capSupport_root_iff.mp ⟨heF,b,capVertex_eq_none.mpr hn⟩
      simpa [d.boundary,hne1,hne2] using hh
    exact G.mem_edgesInside.mpr ⟨G.capSupport_subset A S heF,hSS false,hSS true⟩
  obtain ⟨q,hq,hV⟩ := G.exists_uncap_walk p hpIn
  refine ⟨q,by simpa [hq,p] using hpE,fun e he => hpIn e (hq ▸ he),?_⟩
  intro v hv
  apply hV
  have hVs : some v ∈ X.erase none := Finset.mem_erase.mpr ⟨by simp,hv⟩
  simpa [p] using List.mem_toFinset.mp (hpV.symm ▸ hVs)

/-- A circuit which never uses the cap vertex already lives entirely on
the retained shore. -/
theorem lift_cap_circuit_avoiding_root {A : Finset E} {S : Finset V}
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    {C : Finset E} {X : Finset (Option V)} (hC : (G.capGraph S).CircuitOn C X)
    (hCS : C ⊆ G.capSupport A S) (hx : none ∉ X) :
    ∃ B ⊆ A, ∃ Y, G.CircuitOn B Y ∧ ∀ v, some v ∈ X → v ∈ Y := by
  obtain ⟨u,p,hN,hpE,hp,hpV⟩ := hC.exists_closed_actual (G.capGraph S)
  have hu : u ∈ X := hpV ▸ List.mem_toFinset.mpr p.start_mem_vertices
  cases u with
  | none => exact (hx hu).elim
  | some u =>
    have hEdge (e : E) (he : e ∈ p.edges) : e ∈ G.edgesInside A S := by
      have he' : e ∈ C := hp ▸ List.mem_toFinset.mpr he
      have heS (b : Bool) : G.vertex e b ∈ S := by
        by_contra hn
        have hh : (G.capGraph S).vertex e b = none := capVertex_eq_none.mpr hn
        exact hx (hh ▸ hC.vertex_mem_of_incident (G.capGraph S) he' b)
      exact G.mem_edgesInside.mpr ⟨G.capSupport_subset A S (hCS he'),heS false,heS true⟩
    obtain ⟨q,hq,hV⟩ := G.exists_uncap_walk p hEdge
    have hqA : ∀ e ∈ q.edges, e ∈ A := fun e he => (G.mem_edgesInside.mp (hEdge e (hq ▸ he))).1
    refine ⟨q.edges.toFinset,fun e he => hqA e (List.mem_toFinset.mp he),q.vertices.toFinset,
      G.circuitOn_of_nonempty_closed_trail_subcubic q (hq.symm ▸ hN) (hq.symm ▸ hpE) hqA hDeg,
      ?_⟩
    intro v hv
    exact List.mem_toFinset.mpr (hV v (List.mem_toFinset.mp (hpV.symm ▸ hv)))

end Flow8.SignedGraph
