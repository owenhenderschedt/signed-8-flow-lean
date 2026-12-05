import Flow8.DevosSeed.CircularFrame
import Flow8.DevosSeed.ClaimNineLinkParity

/-! Concrete cycle splicing between two pairs of alternating positions. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval
open Flow8.SignedGraph
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable (G : SignedGraph V E)

/-- A perimeter together with its concrete edge and vertex indexing. -/
structure CircularFrame where
  n : ℕ
  count : 0 < n
  v : Fin n → V
  e : Fin n → E
  inj_v : Function.Injective v
  inj_e : Function.Injective e
  step : ∀ i, ∃ b : Bool, G.vertex (e i) b = v i ∧ G.vertex (e i) (!b) = v (next i)

namespace CircularFrame

variable {G} (C : CircularFrame G)

noncomputable def edgeSupport : Finset E := Finset.univ.image C.e
noncomputable def vertexSupport : Finset V := Finset.univ.image C.v

theorem circuit : G.CircuitOn C.edgeSupport C.vertexSupport :=
  circuitOn_of_circular_indices G C.v C.e C.inj_v C.inj_e C.step C.count

theorem edge_mem (i : Fin C.n) : C.e i ∈ C.edgeSupport := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
theorem vertex_mem (i : Fin C.n) : C.v i ∈ C.vertexSupport := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- Replace the short arcs between paired adjacent starts and ends by the
crossed links. The other two arcs survive in their entirety. -/
theorem splice_crossed_links {A : Finset E} {a b c d : Fin C.n}
    (_hab : a < b) (hbc : b < c) (hcd : c < d) (hda : a < d)
    (p : G.ActualWalk (C.v a) (C.v c)) (q : G.ActualWalk (C.v b) (C.v d))
    (hp : p.edges.Nodup) (hq : q.edges.Nodup)
    (hC : C.edgeSupport ⊆ A) (hpA : ∀ e ∈ p.edges, e ∈ A) (hqA : ∀ e ∈ q.edges, e ∈ A)
    (hpC : ∀ e ∈ p.edges, e ∉ C.edgeSupport) (hqC : ∀ e ∈ q.edges, e ∉ C.edgeSupport)
    (hpq : List.Disjoint p.edges q.edges)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3) :
    ∃ (E' : Finset E) (X : Finset V), E' ⊆ A ∧ G.CircuitOn E' X ∧
      (∀ e, e ∈ E' ↔ e ∈ p.edges ∨ e ∈ q.edges ∨
        (∃ i, (ArcEdgeIndex b c i ∨ ArcEdgeIndex d a i) ∧ C.e i = e)) ∧
      (∀ v, v ∈ X ↔ v ∈ p.vertices ∨ v ∈ q.vertices ∨
        (∃ i, (ArcVertexIndex b c i ∨ ArcVertexIndex d a i) ∧ C.v i = v)) := by
  classical
  obtain ⟨s,_,hs,hsE,hsV⟩ := exists_circular_simple_arc G C.v C.e C.inj_v C.inj_e C.step b c
  obtain ⟨t,_,ht,htE,htV⟩ := exists_circular_simple_arc G C.v C.e C.inj_v C.inj_e C.step d a
  let r := s.reverse
  let w := p.append (r.append (q.append t))
  have hsC (e : E) (he : e ∈ s.edges) : e ∈ C.edgeSupport := by
    obtain ⟨i,_,rfl⟩ := (hsE _).mp he
    exact C.edge_mem i
  have htC (e : E) (he : e ∈ t.edges) : e ∈ C.edgeSupport := by
    obtain ⟨i,_,rfl⟩ := (htE _).mp he
    exact C.edge_mem i
  have hst : List.Disjoint s.edges t.edges := by
    intro e he hf
    obtain ⟨i,hi,hiE⟩ := (hsE _).mp he
    obtain ⟨j,hj,hjE⟩ := (htE _).mp hf
    have heq := C.inj_e (hiE.trans hjE.symm)
    subst j
    have h₁ : b.val ≤ c.val := hbc.le
    have h₂ : ¬ d.val ≤ a.val := not_le.mpr hda
    simp only [ArcEdgeIndex,if_pos h₁,if_neg h₂] at hi hj
    have h₃ : a.val < b.val := _hab
    have h₄ : c.val < d.val := hcd
    omega
  have hE (e : E) : e ∈ w.edges ↔ e ∈ p.edges ∨ e ∈ q.edges ∨ e ∈ s.edges ∨ e ∈ t.edges := by
    simp only [w,r,edges_append,edges_reverse,List.mem_append,List.mem_reverse]
    tauto
  have hW (e : E) (he : e ∈ w.edges) : e ∈ A := by
    rcases (hE e).mp he with h | h | h | h
    · exact hpA e h
    · exact hqA e h
    · exact hC (hsC _ h)
    · exact hC (htC _ h)
  have hTrail : w.edges.Nodup := by
    have hr : r.edges.Nodup := by simpa [r] using hs
    simp only [w,edges_append,List.nodup_append', hp,hq,hr,ht,true_and]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro e he hf
      exact hqC e he (htC _ hf)
    · intro e he hf
      have he' : e ∈ s.edges := by simpa [r] using he
      rcases List.mem_append.mp hf with h | h
      · exact hqC e h (hsC _ he')
      · exact hst he' h
    · intro e he hf
      rcases List.mem_append.mp hf with h | h
      · exact hpC e he (hsC _ (by simpa [r] using h))
      · rcases List.mem_append.mp h with h | h
        · exact hpq he h
        · exact hpC e he (htC _ h)
  have hNon : w.edges ≠ [] := by
    have hp' := p.edges_ne_nil_of_endpoints_ne (fun h => (ne_of_lt (_hab.trans hbc)) (C.inj_v h))
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil p.edges hp'
    intro h
    have hw := (hE e).mpr (Or.inl he)
    rw [h] at hw
    exact List.not_mem_nil hw
  have hCir := G.circuitOn_of_nonempty_closed_trail_subcubic w hNon hTrail hW hMax
  refine ⟨w.edges.toFinset,w.vertices.toFinset,fun e he => hW e (List.mem_toFinset.mp he),hCir,?_,?_⟩
  · intro e
    rw [List.mem_toFinset,hE,hsE,htE]
    simp only [exists_or,or_and_right]
  · intro v
    simp only [List.mem_toFinset,w,r,mem_vertices_append_iff,vertices_reverse,List.mem_reverse,hsV,htV]
    rw [or_left_comm (a := (∃ j, ArcVertexIndex b c j ∧ C.v j = v)) (b := v ∈ q.vertices)]
    simp only [exists_or,or_and_right]

end CircularFrame

end Flow8.DevosSeed.LinkageObstruction
