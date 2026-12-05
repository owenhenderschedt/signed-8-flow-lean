import Flow8.DevosSeed.CircularCrossings
import Flow8.DevosSeed.ClaimNineOutsideTheta
import Flow8.DevosSeed.LLZRotate

/-! Precise signed output of the post-LLZ contraction. Positive rim and
subdivided negative links keep their concrete quotient-edge IDs. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

structure SignedRim (A : Finset E) (k : ℕ) where
  rim : CircularFrame G
  pos : Fin k × Bool → Fin rim.n
  pos_inj : Function.Injective pos
  alternate : Alternating pos
  rim_in : rim.edgeSupport ⊆ A
  rim_positive : ∀ e ∈ rim.edgeSupport, ¬ G.negative e
  link : ∀ i : Fin k, G.ActualWalk (rim.v (pos (i,false))) (rim.v (pos (i,true)))
  link_simple : ∀ i, (link i).vertices.Nodup
  link_in : ∀ i e, e ∈ (link i).edges → e ∈ A
  link_off_rim : ∀ i e, e ∈ (link i).edges → e ∉ rim.edgeSupport
  link_disjoint : ∀ i j, i ≠ j → List.Disjoint (link i).edges (link j).edges
  link_interior_off_rim : ∀ i v, v ∈ (link i).vertices →
    v ≠ rim.v (pos (i,false)) → v ≠ rim.v (pos (i,true)) → v ∉ rim.vertexSupport
  link_interior_disjoint : ∀ i j, i ≠ j → ∀ v ∈ (link i).vertices, v ∉ (link j).vertices
  link_interior_degree : ∀ i v, v ∈ (link i).vertices →
    v ≠ rim.v (pos (i,false)) → v ≠ rim.v (pos (i,true)) → G.subgraphDegree A v = 2
  link_negative : ∀ i, ∃ e ∈ (link i).edges, G.negative e ∧
    ∀ f ∈ (link i).edges, G.negative f → f = e
  negative_covered : ∀ e ∈ A, G.negative e → ∃ i, e ∈ (link i).edges

namespace SignedRim

variable {G} {A : Finset E} {k : ℕ} (S : SignedRim G A k)

abbrev terminal (i : Fin k × Bool) : V := S.rim.v (S.pos i)

theorem terminal_inj : Function.Injective S.terminal := S.rim.inj_v.comp S.pos_inj

theorem terminal_ne (i : Fin k) : S.terminal (i,false) ≠ S.terminal (i,true) :=
  fun h => Bool.false_ne_true (congrArg Prod.snd (S.terminal_inj h))

noncomputable def interior (i : Fin k) : Finset V :=
  ((S.link i).vertices.toFinset.erase (S.terminal (i,false))).erase (S.terminal (i,true))

@[simp] theorem mem_interior (i : Fin k) (v : V) : v ∈ S.interior i ↔
    v ∈ (S.link i).vertices ∧ v ≠ S.terminal (i,false) ∧ v ≠ S.terminal (i,true) := by
  simp only [interior,Finset.mem_erase,List.mem_toFinset]
  tauto

noncomputable def subdivisionCount (i : Fin k) : ℕ := (S.interior i).card

theorem interior_disjoint {i j : Fin k} (h : i ≠ j) : Disjoint (S.interior i) (S.interior j) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact S.link_interior_disjoint i j h v ((S.mem_interior _ _).mp hv).1 ((S.mem_interior _ _).mp hw).1

theorem link_edge_nodup (i : Fin k) : (S.link i).edges.Nodup :=
  (S.link i).edges_nodup_of_vertices_nodup (S.link_simple i)

lemma link_nontrivial (i : Fin k) : (S.link i).edges ≠ [] :=
  (S.link i).edges_ne_nil_of_endpoints_ne (S.terminal_ne i)

/-- Cutting off a displayed terminal on each subdivided link suffices
for eliminating all negative edges from any even support. -/
theorem hits_negative_coordinates {X : Finset V} (hX : ∀ i, ∃ b, S.terminal (i,b) ∈ X) :
    ∀ e ∈ A, G.negative e → ∃ f ∈ A, ∃ b,
      G.SameCycleCoordinate A e f ∧ G.vertex f b ∈ X := by
  intro e he hNeg
  obtain ⟨i,hi⟩ := S.negative_covered e he hNeg
  obtain ⟨b,hb⟩ := hX i
  have hB : S.terminal (i,b) ∈ (S.link i).vertices := by
    cases b
    · exact (S.link i).start_mem_vertices
    · exact (S.link i).end_mem_vertices
  obtain ⟨f,hf,c,hc⟩ := (S.link i).exists_incidence_of_mem_vertices_of_ne_nil (S.link_nontrivial i) hB
  exact ⟨f,S.link_in i f hf,c,
    G.path_sameCycleCoordinate_of_internal_degree_two (S.link i) (S.link_simple i) (S.link_in i)
      (S.link_interior_degree i) e hi f hf,hc.symm ▸ hb⟩

lemma vertex_cases_of_unsubdivided {i : Fin k} (hi : S.subdivisionCount i = 0) {v : V}
    (hv : v ∈ (S.link i).vertices) : v = S.terminal (i,false) ∨ v = S.terminal (i,true) := by
  classical
  by_contra! hn
  have hm := (S.mem_interior i v).mpr ⟨hv,hn.1,hn.2⟩
  have hp := Finset.card_pos.mpr ⟨v,hm⟩
  change (S.interior i).card = 0 at hi
  omega

/-- The unsubdivided link's unique negative edge meets exactly its two
specified terminal vertices. -/
theorem exists_negative_edge_of_unsubdivided {i : Fin k} (hi : S.subdivisionCount i = 0)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) :
    ∃ e ∈ A, G.negative e ∧ ∀ b, ∃ c, G.vertex e b = S.terminal (i,c) := by
  obtain ⟨e,he,hEN,_⟩ := S.link_negative i
  refine ⟨e,S.link_in i e he,hEN,?_⟩
  intro b
  rcases S.vertex_cases_of_unsubdivided hi ((S.link i).end_mem_vertices_of_edge he b) with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

end SignedRim

end Flow8.DevosSeed.LinkageObstruction
