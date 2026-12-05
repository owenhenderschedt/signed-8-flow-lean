import Flow8.DevosSeed.SignedRim
import Flow8.DevosSeed.IndexedCircuit

/-! Recover the concrete edges and orientations of the zero- and
one-subdivision links. -/
namespace Flow8.DevosSeed.LinkageObstruction.SignedRim

open Flow8.Remaining.Data

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Flow8.SignedGraph V E} {A : Finset E} {k : ℕ} (S : SignedRim G A k)

theorem vertices_length_eq_count_add_two (i : Fin k) :
    (S.link i).vertices.length = S.subdivisionCount i + 2 := by
  classical
  have hu : S.terminal (i,false) ∈ (S.link i).vertices := (S.link i).start_mem_vertices
  have hv : S.terminal (i,true) ∈ (S.link i).vertices := (S.link i).end_mem_vertices
  have hEq : (S.link i).vertices.toFinset =
      insert (S.terminal (i,false)) (insert (S.terminal (i,true)) (S.interior i)) := by
    ext w
    simp only [Finset.mem_insert,List.mem_toFinset,S.mem_interior]
    constructor
    · intro h
      by_cases h0 : w = S.terminal (i,false)
      · exact Or.inl h0
      by_cases h1 : w = S.terminal (i,true)
      · exact Or.inr (Or.inl h1)
      exact Or.inr (Or.inr ⟨h,h0,h1⟩)
    · rintro (rfl|rfl|h)
      · exact hu
      · exact hv
      · exact h.1
  have hNot₀ : S.terminal (i,false) ∉ insert (S.terminal (i,true)) (S.interior i) := by
    simp [S.terminal_ne i]
  have hNot₁ : S.terminal (i,true) ∉ S.interior i := by simp
  have hCard := congrArg Finset.card hEq
  rw [List.toFinset_card_of_nodup (S.link_simple i),
    Finset.card_insert_of_notMem hNot₀,Finset.card_insert_of_notMem hNot₁] at hCard
  exact hCard

private theorem walk_of_edge_length_one {u v : V} (p : G.ActualWalk u v)
    (h : p.edges.length = 1) :
    ∃ e b, p.edges = [e] ∧ G.vertex e b = u ∧ G.vertex e (!b) = v := by
  have h0 : 0 < p.edges.length := by omega
  obtain ⟨b,hb₀,hb₁⟩ := p.exists_getElem_edge_orientation 0 h0
  have hLast : p.vertices[1]'(by rw [p.length_vertices_eq_length_edges_succ,h]; decide) = v := by
    simpa only [h] using p.vertices_getElem_length_edges
  exact ⟨p.edges[0]'h0,b,List.eq_cons_of_length_one h,
    hb₀.trans p.vertices_getElem_zero,hb₁.trans hLast⟩

private theorem walk_of_edge_length_two {u v : V} (p : G.ActualWalk u v)
    (h : p.edges.length = 2) :
    ∃ w, p.vertices = [u,w,v] := by
  have hLen : p.vertices.length = 3 := by rw [p.length_vertices_eq_length_edges_succ,h]
  have hLast : p.vertices[2]'(by rw [hLen]; decide) = v := by
    simpa only [h] using p.vertices_getElem_length_edges
  refine ⟨p.vertices[1]'(by rw [hLen]; decide),?_⟩
  calc
    _ = [p.vertices[0]'(by rw [hLen];decide),p.vertices[1]'(by rw [hLen];decide),
          p.vertices[2]'(by rw [hLen];decide)] := List.eq_getElem_of_length_eq_three _ hLen
    _ = _ := by rw [p.vertices_getElem_zero,hLast]

theorem unsubdivided_data {i : Fin k} (hi : S.subdivisionCount i = 0) :
    ∃ e b, (S.link i).edges = [e] ∧ e ∈ A ∧ G.negative e ∧
      G.vertex e b = S.terminal (i,false) ∧ G.vertex e (!b) = S.terminal (i,true) := by
  have hV := S.vertices_length_eq_count_add_two i
  rw [(S.link i).length_vertices_eq_length_edges_succ,hi] at hV
  obtain ⟨e,b,he,h₀,h₁⟩ := walk_of_edge_length_one (S.link i) (Nat.succ.inj hV)
  have hE : e ∈ (S.link i).edges := by rw [he]; exact List.mem_singleton_self _
  obtain ⟨f,hf,hn,_⟩ := S.link_negative i
  have heq : f = e := by simpa only [he,List.mem_singleton] using hf
  exact ⟨e,b,he,S.link_in i e hE,heq ▸ hn,h₀,h₁⟩

/-- The one-subdivision link contains its single interior vertex in
the literal list of three vertices, not merely as an unoriented set. -/
theorem one_subdivided_data {i : Fin k} (hi : S.subdivisionCount i = 1) :
    ∃ y, (S.link i).vertices = [S.terminal (i,false),y,S.terminal (i,true)] ∧
      y ∉ S.rim.vertexSupport ∧ G.subgraphDegree A y = 2 := by
  have hV := S.vertices_length_eq_count_add_two i
  rw [(S.link i).length_vertices_eq_length_edges_succ,hi] at hV
  obtain ⟨y,hy⟩ := walk_of_edge_length_two (S.link i) (Nat.succ.inj hV)
  have hY : y ∈ (S.link i).vertices := by simp [hy]
  have hN := S.link_simple i
  rw [hy] at hN
  have hy0 : y ≠ S.terminal (i,false) := by
    intro h
    apply (List.nodup_cons.mp hN).1
    exact h ▸ List.mem_cons_self
  have hy1 : y ≠ S.terminal (i,true) := by
    intro h
    apply (List.nodup_cons.mp (List.nodup_cons.mp hN).2).1
    exact h ▸ List.mem_singleton_self _
  exact ⟨y,hy,S.link_interior_off_rim i y hY hy0 hy1,S.link_interior_degree i y hY hy0 hy1⟩

def orientLink (i : Fin k) (b : Bool) :
    G.ActualWalk (S.terminal (i,b)) (S.terminal (i,!b)) := by
  cases b
  · exact S.link i
  · exact (S.link i).reverse

theorem orientLink_edges (i : Fin k) (b : Bool) (e : E) :
    e ∈ (S.orientLink i b).edges ↔ e ∈ (S.link i).edges := by
  cases b
  · rfl
  · change e ∈ (S.link i).reverse.edges ↔ _
    rw [Walk.edges_reverse,List.mem_reverse]

theorem orientLink_vertices_of_one_subdivision {i : Fin k} (b : Bool) {y : V}
    (hy : (S.link i).vertices = [S.terminal (i,false),y,S.terminal (i,true)]) :
    (S.orientLink i b).vertices = [S.terminal (i,b),y,S.terminal (i,!b)] := by
  cases b
  · exact hy
  · change (S.link i).reverse.vertices = [S.terminal (i,true),y,S.terminal (i,false)]
    rw [Walk.vertices_reverse,hy]
    rfl

end Flow8.DevosSeed.LinkageObstruction.SignedRim
