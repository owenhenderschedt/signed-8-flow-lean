import Flow8.DevosSeed.ClaimFiveArcs
import Flow8.DevosSeed.StructureLinks

/-! Closed concrete trails in a subcubic support and the sign of an
arc-substitution. This supplies the actual removable circuit in Claim 5. -/

namespace Flow8.Remaining.Data.Walk

variable {V E : Type*} {ends : E → Bool → V}

theorem mem_vertices_append_iff {u v w x : V} (p : Walk ends u v) (q : Walk ends v w) :
    x ∈ (p.append q).vertices ↔ x ∈ p.vertices ∨ x ∈ q.vertices := by
  induction p with
  | nil u =>
    simp only [append, vertices, List.mem_singleton]
    exact ⟨Or.inr, fun h => h.elim (fun h => h.symm ▸ q.start_mem_vertices) id⟩
  | cons e b t ih =>
    simp only [append, vertices, List.mem_cons, ih, or_assoc]

theorem edges_ne_nil_of_endpoints_ne {u v : V} (p : Walk ends u v) (hne : u ≠ v) :
    p.edges ≠ [] := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons => simp [edges]

theorem vertices_eq_singleton_of_edges_eq_nil {u v : V} (p : Walk ends u v)
    (he : p.edges = []) : p.vertices = [u] := by
  cases p with
  | nil => rfl
  | cons => simp [edges] at he

theorem exists_incidence_of_mem_vertices_of_ne_nil {u v : V} (p : Walk ends u v)
    (hE : p.edges ≠ []) {z : V} (hz : z ∈ p.vertices) :
    ∃ e ∈ p.edges, ∃ b, ends e b = z := by
  induction p with
  | nil => exact (hE rfl).elim
  | @cons e b w t ih =>
    rcases List.mem_cons.mp hz with rfl | ht
    · exact ⟨e,List.mem_cons_self,b,rfl⟩
    · by_cases htE : t.edges = []
      · rw [t.vertices_eq_singleton_of_edges_eq_nil htE] at ht
        exact ⟨e,List.mem_cons_self,!b,(List.mem_singleton.mp ht).symm⟩
      · obtain ⟨f,hf,j,hj⟩ := ih htE ht
        exact ⟨f,List.mem_cons_of_mem _ hf,j,hj⟩

end Flow8.Remaining.Data.Walk

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem circuitOn_of_nonempty_closed_trail_subcubic
    {A : Finset E} {u : V} (p : G.ActualWalk u u)
    (hNe : p.edges ≠ []) (hTrail : p.edges.Nodup) (hA : ∀ e ∈ p.edges, e ∈ A)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3) :
    G.CircuitOn p.edges.toFinset p.vertices.toFinset := by
  classical
  let C := p.edges.toFinset
  let X := p.vertices.toFinset
  have hu : u ∈ X := List.mem_toFinset.mpr p.start_mem_vertices
  have hC : ∀ e ∈ p.edges, e ∈ C := fun e he => List.mem_toFinset.mpr he
  have hX : ∀ v ∈ p.vertices, v ∈ X := fun v hv => List.mem_toFinset.mpr hv
  refine ⟨⟨u,hu⟩,?_,?_,?_⟩
  · intro e he
    have he' := List.mem_toFinset.mp he
    exact G.mem_edgesInside.mpr ⟨he, hX _ (p.end_mem_vertices_of_edge he' false),
      hX _ (p.end_mem_vertices_of_edge he' true)⟩
  · letI : Nonempty (↑X : Set V) := ⟨⟨u,hu⟩⟩
    have hr (x : (↑X : Set V)) :
        ((G.underlyingOn (↑C : Set E)).induce (↑X : Set V)).Reachable ⟨u,hu⟩ x :=
      G.actual_walk_reachable_inside p C X hC hX _ (List.mem_toFinset.mp x.property)
    exact ⟨fun x y => (hr x).symm.trans (hr y)⟩
  · intro v hv
    change G.subgraphDegree C v = 2
    have h := G.subgraphDegree_actualTrail_mod_two p hTrail v
    have hEven : G.subgraphDegree C v % 2 = 0 := by
      by_cases he : u = v <;> simpa [C,he] using h
    obtain ⟨e,he,b,hEq⟩ := p.exists_incidence_of_mem_vertices_of_ne_nil hNe (List.mem_toFinset.mp hv)
    have hL := G.subgraphDegree_pos_of_endpoint (hC e he) b
    rw [hEq] at hL
    change 0 < G.subgraphDegree C v at hL
    have hH := (G.subgraphDegree_mono (fun e he => hA e (List.mem_toFinset.mp he)) v).trans (hDeg v)
    change G.subgraphDegree C v ≤ 3 at hH
    omega

end Flow8.SignedGraph
