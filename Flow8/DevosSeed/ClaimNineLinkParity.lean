import Flow8.DevosSeed.ClaimNineCases

/-! Any two edges on one maximal subdivided edge have the same
coordinate in an even support of the ambient quotient. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

lemma sameCycleCoordinate_of_shared_degree_two {A : Finset E} {e f : E}
    (he : e ∈ A) (hf : f ∈ A) (b c : Bool) (hr : G.vertex e b = G.vertex f c)
    (hD : G.subgraphDegree A (G.vertex e b) = 2) : G.SameCycleCoordinate A e f := by
  intro D hDA hEven
  have sat (g : E) (hg : g ∈ D) (i : Bool) (hV : G.vertex g i = G.vertex e b) :
      G.subgraphDegree D (G.vertex e b) = G.subgraphDegree A (G.vertex e b) := by
    have hd := G.subgraphDegree_pos_of_endpoint hg i
    rw [hV] at hd
    have hLe := G.subgraphDegree_mono hDA (G.vertex e b)
    have hE := hEven (G.vertex e b)
    rw [Nat.even_iff] at hE
    omega
  exact ⟨fun h => G.endpoint_mem_of_same_subgraphDegree hDA hf c (hr ▸ sat e h b rfl),
    fun h => G.endpoint_mem_of_same_subgraphDegree hDA he b (sat f h c hr.symm)⟩

private theorem first_incidence_of_nontrivial_walk {u v : V} (p : G.ActualWalk u v)
    (hn : p.edges ≠ []) (hN : p.vertices.Nodup) : u ≠ v ∧ ∃ e ∈ p.edges, ∃ b, G.vertex e b = u := by
  cases p with
  | nil => exact (hn rfl).elim
  | cons e b t =>
    exact ⟨fun h => (List.nodup_cons.mp hN).1 (h.symm ▸ t.end_mem_vertices),
      e,List.mem_cons_self,b,rfl⟩

lemma path_sameCycleCoordinate_of_internal_degree_two {A : Finset E} {u v : V} (p : G.ActualWalk u v)
    (hV : p.vertices.Nodup) (hA : ∀ e ∈ p.edges, e ∈ A)
    (hD : ∀ x ∈ p.vertices, x ≠ u → x ≠ v → G.subgraphDegree A x = 2) :
    ∀ e ∈ p.edges, ∀ f ∈ p.edges, G.SameCycleCoordinate A e f := by
  induction p with
  | nil u => simp [Remaining.Data.Walk.edges]
  | @cons e b v t ih =>
    have hV' := List.nodup_cons.mp hV
    have hA' (f : E) (hf : f ∈ t.edges) : f ∈ A := hA _ (List.mem_cons_of_mem _ hf)
    have hD' (x : V) (hx : x ∈ t.vertices) (_ : x ≠ G.vertex e (!b)) (h : x ≠ v) :
        G.subgraphDegree A x = 2 :=
      hD _ (List.mem_cons_of_mem _ hx) (fun he => hV'.1 (he ▸ hx)) h
    have hSame (f : E) (hf : f ∈ t.edges) : G.SameCycleCoordinate A e f := by
      have ht : t.edges ≠ [] := by intro h; rw [h] at hf; exact List.not_mem_nil hf
      obtain ⟨hn₂,g,hg,c,h₀⟩ := G.first_incidence_of_nontrivial_walk t ht hV'.2
      have hn₁ : G.vertex e (!b) ≠ G.vertex e b := fun h => hV'.1 (h ▸ t.start_mem_vertices)
      have hDeg := hD _ (List.mem_cons_of_mem _ t.start_mem_vertices) hn₁ hn₂
      exact G.sameCycleCoordinate_trans
        (G.sameCycleCoordinate_of_shared_degree_two (hA _ List.mem_cons_self) (hA' _ hg)
          (!b) c h₀.symm hDeg) (ih hV'.2 hA' hD' _ hg _ hf)
    intro f hf g hg
    rcases List.mem_cons.mp hf with rfl | hf <;> rcases List.mem_cons.mp hg with rfl | hg
    · exact G.sameCycleCoordinate_refl A _
    · exact hSame _ hg
    · exact G.sameCycleCoordinate_symm (hSame _ hf)
    · exact ih hV'.2 hA' hD' _ hf _ hg

end Flow8.SignedGraph
