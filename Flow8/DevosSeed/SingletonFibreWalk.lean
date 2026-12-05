import Flow8.DevosSeed.SeriesComponents

/-! Exact inverse transport of concrete walks when their quotient
vertices come from singleton fibres. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

noncomputable def fibreRepresentative (B : Finset E) (c : G.supportComponent B) : V :=
  Classical.choose (G.supportFibre_nonempty B c)

theorem fibreRepresentative_mem (B : Finset E) (c : G.supportComponent B) :
    G.fibreRepresentative B c ∈ G.supportFibre B c :=
  Classical.choose_spec (G.supportFibre_nonempty B c)

@[simp] theorem componentOf_fibreRepresentative (B : Finset E) (c : G.supportComponent B) :
    G.supportComponentOf B (G.fibreRepresentative B c) = c :=
  G.mem_supportFibre.mp (G.fibreRepresentative_mem B c)

theorem fibreRepresentative_injective (B : Finset E) : Function.Injective (G.fibreRepresentative B) := by
  intro c d h
  simpa only [G.componentOf_fibreRepresentative] using congrArg (G.supportComponentOf B) h

theorem eq_fibreRepresentative_of_singleton {B : Finset E} {c : G.supportComponent B}
    {v : V} (hv : G.supportComponentOf B v = c)
    (hC : ∃ w, G.supportFibre B c = {w}) : v = G.fibreRepresentative B c := by
  obtain ⟨w,h⟩ := hC
  have hv' := G.mem_supportFibre.mpr hv
  have hR := G.fibreRepresentative_mem B c
  rw [h,Finset.mem_singleton] at hv' hR
  exact hv'.trans hR.symm

theorem quotient_end_eq_fibreRepresentative {B F : Finset E} (e : ↥F) (b : Bool)
    (h : ∃ w, G.supportFibre B ((G.supportQuotient B F).vertex e b) = {w}) :
    G.vertex e.val b = G.fibreRepresentative B ((G.supportQuotient B F).vertex e b) :=
  G.eq_fibreRepresentative_of_singleton rfl h

theorem exists_lift_walk_of_singleton_fibres
    (B F : Finset E) {u v : G.supportComponent B}
    (p : (G.supportQuotient B F).ActualWalk u v)
    (hs : ∀ w ∈ p.vertices, ∃ x, G.supportFibre B w = {x}) :
    ∃ q : G.ActualWalk (G.fibreRepresentative B u) (G.fibreRepresentative B v),
      q.edges = p.edges.map Subtype.val ∧ q.vertices = p.vertices.map (G.fibreRepresentative B) := by
  induction p with
  | nil u => exact ⟨.nil _,rfl,rfl⟩
  | @cons e b t_end t ih =>
    obtain ⟨r,hrE,hrV⟩ := ih (fun w hw => hs w (List.mem_cons_of_mem _ hw))
    have h₀ := G.quotient_end_eq_fibreRepresentative e b (hs _ List.mem_cons_self)
    have h₁ := G.quotient_end_eq_fibreRepresentative e (!b)
      (hs _ (List.mem_cons_of_mem _ t.start_mem_vertices))
    let s : G.ActualWalk (G.fibreRepresentative B ((G.supportQuotient B F).vertex e b))
        (G.fibreRepresentative B t_end) :=
      (Flow8.Remaining.Data.Walk.cons e.val b (r.cast h₁.symm rfl)).cast h₀ rfl
    exact ⟨s,by simp [s,edges,hrE],by simp [s,vertices,hrV,h₀]⟩

end Flow8.SignedGraph
