import Flow8.DevosSeed.BalancedShoreCounts
import Flow8.DevosSeed.ShoreTheta
import Flow8.DevosSeed.StructureCircuits

/-! Replace visits to one shore by walks among its remaining ports.
This is independent of signed flow equations and does not identify
different edge ends. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private def collapseTo (S : Finset V) (r : V) (v : V) : V :=
  if v ∈ S then r else v

/-- An old route remains a route after collapsing an interior shore
and reinstating connections to its remaining boundary endpoints. -/
theorem reachable_replace_shore
    (A B : Set E) (S : Finset V) (r : V)
    (hKeep : ∀ e ∈ A, ¬ (G.vertex e false ∈ S ∧ G.vertex e true ∈ S) → e ∈ B)
    (hPort : ∀ e ∈ A, ∀ b : Bool, G.vertex e b ∈ S → G.vertex e (!b) ∉ S →
      (G.underlyingOn B).Reachable r (G.vertex e b)) {u v : V}
    (hUV : (G.underlyingOn A).Reachable u v) :
    (G.underlyingOn B).Reachable (collapseTo S r u) (collapseTo S r v) := by
  have hEdge (e : E) (hA : e ∈ A) :
      (G.underlyingOn B).Reachable (collapseTo S r (G.vertex e false))
        (collapseTo S r (G.vertex e true)) := by
    by_cases h₀ : G.vertex e false ∈ S <;> by_cases h₁ : G.vertex e true ∈ S
    · simp [collapseTo,h₀,h₁]
    · have he := hKeep e hA (fun h => h₁ h.2)
      simpa [collapseTo,h₀,h₁] using
        (hPort e hA false h₀ h₁).trans (G.edge_reachable B e he false)
    · have he := hKeep e hA (fun h => h₀ h.1)
      simpa [collapseTo,h₀,h₁] using
        (G.edge_reachable B e he false).trans (hPort e hA true h₁ h₀).symm
    · have he := hKeep e hA (fun h => h₀ h.1)
      simpa [collapseTo,h₀,h₁] using G.edge_reachable B e he false
  obtain ⟨q⟩ := hUV
  induction q with
  | nil => exact .refl _
  | cons h q ih =>
    obtain ⟨_,e,he,b,hu,hv⟩ := h
    have hh := hEdge e he
    apply SimpleGraph.Reachable.trans _ ih
    cases b
    · exact hu ▸ hv ▸ hh
    · exact hu ▸ hv ▸ hh.symm

theorem reachable_replace_shore_outside
    (A B : Set E) (S : Finset V) (r : V)
    (hKeep : ∀ e ∈ A, ¬ (G.vertex e false ∈ S ∧ G.vertex e true ∈ S) → e ∈ B)
    (hPort : ∀ e ∈ A, ∀ b : Bool, G.vertex e b ∈ S → G.vertex e (!b) ∉ S →
      (G.underlyingOn B).Reachable r (G.vertex e b)) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S)
    (hUV : (G.underlyingOn A).Reachable u v) : (G.underlyingOn B).Reachable u v := by
  simpa [collapseTo,hu,hv] using G.reachable_replace_shore A B S r hKeep hPort hUV

private theorem equal_degree_fibre_of_subset {C D : Finset E} (hCD : C ⊆ D) (v : V)
    (hdeg : G.subgraphDegree C v = G.subgraphDegree D v) :
    (C.product (Finset.univ : Finset Bool)).filter (fun p => G.atVertex p = v) =
      (D.product (Finset.univ : Finset Bool)).filter (fun p => G.atVertex p = v) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.filter_subset_filter _ (Finset.product_subset_product hCD (Finset.Subset.refl _))
  · exact hdeg.ge

/-- No proper subset of the edges of a concrete circuit is itself a
nonempty circuit. -/
theorem circuit_eq_of_circuit_subset {C D : Finset E} {X Y : Finset V}
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y) (hCD : C ⊆ D) : C = D := by
  classical
  have hCY : C ⊆ G.edgesInside Finset.univ Y := by
    intro e he
    have hi := G.mem_edgesInside.mp (hD.inside (hCD he))
    exact G.mem_edgesInside.mpr ⟨Finset.mem_univ _,hi.2⟩
  have hXY : X ⊆ Y := G.circuitOn_vertices_subset_shore hC hCY
  have closed (e : E) (he : e ∈ D) (b : Bool) (hx : G.vertex e b ∈ X) : e ∈ C := by
    let v := G.vertex e b
    have hf := G.equal_degree_fibre_of_subset hCD v
      ((hC.degree v hx).trans (hD.degree v (hXY hx)).symm)
    have hr : (e,b) ∈ (D.product (Finset.univ : Finset Bool)).filter
        (fun p => G.atVertex p = v) := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩,rfl⟩
    rw [← hf] at hr
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).1
  have hNo (e : E) (he : e ∈ (↑D : Set E)) : e ∉ G.boundaryOn D X := by
    intro hm
    have hd := (G.mem_boundaryOn.mp hm).2
    by_cases h0 : G.vertex e false ∈ X
    · have hh := (G.mem_edgesInside.mp (hC.inside (closed e he false h0))).2
      exact hd (propext ⟨fun _ => hh.2,fun _ => hh.1⟩)
    · have h1 : G.vertex e true ∈ X := by
        by_contra hn
        exact hd (propext ⟨fun z => (h0 z).elim,fun z => (hn z).elim⟩)
      have hh := (G.mem_edgesInside.mp (hC.inside (closed e he true h1))).2
      exact hd (propext ⟨fun _ => hh.2,fun _ => hh.1⟩)
  obtain ⟨u,hu⟩ := hC.nonempty
  have hYX : Y ⊆ X := by
    intro w hw
    let incl : ((G.underlyingOn (↑D : Set E)).induce (↑Y : Set V)) →g
        (G.underlyingOn (↑D : Set E)) := ⟨Subtype.val,id⟩
    have hp := (hD.connected.preconnected ⟨u,hXY hu⟩ ⟨w,hw⟩).map incl
    exact (G.reach_preserves_mem_of_no_boundary X (↑D : Set E) (Set.Subset.rfl)
      hNo hp).mp hu
  exact Finset.Subset.antisymm hCD (fun e he =>
    closed e he false (hYX (G.mem_edgesInside.mp (hD.inside he)).2.1))

/-- A concrete circuit has even selected degree at each ambient vertex. -/
theorem circuitOn_even_degree {C : Finset E} {X : Finset V} (hC : G.CircuitOn C X) :
    ∀ v, Even (G.subgraphDegree C v) := by
  classical
  intro v
  by_cases hv : v ∈ X
  · rw [hC.degree v hv]
    exact ⟨1,rfl⟩
  · have hd : G.subgraphDegree C v = 0 := by
      unfold subgraphDegree
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hm,hAt⟩ := Finset.mem_filter.mp ha
      have hC' := (Finset.mem_product.mp hm).1
      have hEnds := (G.mem_edgesInside.mp (hC.inside hC')).2
      apply hv
      rw [← hAt]
      rcases a with ⟨e,b⟩
      cases b
      · exact hEnds.1
      · exact hEnds.2
    rw [hd]
    exact ⟨0,rfl⟩

/-- A circuit meeting one edge of a two-cut contains both edges. -/
theorem circuit_contains_two_cut {A C : Finset E} {X S : Finset V}
    (hC : G.CircuitOn C X) (hCA : C ⊆ A)
    {p q : E} (hne : p ≠ q) (hCut : G.boundaryOn A S = {p,q})
    (hq : q ∈ C) : p ∈ C := by
  classical
  by_contra hp
  have hEq : G.boundaryOn C S = {q} := by
    ext e
    have hcon : e ∈ G.boundaryOn C S ↔ e ∈ C ∧ e ∈ G.boundaryOn A S := by
      simp only [G.mem_boundaryOn]
      exact ⟨fun h => ⟨h.1,hCA h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [hcon,hCut,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨he,rfl | rfl⟩
      · exact (hp he).elim
      · rfl
    · rintro rfl
      exact ⟨hq,Or.inr rfl⟩
  have he := G.even_boundaryOn_of_even_support C S (G.circuitOn_even_degree hC)
  rw [hEq,Finset.card_singleton] at he
  exact (by decide : ¬ Even (1 : ℕ)) he

end Flow8.SignedGraph
