import Flow8.DevosSeed.Theta

/-! A bridgeless, connected subcubic signed support with no unbalanced
theta is either balanced or a concrete unbalanced circuit. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

lemma vertex_mem_of_degree_pos_of_inside {A : Finset E} {X : Finset V} {v : V}
    (hA : A ⊆ G.edgesInside A X) (hD : 0 < G.subgraphDegree A v) : v ∈ X := by
  classical
  unfold subgraphDegree at hD
  rw [Finset.product_eq_sprod] at hD
  obtain ⟨⟨e,b⟩,he⟩ := Finset.card_pos.mp hD
  obtain ⟨hA',hv⟩ := Finset.mem_filter.mp he
  have hh := (G.mem_edgesInside.mp (hA (Finset.mem_product.mp hA').1)).2
  have heq : G.vertex e b = v := hv
  rw [← heq]
  cases b
  · exact hh.1
  · exact hh.2

/-- If no additional ear is possible, the unbalanced circuit exhausts
its connected bridgeless subgraph. -/
theorem circuitOn_of_unbalanced_noTheta {A : Finset E} {X : Finset V}
    (hA : A ⊆ G.edgesInside A X) (hConn : G.ConnectedOn A X)
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3) (hBr : G.BridgelessOn A)
    (hUn : ¬ G.BalancedOn A) (hTheta : ¬ G.UnbalancedThetaOn A) : G.CircuitOn A X := by
  classical
  obtain ⟨C,Y,hCA,hCir,hCUn⟩ := G.exists_unbalanced_circuitOn A hUn
  have hdeg (v : V) (hv : v ∈ Y) : G.subgraphDegree A v = 2 := by
    have hLow := G.subgraphDegree_mono hCA v
    rw [hCir.degree v hv] at hLow
    have hup := hmax v
    by_contra hn
    have h3 : G.subgraphDegree A v = 3 := by omega
    exact hTheta (G.unbalancedThetaOn_of_cubic_vertex_on_circuit hmax hBr hCA hCir hCUn hv h3)
  have hClosed (e : E) (he : e ∈ A) (b : Bool) (hv : G.vertex e b ∈ Y) :
      e ∈ C ∧ G.vertex e (!b) ∈ Y := by
    have hsame : G.subgraphDegree C (G.vertex e b) = G.subgraphDegree A (G.vertex e b) :=
      (hCir.degree _ hv).trans (hdeg _ hv).symm
    have hC := G.endpoint_mem_of_same_subgraphDegree hCA he b hsame
    have h := (G.mem_edgesInside.mp (hCir.inside hC)).2
    exact ⟨hC, by cases b; exact h.2; exact h.1⟩
  have hYX : Y ⊆ X := fun v hv => G.vertex_mem_of_degree_pos_of_inside hA (by rw [hdeg v hv]; decide)
  obtain ⟨r,hr⟩ := hCir.nonempty
  have hXY : X ⊆ Y := by
    intro v hv
    obtain ⟨p⟩ := G.reachable_of_connectedOn hConn (hYX hr) hv
    have inside {a b : V} (p : (G.underlyingOn (↑A : Set E)).Walk a b) (ha : a ∈ Y) : b ∈ Y := by
      induction p with
      | nil => exact ha
      | cons h _ ih =>
        obtain ⟨_,e,he,c,h₀,h₁⟩ := h
        exact ih (h₁ ▸ (hClosed e he c (h₀.symm ▸ ha)).2)
    exact inside p hr
  have hY : Y = X := Finset.Subset.antisymm hYX hXY
  have hC : C = A := by
    apply Finset.Subset.antisymm hCA
    intro e he
    exact (hClosed e he false (hXY (G.mem_edgesInside.mp (hA he)).2.1)).1
  simpa [hC,hY] using hCir

end Flow8.SignedGraph
