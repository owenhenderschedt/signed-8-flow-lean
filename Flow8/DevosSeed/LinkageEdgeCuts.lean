import Flow8.DevosSeed.LinkageEdgeFan

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- Edge Menger needs lower bounds only on cuts separating the two
prescribed shores. The reachability shore here starts at every source
vertex, not merely one of them. -/
theorem exists_edge_links_of_separating_cuts
    {A : Finset E} {W S T : Finset V} (k : ℕ)
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hS : S ⊆ W) (hST : Disjoint S T)
    (hCut : ∀ X ⊆ W, S ⊆ X → Disjoint X T → k ≤ (G.boundaryOn A X).card) :
    Nonempty (G.EdgeLinkage A S T k) := by
  classical
  rcases G.edgeLinkage_or_small_separator A S T hST k with hL | ⟨C,hC,hSep⟩
  · exact hL
  · exfalso
    let B := A \ C
    let H := G.underlyingOn (↑B : Set E)
    let X := W.filter fun v => ∃ s ∈ S, H.Reachable s v
    have hX (v : V) : v ∈ X ↔ v ∈ W ∧ ∃ s ∈ S, H.Reachable s v := by simp [X]
    have hXS : S ⊆ X := fun s hs => (hX s).mpr ⟨hS hs,s,hs,.refl _⟩
    have hXT : Disjoint X T := Finset.disjoint_left.mpr (fun t htX htT => by
      obtain ⟨s,hs,hr⟩ := ((hX t).mp htX).2
      exact hSep s hs t htT hr)
    have hBound : G.boundaryOn A X ⊆ C := by
      intro e he
      obtain ⟨heA,hNo⟩ := G.mem_boundaryOn.mp he
      by_contra hn
      have heB : e ∈ B := Finset.mem_sdiff.mpr ⟨heA,hn⟩
      apply hNo
      apply propext
      have hStep (b : Bool) (hb : G.vertex e b ∈ X) : G.vertex e (!b) ∈ X := by
        obtain ⟨s,hs,hr⟩ := ((hX _).mp hb).2
        exact (hX _).mpr ⟨hEnds e heA (!b),s,hs,hr.trans (G.reachable_step_of_mem B e heB b)⟩
      exact ⟨hStep false,hStep true⟩
    have hLower := hCut X (Finset.filter_subset _ _) hXS hXT
    have hUpper := Finset.card_le_card hBound
    omega

/-- Lower bounds on cuts with two or more vertices on each side suffice
to find three joins between two shores with at least two vertices each. -/
theorem exists_three_edge_links_of_large_cuts
    {A : Finset E} {W S T : Finset V}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊆ W, 2 ≤ X.card → 2 ≤ (W \ X).card → 3 ≤ (G.boundaryOn A X).card)
    (hS : S ⊆ W) (hT : T ⊆ W) (hSn : 2 ≤ S.card) (hTn : 2 ≤ T.card)
    (hDis : Disjoint S T) : Nonempty (G.EdgeLinkage A S T 3) := by
  refine G.exists_edge_links_of_separating_cuts 3 hEnds hS hDis (fun X hX hXS hXT => ?_)
  refine hCut X hX (hSn.trans (Finset.card_le_card hXS)) (hTn.trans (Finset.card_le_card ?_))
  intro t ht
  exact Finset.mem_sdiff.mpr ⟨hT ht,fun hx => (Finset.disjoint_left.mp hXT) hx ht⟩

theorem exists_two_edge_links_of_all_cuts
    {A : Finset E} {W S T : Finset V}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 2 ≤ (G.boundaryOn A X).card)
    (hS : S ⊆ W) (hT : T ⊆ W) (hSn : S.Nonempty) (hTn : T.Nonempty)
    (hDis : Disjoint S T) : Nonempty (G.EdgeLinkage A S T 2) := by
  refine G.exists_edge_links_of_separating_cuts 2 hEnds hS hDis (fun X hX hXS hXT => ?_)
  obtain ⟨t,ht⟩ := hTn
  exact hCut X ((Finset.ssubset_iff_of_subset hX).mpr
    ⟨t,hT ht,fun hx => (Finset.disjoint_left.mp hXT) hx ht⟩) (hSn.mono hXS)

end Flow8.SignedGraph
