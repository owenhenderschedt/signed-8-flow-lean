import Flow8.Verified

/-! The two extension lemmas, the path claim and the appendix theorem
in the notation of the revised paper. The balanced modular flow is supplied
by the proof in Flow8.Verified. -/

namespace Flow8

universe u

/-- The appendix theorem, via the factor lift for three-edge-connected graphs. -/
theorem threeConnectedEight : ThreeConnectedEight.{u} :=
  threeConnectedEight_of_deVos deVosBalancedSix

namespace SignedGraph

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

/-- A component of G[X] has no more boundary edges than X. Hence the
connected proper subsets in the paper suffice for the lifting argument. -/
theorem proper_cut_bound_of_connected (R : Finset V)
    (hcut : ∀ Y : Finset V, Y.Nonempty → Y ⊂ R → (G.induced Y).Connected →
      3 ≤ (G.boundary Y).card)
    (X : Finset V) (hn : X.Nonempty) (hs : X ⊂ R) :
    3 ≤ (G.boundary X).card := by
  obtain ⟨v, hv⟩ := hn
  obtain ⟨C, _⟩ := G.componentPart_cover hv
  have hsub : G.componentPart X C ⊂ R :=
    lt_of_le_of_lt (G.componentPart_subset X C) hs
  have hC := hcut _ (G.componentPart_nonempty X C) hsub (G.componentPart_connected X C)
  exact hC.trans (Finset.card_le_card (G.boundary_componentPart_subset X C))

/-- Remaining-component lemma. The equivalence π partitions the boundary.
The type D has at most one element. Routes pair heavy edges injectively
with light edges by edge-disjoint walks, including walks of length zero. -/
theorem remaining_component_extension (R : Finset V)
    {H L D : Type u} [Fintype H] [Fintype L] [Fintype D] [Subsingleton D]
    (π : H ⊕ (L ⊕ D) ≃ G.Ports R) (vD : D → ℤ)
    (hconn : (G.induced R).Connected)
    (hcut : ∀ Y : Finset V, Y.Nonempty → Y ⊂ R → (G.induced Y).Connected →
      3 ≤ (G.boundary Y).card)
    (hsize : 2 ≤ Fintype.card L + Fintype.card D)
    (hvalues : ∀ d, Light (vD d))
    (paths : (G.remainingData R π vD (fun _ => 0) (fun _ => false)).Routes) :
    ∃ x : E → ℤ, G.LocalFlow (↑R : Set V) 8 x ∧
      (∀ h, Heavy (x (π (.inl h)).val)) ∧
      (∀ j, Light (x (π (.inr (.inl j))).val)) ∧
      ∀ d, x (π (.inr (.inr d))).val = vD d := by
  have hD : Fintype.card D ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hL : 0 < Fintype.card L := by omega
  haveI : Nonempty L := Fintype.card_pos_iff.mp hL
  have hc : (G.leftShoreGraph R).underlying.Connected := by
    rw [G.underlying_leftShoreGraph R]
    exact hconn
  exact G.local_remaining_extension R π vD deVosBalancedSix hc
    (G.proper_cut_bound_of_connected R hcut) hsize hvalues paths

/-- Cut-piece extension, in the order of the three parts of the lemma.
Unbalance means that no switching makes every internal edge positive.
For a two-edge boundary, e and f are distinct members of that boundary. -/
theorem cut_piece_extension (P : Finset V)
    (hconn : G.underlying.Connected) (hcubic : G.Cubic)
    (hp : G.CutPiece P) (hu : ¬ ∃ σ, G.SwitchesPositive P σ) :
    (∀ e : E, G.boundary P = {e} → ∀ s : ℤ, Light s →
      ∃ x : E → ℤ, G.LocalFlow (↑P : Set V) 8 x ∧ x e = s) ∧
    ((G.boundary P).card = 2 → ∀ e f : G.Ports P, e ≠ f →
      ∀ s t : ℤ, Heavy s → Light t →
      ∃ x : E → ℤ, G.LocalFlow (↑P : Set V) 8 x ∧ x e.val = s ∧ x f.val = t) ∧
    ((G.boundary P).card = 2 → ∀ e f : G.Ports P, e ≠ f →
      ∀ s : ℤ, Light s →
      ∃ x : E → ℤ, G.LocalFlow (↑P : Set V) 8 x ∧ x e.val = s ∧ Light (x f.val)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Flow8.CutPiece.single_extension_of_unbalanced G P hconn hcubic hu hp
  · intro hsize e f hne s t hs ht
    obtain ⟨x, hx, hf, he⟩ := G.cutPiece_double_mixed P deVosBalancedSix
      hconn hcubic hp hsize hu f e hne.symm t s ht hs
    exact ⟨x, hx, he, hf⟩
  · intro hsize e f hne s hs
    have hcut (X : Finset V) (hn : X.Nonempty) (hX : X ⊂ P) :
        3 ≤ (G.boundary X).card :=
      G.small_shore_strict_boundary_ge_three hconn hp hn hX
    exact G.local_extension_light_light P deVosBalancedSix
      (G.cutPiece_leftShore_connected P hconn hp) hcut
      (G.double_port_equiv P hsize e f hne) s hs

end SignedGraph

namespace Assembly

/-- Path claim (2). Each of the three pairs can be realized separately
while the first value s stays fixed. Part (1) is chain_end_single. -/
theorem chain_path_values (As : List Transfer) (hn : As ≠ [])
    (hAs : ∀ A ∈ As, Double A) {s : Int} (hs : Light s) :
    ∃ t, Light t ∧ chain As s t ∧ chain As s (-6) ∧ chain As s 6 := by
  have h := chain_double As hn hAs
  obtain ⟨t, ht, hst⟩ := h.1 s hs
  have hneg : Heavy (-6) := rfl
  have hpos : Heavy 6 := rfl
  exact ⟨t, ht, hst, h.2.2.2 s (-6) hs hneg, h.2.2.2 s 6 hs hpos⟩

end Assembly

end Flow8
