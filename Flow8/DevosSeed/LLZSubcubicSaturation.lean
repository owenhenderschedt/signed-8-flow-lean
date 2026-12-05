import Flow8.DevosSeed.LLZLastDegree

/-! The closing finite cardinality argument in the LLZ induction.
Once the last two marks are separated, lie on the boundary and have
degree two, the maximal score counts the entire label family. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
set_option linter.unusedSectionVars false

universe u

/-- Claim 6.4, restricted to the subcubic reduced inputs that actually
occur in the induction. -/
def ReducedMaximalImagesDistinct : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E) (A : Finset E) (m : ℕ) (T : PairTerminals V (m + 1)),
    2 ≤ m → Linkage.TwoConnected (G.underlyingOn (↑A : Set E)) →
    (∀ e ∈ A, G.vertex e false ≠ G.vertex e true) →
    (∀ v, G.subgraphDegree A v ≤ 3) → Function.Injective T →
    (∀ i, G.subgraphDegree A (T i) = 2) → ¬ HasWeakTwoLinks G A T →
    G.NoContractibleMarkedShore A T → TerminalRichTwoCuts G A T →
    ∀ M : PartialPairMinor G A T, (∀ N : PartialPairMinor G A T, N.score ≤ M.score) →
    Function.Injective (M.owner ∘ T)

/-- Finish the reduced step from distinctness and the one-edge splice.
The other part of the degree-three elimination uses the two-pair base. -/
theorem reducedStep_of_distinct_of_k2
    (hBase : SubcubicOrderedTwoPair.{u}) (hK2 : DegreeThreeK2Improves.{u})
    (hDistinct : ReducedMaximalImagesDistinct.{u}) : ReducedSubcubicStep.{u} := by
  classical
  intro V E _ _ _ _ G A m T hm hTwo hLoop hMax hT hTD hNo hR hRich M hOpt
  have hInj := hDistinct V E G A m T hm hTwo hLoop hMax hT hTD hNo hR hRich M hOpt
  have hRichH := SupportContraction.terminalRichTwoCuts_quotient G M.contraction M.ownerOnto hRich
  have hAll (a : Fin (m + 1) × Bool) : M.owner (T a) ∈ M.goodVertices := by
    obtain ⟨j,d⟩ := a
    apply (M.mem_goodVertices_iff _).mpr
    refine ⟨⟨(j,d),rfl⟩,?_⟩
    refine Fin.lastCases (motive := fun j => M.H.degree (M.owner (T (j,d))) = 2 ∧
      ∃ i, M.boundary.vertexAt i = M.owner (T (j,d))) ?_ ?_ j
    · exact ⟨M.last_degree_two_of_maximal hBase hK2 hm d hTwo hLoop hMax hTD hNo hR hRich hInj hOpt,
        M.last_end_on_perimeter hm d hNo hInj hRichH⟩
    · intro r
      exact ⟨M.initialDegree (r,d),M.boundary.position (r,d),M.boundary.terminalAt (r,d)⟩
  have hSub : M.markedImage ⊆ M.goodVertices := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hAll i
  have hCard : M.markedImage.card = Fintype.card (Fin (m + 1) × Bool) :=
    (Finset.card_image_of_injective Finset.univ hInj).trans Finset.card_univ
  rw [← hCard]
  exact Finset.card_le_card hSub

end Flow8.DevosSeed.LinkageObstruction
