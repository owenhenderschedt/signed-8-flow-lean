import Flow8.DevosSeed.LLZFuseSolution
import Flow8.DevosSeed.LLZSubcubicSaturation
import Flow8.DevosSeed.STTwoPair

/-! Assemble the restricted multiple-pairs theorem from the two
elementary one-edge refinements. All four-terminal instances use the
kernel-verified two-pair theorem. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.SignedGraph
set_option linter.unusedSectionVars false

universe u

def FusedK2Case : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E) (A : Finset E) (m : ℕ) (T : PairTerminals V (m + 1)),
    (∀ e ∈ A, G.vertex e false ≠ G.vertex e true) →
    (∀ v, G.subgraphDegree A v ≤ 3) → Function.Injective T →
    (∀ i, G.subgraphDegree A (T i) = 2) → ¬ HasWeakTwoLinks G A T →
    ∀ N : PartialPairMinor G A T, N.FusedK2Improves

theorem reducedMaximalImagesDistinct_of_fusedK2
    (hK : FusedK2Case.{u}) : ReducedMaximalImagesDistinct.{u} := by
  classical
  intro V E _ _ _ _ G A m T hm hTwo hLoop hMax hT hTD hNo _ hRich M hOpt
  have hBr := G.bridgelessOn_of_linkageTwoConnected hTwo
  have hCut (S : Finset V) (hS : S.Nonempty) (hU : S ≠ Finset.univ) :
      2 ≤ (G.boundaryOn A S).card := by
    obtain ⟨a,ha⟩ := hS
    obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
      by_contra! h
      exact hU (Finset.eq_univ_of_forall h)
    exact G.boundaryOn_card_ge_two_of_reachable hBr (hTwo.connected b a) hb ha
  exact M.terminal_images_injective_of_fusedK2 hm subcubicOrderedTwoPair hTwo hLoop hMax hT hTD
    hNo hRich hCut hOpt (hK V E G A m T hLoop hMax hT hTD hNo)

theorem subcubicOrderedPairs_of_oneEdgeSplices
    (hThree : DegreeThreeK2Improves.{u}) (hFused : FusedK2Case.{u}) :
    SubcubicOrderedPairs.{u} :=
  subcubicOrderedPairs_of_twoPair_of_reducedStep subcubicOrderedTwoPair
    (reducedStep_of_distinct_of_k2 subcubicOrderedTwoPair hThree
      (reducedMaximalImagesDistinct_of_fusedK2 hFused))

end Flow8.DevosSeed.LinkageObstruction
