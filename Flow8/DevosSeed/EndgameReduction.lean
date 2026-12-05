import Flow8.DevosSeed.SeedFromWaterings
import Flow8.DevosSeed.ClaimSix
import Flow8.DevosSeed.ClaimEight
import Flow8.DevosSeed.LinkageWatkinsMesner
import Flow8.DevosSeed.WateringSwitch

/-! Complete verified reduction to the multi-negative endgame of DeVos
et al. Claims 1–8, the ordinary six-flow dependency, and the modular-to-
integer eight-flow reduction introduce no mathematical assumptions. -/

namespace Flow8

open SignedGraph

universe u

/-- The sole structural endgame after Claims 1–8. This is a proposition
parameterizing the scope of the already-checked reduction. -/
def DeVosMultiNegativeEndgame : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E) (A : Finset E),
    G.MinimalBadWatering G.WateringWitnessOn A (some 0) →
    G.IsMinimumSignatureOn A → G.NoDisjointUnbalancedCircuitsOn A → 2 ≤ G.negCount A → False

theorem noMinimalBadWatering_of_multiNegativeEndgame
    (h : DeVosMultiNegativeEndgame.{u}) : NoMinimalBadWatering.{u} := by
  intro V E _ _ _ _ G A t bad
  obtain ⟨_,rfl⟩ := bad.claims_six_and_seven G
  obtain ⟨s,bad',hSig,hNo⟩ := bad.exists_minimum_signature (bad.claim_six G)
  exact h V E (G.switchBool s) A bad' hSig hNo (bad'.negCount_ge_two_of_degreeTwoK23 degreeTwoK23)

theorem deVosBalancedSix_of_multiNegativeEndgame
    (h : DeVosMultiNegativeEndgame.{u}) : DeVosBalancedSix.{u} :=
  deVosBalancedSix_of_waterings (deVosWateringPrinciple_of_no_minimal_bad
    (noMinimalBadWatering_of_multiNegativeEndgame h))

theorem eightFlow_of_multiNegativeEndgame
    (h : DeVosMultiNegativeEndgame.{u}) : EightFlowTheorem.{u} :=
  eightFlow_of_deVos (deVosBalancedSix_of_multiNegativeEndgame h)

end Flow8
