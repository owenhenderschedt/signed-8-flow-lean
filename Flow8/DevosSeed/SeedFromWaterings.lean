import Flow8.Theorem
import Flow8.DevosSeed.ReductionShrubbery
import Flow8.DevosSeed.WateringMinimalTheta
import Flow8.DevosSeed.ShoreTheta

/-! Section 6.3 and the remaining verification boundary. The only
unproved ingredient in this reduction is the corrected structural
watering statement from Lemma 6.13. It is an argument, not an axiom. -/

namespace Flow8

universe u

/-- DeVos et al., Lemma 6.13, restricted to subgraphs with no positive
loops. The loop restriction is needed for the subcubic statement and is
automatic for the flow-admissible cubic inputs. -/
def DeVosWateringPrinciple : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E) (A : Finset E), G.ShrubberyOn A → G.NoPositiveLoopsOn A →
      ∀ t, SignedGraph.WateringTargetAllowed G.WateringWitnessOn A t → G.WateringTargetOn A t

/-- The exact statement needed from the structural proof is the
impossibility of a minimal bad watering in a shrubbery. -/
def NoMinimalBadWatering : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E) (A : Finset E) (t : Option (ZMod 2)),
      ¬ G.MinimalBadWatering G.WateringWitnessOn A t

theorem deVosWateringPrinciple_of_no_minimal_bad (h : NoMinimalBadWatering.{u}) :
    DeVosWateringPrinciple.{u} := by
  intro V E _ _ _ _ G A hS hL t ht
  classical
  by_contra bad
  obtain ⟨B, _, t', hB⟩ := G.exists_minimalBadWatering G.WateringWitnessOn hS hL ht bad
  exact h _ _ G B t' hB

/-- The verified cubic-shrubbery reduction and §6.3 use only the
positive target when an unbalanced witness is present. -/
theorem deVosBalancedSix_of_waterings (h : DeVosWateringPrinciple.{u}) :
    DeVosBalancedSix.{u} := by
  apply deVosBalancedSix_of_cubicShrubbery
  intro V E _ _ _ G hc h3 hs hl
  classical
  have hL : G.NoPositiveLoopsOn Finset.univ := fun e _ => hl e
  by_cases hB : G.BalancedOn Finset.univ
  · obtain ⟨w, _⟩ := h _ _ G Finset.univ hs hL none trivial
    exact G.hasBalancedModSix_of_watering h3 w (w.negativeParityOn_zero_of_balanced G hB)
  · have hw : G.WateringWitnessOn Finset.univ :=
      G.unbalancedTheta_or_negativeLoop_of_admissible_cubic hc h3
        (G.flowAdmissible_of_cubic_shrubbery h3 hs) hB
    obtain ⟨w, hp⟩ := h _ _ G Finset.univ hs hL (some 0) hw
    exact G.hasBalancedModSix_of_watering h3 w (hp 0 rfl)

theorem eightFlow_of_waterings (h : DeVosWateringPrinciple.{u}) : EightFlowTheorem.{u} :=
  eightFlow_of_deVos (deVosBalancedSix_of_waterings h)

end Flow8
