import Flow8.DevosSeed.ReductionFour
import Flow8.DevosSeed.SmallShorePinned
import Flow8.DevosSeed.CubicLoop
import Flow8.DeVosReduction

/-! Journal Lemma 6.6. The only remaining modular-six existence problem is
a connected cubic shrubbery, with no positive loops. -/

namespace Flow8

universe u

def DeVosCubicShrubberySeed : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    G.underlying.Connected → G.Cubic → G.ShrubberyOn Finset.univ →
    (∀ e, G.vertex e false = G.vertex e true → G.negative e) →
    G.HasBalancedModSix

namespace SignedGraph

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E)

theorem flowAdmissible_of_cubic_shrubbery (hc : G.Cubic) (hs : G.ShrubberyOn Finset.univ) :
    G.FlowAdmissible := by
  have hsupport : G.CubicSupport Finset.univ := fun v =>
    Or.inr ((G.subgraphDegree_univ v).trans (hc v))
  obtain ⟨x,hx,hNZ⟩ := hs.cubic_admissible Finset.univ (Finset.Subset.refl _) hsupport
  exact ⟨x,hx, fun e => (hNZ e).mpr (Finset.mem_univ e)⟩

/-- A cubic admissible graph with no modular-six seed at minimum edge
count satisfies all shrubbery conditions. -/
theorem shrubbery_of_minimal_without_seed
    (ih : DeVosSmallerCubic.{u} (Fintype.card E)) (hc : G.underlying.Connected)
    (hC : G.Cubic) (hA : G.FlowAdmissible) (hno : ¬ G.HasBalancedModSix) :
    G.ShrubberyOn Finset.univ := by
  refine ⟨fun v => ?_, ?_, ?_, ?_⟩
  · rw [G.subgraphDegree_univ v, hC v]
  · intro B _ hB
    exact G.cubic_graph_supports_admissible hC hA B hB
  · exact G.smallShore_density_of_smallerCubic ih hc hC hA hno
  · intro C X _ hCX h4 hbal
    exact hno (G.hasBalancedModSix_of_balanced_four ih hC hc hA hCX h4 hbal)

end SignedGraph

/-- Connected cubic shrubbery existence suffices for the full seed
statement, with no additional theorem assumptions. -/
theorem deVosBalancedSix_of_cubicShrubbery
    (h : DeVosCubicShrubberySeed.{u}) : DeVosBalancedSix.{u} := by
  apply deVosBalancedSix_of_connectedCubic
  have step (n : ℕ) : DeVosSmallerCubic.{u} n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ G hn hc hC hA
      by_cases hm : G.HasBalancedModSix
      · exact hm
      · exact h V E G hc hC (G.shrubbery_of_minimal_without_seed (ih _ hn) hc hC hA hm)
          (G.negative_of_loop_of_cubic_admissible hC hA)
  intro V E _ _ _ G hc hC hA
  exact step (Fintype.card E + 1) V E G (Nat.lt_succ_self _) hc hC hA

theorem deVosBalancedSix_iff_cubicShrubbery :
    DeVosBalancedSix.{u} ↔ DeVosCubicShrubberySeed.{u} := by
  refine ⟨?_, deVosBalancedSix_of_cubicShrubbery⟩
  intro h V E _ _ _ G _ hC hs _
  exact h V E G (G.flowAdmissible_of_cubic_shrubbery hC hs)

end Flow8
