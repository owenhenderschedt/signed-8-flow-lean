import Flow8.DevosSeed.SmallShorePrinciple
import Flow8.DevosSeed.Pinning
import Flow8.DevosSeed.ReductionSuppress

namespace Flow8.DevosSeed

universe u

/-- The ordinary prescribed-star provider is supplied by the checked
pinning theorem, so the small-shore reduction needs only its induction
premise. -/
theorem ordinaryStarExtension : OrdinaryStarExtension.{u} := by
  intro V E _ _ _ _ G hp hcut v hd hloop f hf hzero
  exact G.pinnedTwoThree_of_positive_twoEdgeConnected hp hcut v hd hloop f hf hzero

end Flow8.DevosSeed

namespace Flow8

open DevosSeed

universe u

/-- An induction on cubic graphs can also use a smaller graph with one
vertex of degree two, by suppressing that vertex. -/
theorem smallerNearCubicModSix_of_smallerCubic {n : ℕ}
    (ih : DeVosSmallerCubic.{u} n) : SmallerNearCubicModSix.{u} n := by
  classical
  intro V E _ _ _ G hn hc ha v hd ho
  rcases hd with hd | hd
  · exact G.hasBalancedModSix_of_degreeTwo n ih hn.le v hd ho hc ha
  · apply ih V E G hn hc _ ha
    intro w
    by_cases he : w=v
    · exact he.symm ▸ hd
    · exact ho w he

namespace SignedGraph

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

/-- Part (II) of DeVos et al., Lemma 6.6, with the cap extension and
degree-two normalization both supplied by checked theorems. -/
theorem smallShore_density_of_smallerCubic
    (hih : DeVosSmallerCubic.{u} (Fintype.card E))
    (hconn : G.underlying.Connected)
    (hcub : G.Cubic) (hA : G.FlowAdmissible) (hfail : ¬ G.HasBalancedModSix)
    (B : Finset E) (S : Finset V) (s : V → ℤ)
    (hB : B ⊆ G.edgesInside Finset.univ S)
    (hBc : G.ConnectedOn B S) (hS : 2 ≤ S.card)
    (hs : ∀ v, s v = 1 ∨ s v = -1) (hcompat : ∀ e ∈ B, G.compatible s e) :
    2 * (G.compatibleInside Finset.univ S s).card + 4 ≤ 3 * S.card :=
  G.smallShore_density_of_smaller ordinaryStarExtension
    (smallerNearCubicModSix_of_smallerCubic hih)
    hconn hcub hA hfail B S s hB hBc hS hs hcompat

end SignedGraph
end Flow8
