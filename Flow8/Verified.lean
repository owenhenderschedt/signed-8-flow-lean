import Flow8.DevosSeed.LLZComplete
import Flow8.CRT

/-! Unconditional statements of the cited balanced-flow theorem and
the manuscript's nowhere-zero integer 8-flow theorem. -/

namespace Flow8

open DevosSeed.LinkageObstruction

universe u

/-- DeVos, Li, Lu, Luo, Zhang and Zhang (2021), Theorem 1.3,
in its equivalent residue form. -/
theorem deVosBalancedSix : DeVosBalancedSix.{u} :=
  deVosBalancedSix_of_subcubic_ordered_pairs subcubicOrderedPairs

/-- The balanced nowhere-zero product-group flow in the paper's form. -/
theorem signedGraph_has_balanced_two_three
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
    (G : SignedGraph V E) (hAdmissible : G.FlowAdmissible) : G.HasBalancedTwoThree :=
  G.balanced_mod_six_iff_two_three.mp (deVosBalancedSix V E G hAdmissible)

/-- Every finite flow-admissible signed multigraph has a nowhere-zero
integer 8-flow. Loops, parallel edges and disconnected graphs are included. -/
theorem eightFlow : EightFlowTheorem.{u} := eightFlow_of_deVos deVosBalancedSix

theorem signedGraph_has_nowhereZero_8_flow
    {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
    (G : SignedGraph V E) (hAdmissible : G.FlowAdmissible) : G.HasFlow 8 :=
  eightFlow V E G hAdmissible

end Flow8
