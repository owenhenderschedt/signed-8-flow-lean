import Flow8.BalancedReduction
import Flow8.GlobalReduction
import Flow8.PositiveAdmissibility
import Flow8.Peeling
import Flow8.ThreeConnectedLift

namespace Flow8
universe u

/-- Residual global assembly obligation after the balanced two-shore
    reductions. No global theorem is asserted by defining this proposition. -/
def UnbalancedPartitionAssembly : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    G.underlying.Connected → G.Cubic → G.FlowAdmissible →
    ∀ (P : Finset (Finset V)), P.Nonempty → G.MaximalCutPieceFamily P →
      (∀ S ∈ P, ¬ ∃ s, G.SwitchesPositive S s) → G.HasFlow 8

/-- All global reductions up to the assembly of unbalanced cut-pieces.
    The explicit premises record the precise obligations not supplied by
    this theorem, so the signature cannot be mistaken for the target. -/
theorem eightFlow_of_unbalanced_assembly
    (hThree : ThreeConnectedEight.{u}) (hJaeger : JaegerTripleCover.{u})
    (hAssemble : UnbalancedPartitionAssembly.{u}) : EightFlowTheorem.{u} := by
  apply eightFlow_of_threeConnected_and_smallCut hThree
  intro V E _ _ _ G hconn hC hA hsmall ih
  obtain ⟨Y, hY⟩ := hsmall
  obtain ⟨P, hP0, hP⟩ := G.exists_nonempty_maximal_cutPieceFamily hY
  classical
  by_cases hbal : ∃ S ∈ P, ∃ s, G.SwitchesPositive S s
  · obtain ⟨S, hS, s, hs⟩ := hbal
    have hp := hP.1.1 S hS
    rcases hp.1.2.2 with h1 | h2
    · have hc : G.boundary S = {((Finset.card_eq_one.mp h1).choose)} :=
        (Finset.card_eq_one.mp h1).choose_spec
      exact (G.not_switch_positive_single hc hA ⟨s,hs⟩).elim
    · exact G.eight_of_balanced_twoShore hJaeger ih hC hA S hp.1.1 (SignedGraph.CutPiece.connected G hp hconn) h2 s hs
  · exact hAssemble _ _ G hconn hC hA P hP0 hP (fun S hS hs => hbal ⟨S,hS,hs⟩)


/-- Reuse the modular-six seed theorem in the three-edge-connected case.
    The balanced shore restoration also uses only the induction hypothesis,
    rebuilding its mod-2 triple from a bounded integer flow on the smaller
    positive cap. -/
theorem eightFlow_of_deVos_and_unbalanced_assembly
    (hDeVos : DeVosBalancedSix.{u})
    (hAssemble : UnbalancedPartitionAssembly.{u}) : EightFlowTheorem.{u} := by
  apply eightFlow_of_threeConnected_and_smallCut (threeConnectedEight_of_deVos hDeVos)
  intro V E _ _ _ G hconn hC hA hsmall ih
  obtain ⟨Y, hY⟩ := hsmall
  obtain ⟨P, hP0, hP⟩ := G.exists_nonempty_maximal_cutPieceFamily hY
  classical
  by_cases hbal : ∃ S ∈ P, ∃ s, G.SwitchesPositive S s
  · obtain ⟨S, hS, s, hs⟩ := hbal
    have hp := hP.1.1 S hS
    rcases hp.1.2.2 with h1 | h2
    · have hc : G.boundary S = {((Finset.card_eq_one.mp h1).choose)} :=
        (Finset.card_eq_one.mp h1).choose_spec
      exact (G.not_switch_positive_single hc hA ⟨s,hs⟩).elim
    · have hAd : PositiveBridgelessAdmissible.{u} :=
        fun _ _ {_} {_} {_} B hpos hNo => B.flowAdmissible_of_positive_bridgeless hpos hNo
      have hTriple : PositiveTripleOfEight.{u} :=
        fun _ _ {_} {_} {_} B hpos h8 => B.tripleCover_of_integerEight hpos h8
      exact G.eight_of_balanced_twoShore_of_eight hAd hTriple ih hC hA S hp.1.1
        (SignedGraph.CutPiece.connected G hp hconn) h2 s hs
  · exact hAssemble _ _ G hconn hC hA P hP0 hP (fun S hS hs => hbal ⟨S,hS,hs⟩)

end Flow8
