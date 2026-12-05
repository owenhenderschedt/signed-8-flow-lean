import Flow8.Statements
import Flow8.Cubic
import Flow8.Reduction
import Flow8.Partition

namespace Flow8
universe u

/-- In the remaining global problem, only connected cubic graphs are needed. -/
def ConnectedCubicEight : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    G.underlying.Connected → G.Cubic → G.FlowAdmissible → G.HasFlow 8

theorem eightFlow_of_connectedCubic (h : ConnectedCubicEight.{u}) : EightFlowTheorem.{u} := by
  intro V E _ _ _ G hG
  classical
  let X := G.cubicExpansion
  have hxA : X.FlowAdmissible := G.flowAdmissible_cubicExpansion hG
  have hxC : X.Cubic := G.cubicExpansion_cubic
  apply G.hasFlow_of_cubicExpansion
  apply (X.hasFlow_iff_components 8).mpr
  intro C
  exact h _ _ (X.componentGraph C) (X.componentGraph_connected C)
    (X.cubic_componentGraph hxC C) (X.flowAdmissible_iff_components.mp hxA C)

/-- The induction hypothesis used in reducing a balanced two-edge shore. -/
def SmallerCubicEight (n : ℕ) : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    Fintype.card V < n → G.Cubic → G.FlowAdmissible → G.HasFlow 8

/-- The general minimal-counterexample reduction below makes the remaining
    small-cut proof obligation explicit. -/
def SmallCutStep : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    G.underlying.Connected → G.Cubic → G.FlowAdmissible →
    (∃ S, G.SmallShore S) → SmallerCubicEight.{u} (Fintype.card V) → G.HasFlow 8

theorem eightFlow_of_threeConnected_and_smallCut
    (hThree : ThreeConnectedEight.{u}) (hSmall : SmallCutStep.{u}) : EightFlowTheorem.{u} := by
  apply eightFlow_of_connectedCubic
  have step (n : ℕ) : SmallerCubicEight.{u} n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V E _ _ _ G hn h3 hA
      classical
      apply (G.hasFlow_iff_components 8).mpr
      intro C
      let X := G.componentGraph C
      have hx := G.componentGraph_connected C
      have hx3 := G.cubic_componentGraph h3 C
      have hxA := G.flowAdmissible_iff_components.mp hA C
      have hcard : Fintype.card (↥C) ≤ Fintype.card V :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      by_cases hconn : X.ThreeEdgeConnected
      · exact hThree _ _ X hconn hxA
      · refine hSmall _ _ X hx hx3 hxA ?_ (ih _ (lt_of_le_of_lt hcard hn))
        unfold SignedGraph.ThreeEdgeConnected at hconn
        push Not at hconn
        obtain ⟨S, hs, hsu, hcut⟩ := hconn hx
        have hp := X.boundary_card_pos_of_connected hx hs hsu
        exact ⟨S, hs, hsu, by omega⟩
  intro V E _ _ _ G _ hC hA
  exact step (Fintype.card V + 1) _ _ G (Nat.lt_succ_self _) hC hA

end Flow8
