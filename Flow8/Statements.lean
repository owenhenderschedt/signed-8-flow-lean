import Flow8.BalanceCuts
import Mathlib.Algebra.Group.Int.Even
import Mathlib.SetTheory.Cardinal.NatCard

/-! Exact statements of the global target and of the statements used as interfaces.
There are no declarations of unproved mathematical axioms in this file. -/

namespace Flow8

universe u

/-- The theorem from the manuscript, for finite signed multigraphs with loops. -/
def EightFlowTheorem : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    G.FlowAdmissible → G.HasFlow 8

/-- The 3-edge-connected theorem of DeVos, Nurse and Šámal. -/
def ThreeConnectedEight : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    G.ThreeEdgeConnected → G.FlowAdmissible → G.HasFlow 8

namespace SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- A balanced nowhere-zero `ℤ/6ℤ`-flow, represented by the residues `1,…,5`.
    The balance condition is the parity of negative edges in the mod-2 support. -/
def HasBalancedModSix : Prop :=
  ∃ x : E → ℤ, (∀ e, 1 ≤ x e ∧ x e ≤ 5) ∧ (∀ v, 6 ∣ G.net x v) ∧
    Even (Nat.card {e : E // G.negative e ∧ Odd (x e)})

end SignedGraph

/-- DeVos, Li, Lu, Luo, Zhang and Zhang, Theorem 1.3 (via CRT). -/
def DeVosBalancedSix : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    G.FlowAdmissible → G.HasBalancedModSix

end Flow8
