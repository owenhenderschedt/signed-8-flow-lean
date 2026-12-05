-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Logic.Function.Basic
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.IsAFlow
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.IsKFlow
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.reverseEdge
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.reverseFlow
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Theorems.reverseEdge_preserves_IsAFlow
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let G be a finite directed multigraph with global edge type E, let k be the flow bound, let f : E →
ℤ be an integer-valued edge function, and let e be an admissible selected edge of G for the
construction reverseEdge G e. If f is a k-flow on G, then the updated function reverseFlow f e is a
k-flow on reverseEdge G e at the same bound k. The same edge carrier is used on both sides, zero
values remain permitted, and the value range {0, ±1, …, ±(k−1)} is preserved when the selected value
is negated. No nowhere-zero hypothesis is assumed.
-/
theorem reverseEdge_preserves_IsKFlow
    {α β : Type*} [DecidableEq β]
    (G : FiniteDirectedMultigraph α β) (k : ℕ) (f : β → ℤ) (e : β)
    (he : e ∈ G.toGraph.edgeSet) (hf : IsKFlow G k f) :
    IsKFlow (reverseEdge G e) k (reverseFlow f e) := by
  unfold IsKFlow at hf ⊢
  constructor
  · exact reverseEdge_preserves_IsAFlow G f e he hf.1
  · intro x hx
    change x ∈ G.toGraph.edgeSet at hx
    by_cases hxe : x = e
    · subst x
      simpa [reverseFlow] using hf.2 e he
    · simpa [reverseFlow, hxe] using hf.2 x hx
