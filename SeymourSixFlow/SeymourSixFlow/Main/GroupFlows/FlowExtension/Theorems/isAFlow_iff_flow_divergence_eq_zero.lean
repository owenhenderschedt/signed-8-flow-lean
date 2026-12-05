-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Prelude
import Mathlib.Algebra.Group.Basic
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Defs.flow_divergence
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For any types α, β, and A, an AddCommGroup A, a finite directed multigraph G :
FiniteDirectedMultigraph α β, and a global edge-label function f : β → A, IsAFlow G f holds if and
only if, for every vertex v : α, flow_divergence G f v = 0. This is the exact vanishing-divergence
bridge for the committed finite outgoing-star and incoming-star sums; it is a private helper and
asserts no quotient, extension construction, path, connectivity, nonzero, cardinality, or new public
interface.
-/
theorem isAFlow_iff_flow_divergence_eq_zero {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) :
    IsAFlow G f ↔ ∀ v : α, flow_divergence G f v = 0 := by
  constructor
  · intro h v
    change
      Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f -
          Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f = 0
    exact sub_eq_zero.mpr (h v)
  · intro h v
    exact sub_eq_zero.mp (h v)
