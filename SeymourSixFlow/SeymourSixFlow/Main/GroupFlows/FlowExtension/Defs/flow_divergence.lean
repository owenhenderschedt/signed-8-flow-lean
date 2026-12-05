-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.FlowExtension.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Finite.Basic
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a type A with an AddCommGroup structure, a finite directed multigraph G :
FiniteDirectedMultigraph α β, a global edge-label function f : β → A, and a vertex v : α, define
flow_divergence G f v to be the additive difference between the outgoing and incoming finite
edge-label sums:

Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f − Finset.sum (Set.Finite.toFinset
(finite_inStar G v)) f.

Thus the definition uses the existing global β carrier, outStar and inStar, and their committed
finiteness witnesses; it introduces no quotient, path, alternate graph, alternate edge type, or
flow-extension consumer.
-/
noncomputable def flow_divergence {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) (v : α) : A :=
  Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f -
    Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f
