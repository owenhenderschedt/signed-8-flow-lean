-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Logic.Function.Basic
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For an additive commutative group A, a global edge type E, an edge function f : E → A, and a
selected edge e : E, define the private value-side reversal reverseFlow f e : E → A by reverseFlow f
e = Function.update f e (-f e). Thus the resulting function agrees with f at every input other than
e and assigns the additive inverse of f e at e. This definition is independent of any graph or
incidence structure.
-/
noncomputable def reverseFlow {E A : Type*} [AddCommGroup A] (f : E → A) (e : E) : E → A :=
  by
    classical
    exact Function.update f e (-f e)
