-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α and β be types, and let G be a FiniteDirectedMultigraph α β. Let A be an additive commutative
group (AddCommGroup A), and let f : β → A be a function on the global edge type of G.

Then IsNowhereZero G f holds if and only if 0 does not lie in the image of f on the edge set of G: 0
∉ Set.image f G.toGraph.edgeSet, where G.toGraph.edgeSet is the source edge set E. Equivalently, for
every e ∈ G.toGraph.edgeSet one has f e ≠ 0.

This predicate does not require Kirchhoff conservation.
-/
def IsNowhereZero {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) : Prop :=
  (0 : A) ∉ Set.image f G.toGraph.edgeSet
