-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Combinatorics.Graph.Basic
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.IsAFlow
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α and β be types, and let G be a FiniteDirectedMultigraph α β. Let k be a natural number, and
let f : β → ℤ be a function on the global edge type of G, where ℤ is an additive commutative group
via Int.instAddCommGroup.

Then IsKFlow G k f holds if and only if f is a ℤ-flow, meaning IsAFlow G f, and the values of f on
the edge set of G lie in {0, ±1, …, ±(k-1)}. Equivalently, for every e ∈ G.toGraph.edgeSet one has
|f e| ≤ k-1 (using abs), which by abs_le is the same as -(k-1) ≤ f e ≤ k-1. Zero values of f are
allowed.

Kirchhoff conservation is consumed from committed IsAFlow at A = ℤ and is not restated by a separate
incidence sum. This predicate does not require the nowhere-zero condition, does not use a strict
bound 0 < |f e| < k, and does not encode Tutte's |A|=k conversion.
-/
noncomputable def IsKFlow {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (k : ℕ) (f : β → ℤ) : Prop :=
  IsAFlow G f ∧ ∀ e ∈ G.toGraph.edgeSet, |f e| ≤ (k : ℤ) - 1
