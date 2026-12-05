-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Finite.Basic
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let α and β be types, and let G be a FiniteDirectedMultigraph α β. Let A be an additive commutative
group (AddCommGroup A), and let f : β → A be a function on the global edge type of G.

Then IsAFlow G f holds if and only if Kirchhoff conservation holds at every vertex: for every v : α,
Finset.sum of f over Set.Finite.toFinset (finite_outStar G v) equals Finset.sum of f over
Set.Finite.toFinset (finite_inStar G v). The two index sets are the provider out-star outStar G v
(the source δ⁺(v)) and in-star inStar G v (the source δ⁻(v)), converted from finite sets to Finsets
by Set.Finite.toFinset using the finiteness witnesses finite_outStar G v and finite_inStar G v. No
extra connectivity hypothesis is imposed.

Zero values of f are allowed. This predicate does not include the nowhere-zero condition, does not
mention k-flow, and does not introduce a new incidence representation.
-/
noncomputable def IsAFlow {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) : Prop :=
  ∀ v : α,
    Finset.sum (Set.Finite.toFinset (finite_outStar G v)) f =
      Finset.sum (Set.Finite.toFinset (finite_inStar G v)) f
