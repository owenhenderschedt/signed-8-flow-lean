-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G, every additive commutative group A, and every edge function
f from the edge type of G to A, if IsAFlow G f, then the pointwise negation edge function e ↦ -f(e)
also satisfies IsAFlow G (e ↦ -f(e)).
-/
lemma isAFlow_neg {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) (hf : IsAFlow G f) :
    IsAFlow G (fun e => -f e) := by
  unfold IsAFlow at hf ⊢
  intro v
  simpa only [Finset.sum_neg_distrib] using congrArg Neg.neg (hf v)
