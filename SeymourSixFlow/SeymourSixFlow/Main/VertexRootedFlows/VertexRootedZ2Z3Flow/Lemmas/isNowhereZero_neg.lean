-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G, every additive commutative group A, and every edge function
f from the edge type of G to A, if IsNowhereZero G f (that is, 0 is not in the image of f on the
edge set of G), then the pointwise negation edge function e ↦ -f(e) also satisfies IsNowhereZero G
(e ↦ -f(e)).
-/
lemma isNowhereZero_neg {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) (hf : IsNowhereZero G f) :
    IsNowhereZero G (fun e => -f e) := by
  unfold IsNowhereZero at hf ⊢
  intro h
  rcases h with ⟨e, he, hzero⟩
  apply hf
  exact ⟨e, he, neg_eq_zero.mp hzero⟩
