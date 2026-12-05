-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G, every additive commutative group A, and every pair of edge
functions f and g from the edge type of G to A, if IsAFlow G f and IsAFlow G g, then the pointwise
sum edge function e ↦ f(e) + g(e) also satisfies IsAFlow G (e ↦ f(e) + g(e)).
-/
lemma isAFlow_add {α β A : Type*} [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f g : β → A)
    (hf : IsAFlow G f) (hg : IsAFlow G g) :
    IsAFlow G (fun e => f e + g e) := by
  unfold IsAFlow at hf ⊢
  intro v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hf v, hg v]
