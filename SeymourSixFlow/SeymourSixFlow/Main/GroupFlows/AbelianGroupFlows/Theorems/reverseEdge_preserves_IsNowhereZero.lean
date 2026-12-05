-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Prelude
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Basic
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.IsNowhereZero
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.reverseEdge
import SeymourSixFlow.Main.GroupFlows.AbelianGroupFlows.Defs.reverseFlow
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let G be a finite directed multigraph with global edge type E, let A be an additive commutative
group, let f : E → A be an A-valued edge function, and let e be an admissible selected edge of G for
the construction reverseEdge G e. If f is nowhere-zero on G, then the value-side update reverseFlow
f e is nowhere-zero on the edge-reversed graph reverseEdge G e. Equivalently, IsNowhereZero G f
implies IsNowhereZero (reverseEdge G e) (reverseFlow f e); the edge carrier is unchanged by
reverseEdge and negation preserves the property of avoiding zero. No A-flow assumption is part of
this statement.
-/
theorem reverseEdge_preserves_IsNowhereZero
    {α β A : Type*} [DecidableEq β] [AddCommGroup A]
    (G : FiniteDirectedMultigraph α β) (f : β → A) (e : β)
    (he : e ∈ G.toGraph.edgeSet) (hf : IsNowhereZero G f) :
    IsNowhereZero (reverseEdge G e) (reverseFlow f e) := by
  unfold IsNowhereZero at hf ⊢
  change (0 : A) ∉ Set.image (reverseFlow f e) G.toGraph.edgeSet
  intro hzero
  rcases (Set.mem_image _ _ _).mp hzero with ⟨x, hx, hfx⟩
  by_cases hxe : x = e
  · subst x
    have hneg : -f e = 0 := by
      simpa [reverseFlow, Function.update_apply] using hfx
    exact hf ((Set.mem_image _ _ _).mpr ⟨e, he, neg_eq_zero.mp hneg⟩)
  · have hfx0 : f x = 0 := by
      simpa [reverseFlow, Function.update_apply, hxe] using hfx
    exact hf ((Set.mem_image _ _ _).mpr ⟨x, hx, hfx0⟩)
