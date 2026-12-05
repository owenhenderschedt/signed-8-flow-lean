-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.ZMod.Defs
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Theorems.main
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every canonical finite directed multigraph G with vertex type α and global edge-label type β, if
IsTwoEdgeConnected(G), then there exists a global edge-label function f : β → (ZMod 2 × ZMod 3) such
that:

- IsAFlow(G, f);
- IsNowhereZero(G, f).

This public conclusion has no chosen root and no support-avoidance condition. The direct coefficient
group is ZMod 2 × ZMod 3 on the canonical finite directed multigraph with global edge labels; loops
and parallel edge labels remain allowed, and no SimpleGraph, integer-flow, or alternate
representation assumption is added.
-/
theorem Seymour {α β : Type*}
    (G : FiniteDirectedMultigraph α β)
    (hG : IsTwoEdgeConnected G) :
    ∃ f : β → ZMod 2 × ZMod 3,
      IsAFlow G f ∧
        IsNowhereZero G f := by
  classical
  by_cases hV : G.toGraph.vertexSet.Nonempty
  · rcases hV with ⟨u, hu⟩
    rcases main G hG u hu with ⟨f, hf, hfnz, _⟩
    exact ⟨f, hf, hfnz⟩
  · have hVempty : G.toGraph.vertexSet = ∅ := by
      ext v
      constructor
      · intro hv
        exact (hV ⟨v, hv⟩).elim
      · intro hv
        simp at hv
    have hEempty : G.toGraph.edgeSet = ∅ := by
      ext e
      constructor
      · intro he
        have hlink := G.isLink_source_target e he
        have hs : G.source e ∈ G.toGraph.vertexSet := hlink.left_mem
        exact (hV ⟨G.source e, hs⟩).elim
      · intro he
        simp at he
    have hout_empty : ∀ v : α, outStar G v = ∅ := by
      intro v
      ext e
      constructor
      · intro he
        have he' : e ∈ G.toGraph.edgeSet := (mem_outStar G v e).mp he |>.1
        simp [hEempty] at he'
      · intro he
        simp at he
    have hin_empty : ∀ v : α, inStar G v = ∅ := by
      intro v
      ext e
      constructor
      · intro he
        have he' : e ∈ G.toGraph.edgeSet := (mem_inStar G v e).mp he |>.1
        simp [hEempty] at he'
      · intro he
        simp at he
    refine ⟨(fun _ => (0, 0)), ?_, ?_⟩
    · unfold IsAFlow
      intro v
      simp [hout_empty v, hin_empty v]
    · unfold IsNowhereZero
      rw [hEempty]
      simp
