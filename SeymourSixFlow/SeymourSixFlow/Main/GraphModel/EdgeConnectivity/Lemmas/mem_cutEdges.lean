-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Prelude
import Mathlib.Combinatorics.Graph.Basic
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.cutEdges
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and the existing global edge type β,
vertex sets X and Y, and edge e : β, e belongs to cutEdges G X Y if and only if there exist vertices
x and y such that x ∈ X, y ∈ Y, and G.toGraph.IsLink e x y. No disjointness, covering, or
orientation hypothesis is assumed for X and Y; Graph.IsLink is symmetric, so the characterization
treats the two ends as an undirected pair and is invariant under swapping them.
-/
lemma mem_cutEdges {α β : Type*} (G : FiniteDirectedMultigraph α β)
    (X Y : Set α) (e : β) :
    e ∈ cutEdges G X Y ↔
      ∃ x y, G.toGraph.IsLink e x y ∧ x ∈ X ∧ y ∈ Y := by
  rfl
