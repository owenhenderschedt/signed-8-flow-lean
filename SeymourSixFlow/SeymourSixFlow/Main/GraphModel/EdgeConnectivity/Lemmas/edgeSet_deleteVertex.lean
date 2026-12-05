-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.deleteVertex
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and the existing global edge type β, and
every vertex u : α, the edge set of the underlying graph of deleteVertex G u is
{e | there exist vertices x and y with G.toGraph.IsLink e x y, x ∉ {u}, and y ∉ {u}}.
Equivalently, this is the edge set of G.toGraph.deleteVerts {u}. Thus it is exactly the set of
original global edges whose two underlying Graph endpoints survive deletion of u. The statement
preserves the source and target data carried by G and imposes no orientation or additional
hypothesis on u.
-/
lemma edgeSet_deleteVertex {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α) :
    (deleteVertex G u).toGraph.edgeSet =
      {e | ∃ x y, G.toGraph.IsLink e x y ∧
        x ∉ ({u} : Set α) ∧ y ∉ ({u} : Set α)} := by
  simp [deleteVertex]
