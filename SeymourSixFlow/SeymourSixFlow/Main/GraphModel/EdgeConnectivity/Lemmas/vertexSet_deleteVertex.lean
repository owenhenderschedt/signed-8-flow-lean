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
every vertex u : α, the vertex set of the underlying graph of deleteVertex G u is exactly
G.toGraph.vertexSet \ {u}. This is the singleton-vertex deletion G.toGraph.deleteVerts {u}, retains
the same global edge type and source/target data, and requires no orientation or additional
hypothesis on u.
-/
lemma vertexSet_deleteVertex {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α) :
    (deleteVertex G u).toGraph.vertexSet = G.toGraph.vertexSet \ ({u} : Set α) := by
  simp [deleteVertex]
