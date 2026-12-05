-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Data.Set.Operations
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, every edge set S ⊆ β, and
every vertex u : α, if u ∈ G.toGraph.vertexSet, then identifyEndsMap G S u ∈ (contractEdgeSet G
S).toGraph.vertexSet. Here contractEdgeSet G S is the canonical contraction by S and identifyEndsMap
G S is its canonical endpoint-identification map; no connectivity, endpoint-closure, parallel-set,
root, non-loop, or flow hypothesis is assumed.
-/
lemma contract_vertex_mem {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (u : α)
    (hu : u ∈ G.toGraph.vertexSet) :
    identifyEndsMap G S u ∈ (contractEdgeSet G S).toGraph.vertexSet := by
  have hvertex :
      (contractEdgeSet G S).toGraph.vertexSet =
        identifyEndsMap G S '' G.toGraph.vertexSet := by
    change (Graph.deleteEdges
      (Graph.map (identifyEndsMap G S) G.toGraph) S).vertexSet =
        identifyEndsMap G S '' G.toGraph.vertexSet
    rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_map]
  rw [hvertex]
  exact (Set.mem_image (identifyEndsMap G S) G.toGraph.vertexSet
    (identifyEndsMap G S u)).2 ⟨u, hu, rfl⟩
