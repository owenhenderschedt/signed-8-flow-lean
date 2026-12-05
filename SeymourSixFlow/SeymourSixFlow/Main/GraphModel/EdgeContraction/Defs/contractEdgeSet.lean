-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsMap
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsRel
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `S : Set β` be an arbitrary set of edge labels.
The public definition `contractEdgeSet G S` is the `FiniteDirectedMultigraph` whose vertex type is
the quotient type supplied by `identifyEndsMap G S` and whose global edge type remains `β`.

Its underlying graph is exactly
```
Graph.deleteEdges (Graph.map (identifyEndsMap G S) G.toGraph) S
```
The `Graph.map` step sends every endpoint of every edge through the canonical quotient map, so the
two ends of each edge in `S` are identified. The subsequent `Graph.deleteEdges` step removes the
original labels in `S` from the edge set, so those contracted edges are not retained as loops. The
source and target functions of the rewrapped directed multigraph are obtained by postcomposition:
```
e ↦ identifyEndsMap G S (G.source e)
e ↦ identifyEndsMap G S (G.target e)
```
respectively, on the retained global edge labels.

Thus `contractEdgeSet G S` preserves the original edge-label type and directed endpoint data while
implementing the source notation \\(G/S\\); the same construction applies to \\(G_i = G/E_i\\) and
to the nested contractions \\(G_1 = G/E(H)\\) and \\(G_2 = G_1/S\\). The definition is for arbitrary
`S`, not only for parallel sets. It is only this graph construction: it does not state incidence,
contracted-vertex, loop, or parallel-bundle lemmas, and it does not introduce flows,
2-edge-connectivity, or `G-u`.
-/
def contractEdgeSet {α β : Type*} (G : FiniteDirectedMultigraph α β) (S : Set β) :
    FiniteDirectedMultigraph
      (Quotient
        ⟨identifyEndsRel G S, by
          simpa [identifyEndsRel] using
            (Relation.EqvGen.is_equivalence
              (r := fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y))⟩)
      β where
  toGraph := Graph.deleteEdges (Graph.map (identifyEndsMap G S) G.toGraph) S
  source := fun e => identifyEndsMap G S (G.source e)
  target := fun e => identifyEndsMap G S (G.target e)
  isLink_source_target := by
    intro e he
    have he' :
        e ∈ (Graph.map (identifyEndsMap G S) G.toGraph).edgeSet ∧ e ∉ S := by
      simpa [Graph.deleteEdges] using he
    have heG : e ∈ G.toGraph.edgeSet := by
      simpa [Graph.map] using he'.1
    change
      (Graph.map (identifyEndsMap G S) G.toGraph).IsLink e
          (identifyEndsMap G S (G.source e))
          (identifyEndsMap G S (G.target e)) ∧ e ∉ S
    exact ⟨(G.isLink_source_target e heG).map (identifyEndsMap G S), he'.2⟩
  vertexSet_finite := by
    change Set.Finite ((identifyEndsMap G S) '' G.toGraph.vertexSet)
    exact G.vertexSet_finite.image (identifyEndsMap G S)
  edgeSet_finite := by
    change Set.Finite (G.toGraph.edgeSet \ S)
    exact G.edgeSet_finite.sdiff
