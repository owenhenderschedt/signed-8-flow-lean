-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finite.Defs
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

A finite directed multigraph is a structure `FiniteDirectedMultigraph α β`, parameterized by a
vertex type `α` and a global edge type `β`, representing the paper's standing finite directed graph
\(G=(V,E)\) in which loops and multiple edges are allowed.

It comprises the following data and axioms, and nothing further:

- An underlying Mathlib `Graph α β`, written `toGraph`. The vertex set of \(G\) is the structure
field `toGraph.vertexSet`, the edge set is the structure field `toGraph.edgeSet`, and incidence of
an edge with a pair of ends is the structure field `toGraph.IsLink`. This `Graph` is the carrier;
the structure does not use `SimpleGraph`, `Digraph`, or `Quiver`.
- Maps `source : β → α` and `target : β → α` on the global edge type, recording the initial vertex
and the terminal vertex of each edge.
- Compatibility with undirected incidence: for every `e ∈ toGraph.edgeSet`, one has `toGraph.IsLink
e (source e) (target e)`.
- Finiteness: `Set.Finite toGraph.vertexSet` and `Set.Finite toGraph.edgeSet`.

Thus for each actual edge `e` of \(G\), the vertices `source e` and `target e` are the two ends of
`e` in `toGraph` (the same vertex when `e` is a loop). Distinct labels in `β` may share the same
ends, so multiple edges are allowed. Because `Graph.IsLink` is symmetric, the maps `source` and
`target` supply the orientation of \(G\). The maps are defined on all of `β`; the `IsLink`
constraint is required only on `toGraph.edgeSet`.

This structure is only the finite directed multigraph carrier: it does not include flow values,
connectivity or cut data, contraction, or the incidence sets \(\delta^+(v)\), \(\delta^-(v)\), and
\(\delta(u)\).
-/
structure FiniteDirectedMultigraph (α β : Type*) where
  toGraph : Graph α β
  source : β → α
  target : β → α
  isLink_source_target :
    ∀ e ∈ toGraph.edgeSet, toGraph.IsLink e (source e) (target e)
  vertexSet_finite : Set.Finite toGraph.vertexSet
  edgeSet_finite : Set.Finite toGraph.edgeSet
