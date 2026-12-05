-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Card
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `S : Set β`. The predicate `IsParallelSet G S`
holds if and only if all of the following are true:

- `S ⊆ G.toGraph.edgeSet`;
- `1 < S.ncard`;
- there exist vertices `u v : α` with `u ≠ v` such that every edge `e ∈ S` is incident to exactly
these two vertices: `G.toGraph.IsLink e u v`, equivalently `{G.source e, G.target e} = {u, v}`.
Because `u ≠ v`, each such edge is a non-loop at each end: `G.toGraph.IsNonloopAt e u` and
`G.toGraph.IsNonloopAt e v`.

Thus `S` is a set of at least two edges sharing the same two distinct ends (loops excluded). A
common orientation of the edges of `S` is not required: `Graph.IsLink` is undirected, and the maps
`source` and `target` of `G` may send different edges of `S` in either direction between `u` and
`v`.

`IsParallelSet` is a predicate on an existing graph and edge set; it does not construct a new graph.
-/
def IsParallelSet {α β : Type*} (G : FiniteDirectedMultigraph α β) (S : Set β) : Prop :=
  S ⊆ G.toGraph.edgeSet ∧
    1 < S.ncard ∧
    ∃ u v : α, u ≠ v ∧ ∀ e ∈ S, G.toGraph.IsLink e u v
