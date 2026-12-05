-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Defs
import Mathlib.Order.Disjoint
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.cutEdges
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β`. The predicate `IsTwoEdgeConnected G` holds if and only
if every pair of nonempty disjoint sets `V1 V2 : Set α` whose union is `G.toGraph.vertexSet`
satisfies `|cutEdges G V1 V2| ≥ 2`:

`IsTwoEdgeConnected G ↔ ∀ V1 V2, V1.Nonempty → V2.Nonempty → Disjoint V1 V2 → V1 ∪ V2 =
G.toGraph.vertexSet → 2 ≤ (cutEdges G V1 V2).ncard`.

This is the 2-edge-connected hypothesis of the Seymour theorem and of theorem main at
paper/short6flow.tex L100 and L110, in Diestel's `λ(G)≥2` partition form. If `G.toGraph.vertexSet`
is a singleton, no such pair `V1, V2` exists, so the predicate holds vacuously, matching the trivial
`|V|=1` base at L114; Diestel's side-condition `|G|>1` is not copied. The bound is at least two
cut-edges, not three. The predicate consumes committed `cutEdges` (undirected `Graph.IsLink`), so it
is orientation-invariant on the underlying `Graph`. It does not use walks or
`SimpleGraph.IsEdgeConnected`.
-/
def IsTwoEdgeConnected {α β : Type*} (G : FiniteDirectedMultigraph α β) : Prop :=
  ∀ (V1 V2 : Set α),
    V1.Nonempty → V2.Nonempty → Disjoint V1 V2 →
      V1 ∪ V2 = G.toGraph.vertexSet → 2 ≤ (cutEdges G V1 V2).ncard
