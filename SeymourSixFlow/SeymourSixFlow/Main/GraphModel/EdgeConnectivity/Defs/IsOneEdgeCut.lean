-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Disjoint
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Defs.cutEdges
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `e : β`. The predicate `IsOneEdgeCut G e` holds
if and only if there exist nonempty disjoint sets `V1 V2 : Set α` whose union is
`G.toGraph.vertexSet` such that `cutEdges G V1 V2 = {e}`:

`IsOneEdgeCut G e ↔ ∃ V1 V2, V1.Nonempty ∧ V2.Nonempty ∧ Disjoint V1 V2 ∧ V1 ∪ V2 =
G.toGraph.vertexSet ∧ cutEdges G V1 V2 = {e}`.

This is the source 1-edge-cut `E(V_1,V_2)={e}` at paper/short6flow.tex L116 and Diestel's singleton
cut `F=E(V_1,V_2)` with `|F|=1`. It is the contract interface equivalently a cut-edge/bridge, stated
in this partition form from committed `cutEdges`. It does not require walks, that `e` is given as a
path-separator, or `SimpleGraph.IsBridge`. Because `cutEdges` uses undirected `Graph.IsLink`, the
predicate is orientation-invariant on the underlying `Graph`.
-/
def IsOneEdgeCut {α β : Type*} (G : FiniteDirectedMultigraph α β) (e : β) : Prop :=
  ∃ (V1 V2 : Set α),
    V1.Nonempty ∧ V2.Nonempty ∧ Disjoint V1 V2 ∧
      V1 ∪ V2 = G.toGraph.vertexSet ∧ cutEdges G V1 V2 = {e}
