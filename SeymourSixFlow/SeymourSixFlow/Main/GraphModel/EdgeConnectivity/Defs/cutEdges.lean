-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeConnectivity.Prelude
import Mathlib.Combinatorics.Graph.Basic
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `X Y : Set α`. The set of `X`--`Y` edges of `G`,
written `cutEdges G X Y`, is the set of edges `e : β` for which there exist vertices `x ∈ X` and `y
∈ Y` with `G.toGraph.IsLink e x y`:

`cutEdges G X Y = { e | ∃ x y, G.toGraph.IsLink e x y ∧ x ∈ X ∧ y ∈ Y }`.

This is Diestel's `E(X,Y)` and the source notation `E(V_1,V_2)` at paper/short6flow.tex L116. The
sets `X` and `Y` are arbitrary sets of the vertex type: they are not required to be disjoint,
complementary, or a partition of `G.toGraph.vertexSet`. Membership is decided by the undirected
incidence predicate `Graph.IsLink` of the underlying `Graph`, which is symmetric, so the
construction is orientation-invariant and does not use `G.source` or `G.target`. It does not use
walks, `SimpleGraph`, or a connectivity predicate.
-/
def cutEdges {α β : Type*} (G : FiniteDirectedMultigraph α β) (X Y : Set α) : Set β :=
  { e | ∃ x y, G.toGraph.IsLink e x y ∧ x ∈ X ∧ y ∈ Y }
