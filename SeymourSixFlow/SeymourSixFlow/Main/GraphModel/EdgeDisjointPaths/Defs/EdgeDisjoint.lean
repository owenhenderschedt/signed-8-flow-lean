-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Prelude
import Mathlib.Order.Disjoint
import SeymourSixFlow.Main.GraphModel.EdgeDisjointPaths.Defs.pathEdgeSet
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For a finite directed multigraph G and two EdgePaths p and q over G, EdgeDisjoint p q means that
their finite global edge-label supports are disjoint: EdgeDisjoint p q holds exactly when Disjoint
(pathEdgeSet p) (pathEdgeSet q). Equivalently, no global edge label occurs in both paths'
pathEdgeSet Finsets. This compares edge identities in G's global edge type, so distinct parallel
edges are not identified merely because they have the same endpoints, while traversing the same loop
label in both paths is a collision. The relation is independent of the stored orientation and of
endpoint-only or SimpleGraph edge relations, and it adds no reachability or connectivity assumption.
-/
def EdgeDisjoint {α β : Type*} {G : FiniteDirectedMultigraph α β}
    (p q : EdgePath G) : Prop :=
  Disjoint (pathEdgeSet p) (pathEdgeSet q)
