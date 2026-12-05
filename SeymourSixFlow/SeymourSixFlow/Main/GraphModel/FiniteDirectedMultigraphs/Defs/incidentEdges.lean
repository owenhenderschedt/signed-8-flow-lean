-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude
import Mathlib.Combinatorics.Graph.Basic
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Types.FiniteDirectedMultigraph
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `u : α`. The incidence set `δ(u)`, written
`incidentEdges G u`, is the set of edges incident to vertex `u`:

`incidentEdges G u = G.toGraph.incidenceSet u`.

This is Mathlib's undirected incidence set `Graph.incidenceSet` of the accepted carrier's underlying
`Graph`, on the global edge type. It is not a directed construction from the source or target maps,
and it does not include contraction `G/S`.
-/
def incidentEdges {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α) : Set β :=
  G.toGraph.incidenceSet u
