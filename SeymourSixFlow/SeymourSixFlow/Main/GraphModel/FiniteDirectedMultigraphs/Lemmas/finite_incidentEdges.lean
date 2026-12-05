-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Defs.incidentEdges
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Types.FiniteDirectedMultigraph
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `u : α`. Then

`Set.Finite (incidentEdges G u)`.

That is, the incidence set `δ(u)` is a finite set of edges, using that all graphs in the paper are
finite and that `G` has a finite edge set. This lemma does not address finiteness of the out-star or
in-star.
-/
lemma finite_incidentEdges {α β : Type*} (G : FiniteDirectedMultigraph α β)
    (u : α) :
    Set.Finite (incidentEdges G u) := by
  have hsub : incidentEdges G u ⊆ G.toGraph.edgeSet := by
    unfold incidentEdges
    exact Graph.incidenceSet_subset_edgeSet (G := G.toGraph) u
  exact Set.Finite.subset G.edgeSet_finite hsub
