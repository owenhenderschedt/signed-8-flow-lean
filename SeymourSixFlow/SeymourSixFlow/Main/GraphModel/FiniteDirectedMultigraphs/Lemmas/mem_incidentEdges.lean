-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude
import Mathlib.Combinatorics.Graph.Basic
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Defs.incidentEdges
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Types.FiniteDirectedMultigraph
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β`, let `u : α`, and let `e : β`. Then

`e ∈ incidentEdges G u ↔ G.toGraph.Inc e u`,

and equivalently

`e ∈ incidentEdges G u ↔ e ∈ G.toGraph.incidenceSet u`.

That is, `e` lies in `δ(u)` if and only if `e` is incident to `u` in the accepted carrier's
underlying `Graph`, matching `Graph.mem_incidenceSet` on `incidentEdges G u = G.toGraph.incidenceSet
u`. This lemma does not address finiteness or containment between stars.
-/
lemma mem_incidentEdges {α β : Type*} (G : FiniteDirectedMultigraph α β) (u : α)
    (e : β) :
    (e ∈ incidentEdges G u ↔ G.toGraph.Inc e u) ∧
      (e ∈ incidentEdges G u ↔ e ∈ G.toGraph.incidenceSet u) := by
  unfold incidentEdges
  exact ⟨Graph.mem_incidenceSet u e, Iff.rfl⟩
