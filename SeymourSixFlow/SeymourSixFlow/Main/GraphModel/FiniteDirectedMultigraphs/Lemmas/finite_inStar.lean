-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Defs.inStar
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Lemmas.mem_inStar
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Types.FiniteDirectedMultigraph
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `v : α`. Then

`Set.Finite (inStar G v)`.

That is, the in-star `δ⁻(v)` is a finite set of edges, using that all graphs in the paper are finite
and that `G` has a finite edge set. This lemma does not address finiteness of the out-star or of
`incidentEdges`.
-/
lemma finite_inStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) :
    Set.Finite (inStar G v) := by
  have hsub : inStar G v ⊆ G.toGraph.edgeSet := by
    intro e he
    exact ((mem_inStar G v e).mp he).1
  exact Set.Finite.subset G.edgeSet_finite hsub
