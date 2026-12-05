-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude
import Mathlib.Combinatorics.Graph.Basic
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Defs.outStar
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Types.FiniteDirectedMultigraph
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β`, let `v : α`, and let `e : β`. Then

`e ∈ outStar G v ↔ e ∈ G.toGraph.edgeSet ∧ G.source e = v`.

That is, `e` lies in `δ⁺(v)` if and only if `e` is an edge of `G` whose initial vertex is `v`,
unfolding the accepted `outStar` definition and the carrier's `source` map. This lemma does not
address finiteness or the in-star.
-/
lemma mem_outStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) (e : β) :
    e ∈ outStar G v ↔ e ∈ G.toGraph.edgeSet ∧ G.source e = v := by
  unfold outStar
  rfl
