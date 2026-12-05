-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude
import Mathlib.Combinatorics.Graph.Basic
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Defs.inStar
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Types.FiniteDirectedMultigraph
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β`, let `v : α`, and let `e : β`. Then

`e ∈ inStar G v ↔ e ∈ G.toGraph.edgeSet ∧ G.target e = v`.

That is, `e` lies in `δ⁻(v)` if and only if `e` is an edge of `G` whose terminal vertex is `v`,
unfolding the accepted `inStar` definition and the carrier's `target` map. This lemma does not
address finiteness or the out-star.
-/
lemma mem_inStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) (e : β) :
    e ∈ inStar G v ↔ e ∈ G.toGraph.edgeSet ∧ G.target e = v := by
  unfold inStar
  rfl
