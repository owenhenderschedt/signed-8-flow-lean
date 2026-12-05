-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude
import Mathlib.Combinatorics.Graph.Basic
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Types.FiniteDirectedMultigraph
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `v : α`. The in-star `δ⁻(v)`, written `inStar G
v`, is the set of edges of `G` whose terminal vertex is `v`:

`inStar G v = { e ∈ G.toGraph.edgeSet | G.target e = v }`.

This selects from the accepted carrier's underlying `Graph` edge set by the existing `target` map on
the global edge type (the paper's terminal vertex). It does not introduce a second orientation, and
it does not include flow or cut data.
-/
def inStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) : Set β :=
  { e ∈ G.toGraph.edgeSet | G.target e = v }
