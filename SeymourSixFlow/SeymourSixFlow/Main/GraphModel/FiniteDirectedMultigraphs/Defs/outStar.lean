-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Prelude
import Mathlib.Combinatorics.Graph.Basic
import SeymourSixFlow.Main.GraphModel.FiniteDirectedMultigraphs.Types.FiniteDirectedMultigraph
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `v : α`. The out-star `δ⁺(v)`, written `outStar
G v`, is the set of edges of `G` whose initial vertex is `v`:

`outStar G v = { e ∈ G.toGraph.edgeSet | G.source e = v }`.

This selects from the accepted carrier's underlying `Graph` edge set by the existing `source` map on
the global edge type (the paper's initial vertex). It does not introduce a second orientation, and
it does not include flow or cut data.
-/
def outStar {α β : Type*} (G : FiniteDirectedMultigraph α β) (v : α) : Set β :=
  { e ∈ G.toGraph.edgeSet | G.source e = v }
