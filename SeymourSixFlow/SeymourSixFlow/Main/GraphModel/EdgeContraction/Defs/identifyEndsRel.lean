-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Logic.Relation
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G` be a `FiniteDirectedMultigraph α β` and let `S : Set β`. Let `r : α → α → Prop` be the
generating relation on vertices given by the undirected ends of edges in `S`:

`r x y := ∃ e ∈ S, G.toGraph.IsLink e x y`.

For each `e ∈ S` that also lies in `G.toGraph.edgeSet`, `Graph.exists_isLink_of_mem_edgeSet`
supplies ends `x`, `y` with `G.toGraph.IsLink e x y`. Equivalently, `r x y` holds when some such `e`
has `{G.source e, G.target e} = {x, y}`.

The relation `identifyEndsRel G S` is `Relation.EqvGen r`, the equivalence closure of `r`.

This relation is defined for an arbitrary set `S` of edge labels, not only a parallel set. It
identifies both ends of each edge of `S` and is the smallest equivalence relation containing those
generating pairs. Labels in `S` that are not edges of `G` contribute no generating pairs.

`identifyEndsRel` is a relation on vertices. It is the vertex-identification used by the source
constructions \(G/S\), \(G_i = G/E_i\), and \(G_1 = G/E(H)\). It does not construct a quotient type,
a `Graph.map`, a rewrapped `FiniteDirectedMultigraph`, or the contracted graph itself.
-/
def identifyEndsRel {α β : Type*} (G : FiniteDirectedMultigraph α β) (S : Set β) :
    α → α → Prop :=
  Relation.EqvGen fun x y => ∃ e ∈ S, G.toGraph.IsLink e x y
