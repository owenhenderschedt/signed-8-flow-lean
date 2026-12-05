-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude
import Mathlib.Logic.Relation
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsMap
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsRel
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β`, let `S : Set β` be arbitrary, and let `e : β`. If
```
e ∈ G.toGraph.edgeSet ∧ e ∈ S
```
then
```
identifyEndsMap G S (G.source e) =
  identifyEndsMap G S (G.target e)
```

The two directed ends of every edge label in `S` that is an edge of `G` lie in the same equivalence
class for the accepted relation `identifyEndsRel G S`: the relation contains the generating pair
supplied by that edge, and `identifyEndsMap G S` sends related vertices to the same quotient class.
This holds for arbitrary `S`; it assumes neither a parallel set nor any condition about loops,
flows, or connectivity. The lemma does not refer to `contractEdgeSet`.
-/
lemma identifyEndsMap_source_eq_target_of_mem {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β) (e : β)
    (h : e ∈ G.toGraph.edgeSet ∧ e ∈ S) :
    identifyEndsMap G S (G.source e) =
      identifyEndsMap G S (G.target e) := by
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ ⟨e, h.2, G.isLink_source_target e h.1⟩
