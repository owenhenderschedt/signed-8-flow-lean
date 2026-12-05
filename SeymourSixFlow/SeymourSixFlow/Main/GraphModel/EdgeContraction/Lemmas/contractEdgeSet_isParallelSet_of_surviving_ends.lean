-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Prelude
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Data.Set.Card
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.IsParallelSet
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.contractEdgeSet
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Defs.identifyEndsMap
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_edge_mem_iff
import SeymourSixFlow.Main.GraphModel.EdgeContraction.Lemmas.contractEdgeSet_isLink_of_mem
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

Let `G : FiniteDirectedMultigraph α β` and let `P S : Set β`. Assume that `IsParallelSet G P`.
Suppose there are vertices `u v : α` witnessing the two common ends of `P`, so that
```
u ≠ v
∀ e ∈ P, G.toGraph.IsLink e u v
```
and suppose that the quotient images of these ends remain distinct:
```
identifyEndsMap G S u ≠ identifyEndsMap G S v
```
If the parallel edge set is disjoint from the contracted set,
```
P ∩ S = ∅
```
then
```
IsParallelSet (contractEdgeSet G S) P
```

In other words, every edge label in `P` survives deletion, and all of its edges still link the same
two distinct quotient vertices in `contractEdgeSet G S`. The theorem applies to arbitrary `S`; the
explicit distinctness of the quotient images prevents the common ends from collapsing into a loop.
It makes no unconditional parallel-preservation claim and introduces no flow, cut, connectivity, or
`G-u` conclusion.
-/
lemma contractEdgeSet_isParallelSet_of_surviving_ends {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (P S : Set β)
    (hP : IsParallelSet G P) (u v : α) (huv : u ≠ v)
    (hlinks : ∀ e ∈ P, G.toGraph.IsLink e u v)
    (hmap : identifyEndsMap G S u ≠ identifyEndsMap G S v)
    (hdisjoint : P ∩ S = ∅) :
    IsParallelSet (contractEdgeSet G S) P := by
  unfold IsParallelSet at hP ⊢
  rcases hP with ⟨hPsub, hPcard, _⟩
  have hnotS : ∀ e ∈ P, e ∉ S := by
    intro e heP heS
    have hePS : e ∈ P ∩ S := ⟨heP, heS⟩
    rw [hdisjoint] at hePS
    exact hePS
  have hmap' : identifyEndsMap G S u ≠ identifyEndsMap G S v := by
    intro hEq
    rcases eq_or_ne u v with huv' | huv'
    · exact (huv huv').elim
    · exact hmap hEq
  refine
    ⟨?_, hPcard, identifyEndsMap G S u, identifyEndsMap G S v, hmap', ?_⟩
  · intro e heP
    exact (contractEdgeSet_edge_mem_iff G S e).2
      ⟨hPsub heP, hnotS e heP⟩
  · intro e heP
    have heG : e ∈ G.toGraph.edgeSet := hPsub heP
    have heS : e ∉ S := hnotS e heP
    change
      (Graph.deleteEdges (Graph.map (identifyEndsMap G S) G.toGraph) S).IsLink e
        (identifyEndsMap G S u) (identifyEndsMap G S v)
    rw [Graph.deleteEdges_isLink]
    exact ⟨(hlinks e heP).map (identifyEndsMap G S), heS⟩
