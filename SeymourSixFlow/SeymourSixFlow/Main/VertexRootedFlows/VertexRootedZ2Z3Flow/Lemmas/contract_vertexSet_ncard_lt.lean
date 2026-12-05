-- lean-constellation: managed-imports-begin
import SeymourSixFlow.Main.VertexRootedFlows.VertexRootedZ2Z3Flow.Prelude
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Operations
-- lean-constellation: managed-imports-end

-- lean-constellation: declaration-source-begin

/--
# lean-constellation target

For every finite directed multigraph G with vertex type α and edge type β, and every edge-label set
S ⊆ β, suppose there exist an edge e ∈ S and distinct vertices x, y : α such that e ∈
G.toGraph.edgeSet and G.toGraph.IsLink(e, x, y). Then contracting S strictly decreases the
cardinality of the vertex set:
(contractEdgeSet(G, S)).toGraph.vertexSet.ncard < G.toGraph.vertexSet.ncard.

The non-loop-edge witness e ∈ S, together with its distinct linked endpoints x and y, is an explicit
hypothesis. No endpoint-closure, parallel-set, root, connectivity, SimpleGraph, or integer-flow
hypothesis is assumed.
-/
lemma contract_vertexSet_ncard_lt {α β : Type*}
    (G : FiniteDirectedMultigraph α β) (S : Set β)
    (h_witness :
      ∃ e ∈ S, ∃ x y : α,
        x ≠ y ∧ e ∈ G.toGraph.edgeSet ∧ G.toGraph.IsLink e x y) :
    (contractEdgeSet G S).toGraph.vertexSet.ncard <
      G.toGraph.vertexSet.ncard := by
  classical
  rcases h_witness with ⟨e, heS, x, y, hxy, heG, hlink⟩
  let q := identifyEndsMap G S
  have hxV : x ∈ G.toGraph.vertexSet := hlink.left_mem
  have hyV : y ∈ G.toGraph.vertexSet := hlink.right_mem
  have hqxy : q x = q y := by
    have heq := identifyEndsMap_source_eq_target_of_mem G S e ⟨heG, heS⟩
    rcases hlink.eq_and_eq_or_eq_and_eq (G.isLink_source_target e heG) with h | h
    · simpa [q, h.1, h.2] using heq
    · simpa [q, h.1, h.2] using heq.symm
  have hvertex :
      (contractEdgeSet G S).toGraph.vertexSet = q '' G.toGraph.vertexSet := by
    change (Graph.deleteEdges (Graph.map q G.toGraph) S).vertexSet =
      q '' G.toGraph.vertexSet
    rw [Graph.vertexSet_deleteEdges, Graph.vertexSet_map]
  let Vminus : Set α := G.toGraph.vertexSet \ {y}
  have hVminusfinite : Vminus.Finite := by
    dsimp [Vminus]
    exact G.vertexSet_finite.sdiff
  have hxminus : x ∈ Vminus := by
    refine ⟨hxV, ?_⟩
    simpa only [Set.mem_singleton_iff] using hxy
  have himage : q '' G.toGraph.vertexSet = q '' Vminus := by
    apply Set.Subset.antisymm
    · intro z hz
      rcases (Set.mem_image q G.toGraph.vertexSet z).1 hz with ⟨v, hv, rfl⟩
      by_cases hvy : v = y
      · subst v
        exact (Set.mem_image q Vminus (q y)).2 ⟨x, hxminus, hqxy⟩
      · apply (Set.mem_image q Vminus (q v)).2
        refine ⟨v, ?_, rfl⟩
        refine ⟨hv, ?_⟩
        simpa only [Set.mem_singleton_iff] using hvy
    · intro z hz
      rcases (Set.mem_image q Vminus z).1 hz with ⟨v, hv, rfl⟩
      exact (Set.mem_image q G.toGraph.vertexSet (q v)).2 ⟨v, hv.1, rfl⟩
  have hdiff_toFinset :
      hVminusfinite.toFinset = G.vertexSet_finite.toFinset.erase y := by
    have hsingleton : ({y} : Set α).Finite := by simp
    have h := Set.Finite.toFinset_sdiff G.vertexSet_finite hsingleton hVminusfinite
    simpa [Vminus, Finset.erase_eq] using h
  have hyfin : y ∈ G.vertexSet_finite.toFinset :=
    G.vertexSet_finite.mem_toFinset.mpr hyV
  have hstrict : Vminus.ncard < G.toGraph.vertexSet.ncard := by
    calc
      Vminus.ncard = hVminusfinite.toFinset.card :=
        Set.ncard_eq_toFinset_card Vminus hVminusfinite
      _ = (G.vertexSet_finite.toFinset.erase y).card := by rw [← hdiff_toFinset]
      _ < G.vertexSet_finite.toFinset.card := Finset.card_erase_lt_of_mem hyfin
      _ = G.toGraph.vertexSet.ncard :=
        (Set.ncard_eq_toFinset_card G.toGraph.vertexSet G.vertexSet_finite).symm
  calc
    (contractEdgeSet G S).toGraph.vertexSet.ncard =
        (q '' G.toGraph.vertexSet).ncard := by rw [hvertex]
    _ = (q '' Vminus).ncard := by rw [himage]
    _ ≤ Vminus.ncard := Set.ncard_image_le hVminusfinite
    _ < G.toGraph.vertexSet.ncard := hstrict
