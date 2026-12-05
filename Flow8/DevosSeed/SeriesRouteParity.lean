import Flow8.DevosSeed.ClaimSixRoutes

/-! Route parity is additive across disjoint fibres. Changing one route
changes exactly its own summand, so any flexible fibre fixes the sign. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {B F : Finset E} {X : Finset (G.supportComponent B)}

lemma disjoint_route_supports (R : ∀ k : ↥X, G.QuotientRoute B F k) {k j : ↥X} (h : k ≠ j) :
    Disjoint (R k).walk.edges.toFinset (R j).walk.edges.toFinset := by
  apply Finset.disjoint_left.mpr
  intro e hk hj
  apply h
  apply Subtype.ext
  exact ((R k).confined _ ((R k).walk.end_mem_vertices_of_edge (List.mem_toFinset.mp hk) false)).symm.trans
    ((R j).confined _ ((R j).walk.end_mem_vertices_of_edge (List.mem_toFinset.mp hj) false))

lemma parity_biUnion_of_disjoint {K : Type*} (S : Finset K) (D : K → Finset E)
    (hd : ∀ k ∈ S, ∀ j ∈ S, k ≠ j → Disjoint (D k) (D j)) :
    G.negativeParityOn (S.biUnion D) = ∑ k ∈ S, G.negativeParityOn (D k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hk,G.negativeParityOn_union]
    · rw [ih (fun x hx y hy hxy => hd x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)]
    · apply Finset.disjoint_left.mpr
      intro e he h'
      obtain ⟨j,hj,hD⟩ := Finset.mem_biUnion.mp h'
      exact Finset.disjoint_left.mp (hd _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hj)
        (fun h => hk (h.symm ▸ hj))) he hD

theorem parity_route_edges (R : ∀ k : ↥X, G.QuotientRoute B F k) (hD : Disjoint B F) :
    G.negativeParityOn (G.routeEdges R ∪ F) =
      (∑ k : ↥X, G.negativeParityOn (R k).walk.edges.toFinset) + G.negativeParityOn F := by
  classical
  rw [G.negativeParityOn_union (hD.mono_left (G.routeEdges_subset R))]
  congr 1
  unfold routeEdges
  have hU : X.attach = (Finset.univ : Finset ↥X) := Finset.eq_univ_of_forall (fun k => Finset.mem_attach X k)
  rw [hU]
  exact G.parity_biUnion_of_disjoint _ _ (fun a _ b _ hn => G.disjoint_route_supports R hn)

/-- Adjust just the chosen fibre, without changing either marked route. -/
theorem exists_parity_adjusted_routes (R : ∀ k : ↥X, G.QuotientRoute B F k) (hD : Disjoint B F)
    (k : ↥X) (hFlexible : ∀ p : ZMod 2, ∃ S : G.QuotientRoute B F k,
      G.negativeParityOn S.walk.edges.toFinset = p) (p : ZMod 2) :
    ∃ T : ∀ j : ↥X, G.QuotientRoute B F j,
      (∀ j, j ≠ k → T j = R j) ∧ G.negativeParityOn (G.routeEdges T ∪ F) = p := by
  classical
  let s := ∑ j ∈ (Finset.univ : Finset ↥X).erase k, G.negativeParityOn (R j).walk.edges.toFinset
  obtain ⟨U,hU⟩ := hFlexible (p - (s + G.negativeParityOn F))
  let T := Function.update R k U
  have hRest (j : ↥X) (hj : j ≠ k) : T j = R j := Function.update_of_ne hj U R
  have hSum : (∑ j ∈ (Finset.univ : Finset ↥X).erase k, G.negativeParityOn (T j).walk.edges.toFinset) = s := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hRest j (Finset.mem_erase.mp hj).1]
  have hK : T k = U := Function.update_self k U R
  refine ⟨T,hRest,?_⟩
  rw [G.parity_route_edges T hD, ← Finset.sum_erase_add _ _ (Finset.mem_univ k),hSum,hK,hU]
  ring

end Flow8.SignedGraph
