import Flow8.DevosSeed.LLZBridgeTree

/-! Contracting each bridge tree keeps the total degree of its unique
core representative, because every other vertex is degree two. -/
namespace Flow8.SignedGraph

open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem positiveBridge_fibre_boundary_card
    {A : Finset E} {t : Option (ZMod 2)}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hm : G.IsMinimumSignatureOn A) (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hN : 2 ≤ G.negCount A)
    {U : Finset V} (hUW : U ⊆ G.wateringVertices A)
    (hConn : G.ConnectedOn (G.positiveCycleCore A) U)
    (hPu : G.positiveCycleCore A ⊆ G.edgesInside (G.positiveCycleCore A) U)
    (hCub : ∀ v, G.subgraphDegree A v = 3 → v ∈ U)
    {w : V} (hw : w ∈ U) :
    (G.boundaryOn A (G.componentShore (G.positiveBridges A) (G.wateringVertices A)
      (G.supportComponentOf (G.positiveBridges A) w))).card = G.subgraphDegree A w := by
  classical
  let W := G.wateringVertices A
  let P := G.positiveCycleCore A
  let B := G.positiveOn A
  let F := G.positiveBridges A
  let S := G.componentShore F W (G.supportComponentOf F w)
  let I := G.edgesInside F S
  have hAW : A ⊆ G.edgesInside A W := MinimalBadWatering.active_inside
  have hPosConn := G.positiveOn_connected hm hAW bad.connected_active
  have hFend (e : E) (he : e ∈ F) (b : Bool) : G.vertex e b ∈ W :=
    G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end
      (G.mem_positiveOn.mp (G.mem_positiveBridges.mp he).1).1 b)
  have hwS : w ∈ S := G.mem_componentShore.mpr ⟨hUW hw,rfl⟩
  have hIConn : G.ConnectedOn I S := G.connectedOn_componentShore hFend ⟨w,hwS⟩
  have hISS : I ⊆ G.edgesInside I S := fun e he =>
    G.mem_edgesInside.mpr ⟨he,(G.mem_edgesInside.mp he).2⟩
  have hIbr (e : E) (he : e ∈ I) :
      ¬ (G.underlyingOn (↑(I.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true) := by
    intro h
    have heF := (G.mem_edgesInside.mp he).1
    apply (G.mem_positiveBridges.mp heF).2
    exact h.mono' (G.underlyingOn_mono_finite (Finset.erase_subset_erase _
      (fun f hf => (G.mem_positiveBridges.mp (G.mem_edgesInside.mp hf).1).1)))
  have hTree := G.card_add_one_of_connected_all_bridges hISS hIConn hIbr
  have hInside : G.edgesInside A S = I := by
    ext e
    simp only [I,G.mem_edgesInside]
    constructor
    · rintro ⟨he,he0,he1⟩
      have hR : (G.underlyingOn (↑F : Set E)).Reachable (G.vertex e false) (G.vertex e true) :=
        SimpleGraph.ConnectedComponent.exact ((G.mem_componentShore.mp he0).2.trans
          (G.mem_componentShore.mp he1).2.symm)
      have hPos : ¬ G.negative e := by
        intro hn
        exact G.negative_ends_not_positiveBridge_reachable hm bad.bridgelessOn hAW hPosConn
          bad.shrubbery.subcubic hNo hN he hn hR
      have heB : e ∈ B := G.mem_positiveOn.mpr ⟨he,hPos⟩
      have hnP : e ∉ P := by
        intro heP
        have hEP := (G.mem_edgesInside.mp (hPu heP)).2
        exact bad.loopless he (G.eq_of_positiveBridge_reachable_between_core hConn hEP.1 hEP.2 hR)
      exact ⟨Finset.mem_sdiff.mpr ⟨heB,hnP⟩,he0,he1⟩
    · rintro ⟨he,he0,he1⟩
      exact ⟨(G.mem_positiveOn.mp (G.mem_positiveBridges.mp he).1).1,he0,he1⟩
  have hOthers (v : V) (hv : v ∈ S.erase w) : G.subgraphDegree A v = 2 := by
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hv
    have h := G.mem_componentShore.mp hs
    have hDm := bad.active_min_degree_two h.1
    have hDp := bad.shrubbery.subcubic v
    by_contra hNe
    have hCu : G.subgraphDegree A v = 3 := by omega
    exact hne (G.eq_of_positiveBridge_reachable_between_core hConn (hCub _ hCu) hw
      (SimpleGraph.ConnectedComponent.exact h.2))
  have hsum : (∑ v ∈ S.erase w, G.subgraphDegree A v) = (S.card - 1) * 2 := by
    calc
      _ = ∑ _ ∈ S.erase w, (2 : ℕ) := Finset.sum_congr rfl hOthers
      _ = _ := by simp [Finset.card_erase_of_mem hwS]
  have hBoundary := G.sum_subgraphDegree_eq_inside_boundary A S
  rw [← Finset.sum_erase_add S (G.subgraphDegree A) hwS,hsum,hInside] at hBoundary
  change (G.boundaryOn A S).card = G.subgraphDegree A w
  omega

end Flow8.SignedGraph
