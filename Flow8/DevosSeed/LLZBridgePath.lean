import Flow8.DevosSeed.LLZBridgeTheta

/-! A positive bridge of the minimum bad graph belongs to the positive
part of a subdivided negative edge. The removed shore consists solely
of degree-two vertices. -/
namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem outside_eq_inside_compl_on_support {A : Finset E} {W S : Finset V}
    (hAw : A ⊆ G.edgesInside A W) :
    G.outsideSupport A S = G.edgesInside A (W \ S) := by
  classical
  ext e
  simp only [outsideSupport,Finset.mem_filter,G.mem_edgesInside, Finset.mem_sdiff]
  constructor
  · rintro ⟨he,he0,he1⟩
    have h := (G.mem_edgesInside.mp (hAw he)).2
    exact ⟨he,⟨h.1,he0⟩,h.2,he1⟩
  · tauto

theorem balanced_inside_of_theta_outside_of_no_packing
    {A : Finset E} {S : Finset V}
    (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hOut : G.UnbalancedThetaOn (G.outsideSupport A S)) :
    G.BalancedOn (G.edgesInside A S) := by
  by_contra! hn
  obtain ⟨C,X,hCSub,hC,hCneg⟩ := G.exists_unbalanced_circuitOn _ hn
  obtain ⟨D,Y,hDSub,hD,hDneg,_⟩ := hOut
  have hX := G.circuitOn_vertices_subset_shore hC
    (hCSub.trans (G.edgeSupport_inside_mono (Finset.subset_univ _)))
  exact hNo C X D Y (hCSub.trans (Finset.filter_subset _ _))
    (hDSub.trans (G.outsideSupport_subset A S)) hC hD hCneg hDneg
    (Finset.disjoint_left.mpr (fun v hv hY =>
      Finset.disjoint_left.mp (hD.disjoint_of_subset_outsideSupport G hDSub) (hX hv) hY))

theorem positive_bridge_splits_degree_two_shore
    {A : Finset E} {t : Option (ZMod 2)}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hm : G.IsMinimumSignatureOn A) (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hN : 2 ≤ G.negCount A)
    {p : E} (hp : p ∈ G.positiveOn A)
    (hB : ¬ (G.underlyingOn (↑((G.positiveOn A).erase p) : Set E)).Reachable
      (G.vertex p false) (G.vertex p true)) :
    ∃ (S : Finset V) (q : E), S.Nonempty ∧ S ⊂ G.wateringVertices A ∧
      G.negative q ∧ p ≠ q ∧ G.boundaryOn A S = {p,q} ∧
      G.boundaryOn (G.positiveOn A) S = {p} ∧
      G.UnbalancedThetaOn (G.outsideSupport A S) ∧
      (∀ v ∈ S, G.subgraphDegree A v = 2) ∧
      ∀ e ∈ G.edgesInside A S, ¬ G.negative e := by
  classical
  let W := G.wateringVertices A
  let B := G.positiveOn A
  have hAW : A ⊆ G.edgesInside A W := MinimalBadWatering.active_inside
  have hBW : B ⊆ G.edgesInside B W := by
    intro e he
    exact G.mem_edgesInside.mpr ⟨he,(G.mem_edgesInside.mp (hAW (G.mem_positiveOn.mp he).1)).2⟩
  have hPositive := G.positiveOn_connected hm hAW bad.connected_active
  obtain ⟨S,q,hSW,hp₀,hp₁,hq,hpq,hCut,hCutB⟩ := G.exists_positive_bridge_shore hm
    bad.bridgelessOn hAW hp hB
  have hSn : S.Nonempty := ⟨_,hp₀⟩
  let T := W \ S
  have hTn : T.Nonempty := Finset.sdiff_nonempty.mpr
    (fun h => (ne_of_lt hSW) (Finset.Subset.antisymm hSW.le h))
  have hTW : T ⊂ W := Finset.sdiff_ssubset hSW.le hSn
  have hCutT : G.boundaryOn A T = {p,q} := (G.boundaryOn_compl_in_support hAW).trans hCut
  have hCutBT : G.boundaryOn B T = {p} := (G.boundaryOn_compl_in_support hBW).trans hCutB
  have hFinal {Z : Finset V} (hZn : Z.Nonempty) (hZW : Z ⊂ W)
      (hC : G.boundaryOn A Z = {p,q}) (hCB : G.boundaryOn B Z = {p})
      (hTh : G.UnbalancedThetaOn (G.outsideSupport A Z)) :
      ∃ (S : Finset V) (q : E), S.Nonempty ∧ S ⊂ G.wateringVertices A ∧
        G.negative q ∧ p ≠ q ∧ G.boundaryOn A S = {p,q} ∧
        G.boundaryOn (G.positiveOn A) S = {p} ∧
        G.UnbalancedThetaOn (G.outsideSupport A S) ∧
        (∀ v ∈ S, G.subgraphDegree A v = 2) ∧
        ∀ e ∈ G.edgesInside A S, ¬ G.negative e := by
    have hBal := G.balanced_inside_of_theta_outside_of_no_packing hNo hTh
    have hCard : (G.boundaryOn A Z).card = 2 := Finset.card_eq_two.mpr ⟨p,q,hpq,hC⟩
    refine ⟨Z,q,hZn,hZW,hq,hpq,hC,hCB,hTh,fun v hv => bad.balanced_twoCut_degree_two hZW
      hCard hBal (Or.inl hTh) hv,?_⟩
    intro e he hneg
    have hqZ : q ∈ G.boundaryOn A Z := by simp [hC]
    have ht := G.theta_in_negative_positive_bridge_shore hm bad.bridgelessOn hAW hPositive
      bad.shrubbery.subcubic hNo hZW.le hqZ hq hCB he hneg
    obtain ⟨D,Y,hD,hCir,hNot,_⟩ := ht
    exact hNot (G.balancedOn_mono hD hBal)
  have hPosq : q ∈ G.boundaryOn A S := by simp [hCut]
  have hNegEx : ∃ r ∈ A, G.negative r ∧ r ≠ q := by
    by_contra! h
    have hsub : A.filter G.negative ⊆ {q} := by
      intro e he
      obtain ⟨hA,heN⟩ := Finset.mem_filter.mp he
      exact Finset.mem_singleton.mpr (h e hA heN)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    change 2 ≤ (A.filter G.negative).card at hN
    omega
  obtain ⟨r,hr,hrN,hrq⟩ := hNegEx
  have hrp : r ≠ p := fun h => (G.mem_positiveOn.mp hp).2 (h ▸ hrN)
  have hrNo : r ∉ G.boundaryOn A S := by simp [hCut,hrp,hrq]
  have hrW := (G.mem_edgesInside.mp (hAW hr)).2
  have hEq : (G.vertex r false ∈ S) = (G.vertex r true ∈ S) := by
    by_contra h
    exact hrNo (G.mem_boundaryOn.mpr ⟨hr,h⟩)
  by_cases hs : G.vertex r false ∈ S
  · have hrS : r ∈ G.edgesInside A S := G.mem_edgesInside.mpr ⟨hr,hs,hEq ▸ hs⟩
    have ht := G.theta_in_negative_positive_bridge_shore hm bad.bridgelessOn hAW hPositive
      bad.shrubbery.subcubic hNo hSW.le hPosq hq hCutB hrS hrN
    apply hFinal hTn hTW hCutT hCutBT
    have hEq : W \ T = S := by
      ext v
      simp only [T,Finset.mem_sdiff]
      by_cases hv : v ∈ S
      · simp [hv,hSW.le hv]
      · simp [hv]
    rw [G.outside_eq_inside_compl_on_support hAW,hEq]
    exact ht
  · have hrT : r ∈ G.edgesInside A T := G.mem_edgesInside.mpr
      ⟨hr,Finset.mem_sdiff.mpr ⟨hrW.1,hs⟩,Finset.mem_sdiff.mpr ⟨hrW.2,fun h => hs (hEq.symm ▸ h)⟩⟩
    have hPosT : q ∈ G.boundaryOn A T := by simp [hCutT]
    have ht := G.theta_in_negative_positive_bridge_shore hm bad.bridgelessOn hAW hPositive
      bad.shrubbery.subcubic hNo hTW.le hPosT hq hCutBT hrT hrN
    apply hFinal hSn hSW hCut hCutB
    rwa [G.outside_eq_inside_compl_on_support hAW]

end Flow8.SignedGraph
