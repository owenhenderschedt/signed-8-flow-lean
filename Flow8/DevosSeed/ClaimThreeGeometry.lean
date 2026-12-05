import Flow8.DevosSeed.StructureRemovable
import Flow8.DevosSeed.BalancedShoreCounts
import Flow8.DevosSeed.SeriesCuts
import Flow8.DevosSeed.TwoConnected

/-! Select a bridgeless interior within a two-cut shore while keeping a
prescribed vertex. This is the minimality geometry in DeVos Claim 3. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

private theorem boundaryOn_inside_union_eq_inter (A : Finset E) (U W : Finset V)
    (hd : Disjoint U W) :
    G.boundaryOn (G.edgesInside A (U ∪ W)) U =
      G.boundaryOn A U ∩ G.boundaryOn A W := by
  classical
  ext f
  simp only [G.mem_boundaryOn, G.mem_edgesInside, Finset.mem_inter, Finset.mem_union]
  have disj (v : V) (hU : v ∈ U) (hW : v ∈ W) : False := Finset.disjoint_left.mp hd hU hW
  by_cases h0 : G.vertex f false ∈ U <;> by_cases h1 : G.vertex f true ∈ U <;>
    by_cases hw0 : G.vertex f false ∈ W <;> by_cases hw1 : G.vertex f true ∈ W <;>
    simp_all

private theorem boundaryOn_disjoint_union_card (A : Finset E) (U W : Finset V)
    (hd : Disjoint U W) :
    (G.boundaryOn A U).card + (G.boundaryOn A W).card =
      (G.boundaryOn A (U ∪ W)).card + 2 * (G.boundaryOn A U ∩ G.boundaryOn A W).card := by
  classical
  have hi : G.boundaryOn A U ∩ G.boundaryOn A W = A.filter (fun e =>
      ((G.vertex e false ∈ U) ≠ (G.vertex e true ∈ U)) ∧
      ((G.vertex e false ∈ W) ≠ (G.vertex e true ∈ W))) := by
    ext e
    simp only [G.mem_boundaryOn, Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [hi]
  unfold boundaryOn
  simp only [Finset.card_filter, two_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Finset.mem_union]
  have h₀ (hy : G.vertex e false ∈ U) (hz : G.vertex e false ∈ W) : False :=
    Finset.disjoint_left.mp hd hy hz
  have h₁ (hy : G.vertex e true ∈ U) (hz : G.vertex e true ∈ W) : False :=
    Finset.disjoint_left.mp hd hy hz
  by_cases hy₀ : G.vertex e false ∈ U <;> by_cases hy₁ : G.vertex e true ∈ U <;>
    by_cases hz₀ : G.vertex e false ∈ W <;> by_cases hz₁ : G.vertex e true ∈ W <;>
    simp_all

variable [Fintype V] [Fintype E]

/-- An internal bridge splits an induced two-cut shore into two smaller
ambient two-cut shores when the ambient connected graph is bridgeless. -/
theorem split_twoCut_of_internal_bridge {A : Finset E} {V₀ Y : Finset V}
    (hConn : G.ConnectedOn A V₀) (hBr : G.BridgelessOn A) (hY : Y ⊂ V₀)
    (hcut : (G.boundaryOn A Y).card = 2)
    {e : E} (he : e ∈ G.edgesInside A Y)
    (hbr : ¬ (G.underlyingOn (↑((G.edgesInside A Y).erase e) : Set E)).Reachable
      (G.vertex e false) (G.vertex e true)) :
    ∃ U W : Finset V, U ⊂ Y ∧ W ⊂ Y ∧ U ∪ W = Y ∧ Disjoint U W ∧
      (G.boundaryOn A U).card = 2 ∧ (G.boundaryOn A W).card = 2 := by
  classical
  let B := G.edgesInside A Y
  let H := G.underlyingOn (↑(B.erase e) : Set E)
  let U := Y.filter (fun v => H.Reachable (G.vertex e false) v)
  let W := Y \ U
  have hU (v : V) : v ∈ U ↔ v ∈ Y ∧ H.Reachable (G.vertex e false) v := by simp [U]
  have hUS : U ⊆ Y := Finset.filter_subset _ _
  have hWS : W ⊆ Y := Finset.sdiff_subset
  have hUW : U ∪ W = Y := Finset.union_sdiff_of_subset hUS
  have hd : Disjoint U W := Finset.disjoint_sdiff
  obtain ⟨_, h₀, h₁⟩ := G.mem_edgesInside.mp he
  have h₀U : G.vertex e false ∈ U := (hU _).mpr ⟨h₀, SimpleGraph.Reachable.rfl⟩
  have h₁U : G.vertex e true ∉ U := fun h => hbr ((hU _).mp h).2
  have hnU : U.Nonempty := ⟨_, h₀U⟩
  have hnW : W.Nonempty := ⟨G.vertex e true, Finset.mem_sdiff.mpr ⟨h₁, h₁U⟩⟩
  have hUP : U ⊂ Y := Finset.ssubset_iff_of_subset hUS |>.mpr ⟨_, h₁, h₁U⟩
  have hWP : W ⊂ Y := Finset.ssubset_iff_of_subset hWS |>.mpr
    ⟨G.vertex e false, h₀, fun h => (Finset.mem_sdiff.mp h).2 h₀U⟩
  have hCross : G.boundaryOn B U = {e} := by
    ext f
    rw [G.mem_boundaryOn, Finset.mem_singleton]
    constructor
    · rintro ⟨hfB, hfCut⟩
      by_contra hf
      have hf' : f ∈ B.erase e := Finset.mem_erase.mpr ⟨hf, hfB⟩
      have hp : H.Reachable (G.vertex f false) (G.vertex f true) :=
        G.reachable_step_of_mem (B.erase e) f hf' false
      obtain ⟨_, hf₀, hf₁⟩ := G.mem_edgesInside.mp hfB
      apply hfCut
      apply propext
      simp only [hU, hf₀, hf₁, true_and]
      exact ⟨fun h => h.trans hp, fun h => h.trans hp.symm⟩
    · rintro rfl
      exact ⟨he, fun h => h₁U (h ▸ h₀U)⟩
  have hInter : G.boundaryOn A U ∩ G.boundaryOn A W = {e} := by
    rw [← G.boundaryOn_inside_union_eq_inter A U W hd, hUW]
    exact hCross
  have hSum := G.boundaryOn_disjoint_union_card A U W hd
  rw [hUW, hcut, hInter, Finset.card_singleton] at hSum
  have hTwo (S : Finset V) (hn : S.Nonempty) (hSub : S ⊆ Y) :
      2 ≤ (G.boundaryOn A S).card := by
    have hP : S ⊂ V₀ := lt_of_le_of_lt hSub hY
    have hp := G.boundaryOn_card_pos_of_connectedOn A hConn hn hP
    have hnp := G.boundaryOn_card_ne_one_of_bridgeless hBr S
    omega
  have hlo := hTwo U hnU hUS
  have hhi := hTwo W hnW hWS
  exact ⟨U, W, hUP, hWP, hUW, hd, by omega, by omega⟩

/-- The smallest two-cut shore containing a prescribed vertex is
connected and bridgeless inside, irrespective of the signature. -/
theorem exists_minimal_twoCut_containing {A : Finset E} {V₀ X : Finset V}
    (hConn : G.ConnectedOn A V₀) (hBr : G.BridgelessOn A)
    (hX : X ⊂ V₀) (hCut : (G.boundaryOn A X).card = 2) {v : V} (hv : v ∈ X) :
    ∃ Y ⊆ X, v ∈ Y ∧ (G.boundaryOn A Y).card = 2 ∧
      G.ConnectedOn (G.edgesInside A Y) Y ∧ G.BridgelessOn (G.edgesInside A Y) := by
  classical
  let cand := X.powerset.filter (fun Y => v ∈ Y ∧ (G.boundaryOn A Y).card = 2)
  have hXcand : X ∈ cand := by simp [cand, hv, hCut]
  obtain ⟨Y, hY, hMin⟩ := Finset.exists_min_image cand Finset.card ⟨X, hXcand⟩
  obtain ⟨hSub,hvY,hCutY⟩ : Y ⊆ X ∧ v ∈ Y ∧ (G.boundaryOn A Y).card = 2 := by
    simpa [cand] using hY
  have hYp : Y ⊂ V₀ := lt_of_le_of_lt hSub hX
  have hcY := G.connectedOn_inside_of_small_boundary hConn hBr ⟨v,hvY⟩ hYp (by omega)
  refine ⟨Y, hSub, hvY, hCutY, hcY, ?_⟩
  intro e he
  by_contra hne
  obtain ⟨U,W,hU,hW,hUW,_,hCutU,hCutW⟩ :=
    G.split_twoCut_of_internal_bridge hConn hBr hYp hCutY he hne
  have hvUnion : v ∈ U ∪ W := hUW.symm ▸ hvY
  rcases Finset.mem_union.mp hvUnion with hvU | hvW
  · have hUc : U ∈ cand := by simp [cand, hU.le.trans hSub, hvU, hCutU]
    exact (Nat.not_le_of_gt (Finset.card_lt_card hU)) (hMin U hUc)
  · have hWc : W ∈ cand := by simp [cand, hW.le.trans hSub, hvW, hCutW]
    exact (Nat.not_le_of_gt (Finset.card_lt_card hW)) (hMin W hWc)

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem boundaryOn_singleton_card_eq_of_no_loop (A : Finset E) (v : V)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) :
    (G.boundaryOn A {v}).card = G.subgraphDegree A v := by
  classical
  have hNo : G.edgesInside A ({v} : Finset V) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hA,h₀,h₁⟩ := G.mem_edgesInside.mp he
    exact hLoop e hA ((Finset.mem_singleton.mp h₀).trans (Finset.mem_singleton.mp h₁).symm)
  have h := G.sum_subgraphDegree_eq_inside_boundary A ({v} : Finset V)
  simpa [hNo] using h.symm

/-- A loopless bridgeless shrubbery's balanced two-cut shore containing
a cubic vertex contains a removable circuit. No balance requirement is
imposed on the other side at this stage. -/
theorem exists_removable_inside_balanced_twoCut_of_degreeThree
    {A : Finset E} {V₀ X : Finset V} (hShrub : G.ShrubberyOn A)
    (hConn : G.ConnectedOn A V₀) (hBr : G.BridgelessOn A)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hX : X ⊂ V₀) (hCut : (G.boundaryOn A X).card = 2)
    (hBal : G.BalancedOn (G.edgesInside A X))
    {v : V} (hv : v ∈ X) (hvd : G.subgraphDegree A v = 3) :
    ∃ C Y, C ⊆ G.edgesInside A X ∧ Y ⊆ X ∧ G.RemovableCircuitOn A C Y := by
  classical
  obtain ⟨P, hPX, hvP, hCutP, hPConn, hPBr⟩ := G.exists_minimal_twoCut_containing hConn hBr hX hCut hv
  let B := G.edgesInside A P
  have hBX : B ⊆ G.edgesInside A X := by
    intro e he
    obtain ⟨ha,h₀,h₁⟩ := G.mem_edgesInside.mp he
    exact G.mem_edgesInside.mpr ⟨ha,hPX h₀,hPX h₁⟩
  have hBB : B ⊆ G.edgesInside B P := by
    intro e he
    exact G.mem_edgesInside.mpr ⟨he,(G.mem_edgesInside.mp he).2⟩
  have hBBa : B ⊆ A := Finset.filter_subset _ _
  have hBalP := G.balancedOn_mono hBX hBal
  have hMin (u : V) (huP : u ∈ P) : 2 ≤ G.subgraphDegree A u := by
    have hU : ({u} : Finset V) ⊆ X := Finset.singleton_subset_iff.mpr (hPX huP)
    have hpos := G.boundaryOn_card_pos_of_connectedOn A hConn (Finset.singleton_nonempty u)
      (lt_of_le_of_lt hU hX)
    have hn := G.boundaryOn_card_ne_one_of_bridgeless hBr {u}
    rw [G.boundaryOn_singleton_card_eq_of_no_loop A u hLoop] at hpos hn
    omega
  have hsize₁ : 2 ≤ P.card := by
    by_contra he
    have h₁ : P.card = 1 := by
      have hpos : 0 < P.card := Finset.card_pos.mpr ⟨v,hvP⟩
      omega
    obtain ⟨u,hU⟩ := Finset.card_eq_one.mp h₁
    have hEq : v = u := Finset.mem_singleton.mp (hU ▸ hvP)
    subst u
    rw [hU, G.boundaryOn_singleton_card_eq_of_no_loop A v hLoop, hvd] at hCutP
    contradiction
  have hsize₂ : 3 ≤ P.card := by
    let R := P.filter (fun w => G.subgraphDegree A w = 2)
    have hTwo : 2 ≤ R.card := by
      have h := G.balanced_shrubbery_shore_cut_plus_degreeTwo A P hShrub hPConn hsize₁ hMin hBalP
      change 4 ≤ (G.boundaryOn A P).card + R.card at h
      omega
    have hSub : R ⊆ P.erase v := by
      intro w hw
      obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨fun hh => by rw [hh,hvd] at hd; contradiction,hp⟩
    have hle := Finset.card_le_card hSub
    rw [Finset.card_erase_of_mem hvP] at hle
    omega
  have hTC := G.twoConnected_of_bridgelessOn hBB hPConn hsize₂
    (fun u => (G.subgraphDegree_mono hBBa u).trans (hShrub.subcubic u)) hPBr
  obtain ⟨C,Y,hCB,hYP,hC⟩ := G.exists_removable_of_balanced_twoCut_shore A P
    hShrub hsize₁ (by omega) hTC hMin hBalP
  exact ⟨C,Y,hCB.trans hBX,hYP.trans hPX,hC⟩

end Flow8.SignedGraph
