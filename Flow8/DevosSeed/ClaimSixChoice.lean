import Flow8.DevosSeed.ClaimSixSetup

/-! Classification and selection of paths in the cyclic decomposition. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

lemma disjoint_supportFibre {B : Finset E} {i j : G.supportComponent B} (h : i ≠ j) :
    Disjoint (G.supportFibre B i) (G.supportFibre B j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact h ((G.mem_supportFibre.mp hi).symm.trans (G.mem_supportFibre.mp hj))

lemma edgesInside_subset_outsideSupport {A : Finset E} {X Y : Finset V} (h : Disjoint X Y) :
    G.edgesInside A Y ⊆ G.outsideSupport A X := by
  intro e he
  obtain ⟨ha,h₀,h₁⟩ := G.mem_edgesInside.mp he
  exact Finset.mem_filter.mpr ⟨ha,fun hf => Finset.disjoint_left.mp h hf h₀,
    fun hf => Finset.disjoint_left.mp h hf h₁⟩

lemma supportFibre_degree {B : Finset E} {k : G.supportComponent B} {x : V}
    (hx : G.supportComponentOf B x = k) :
    G.subgraphDegree (G.edgesInside B (G.supportFibre B k)) x = G.subgraphDegree B x := by
  classical
  unfold subgraphDegree
  rw [Finset.product_eq_sprod, Finset.product_eq_sprod]
  congr 1
  ext ⟨f,b⟩
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,G.mem_edgesInside]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hf,he⟩
    change G.vertex f b = x at he
    have h₀ : G.vertex f b ∈ G.supportFibre B k := G.mem_supportFibre.mpr (he.symm ▸ hx)
    have h₁ : G.vertex f (!b) ∈ G.supportFibre B k := G.mem_supportFibre.mpr
      ((G.supportComponent_edge B f hf b).symm.trans (G.mem_supportFibre.mp h₀))
    exact ⟨⟨hf,by cases b; exact ⟨h₀,h₁⟩; exact ⟨h₁,h₀⟩⟩,he⟩

/-- With two nontrivial fibres, Claim 2 defeats an unbalanced theta
in any fibre by finding a removable circuit in a different fibre. -/
theorem MinimalBadWatering.series_fibre_balanced_or_circuit {A : Finset E} {p : ZMod 2}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some p))
    (e : E) (hF : 2 ≤ (G.seriesClass A e).card)
    {X : Finset (G.supportComponent (A \ G.seriesClass A e))}
    (hQ : (G.supportQuotient (A \ G.seriesClass A e) (G.seriesClass A e)).CircuitOn Finset.univ X)
    (i j : ↥X) (hij : i ≠ j)
    (hi : 2 ≤ (G.supportFibre (A \ G.seriesClass A e) i).card)
    (hj : 2 ≤ (G.supportFibre (A \ G.seriesClass A e) j).card) :
    let B := A \ G.seriesClass A e
    ∀ k : ↥X, let S := G.supportFibre B k
      G.BalancedOn (G.edgesInside B S) ∨ G.CircuitOn (G.edgesInside B S) S := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  change ∀ k : ↥X, G.BalancedOn (G.edgesInside B (G.supportFibre B k)) ∨
    G.CircuitOn (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k)
  intro k
  let S := G.supportFibre B k
  let I := G.edgesInside B S
  by_cases hBal : G.BalancedOn I
  · exact Or.inl hBal
  have hTheta : ¬ G.UnbalancedThetaOn I := by
    intro hth
    obtain ⟨l,hlk,hl⟩ : ∃ l : ↥X, l ≠ k ∧ 2 ≤ (G.supportFibre B l).card := by
      by_cases hit : i = k
      · exact ⟨j,fun h => hij (hit.trans h.symm),hj⟩
      · exact ⟨i,hit,hi⟩
    obtain ⟨C,Y,_,hY,hRem⟩ := G.exists_removable_in_series_fibre bad.shrubbery bad.bridgelessOn
      (fun _ hf => bad.loopless hf) e hF l (hQ.degree _ l.property) hl
    have hSub : I ⊆ G.outsideSupport A Y := by
      have hDis := (G.disjoint_supportFibre (B := B) (fun h => hlk (Subtype.ext h))).mono_left hY
      exact (Finset.filter_subset_filter _ Finset.sdiff_subset).trans
        (G.edgesInside_subset_outsideSupport hDis)
    exact (bad.no_removable_of_theta_outside (G.unbalancedThetaOn_mono hSub hth)) hRem
  refine Or.inr (G.circuitOn_of_unbalanced_noTheta ?_ (G.supportFibre_connected B k) ?_ ?_ hBal hTheta)
  · intro f hf
    exact G.mem_edgesInside.mpr ⟨hf,(G.mem_edgesInside.mp hf).2⟩
  · intro v
    exact (G.subgraphDegree_mono ((Finset.filter_subset _ _).trans Finset.sdiff_subset) v).trans (bad.shrubbery.subcubic v)
  · exact G.supportFibre_bridgeless (G.bridgelessOn_sdiff_seriesClass bad.bridgelessOn e) k

lemma seriesClass_subset {A : Finset E} (e : E) : G.seriesClass A e ⊆ A :=
  fun _ he => (G.mem_seriesClass.mp he).1

/-- Every nontrivial fibre except the one reserved for parity can be
traversed so as to contribute to circuit removability. -/
theorem exists_contributing_series_route {A : Finset E} (hShrub : G.ShrubberyOn A)
    (hBr : G.BridgelessOn A) (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (e : E) (hF : 2 ≤ (G.seriesClass A e).card) (k : G.supportComponent (A \ G.seriesClass A e))
    (hK : (G.supportQuotient (A \ G.seriesClass A e) (G.seriesClass A e)).subgraphDegree Finset.univ k = 2)
    (hNontrivial : 2 ≤ (G.supportFibre (A \ G.seriesClass A e) k).card)
    (hClass : let B := A \ G.seriesClass A e; let S := G.supportFibre B k;
      G.BalancedOn (G.edgesInside B S) ∨ G.CircuitOn (G.edgesInside B S) S) :
    let F := G.seriesClass A e
    ∃ R : G.QuotientRoute (A \ F) F k, QuotientRoute.Contributes G R A := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  let S := G.supportFibre B k
  let I := G.edgesInside B S
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hFA : F ⊆ A := G.seriesClass_subset e
  have hDis : Disjoint B F := Finset.disjoint_left.mpr (fun f hf hn => (Finset.mem_sdiff.mp hf).2 hn)
  have hA : B ∪ F = A := Finset.sdiff_union_of_subset hFA
  have hBBr := G.bridgelessOn_sdiff_seriesClass hBr e
  have hIB : I ⊆ B := Finset.filter_subset _ _
  have hConn : G.ConnectedOn I S := G.supportFibre_connected B k
  have hIInside : I ⊆ G.edgesInside I S := fun f hf =>
    G.mem_edgesInside.mpr ⟨hf,(G.mem_edgesInside.mp hf).2⟩
  change 2 ≤ S.card at hNontrivial
  have hCut := G.series_fibre_boundary_card e hF k
  change (G.boundaryOn A S).card = (G.supportQuotient B F).subgraphDegree Finset.univ k at hCut
  rw [hK] at hCut
  obtain ⟨R⟩ := G.exists_quotientRoute B F k hK
  have hPorts := R.distinct_port_vertices G hDis hBA hFA hShrub.subcubic hNontrivial hBBr
  have hIeq : G.edgesInside A S = I := G.edgesInside_supportFibre_of_series e hF k
  change G.BalancedOn I ∨ G.CircuitOn I S at hClass
  by_cases hBal : G.BalancedOn I
  · have hSize : 3 ≤ S.card := by
      by_contra hn
      exact G.connected_loopless_two_vertices_not_balanced hShrub (hIB.trans hBA) hIInside
        (by omega) hConn (G.supportFibre_bridgeless hBBr k) (fun _ hf => hLoop _ (hBA (hIB hf))) hBal
    have hMin (x : V) (hx : x ∈ S) : 2 ≤ G.subgraphDegree A x := by
      obtain ⟨f,hf,b,rfl⟩ := G.exists_incident_of_connectedOn hConn hNontrivial hx
      exact (G.two_le_degree_of_incident_of_bridgelessOn hBBr (hIB hf) b).trans (G.subgraphDegree_mono hBA _)
    have hc := G.balanced_shrubbery_shore_cut_plus_degreeTwo A S hShrub
      (by rw [hIeq]; exact hConn) hNontrivial hMin (by rw [hIeq]; exact hBal)
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (S.filter fun v => G.subgraphDegree A v = 2).card by omega)
    obtain ⟨vS,vD⟩ := Finset.mem_filter.mp hv
    have hTwo := G.twoConnected_of_bridgelessOn hIInside hConn hSize
      (fun x => (G.subgraphDegree_mono (hIB.trans hBA) x).trans (hShrub.subcubic x)) (G.supportFibre_bridgeless hBBr k)
    obtain ⟨T,hT⟩ := R.exists_through_of_twoConnected G hTwo hPorts vS
    exact ⟨T,Or.inl ⟨v,hT,vD⟩⟩
  · have hCirc := hClass.resolve_left hBal
    by_cases hSmall : S.card ≤ 2
    · have hEq : S.card = 2 := by omega
      exact R.exists_contribution_of_two_vertices G hPorts hEq hBA hBal hLoop
    · let u := G.atVertex R.p₀
      let v := G.atVertex R.p₁
      have hSome : ∃ x ∈ S, u ≠ x ∧ v ≠ x := by
        by_contra! hn
        have hs : S ⊆ {u,v} := by
          intro x hx
          rcases (show u = x ∨ v = x from Classical.or_iff_not_imp_left.mpr (hn x hx)) with h | h
          · exact Finset.mem_insert.mpr (Or.inl h.symm)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm))
        have hl := Finset.card_le_card hs
        have hle := Finset.card_insert_le (a := u) ({v} : Finset V)
        rw [Finset.card_singleton] at hle
        omega
      obtain ⟨x,hx,hux,hvx⟩ := hSome
      have hFx := R.degree_ports (G.mem_supportFibre.mp hx)
      change G.subgraphDegree F x = (if u = x then 1 else 0) + (if v = x then 1 else 0) at hFx
      simp only [hux,hvx,if_false,Nat.zero_add] at hFx
      have hD : G.subgraphDegree A x = 2 := by
        rw [← hA,G.subgraphDegree_union hDis,hFx,add_zero,← G.supportFibre_degree (G.mem_supportFibre.mp hx)]
        exact hCirc.degree _ hx
      obtain ⟨T,hT⟩ := R.exists_through_of_unbalanced G hCirc hBal hPorts hx
      exact ⟨T,Or.inl ⟨x,hT,hD⟩⟩

end Flow8.SignedGraph
