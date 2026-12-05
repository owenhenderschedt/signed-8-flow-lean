import Flow8.DevosSeed.ClaimEightSeries
import Flow8.DevosSeed.ReductionFour

/-! Claim 8's positive connected core, characterized by the series class
rather than by maximal subdivided paths. -/

namespace Flow8.SignedGraph

open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- The balanced-outside-with-a-circuit half of Claim 3. -/
def NoCubicInBalancedTwoShore (A : Finset E) (W : Finset V) : Prop :=
  ∀ X ⊂ W, 2 ≤ X.card → (G.boundaryOn A X).card = 2 →
    G.BalancedOn (G.edgesInside A X) → G.BalancedOn (G.outsideSupport A X) →
    (∃ C Y, C ⊆ G.outsideSupport A X ∧ G.CircuitOn C Y) →
    ∀ v ∈ X, G.subgraphDegree A v = 2

structure SingleNegativeCore (A : Finset E) (e : E) (W X : Finset V) : Prop where
  vertices : X ⊆ W
  nontrivial : 2 ≤ X.card
  inside : A \ G.seriesClass A e ⊆ G.edgesInside (A \ G.seriesClass A e) X
  connected : G.ConnectedOn (A \ G.seriesClass A e) X
  bridgeless : G.BridgelessOn (A \ G.seriesClass A e)
  positive : ∀ f ∈ A \ G.seriesClass A e, ¬ G.negative f
  two_ports : ∑ v ∈ X, G.subgraphDegree (G.seriesClass A e) v = 2

theorem exists_singleNegativeCore {A : Finset E} {e : E} (he : e ∈ A)
    {W : Finset V} (hInside : ∀ f ∈ A, ∀ b, G.vertex f b ∈ W)
    (hConn : G.ConnectedOn A W) (hBr : G.BridgelessOn A)
    (hLoop : ∀ f ∈ A, G.vertex f false ≠ G.vertex f true)
    (hPos : ∀ f ∈ A, f ≠ e → ¬ G.negative f)
    (h3 : G.NoCubicInBalancedTwoShore A W)
    {v : V} (hv : v ∈ W) (hvD : G.subgraphDegree A v = 3) :
    ∃ X, v ∈ X ∧ G.SingleNegativeCore A e W X := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  let Q := G.supportQuotient B F
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  let q := G.supportComponentOf B
  let X := G.componentShore B W (q v)
  have hV : v ∈ X := G.mem_componentShore.mpr ⟨hv,rfl⟩
  have heF : e ∈ F := G.mem_seriesClass.mpr ⟨he,G.sameCycleCoordinate_refl A e⟩
  have hFA : F ⊆ A := fun f hf => (G.mem_seriesClass.mp hf).1
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hBpos (f : E) (hf : f ∈ B) : ¬ G.negative f :=
    hPos f (hBA hf) (fun hh => (Finset.mem_sdiff.mp hf).2 (hh.symm ▸ heF))
  have hW_B (f : E) (hf : f ∈ B) (b : Bool) : G.vertex f b ∈ W := hInside f (hBA hf) b
  have hW_F (f : E) (hf : f ∈ F) (b : Bool) : G.vertex f b ∈ W := hInside f (hFA hf) b
  have hBrB : G.BridgelessOn B := G.bridgelessOn_sdiff_seriesClass hBr e
  have hU : B ∪ F = A := Finset.sdiff_union_of_subset hFA
  have hD (z : V) : G.subgraphDegree B z + G.subgraphDegree F z = G.subgraphDegree A z := by
    have hdis : Disjoint B F := Finset.disjoint_left.mpr (fun _ hg hh => (Finset.mem_sdiff.mp hg).2 hh)
    rw [← G.subgraphDegree_union hdis, hU]
  obtain ⟨T,hT⟩ := G.series_quotient_is_circuit hBr e he
  change Q.CircuitOn Finset.univ T at hT
  have hQ (w : V) (hw : w ∈ W) : q w ∈ T := by
    let u := G.vertex e false
    have hu := hInside e he false
    have hR : (G.underlyingOn (↑A : Set E)).Reachable u w := (hConn.preconnected ⟨u,hu⟩ ⟨w,hw⟩).map
      (show ((G.underlyingOn (↑A : Set E)).induce (↑W : Set V)) →g
        G.underlyingOn (↑A : Set E) from ⟨Subtype.val,id⟩)
    have hTrace : traceSupport (Finset.univ : Finset (↥F)) = F := by
      ext f
      exact ⟨fun hf => by obtain ⟨d,_,hd⟩ := (mem_traceSupport _ _).mp hf; exact hd ▸ d.property,
        fun hf => (mem_traceSupport _ _).mpr ⟨⟨f,hf⟩,Finset.mem_univ _,rfl⟩⟩
    have hRq := (G.reachable_supportQuotient_iff B F Finset.univ u w).mpr
      (by simpa only [hTrace,hU] using hR)
    have huT : q u ∈ T :=
      (Q.mem_edgesInside.mp (hT.inside (Finset.mem_univ (⟨e,heF⟩ : ↥F)))).2.1
    have hBoundary (f : ↥F) (_ : f ∈ (↑(Finset.univ : Finset (↥F)) : Set (↥F))) :
        f ∉ Q.boundaryOn Finset.univ T := by
      intro hf
      have hh := (Q.mem_edgesInside.mp (hT.inside (Finset.mem_univ f))).2
      exact (Q.mem_boundaryOn.mp hf).2 (propext ⟨fun _ => hh.2,fun _ => hh.1⟩)
    exact (Q.reach_preserves_mem_of_no_boundary T _ (fun _ hh => hh) hBoundary hRq).mp huT
  have hPorts (w : V) (hw : w ∈ W) :
      ∑ z ∈ G.componentShore B W (q w), G.subgraphDegree F z = 2 :=
    (G.sum_subgraphDegree_componentShore B F W hW_F (q w)).trans (hT.degree _ (hQ w hw))
  have hSize : 2 ≤ X.card := by
    by_contra hh
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show X.card = 1 by
      have h := Finset.card_pos.mpr ⟨v,hV⟩
      omega)
    have hB0 : G.edgesInside B X = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hfB,hf₀,hf₁⟩ := G.mem_edgesInside.mp hf
      rw [hz,Finset.mem_singleton] at hf₀ hf₁
      exact hLoop f (hBA hfB) (hf₀.trans hf₁.symm)
    have hEq : z = v := by simpa [hz,eq_comm] using hV
    have hBv := G.subgraphDegree_componentShore hW_B hV
    rw [hB0] at hBv
    have hVports := hPorts v hv
    change ∑ w ∈ X, G.subgraphDegree F w = 2 at hVports
    rw [hz,Finset.sum_singleton,hEq] at hVports
    rw [show G.subgraphDegree (∅ : Finset E) v = 0 by simp [subgraphDegree]] at hBv
    have := hD v
    omega
  have hAllB : B ⊆ G.edgesInside B X := by
    intro f hf
    by_contra hFout
    have hfa := hBA hf
    let u := G.vertex f false
    have hu := hInside f hfa false
    have huX : u ∉ X := by
      intro hn
      exact hFout (G.mem_edgesInside.mpr ⟨hf,hn,(G.mem_componentShore_of_edge hW_B hf false).mp hn⟩)
    let Y := G.componentShore B W (q u)
    have hneq : q u ≠ q v := fun hh => huX (G.mem_componentShore.mpr ⟨hu,hh⟩)
    have hYd : Disjoint X Y := by
      refine Finset.disjoint_left.mpr (fun z hz hx => hneq ?_)
      exact (G.mem_componentShore.mp hx).2.symm.trans (G.mem_componentShore.mp hz).2
    have hSmall : 2 ≤ F.card := by
      have hsub : ({q u,q v} : Finset (G.supportComponent B)) ⊆ T := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hQ u hu
        · rcases Finset.mem_singleton.mp hz with rfl
          exact hQ v hv
      have h := Finset.card_le_card hsub
      have hIn : Q.edgesInside Finset.univ T = Finset.univ :=
        Finset.eq_univ_of_forall (fun d => hT.inside (Finset.mem_univ d))
      have hOut : Q.boundaryOn Finset.univ T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        have hh := (Q.mem_edgesInside.mp (hT.inside (Finset.mem_univ d))).2
        exact (Q.mem_boundaryOn.mp hd).2 (propext ⟨fun _ => hh.2,fun _ => hh.1⟩)
      have hCount := Q.sum_subgraphDegree_eq_inside_boundary Finset.univ T
      rw [hIn,hOut,Finset.card_empty,add_zero,Finset.card_univ,Fintype.card_coe] at hCount
      rw [Finset.sum_congr rfl hT.degree,Finset.sum_const,nsmul_eq_mul] at hCount
      have hLow : 2 ≤ T.card := by simpa [hneq] using h
      change T.card * 2 = 2 * F.card at hCount
      omega
    have hY₀ : u ∈ Y := G.mem_componentShore.mpr ⟨hu,rfl⟩
    have hY₁ : G.vertex f true ∈ Y := (G.mem_componentShore_of_edge hW_B hf false).mp hY₀
    have hYsize : 2 ≤ Y.card := Finset.one_lt_card.mpr ⟨u,hY₀,G.vertex f true,hY₁,hLoop f hfa⟩
    have hYconn := G.connectedOn_componentShore hW_B ⟨u,hY₀⟩
    have hYBr := G.bridgelessOn_componentShore hBrB hW_B (q u)
    obtain ⟨C,Z,hCB,hCZ⟩ := G.exists_circuitOn_of_bridgeless_connected hYBr hYconn hYsize
    have hCout : C ⊆ G.outsideSupport A X := by
      intro d hd
      obtain ⟨hdB,hd₀,hd₁⟩ := G.mem_edgesInside.mp (hCB hd)
      exact Finset.mem_filter.mpr
        ⟨hBA hdB,fun hh => Finset.disjoint_left.mp hYd hh hd₀,
          fun hh => Finset.disjoint_left.mp hYd hh hd₁⟩
    have hCut := G.boundary_componentShore_eq_degree_of_series_two he hSmall hInside (q v)
    change (G.boundaryOn A X).card = Q.subgraphDegree Finset.univ (q v) at hCut
    rw [hT.degree _ (hQ v hv)] at hCut
    have hBalX : G.BalancedOn (G.edgesInside A X) := by
      rw [G.inside_componentShore_eq_of_series_two he hSmall W (q v)]
      exact G.balancedOn_of_all_positive (fun d hd => hBpos d (G.mem_edgesInside.mp hd).1)
    obtain ⟨f',hf',b,hEq⟩ := hT.incident_at Q (hQ v hv)
    have hIn : G.vertex f'.val b ∈ X := G.mem_componentShore.mpr ⟨hW_F _ f'.property b,hEq⟩
    have hBalOut := G.balanced_outside_of_hit_single_negative_series hPos f'.property X b hIn
    have hXsub : X ⊂ W := Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ⟨u,hu,huX⟩
    have h := h3 X hXsub hSize hCut hBalX hBalOut ⟨C,Z,hCout,hCZ⟩ v hV
    omega
  have hXConn := G.connectedOn_componentShore hW_B ⟨v,hV⟩
  change G.ConnectedOn (G.edgesInside B X) X at hXConn
  have hEqB : G.edgesInside B X = B := Finset.Subset.antisymm (Finset.filter_subset _ _) hAllB
  rw [hEqB] at hXConn
  exact ⟨X,hV,Finset.filter_subset _ _,hSize,hAllB,hXConn,hBrB,hBpos,hPorts v hv⟩

end Flow8.SignedGraph
