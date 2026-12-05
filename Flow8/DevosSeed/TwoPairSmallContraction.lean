import Flow8.DevosSeed.LLZContraction
import Flow8.DevosSeed.ReductionContract
import Flow8.DevosSeed.BalancedShoreCounts
import Flow8.DevosSeed.LinkageSubcubic

/-! Safe contraction in the two-pair obstruction. A connected
terminal-free shore of size at least two and boundary at most three can
be collapsed. The smaller quotient keeps the subcubic degree bound,
two-connectivity, all four terminal degrees, and the absence of weak
two-links. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

section Project
variable {V E W : Type*} [DecidableEq E]
variable (G : SignedGraph V E)

theorem SupportContraction.project_reachable
    {A R B : Finset E} {owner : V → W} (h : G.SupportContraction A owner R)
    (hBA : B ⊆ A) (D : Finset (↥R))
    (hKeep : ∀ e ∈ B, ∀ hr : e ∈ R, (⟨e,hr⟩ : ↥R) ∈ D)
    {u v : V} (hr : (G.underlyingOn (↑B : Set E)).Reachable u v) :
    ((quotientBy G owner R).underlyingOn (↑D : Set (↥R))).Reachable (owner u) (owner v) := by
  classical
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact .refl _
  | cons hEdge _ ih =>
    apply SimpleGraph.Reachable.trans _ ih
    obtain ⟨_,e,he,b,ha,hb⟩ := hEdge
    rw [← ha,← hb]
    by_cases hr : e ∈ R
    · by_cases hEq : owner (G.vertex e b) = owner (G.vertex e (!b))
      · exact hEq.symm ▸ .refl _
      · exact (show ((quotientBy G owner R).underlyingOn (↑D : Set (↥R))).Adj _ _ from
          ⟨hEq,⟨e,hr⟩,hKeep e he hr,b,rfl,rfl⟩).reachable
    · have hEq := h.deletedInternal e (hBA he) hr
      cases b
      · exact hEq.symm ▸ .refl _
      · exact hEq ▸ .refl _

theorem SupportContraction.quotient_bridgeless
    {A R : Finset E} {owner : V → W} (h : G.SupportContraction A owner R)
    (hBr : G.BridgelessOn A) :
    (quotientBy G owner R).BridgelessOn (Finset.univ : Finset (↥R)) := by
  classical
  intro e _
  let D := (Finset.univ : Finset (↥R)).erase e
  have hp : ∀ f ∈ A.erase e.val, ∀ hr : f ∈ R, (⟨f,hr⟩ : ↥R) ∈ D := by
    intro f hf hr
    exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hf).1
      (congrArg Subtype.val he),Finset.mem_univ _⟩
  exact h.project_reachable G (Finset.erase_subset _ _) D hp
    (hBr e.val (h.retained_subset e.property))

end Project

section Collapse

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

def shoreRetained (A : Finset E) (S : Finset V) : Finset E := A \ G.edgesInside A S

theorem supportContraction_of_connected_shore {A : Finset E} {S : Finset V}
    (hS : G.ConnectedOn (G.edgesInside A S) S) :
    G.SupportContraction A (collapseShore S) (G.shoreRetained A S) := by
  classical
  refine ⟨Finset.sdiff_subset,?_,?_⟩
  · intro e he hn
    have hI : e ∈ G.edgesInside A S := by
      by_contra hn'
      exact hn (Finset.mem_sdiff.mpr ⟨he,hn'⟩)
    have h := (G.mem_edgesInside.mp hI).2
    exact ((collapseShore_eq_none S _).mpr h.1).trans ((collapseShore_eq_none S _).mpr h.2).symm
  · intro a b hab
    by_cases ha : a ∈ S
    · have hb : b ∈ S := (collapseShore_eq_none S b).mp
        (hab.symm.trans ((collapseShore_eq_none S a).mpr ha))
      obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable (G.edgesInside A S)
        (G.reachable_of_connectedOn hS ha hb)
      exact ⟨p,fun e he => ⟨(G.mem_edgesInside.mp (hp e he)).1,
        fun hn => (Finset.mem_sdiff.mp hn).2 (hp e he)⟩⟩
    · let x : RightShore S := ⟨a,ha⟩
      have ha' : collapseShore S a = some x := (collapseShore_eq_some S a x).mpr rfl
      have hb : b = a := (collapseShore_eq_some S b x).mp (hab.symm.trans ha')
      subst b
      exact ⟨.nil _,fun _ h => (List.not_mem_nil h).elim⟩

private theorem subgraphDegree_eq_boundary_singleton_of_loopless
    {A : Finset E} (hLoopless : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) (v : V) :
    G.subgraphDegree A v = (G.boundaryOn A {v}).card := by
  have h := G.sum_subgraphDegree_eq_inside_boundary A ({v} : Finset V)
  have hEmpty : G.edgesInside A ({v} : Finset V) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heA,h₀,h₁⟩ := G.mem_edgesInside.mp he
    exact hLoopless e heA ((Finset.mem_singleton.mp h₀).trans (Finset.mem_singleton.mp h₁).symm)
  simpa [hEmpty] using h

theorem shore_quotient_loopless {A : Finset E} {S : Finset V}
    (hLoopless : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) :
    ∀ a : ↥(G.shoreRetained A S),
      (quotientBy G (collapseShore S) (G.shoreRetained A S)).vertex a false ≠
        (quotientBy G (collapseShore S) (G.shoreRetained A S)).vertex a true := by
  intro a h
  let e := a.val
  have ha := Finset.mem_sdiff.mp a.property
  change collapseShore S (G.vertex e false) = collapseShore S (G.vertex e true) at h
  by_cases h₀ : G.vertex e false ∈ S
  · have h₁ : G.vertex e true ∈ S := (collapseShore_eq_none S _).mp
        (h.symm.trans ((collapseShore_eq_none S _).mpr h₀))
    exact ha.2 (G.mem_edgesInside.mpr ⟨ha.1,h₀,h₁⟩)
  · let v : RightShore S := ⟨G.vertex e false,h₀⟩
    have h₀' : collapseShore S (G.vertex e false) = some v :=
      (collapseShore_eq_some S _ v).mpr rfl
    exact hLoopless e ha.1 ((collapseShore_eq_some S _ v).mp (h.symm.trans h₀')).symm

/-- Every quotient vertex away from the shore keeps its old incidence
degree, and the collapsed vertex has degree exactly the cut size. -/
theorem degree_shore_quotient {A : Finset E} {S : Finset V}
    (hS : G.ConnectedOn (G.edgesInside A S) S)
    (hLoopless : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) :
    let H := quotientBy G (collapseShore S) (G.shoreRetained A S)
    H.degree none = (G.boundaryOn A S).card ∧
    ∀ v : RightShore S, H.degree (some v) = G.subgraphDegree A v.val := by
  classical
  let R := G.shoreRetained A S
  let H := quotientBy G (collapseShore S) R
  have hCut := G.supportContraction_of_connected_shore hS
  have hLoop := G.shore_quotient_loopless (S := S) hLoopless
  have hSingle (v : Option (RightShore S)) : H.degree v = (H.boundary {v}).card := by
    have h := H.subgraphDegree_eq_boundary_singleton_of_loopless
      (A := Finset.univ) (fun e _ => hLoop e) v
    rw [H.subgraphDegree_univ] at h
    exact h
  have hN : SupportContraction.pullbackShore (collapseShore S) ({none} : Finset (Option (RightShore S))) = S := by
    ext v
    rw [SupportContraction.mem_pullbackShore,Finset.mem_singleton,collapseShore_eq_none]
  have hSome (v : RightShore S) :
      SupportContraction.pullbackShore (collapseShore S) ({some v} : Finset (Option (RightShore S))) =
        {v.val} := by
    ext x
    rw [SupportContraction.mem_pullbackShore,Finset.mem_singleton,collapseShore_eq_some,Finset.mem_singleton]
  change H.degree none = _ ∧ _
  refine ⟨?_,?_⟩
  · rw [hSingle,hCut.card_boundary_pullback,hN]
  · intro v
    rw [hSingle,hCut.card_boundary_pullback,hSome,
      G.subgraphDegree_eq_boundary_singleton_of_loopless hLoopless]

/-- The quotient of a connected shore of boundary at most three
preserves the obstruction. It may swallow one terminal only if the cut
has size two, so the contracted terminal still has degree two. -/
theorem contract_small_terminal_shore
    {A : Finset E} {S : Finset V} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k) (hS : G.ConnectedOn (G.edgesInside A S) S) (hSN : 2 ≤ S.card)
    (hConn : (G.underlyingOn (↑A : Set E)).Connected) (hBr : G.BridgelessOn A)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    (hLoopless : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hBound : (G.boundaryOn A S).card ≤ 3)
    (hAtMostOne : ∀ i j, T i ∈ S → T j ∈ S → i = j)
    (hTerminalCut : ∀ i, T i ∈ S → (G.boundaryOn A S).card = 2)
    (hT : Function.Injective T) (hTD : ∀ i, G.subgraphDegree A (T i) = 2)
    (hNo : ¬ HasWeakTwoLinks G A T) :
    let owner := collapseShore S
    let R := G.shoreRetained A S
    let H := quotientBy G owner R
    G.SupportContraction A owner R ∧ Function.Surjective owner ∧
    Fintype.card (Option (RightShore S)) < Fintype.card V ∧
    Flow8.DevosSeed.Linkage.TwoConnected H.underlying ∧
    (∀ v, H.degree v ≤ 3) ∧
    Function.Injective (owner ∘ T) ∧
    (∀ i, H.degree (owner (T i)) = 2) ∧
    ¬ HasWeakTwoLinks H Finset.univ (owner ∘ T) := by
  classical
  let owner := collapseShore S
  let R := G.shoreRetained A S
  let H := quotientBy G owner R
  have hContract := G.supportContraction_of_connected_shore hS
  have hN : S.Nonempty := Finset.card_pos.mp (by omega)
  have hOnto := collapseShore_surjective hN
  have hTD' (i : Fin k × Bool) : H.degree (owner (T i)) = 2 := by
    by_cases hi : T i ∈ S
    · have hh : owner (T i) = none := (collapseShore_eq_none S (T i)).mpr hi
      rw [hh,(G.degree_shore_quotient hS hLoopless).1,hTerminalCut i hi]
    · let t : RightShore S := ⟨T i,hi⟩
      have hEq : owner (T i) = some t := (collapseShore_eq_some S (T i) t).mpr rfl
      rw [hEq,(G.degree_shore_quotient hS hLoopless).2,hTD i]
  have hT' : Function.Injective (owner ∘ T) := by
    intro i j he
    by_cases hI : T i ∈ S
    · have hi : owner (T i) = none := (collapseShore_eq_none S (T i)).mpr hI
      have hj : owner (T j) = none := he.symm.trans hi
      exact hAtMostOne i j hI ((collapseShore_eq_none S (T j)).mp hj)
    · let t : RightShore S := ⟨T i,hI⟩
      have hi : owner (T i) = some t := (collapseShore_eq_some S (T i) t).mpr rfl
      have hj : owner (T j) = some t := he.symm.trans hi
      exact hT ((collapseShore_eq_some S _ t).mp hj).symm
  have hDeg' (v : Option (RightShore S)) : H.degree v ≤ 3 := by
    cases v with
    | none => rw [(G.degree_shore_quotient hS hLoopless).1]; exact hBound
    | some u => rw [(G.degree_shore_quotient hS hLoopless).2]; exact hDeg u.val
  have hLt : Fintype.card (Option (RightShore S)) < Fintype.card V := by
    have hC := Fintype.card_congr (Equiv.sumCompl (fun v => v ∈ S))
    rw [Fintype.card_sum, Fintype.card_coe] at hC
    rw [Fintype.card_option,← hC]
    change Fintype.card (RightShore S) + 1 < S.card + Fintype.card (RightShore S)
    omega
  have hHC : H.underlying.Connected := by
    refine ⟨?_⟩
    intro u v
    obtain ⟨x,rfl⟩ := hOnto u
    obtain ⟨y,rfl⟩ := hOnto v
    have hR := hContract.project_reachable G (Finset.Subset.refl A) (Finset.univ : Finset (↥R))
      (fun _ _ _ => Finset.mem_univ _) (hConn x y)
    apply hR.mono'
    rintro a b ⟨hNe,e,_,t,h₀,h₁⟩
    exact ⟨hNe,e,t,h₀,h₁⟩
  have hHSize : 4 ≤ Fintype.card (Option (RightShore S)) := by
    have hL := Fintype.card_le_of_injective (owner ∘ T) hT'
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hL
    change k * 2 ≤ Fintype.card (Option (RightShore S)) at hL
    omega
  have hSomeOther (u v : Option (RightShore S)) (_ : u ≠ v) :
      ∃ w, w ≠ u ∧ w ≠ v := by
    by_contra! h
    have hEq : (Finset.univ : Finset (Option (RightShore S))) ⊆ {u,v} :=
      fun w _ => by
        by_cases hW : w = u
        · simp [hW]
        · simpa [h w hW]
    have hCard := Finset.card_le_card hEq
    have hUV : ({u,v} : Finset (Option (RightShore S))).card ≤ 2 := by
      simpa using Finset.card_insert_le (a := u) ({v} : Finset (Option (RightShore S)))
    rw [Finset.card_univ] at hCard
    omega
  have hHBounds (U : Finset (Option (RightShore S))) (hU : U.Nonempty)
      (hProper : U ≠ Finset.univ) : 2 ≤ (H.boundary U).card := by
    obtain ⟨u,hu⟩ := hU
    have hV : ∃ v, v ∉ U := by
      by_contra! hn
      exact hProper (Finset.eq_univ_of_forall hn)
    obtain ⟨v,hv⟩ := hV
    obtain ⟨a,ha⟩ := hOnto u
    obtain ⟨b,hb⟩ := hOnto v
    have ha' : owner a = u := ha
    have hb' : owner b = v := hb
    rw [hContract.card_boundary_pullback]
    exact G.boundaryOn_card_ge_two_of_reachable hBr (hConn b a)
      (fun h => hv (hb' ▸ (SupportContraction.mem_pullbackShore owner U b).mp h))
      ((SupportContraction.mem_pullbackShore owner U a).mpr (ha'.symm ▸ hu))
  have hTwo := H.underlying_twoConnected_of_subcubic_twoEdgeCuts hHC hSomeOther hDeg' hHBounds
  refine ⟨hContract,hOnto,hLt,hTwo,hDeg',hT',hTD',?_⟩
  intro h
  apply hNo
  apply Flow8.DevosSeed.LinkageObstruction.SupportContraction.weakLinks_of_vertexDisjointTwoLinks G hContract
  exact vertexDisjointTwoLinks_of_weakLinks H hT'
    (fun v => (H.subgraphDegree_univ v).symm ▸ hDeg' v)
    (fun i => (H.subgraphDegree_univ _).symm ▸ (hTD' i).le) h

/-- The common special case in which all terminal labels are outside. -/
theorem contract_terminal_free_three_shore
    {A : Finset E} {S : Finset V} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k) (hS : G.ConnectedOn (G.edgesInside A S) S) (hSN : 2 ≤ S.card)
    (hConn : (G.underlyingOn (↑A : Set E)).Connected) (hBr : G.BridgelessOn A)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3)
    (hLoopless : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hBound : (G.boundaryOn A S).card ≤ 3) (hTS : ∀ i, T i ∉ S)
    (hT : Function.Injective T) (hTD : ∀ i, G.subgraphDegree A (T i) = 2)
    (hNo : ¬ HasWeakTwoLinks G A T) :
    let owner := collapseShore S
    let R := G.shoreRetained A S
    let H := quotientBy G owner R
    G.SupportContraction A owner R ∧ Function.Surjective owner ∧
    Fintype.card (Option (RightShore S)) < Fintype.card V ∧
    Flow8.DevosSeed.Linkage.TwoConnected H.underlying ∧
    (∀ v, H.degree v ≤ 3) ∧
    Function.Injective (owner ∘ T) ∧
    (∀ i, H.degree (owner (T i)) = 2) ∧
    ¬ HasWeakTwoLinks H Finset.univ (owner ∘ T) :=
  G.contract_small_terminal_shore hk hS hSN hConn hBr hDeg hLoopless hBound
    (fun i _ hi _ => (hTS i hi).elim) (fun i hi => (hTS i hi).elim) hT hTD hNo

end Collapse

end Flow8.SignedGraph
