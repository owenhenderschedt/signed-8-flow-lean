import Flow8.DevosSeed.ClaimEightFibres
import Flow8.DevosSeed.ClaimSeven

/-! A subcubic shrubbery with a single negative edge has only one nontrivial
component after deletion of that edge's series class, by Claim 3. -/

namespace Flow8.SignedGraph

open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem balancedOn_of_all_positive {B : Finset E}
    (h : ∀ e ∈ B, ¬ G.negative e) : G.BalancedOn B := by
  refine ⟨fun _ => 1,fun _ => Or.inl rfl,fun e he => ?_⟩
  apply (G.compatible_iff_switchBy_positive _ (fun _ => Or.inl rfl) e).mpr
  simpa [switchBy] using h e he

/-- With one negative edge, deleting one series-class incidence kills
every unbalanced circuit, wherever the other series edges lie. -/
theorem balanced_outside_of_hit_single_negative_series
    {A : Finset E} {e f : E} (hpos : ∀ d ∈ A, d ≠ e → ¬ G.negative d)
    (hf : f ∈ G.seriesClass A e) (X : Finset V) (b : Bool)
    (hb : G.vertex f b ∈ X) :
    G.BalancedOn (G.outsideSupport A X) := by
  classical
  by_contra hU
  obtain ⟨C,Y,hC,hCir,hUn⟩ := G.exists_unbalanced_circuitOn _ hU
  have hCA : C ⊆ A := hC.trans (G.outsideSupport_subset _ _)
  have heC : e ∈ C := by
    by_contra he
    exact hUn (G.balancedOn_of_all_positive
      (fun d hd heq => hpos d (hCA hd) (fun h => he (h ▸ hd)) heq))
  have hfC := ((G.mem_seriesClass.mp hf).2 C hCA (hCir.even_degrees G)).mp heC
  have hOut := (Finset.mem_filter.mp (hC hfC)).2
  cases b
  · exact hOut.1 hb
  · exact hOut.2 hb

theorem exists_circuitOn_of_bridgeless_connected
    {B : Finset E} {X : Finset V}
    (hB : G.BridgelessOn B) (hconn : G.ConnectedOn B X) (hX : 2 ≤ X.card) :
    ∃ C Y, C ⊆ B ∧ G.CircuitOn C Y := by
  classical
  obtain ⟨u,hu,v,hv,hne⟩ := Finset.one_lt_card.mp hX
  have hReach := (hconn.preconnected ⟨u,hu⟩ ⟨v,hv⟩).map
    (show ((G.underlyingOn (↑B : Set E)).induce (↑X : Set V)) →g
      G.underlyingOn (↑B : Set E) from ⟨Subtype.val,id⟩)
  obtain ⟨e,he⟩ := G.boundaryOn_nonempty_of_reachable hReach
    (show u ∉ ({v} : Finset V) from by simpa using hne)
    (Finset.mem_singleton_self v)
  have heB := (G.mem_boundaryOn.mp he).1
  obtain ⟨p,hPV,hPE,hp⟩ := G.exists_actual_path_of_reachable (B.erase e) (hB e heB)
  have heP : e ∉ p.edges := fun h => (Finset.mem_erase.mp (hp e h)).1 rfl
  refine ⟨_,_,?_,G.circuitOn_insert_closing e p hPV hPE heP⟩
  exact Finset.insert_subset heB (fun d hd => (Finset.mem_erase.mp (hp d (List.mem_toFinset.mp hd))).2)

theorem two_le_subgraphDegree_of_connected_bridgeless
    {B : Finset E} {X : Finset V} (hB : G.BridgelessOn B)
    (hconn : G.ConnectedOn B X) (hX : 2 ≤ X.card) {v : V} (hv : v ∈ X) :
    2 ≤ G.subgraphDegree B v := by
  classical
  have hne : ∃ u ∈ X, u ≠ v := by
    by_contra! hne
    have hsub : X ⊆ {v} := fun u hu => Finset.mem_singleton.mpr (hne u hu)
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  obtain ⟨u,hu,huv⟩ := hne
  have hReach := (hconn.preconnected ⟨u,hu⟩ ⟨v,hv⟩).map
    (show ((G.underlyingOn (↑B : Set E)).induce (↑X : Set V)) →g
      G.underlyingOn (↑B : Set E) from ⟨Subtype.val,id⟩)
  have hbound := G.boundaryOn_card_ge_two_of_reachable hB hReach
    (show u ∉ ({v} : Finset V) from by simpa using huv) (Finset.mem_singleton_self v)
  have hd := G.sum_subgraphDegree_eq_inside_boundary B ({v} : Finset V)
  rw [Finset.sum_singleton] at hd
  omega

theorem series_component_ne_of_two {A : Finset E} {e : E} (he : e ∈ A)
    (hF : 2 ≤ (G.seriesClass A e).card) {f : E} (hf : f ∈ G.seriesClass A e) :
    let B := A \ G.seriesClass A e
    G.supportComponentOf B (G.vertex f false) ≠ G.supportComponentOf B (G.vertex f true) := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  change 2 ≤ F.card at hF
  change G.supportComponentOf B (G.vertex f false) ≠ G.supportComponentOf B (G.vertex f true)
  intro hEq
  obtain ⟨d,hd,hdf⟩ : ∃ d ∈ F, d ≠ f := by
    by_contra! h
    have hsub : F ⊆ {f} := fun d hd => Finset.mem_singleton.mpr (h d hd)
    have hn := Finset.card_le_card hsub
    simp at hn
    omega
  have href : G.SameCycleCoordinate A f e := G.sameCycleCoordinate_symm (G.mem_seriesClass.mp hf).2
  have hfd : G.SameCycleCoordinate A f d :=
    G.sameCycleCoordinate_trans href (G.mem_seriesClass.mp hd).2
  have hdf' : d ∈ G.seriesClass A f := G.mem_seriesClass.mpr ⟨(G.mem_seriesClass.mp hd).1,hfd⟩
  apply G.not_reachable_avoiding_series_pair (G.mem_seriesClass.mp hf).1 hdf' hdf.symm
  apply (show (G.underlyingOn (↑B : Set E)).Reachable (G.vertex f false) (G.vertex f true) from
    ConnectedComponent.exact hEq).mono'
  apply G.underlyingOn_mono_finite
  intro u hu
  obtain ⟨huA,huF⟩ := Finset.mem_sdiff.mp hu
  exact Finset.mem_erase.mpr
    ⟨fun h => huF (h.symm ▸ hd),Finset.mem_erase.mpr ⟨fun h => huF (h.symm ▸ hf),huA⟩⟩

theorem inside_componentShore_eq_of_series_two {A : Finset E} {e : E} (he : e ∈ A)
    (hF : 2 ≤ (G.seriesClass A e).card) (W : Finset V)
    (c : G.supportComponent (A \ G.seriesClass A e)) :
    let B := A \ G.seriesClass A e
    let X := G.componentShore B W c
    G.edgesInside A X = G.edgesInside B X := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  let X := G.componentShore B W c
  change G.edgesInside A X = G.edgesInside B X
  ext f
  simp only [G.mem_edgesInside]
  constructor
  · rintro ⟨hA,h₀,h₁⟩
    have hf : f ∉ F := fun hf => G.series_component_ne_of_two he hF hf
      ((G.mem_componentShore.mp h₀).2.trans (G.mem_componentShore.mp h₁).2.symm)
    exact ⟨Finset.mem_sdiff.mpr ⟨hA,hf⟩,h₀,h₁⟩
  · exact fun ⟨hB,h₀,h₁⟩ => ⟨(Finset.mem_sdiff.mp hB).1,h₀,h₁⟩

theorem boundary_componentShore_eq_degree_of_series_two
    {A : Finset E} {e : E} (he : e ∈ A) (hF : 2 ≤ (G.seriesClass A e).card)
    {W : Finset V} (hW : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (c : G.supportComponent (A \ G.seriesClass A e)) :
    let F := G.seriesClass A e
    let B := A \ F
    let X := G.componentShore B W c
    (G.boundaryOn A X).card = (G.supportQuotient B F).subgraphDegree Finset.univ c := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  let X := G.componentShore B W c
  change (G.boundaryOn A X).card = _
  have hB (e : E) (he : e ∈ B) (b : Bool) : G.vertex e b ∈ W :=
    hW e (Finset.mem_sdiff.mp he).1 b
  have hBound : G.boundaryOn A X = G.boundaryOn F X := by
    ext f
    simp only [G.mem_boundaryOn]
    constructor
    · rintro ⟨hf,hCut⟩
      refine ⟨?_,hCut⟩
      by_contra hn
      have hB' : f ∈ B := Finset.mem_sdiff.mpr ⟨hf,hn⟩
      exact hCut (propext (G.mem_componentShore_of_edge hB hB' false))
    · exact fun ⟨hf,hCut⟩ => ⟨(G.mem_seriesClass.mp hf).1,hCut⟩
  have hInside : G.edgesInside F X = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hfF,h₀,h₁⟩ := G.mem_edgesInside.mp hf
    exact G.series_component_ne_of_two he hF hfF
      ((G.mem_componentShore.mp h₀).2.trans (G.mem_componentShore.mp h₁).2.symm)
  have hSum := G.sum_subgraphDegree_eq_inside_boundary F X
  rw [hInside,Finset.card_empty,mul_zero,zero_add,← hBound] at hSum
  exact hSum.symm.trans (G.sum_subgraphDegree_componentShore B F W
    (fun f hf b => hW f (G.mem_seriesClass.mp hf).1 b) c)

end Flow8.SignedGraph
