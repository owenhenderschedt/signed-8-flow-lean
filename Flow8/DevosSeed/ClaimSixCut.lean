import Flow8.DevosSeed.ClaimSixFan

/-! Turning a vertex-Menger separator into a concrete edge cut. At
a separator vertex of degree at most three, choosing the side that
already contains at least two incidences leaves at most one crossing
incidence to charge to that separator vertex. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem oriented_boundary {A : Finset E} {W : Finset V} {e : E}
    (he : e ∈ G.boundaryOn A W) :
    ∃ i : Bool, G.vertex e i ∈ W ∧ G.vertex e (!i) ∉ W := by
  have hm := (G.mem_boundaryOn.mp he).2
  by_cases h₀ : G.vertex e false ∈ W
  · exact ⟨false,h₀,fun h₁ => hm (propext ⟨fun _ => h₁,fun _ => h₀⟩)⟩
  · have h₁ : G.vertex e true ∈ W := by
      by_contra hn
      exact hm (propext ⟨fun h => (h₀ h).elim,fun h => (hn h).elim⟩)
    exact ⟨true,h₁,h₀⟩

private theorem outside_walk_support
    (A : Finset E) (S : Finset V) {x y : V}
    (p : (G.underlyingOn (↑(G.outsideSupport A S) : Set E)).Walk x y)
    (hx : x ∉ S) : ∀ z ∈ p.support, z ∉ S := by
  induction p with
  | nil =>
    intro z hz
    simp only [Walk.support_nil,List.mem_singleton] at hz
    exact hz.symm ▸ hx
  | @cons x y w h p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | ht
    · exact hx
    · obtain ⟨_, e, he, b, _, hy⟩ := h
      have hEnds := (Finset.mem_filter.mp he).2
      have hY : y ∉ S := by
        cases b
        · exact hy ▸ hEnds.2
        · exact hy ▸ hEnds.1
      exact ih hY z ht

/-- In subcubic incidence counting, a vertex separator between a root and
a target set of minimum internal degree two yields an edge boundary of
no greater cardinality. -/
theorem exists_small_edge_boundary_of_vertex_separator
    {A : Finset E} {T S : Finset V} {x : V}
    (hDegree : ∀ v, G.subgraphDegree A v ≤ 3)
    (hTarget : ∀ v ∈ T, 2 ≤ G.subgraphDegree (G.edgesInside A T) v)
    (hSep : SeparatesTargets (G.underlyingOn (↑A : Set E)) x T S) :
    ∃ W : Finset V, x ∈ W ∧ Disjoint W T ∧ (G.boundaryOn A W).card ≤ S.card := by
  classical
  let B := G.outsideSupport A S
  let R := G.reachableShore B x
  have hXR : x ∈ R := G.mem_reachableShore.mpr (.refl _)
  have hRS : Disjoint R S := by
    apply Finset.disjoint_left.mpr
    intro v hv hvS
    obtain ⟨p⟩ := G.mem_reachableShore.mp hv
    exact G.outside_walk_support A S p hSep.1 v p.end_mem_support hvS
  have hRT : Disjoint R T := by
    apply Finset.disjoint_left.mpr
    intro v hv hvT
    obtain ⟨p⟩ := G.mem_reachableShore.mp hv
    let emb : G.underlyingOn (↑B : Set E) →g G.underlyingOn (↑A : Set E) :=
      ⟨id, by
        rintro u w ⟨hn,e,he,b,hu,hw⟩
        exact ⟨hn,e,G.outsideSupport_subset A S he,b,hu,hw⟩⟩
    let q : (G.underlyingOn (↑A : Set E)).Walk x v :=
      (p.map emb).copy (show emb x = x from rfl) (show emb v = v from rfl)
    obtain ⟨u,hu,huS⟩ := hSep.2 v hvT q
    have hU : u ∈ p.support := by
      simp only [q,Walk.support_copy,Walk.support_map] at hu
      obtain ⟨z,hz,hEq⟩ := List.mem_map.mp hu
      have hEq' : z = u := hEq
      exact hEq' ▸ hz
    exact G.outside_walk_support A S p hSep.1 u hU huS
  let I (v : V) : Finset (Incidence E) :=
    (A.product (Finset.univ : Finset Bool)).filter (fun a => G.atVertex a = v)
  let IR (v : V) := (I v).filter (fun a => G.vertex a.1 (!a.2) ∈ R)
  let J := S.filter (fun v => 2 ≤ (IR v).card)
  let W := R ∪ J
  have hCountI (v : V) : (I v).card = G.subgraphDegree A v := rfl
  have hSub (v : V) : IR v ⊆ I v := Finset.filter_subset _ _
  have hJ (v : V) : v ∈ J ↔ v ∈ S ∧ 2 ≤ (IR v).card := Finset.mem_filter
  have hJT : Disjoint J T := by
    apply Finset.disjoint_left.mpr
    intro v hvJ hvT
    let IT := ((G.edgesInside A T).product (Finset.univ : Finset Bool)).filter
      (fun a => G.atVertex a = v)
    have hIT : IT ⊆ I v \ IR v := by
      rintro ⟨e,b⟩ he
      obtain ⟨hprod,hAt⟩ := Finset.mem_filter.mp he
      obtain ⟨hE,hEnds₀,hEnds₁⟩ := G.mem_edgesInside.mp (Finset.mem_product.mp hprod).1
      have hI : (e,b) ∈ I v :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hE,Finset.mem_univ _⟩,hAt⟩
      refine Finset.mem_sdiff.mpr ⟨hI,fun h => ?_⟩
      have hE := (Finset.mem_filter.mp h).2
      cases b
      · exact Finset.disjoint_left.mp hRT hE hEnds₁
      · exact Finset.disjoint_left.mp hRT hE hEnds₀
    have hL : IT.card ≤ (I v \ IR v).card := Finset.card_le_card hIT
    have hT : 2 ≤ IT.card := hTarget v hvT
    have hH := hDegree v
    have hAc := (hJ v).mp hvJ
    rw [Finset.card_sdiff_of_subset (hSub v), hCountI] at hL
    omega
  have hWT : Disjoint W T := Finset.disjoint_union_left.mpr ⟨hRT,hJT⟩
  let Charge (v : V) :=
    if v ∈ J then I v \ IR v else IR v
  have hCharge (v : V) (hv : v ∈ S) : (Charge v).card ≤ 1 := by
    by_cases h : v ∈ J
    · have hR := ((hJ v).mp h).2
      have hHi := hDegree v
      simp only [Charge, h, if_true, Finset.card_sdiff_of_subset (hSub v), hCountI]
      omega
    · have hR : ¬ 2 ≤ (IR v).card := fun hY => h ((hJ v).mpr ⟨hv,hY⟩)
      simp only [Charge,h,if_false]
      omega
  have pick (e : E) (he : e ∈ G.boundaryOn A W) :
      ∃ v ∈ S, ∃ b : Bool, (e,b) ∈ Charge v := by
    obtain ⟨i,hi,ho⟩ := G.oriented_boundary he
    have hEa := (G.mem_boundaryOn.mp he).1
    have memI (b : Bool) : (e,b) ∈ I (G.vertex e b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hEa,Finset.mem_univ _⟩,rfl⟩
    have hNoR : G.vertex e (!i) ∉ R := fun h => ho (Finset.mem_union_left J h)
    have hNoJ : G.vertex e (!i) ∉ J := fun h => ho (Finset.mem_union_right R h)
    rcases Finset.mem_union.mp hi with hR | hJ'
    · have huvS : G.vertex e (!i) ∈ S := by
        by_contra hn
        have huNot : G.vertex e i ∉ S := fun h => Finset.disjoint_left.mp hRS hR h
        have heB : e ∈ B := by
          cases i
          · exact Finset.mem_filter.mpr ⟨hEa,huNot,hn⟩
          · exact Finset.mem_filter.mpr ⟨hEa,hn,huNot⟩
        exact hNoR (G.mem_reachableShore.mpr ((G.mem_reachableShore.mp hR).trans
          (G.reachable_step_of_mem B e heB i)))
      refine ⟨_,huvS,!i,?_⟩
      rw [show Charge (G.vertex e (!i)) = IR (G.vertex e (!i)) from if_neg hNoJ]
      exact Finset.mem_filter.mpr ⟨memI (!i), by simpa only [Bool.not_not] using hR⟩
    · refine ⟨_,((hJ _).mp hJ').1,i,?_⟩
      rw [show Charge (G.vertex e i) = I (G.vertex e i) \ IR (G.vertex e i)
        from if_pos hJ']
      exact Finset.mem_sdiff.mpr ⟨memI i,fun h => hNoR (Finset.mem_filter.mp h).2⟩
  let assign (e : G.boundaryOn A W) : S :=
    ⟨(pick e e.property).choose,(pick e e.property).choose_spec.1⟩
  have hInj : Function.Injective assign := by
    intro e f heq
    apply Subtype.ext
    by_contra hn
    have hEq : (assign e).val = (assign f).val := congrArg Subtype.val heq
    obtain ⟨i,hi⟩ := (pick e e.property).choose_spec.2
    obtain ⟨j,hj⟩ := (pick f f.property).choose_spec.2
    have hi' : (e.val,i) ∈ Charge (assign e).val := hi
    have hj' : (f.val,j) ∈ Charge (assign e).val := hEq.symm ▸ hj
    have hNe : (e.val,i) ≠ (f.val,j) := fun h => hn (congrArg Prod.fst h)
    have hBig := Finset.one_lt_card.mpr ⟨_,hi',_,hj',hNe⟩
    have hSmall := hCharge (assign e).val (assign e).property
    omega
  refine ⟨W,Finset.mem_union_left J hXR,hWT,?_⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective assign hInj

/-- Claim 6, initial separator: for any cubic vertex outside two disjoint
unbalanced circuits, find an actual two-edge boundary keeping both
circuits on the opposite side. -/
theorem MinimalBadWatering.exists_two_cut_separating_circuits
    {A C D : Finset E} {X Y : Finset V} {x : V} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hCUn : ¬ G.BalancedOn C) (hDUn : ¬ G.BalancedOn D) (hXY : Disjoint X Y)
    (hx : x ∉ X ∪ Y) (hx3 : G.subgraphDegree A x = 3) :
    ∃ W : Finset V, x ∈ W ∧ Disjoint W (X ∪ Y) ∧ (G.boundaryOn A W).card = 2 := by
  have hRemC : G.RemovableCircuitOn A C X := ⟨hCA,hC,Or.inl hCUn⟩
  have hRemD : G.RemovableCircuitOn A D Y := ⟨hDA,hD,Or.inl hDUn⟩
  cases t with
  | none => exact (h.no_removable_of_none hRemC).elim
  | some p =>
    have hNoX := (h.removable_constraints hRemC).1
    have hNoY := (h.removable_constraints hRemD).1
    have hNo := G.no_three_fan_to_disjoint_unbalanced_circuits hx hCA hDA hC hD
      hCUn hDUn hXY hNoX hNoY
    obtain ⟨S,hS,hSep⟩ := (fan_or_small_separator _ x (X ∪ Y) hx 3).resolve_left hNo
    have hTarget (v : V) (hv : v ∈ X ∪ Y) :
        2 ≤ G.subgraphDegree (G.edgesInside A (X ∪ Y)) v := by
      rcases Finset.mem_union.mp hv with hVX | hVY
      · have hSub : C ⊆ G.edgesInside A (X ∪ Y) := by
          intro e he
          have hEnds := (G.mem_edgesInside.mp (hC.inside he)).2
          exact G.mem_edgesInside.mpr ⟨hCA he,Finset.mem_union_left Y hEnds.1,
            Finset.mem_union_left Y hEnds.2⟩
        exact hC.degree v hVX ▸ G.subgraphDegree_mono hSub v
      · have hSub : D ⊆ G.edgesInside A (X ∪ Y) := by
          intro e he
          have hEnds := (G.mem_edgesInside.mp (hD.inside he)).2
          exact G.mem_edgesInside.mpr ⟨hDA he,Finset.mem_union_right X hEnds.1,
            Finset.mem_union_right X hEnds.2⟩
        exact hD.degree v hVY ▸ G.subgraphDegree_mono hSub v
    obtain ⟨W,hxW,hWT,hCard⟩ :=
      G.exists_small_edge_boundary_of_vertex_separator h.shrubbery.subcubic hTarget hSep
    obtain ⟨v,hvX⟩ := hC.nonempty
    have hvW : v ∉ W := fun h => Finset.disjoint_left.mp hWT h (Finset.mem_union_left Y hvX)
    have hxA : x ∈ G.wateringVertices A := G.mem_wateringVertices.mpr (by
      rw [G.supportDegree_eq_subgraphDegree,hx3]; decide)
    have hvA := hC.vertices_subset_wateringVertices G hCA hvX
    have hNon := h.border_nonempty_of_active_opposite hxA hvA hxW hvW
    have hOne := h.no_single_cut W
    rw [G.borderSupport_eq_boundaryOn] at hNon hOne
    have hPos := Finset.card_pos.mpr hNon
    exact ⟨W,hxW,hWT,by omega⟩

/-- The form of the separator used immediately after Claim 5. -/
theorem MinimalBadWatering.exists_cubic_and_two_cut_separating_circuits
    {A C D : Finset E} {X Y : Finset V} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hCUn : ¬ G.BalancedOn C) (hDUn : ¬ G.BalancedOn D) (hXY : Disjoint X Y) :
    ∃ x, G.subgraphDegree A x = 3 ∧
      ∃ W : Finset V, x ∈ W ∧ Disjoint W (X ∪ Y) ∧ (G.boundaryOn A W).card = 2 := by
  have hExists : ∃ x, G.subgraphDegree A x = 3 ∧ x ∉ X ∪ Y := by
    by_contra hn
    exact h.claim_five G hCA hDA hC hD hCUn hDUn hXY (fun v hv => by
      by_contra hvN
      exact hn ⟨v,hv,hvN⟩)
  obtain ⟨x,hxD,hx⟩ := hExists
  exact ⟨x,hxD,h.exists_two_cut_separating_circuits G hCA hDA hC hD hCUn hDUn hXY hx hxD⟩

end Flow8.SignedGraph
