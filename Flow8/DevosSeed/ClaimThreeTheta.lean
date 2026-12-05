import Flow8.DevosSeed.ClaimThreePaths
import Flow8.DevosSeed.SeriesCuts
import Flow8.DevosSeed.WateringMinimalTheta
import Flow8.DevosSeed.StructureBalance
import Flow8.DevosSeed.TwoShoreBalance

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem cut_has_inner_endpoint {A : Finset E} {S : Finset V} {e : E}
    (he : e ∈ G.boundaryOn A S) :
    ∃ b : Bool, G.vertex e b ∈ S ∧ G.vertex e (!b) ∉ S := by
  classical
  have hc := (G.mem_boundaryOn.mp he).2
  by_cases h : G.vertex e false ∈ S
  · exact ⟨false,h,fun hh => hc (propext ⟨fun _ => hh,fun _ => h⟩)⟩
  · exact ⟨true,by by_contra hn; exact hc (propext ⟨fun x => (h x).elim,fun x => (hn x).elim⟩),h⟩

private theorem circuitOn_bridgeless {D : Finset E} {X : Finset V} (hD : G.CircuitOn D X) :
    G.BridgelessOn D := by
  classical
  intro e he
  by_contra h
  let U := Finset.univ.filter fun v =>
    (G.underlyingOn (↑(D.erase e) : Set E)).Reachable (G.vertex e false) v
  have hu (v : V) : v ∈ U ↔ (G.underlyingOn (↑(D.erase e) : Set E)).Reachable
      (G.vertex e false) v := by simp [U]
  have hsrc : G.vertex e false ∈ U := (hu _).2 (.refl _)
  have hdst : G.vertex e true ∉ U := fun z => h ((hu _).1 z)
  have hm : e ∈ G.boundaryOn D U := G.mem_boundaryOn.mpr
    ⟨he,fun hn => hdst (hn ▸ hsrc)⟩
  have hCut : G.boundaryOn D U = {e} := by
    refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hm)
    intro d hd
    obtain ⟨hdD,hdCross⟩ := G.mem_boundaryOn.mp hd
    by_contra hdn
    have hn : d ≠ e := by simpa using hdn
    have hdE : d ∈ D.erase e := Finset.mem_erase.mpr ⟨hn,hdD⟩
    have hwalk : (G.vertex d false ∈ U) ↔ (G.vertex d true ∈ U) := by
      constructor <;> intro hh
      · exact (hu _).2 (((hu _).1 hh).trans (G.edge_reachable (↑(D.erase e) : Set E) d hdE false))
      · exact (hu _).2 (((hu _).1 hh).trans (G.edge_reachable (↑(D.erase e) : Set E) d hdE true))
    exact hdCross (propext hwalk)
  have hEven := G.even_boundaryOn_of_even_support D U (G.circuitOn_even_degree hD)
  rw [hCut,Finset.card_singleton] at hEven
  exact (by decide : ¬ Even (1 : ℕ)) hEven

/-- Outside connectivity follows from the corresponding two-cut, with all
endpoints understood to be in the actual supported vertex set. -/
theorem connectedOn_outside_of_two_cut {A : Finset E} {V₀ S : Finset V}
    (hAv : A ⊆ G.edgesInside A V₀) (hconn : G.ConnectedOn A V₀) (hBr : G.BridgelessOn A)
    (hSn : S.Nonempty) (hSV : S ⊂ V₀) (hcut : (G.boundaryOn A S).card = 2) :
    G.ConnectedOn (G.outsideSupport A S) (V₀ \ S) := by
  classical
  let W := V₀ \ S
  have hWn : W.Nonempty := Finset.sdiff_nonempty.mpr
    (fun hh => (ne_of_lt hSV) (Finset.Subset.antisymm hSV.le hh))
  have hWlt : W ⊂ V₀ := Finset.sdiff_ssubset hSV.le hSn
  have heq : G.edgesInside A W = G.outsideSupport A S := by
    ext e
    simp only [G.mem_edgesInside, outsideSupport,Finset.mem_filter,W,Finset.mem_sdiff]
    constructor
    · tauto
    · rintro ⟨he,ha,hb⟩
      have hv := (G.mem_edgesInside.mp (hAv he)).2
      exact ⟨he,⟨hv.1,ha⟩,hv.2,hb⟩
  have hB : G.boundaryOn A W = G.boundaryOn A S := by
    ext e
    simp only [G.mem_boundaryOn]
    by_cases hm : e ∈ A
    · have h := (G.mem_edgesInside.mp (hAv hm)).2
      simp only [hm,true_and,W,Finset.mem_sdiff,h.1,h.2]
      by_cases h₀ : G.vertex e false ∈ S <;> by_cases h₁ : G.vertex e true ∈ S <;>
        simp [h₀,h₁]
    · simp [hm]
  rw [← heq]
  exact G.connectedOn_inside_of_small_boundary hconn hBr hWn hWlt (by rw [hB,hcut]; decide)

/-- An unbalanced circuit crossing both ports of a two-cut can be retained
and joined to the outside. If the connected outside contains a circuit,
there is an extra outside edge at the unbalanced circuit. All edges in
this retained support remain on circuits. -/
theorem theta_of_crossing_circuit_outside
    {A D T : Finset E} {V₀ S X Y : Finset V}
    (hAv : A ⊆ G.edgesInside A V₀)
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hBr : G.BridgelessOn A)
    (hConn : G.ConnectedOn (G.outsideSupport A S) (V₀ \ S))
    {p q : E} (hpq : p ≠ q) (hCut : G.boundaryOn A S = {p,q})
    (hDA : D ⊆ A) (hD : G.CircuitOn D X) (hDneg : ¬ G.BalancedOn D)
    (hp : p ∈ D) (hq : q ∈ D)
    (hTout : T ⊆ G.outsideSupport A S) (hT : G.CircuitOn T Y) :
    G.UnbalancedThetaOn (D ∪ G.outsideSupport A S) := by
  classical
  let O := G.outsideSupport A S
  let B := D ∪ O
  let W := V₀ \ S
  have hBA : B ⊆ A := Finset.union_subset hDA (G.outsideSupport_subset A S)
  have hDB : D ⊆ B := Finset.subset_union_left
  have hOB : O ⊆ B := Finset.subset_union_right
  have hBmax (v : V) : G.subgraphDegree B v ≤ 3 :=
    (G.subgraphDegree_mono hBA v).trans (hmax v)
  have hqCut : q ∈ G.boundaryOn A S := by simp [hCut]
  obtain ⟨qb,hqIn,hqOut⟩ := G.cut_has_inner_endpoint hqCut
  have hqX : ∀ b : Bool, G.vertex q b ∈ X := by
    have h := (G.mem_edgesInside.mp (hD.inside hq)).2
    intro b
    cases b
    · exact h.1
    · exact h.2
  let r := G.vertex q (!qb)
  have hrX : r ∈ X := hqX (!qb)
  have hrW : r ∈ W := by
    have ha := (G.mem_edgesInside.mp (hAv (hDA hq))).2
    have hv : r ∈ V₀ := by
      unfold r
      cases qb
      · exact ha.2
      · exact ha.1
    exact Finset.mem_sdiff.mpr ⟨hv,hqOut⟩
  have hReachX {v : V} (hv : v ∈ X) :
      (G.underlyingOn (↑D : Set E)).Reachable r v := by
    let incl : ((G.underlyingOn (↑D : Set E)).induce (↑X : Set V)) →g
        (G.underlyingOn (↑D : Set E)) := ⟨Subtype.val,id⟩
    exact (hD.connected.preconnected ⟨r,hrX⟩ ⟨v,hv⟩).map incl
  have attach (e : E) (heA : e ∈ A) (b : Bool) (hin : G.vertex e b ∈ S)
      (hout : G.vertex e (!b) ∉ S) : e ∈ D := by
    have hcross : e ∈ G.boundaryOn A S := by
      apply G.mem_boundaryOn.mpr
      refine ⟨heA,?_⟩
      cases b
      · exact fun h => hout (h ▸ hin)
      · exact fun h => hout (h.symm ▸ hin)
    rw [hCut,Finset.mem_insert,Finset.mem_singleton] at hcross
    rcases hcross with rfl | rfl
    · exact hp
    · exact hq
  have hBridgeB : G.BridgelessOn B := by
    intro e he
    by_cases heD : e ∈ D
    · exact (G.circuitOn_bridgeless hD e heD).mono'
        (G.underlyingOn_mono_finite (Finset.erase_subset_erase e hDB))
    · have heO : e ∈ O := (Finset.mem_union.mp he).resolve_left heD
      obtain ⟨_,h0,h1⟩ := Finset.mem_filter.mp heO
      have hSub : D ⊆ B.erase e := fun d hd =>
        Finset.mem_erase.mpr ⟨fun h => heD (h ▸ hd),hDB hd⟩
      apply G.reachable_replace_shore_outside (↑(A.erase e) : Set E) (↑(B.erase e) : Set E) S r
        _ _ h0 h1 (hBr e (hBA he))
      · intro f hf hn
        obtain ⟨hne,hfA⟩ := Finset.mem_erase.mp hf
        apply Finset.mem_erase.mpr
        refine ⟨hne,?_⟩
        by_cases hf0 : G.vertex f false ∈ S
        · exact hDB (attach f hfA false hf0 (fun hf1 => hn ⟨hf0,hf1⟩))
        · by_cases hf1 : G.vertex f true ∈ S
          · exact hDB (attach f hfA true hf1 hf0)
          · exact hOB (Finset.mem_filter.mpr ⟨hfA,hf0,hf1⟩)
      · intro f hf b hfin hfout
        have hfD := attach f (Finset.mem_erase.mp hf).2 b hfin hfout
        have hX := (G.mem_edgesInside.mp (hD.inside hfD)).2
        have hx : G.vertex f b ∈ X := by
          cases b
          · exact hX.1
          · exact hX.2
        exact (hReachX hx).mono' (G.underlyingOn_mono_finite hSub)
  have hex : ∃ f ∈ O, f ∉ D ∧ ∃ b : Bool, G.vertex f b ∈ X := by
    by_contra! hno
    have hn (f : E) (hf : f ∈ (↑O : Set E)) : f ∉ G.boundaryOn O X := by
      intro he
      have hcx := (G.mem_boundaryOn.mp he).2
      by_cases h : f ∈ D
      · have hx := (G.mem_edgesInside.mp (hD.inside h)).2
        exact hcx (propext ⟨fun _ => hx.2,fun _ => hx.1⟩)
      · exact hcx (propext ⟨fun x => (hno f hf h false x).elim,fun x => (hno f hf h true x).elim⟩)
    have hWX : W ⊆ X := by
      intro w hw
      let incl : ((G.underlyingOn (↑O : Set E)).induce (↑W : Set V)) →g
          (G.underlyingOn (↑O : Set E)) := ⟨Subtype.val,id⟩
      have hh := (hConn.preconnected ⟨r,hrW⟩ ⟨w,hw⟩).map incl
      exact (G.reach_preserves_mem_of_no_boundary X (↑O : Set E) (Set.Subset.rfl) hn hh).mp hrX
    have hOD : O ⊆ D := by
      intro f hf
      by_contra h
      have hOut := (Finset.mem_filter.mp hf).2.1
      have hfV := (G.mem_edgesInside.mp (hAv (hBA (hOB hf)))).2.1
      exact hno f hf h false (hWX (Finset.mem_sdiff.mpr ⟨hfV,hOut⟩))
    have htD : T = D := G.circuit_eq_of_circuit_subset hT hD (hTout.trans hOD)
    have hqO : q ∈ O := hTout (htD.symm ▸ hq)
    have hq' := (Finset.mem_filter.mp hqO).2
    cases qb
    · exact hq'.1 hqIn
    · exact hq'.2 hqIn
  obtain ⟨f,hfO,hfD,b,hx⟩ := hex
  let x := G.vertex f b
  let fibres (C : Finset E) := (C.product (Finset.univ : Finset Bool)).filter
    (fun a => G.atVertex a = x)
  have hNew : (f,b) ∉ fibres D := by
    intro hh
    exact hfD (Finset.mem_product.mp (Finset.mem_filter.mp hh).1).1
  have hIns : insert (f,b) (fibres D) ⊆ fibres B := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hOB hfO,Finset.mem_univ _⟩,rfl⟩
    · obtain ⟨hm,hAt⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hDB (Finset.mem_product.mp hm).1,Finset.mem_univ _⟩,hAt⟩
  have hLo := Finset.card_le_card hIns
  rw [Finset.card_insert_of_notMem hNew] at hLo
  change G.subgraphDegree D x + 1 ≤ G.subgraphDegree B x at hLo
  have h3 : G.subgraphDegree B x = 3 := by
    rw [hD.degree x hx] at hLo
    exact le_antisymm (hBmax x) hLo
  exact G.unbalancedThetaOn_of_cubic_vertex_on_circuit hBmax hBridgeB hDB hD hDneg hx h3


private theorem unbalanced_of_watering_witness {A : Finset E}
    (hw : G.WateringWitnessOn A) : ¬ G.BalancedOn A := by
  intro hb
  rcases hw with ⟨D,X,hDA,_,hDNo,_⟩ | ⟨e,he,hLoop,hNeg⟩
  · exact hDNo (G.balancedOn_mono hDA hb)
  · obtain ⟨s,hs,hBal⟩ := hb
    have h := hBal e he
    have hsign : G.sign e false = G.sign e true := by
      unfold sign
      rw [hNeg]
    unfold compatible at h
    rw [hLoop,hsign] at h
    rcases hs (G.vertex e true) with ha | ha <;>
      rcases G.sign_eq e true with hb | hb <;> simp [ha,hb] at h

private theorem outside_eq_inside_compl (A : Finset E) (S : Finset V) :
    G.outsideSupport A S = G.edgesInside A (Finset.univ \ S) := by
  classical
  ext e
  simp [outsideSupport,Finset.mem_sdiff,G.mem_edgesInside]

namespace MinimalBadWatering

/-- The obstruction in Claim 3: a balanced shore of a two-cut with a
removable circuit inside is incompatible with either a theta outside
or a balanced outside containing a circuit. -/
theorem no_removable_inside_two_cut
    {A C : Finset E} {V₀ S X : Finset V} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hAv : A ⊆ G.edgesInside A V₀)
    (hConn : G.ConnectedOn A V₀) (hBr : G.BridgelessOn A)
    (hS : S.Nonempty) (hSV : S ⊂ V₀)
    (hCut : (G.boundaryOn A S).card = 2)
    (hIn : G.BalancedOn (G.edgesInside A S))
    (hOut : G.UnbalancedThetaOn (G.outsideSupport A S) ∨
      (G.BalancedOn (G.outsideSupport A S) ∧
        ∃ T Y, T ⊆ G.outsideSupport A S ∧ G.CircuitOn T Y))
    (hXS : X ⊆ S) :
    ¬ G.RemovableCircuitOn A C X := by
  classical
  intro hC
  cases t with
  | none => exact h.no_removable_of_none hC
  | some k =>
    have hSout : G.outsideSupport A S ⊆ G.outsideSupport A X := by
      intro e he
      obtain ⟨heA,h0,h1⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heA,fun hx => h0 (hXS hx),fun hx => h1 (hXS hx)⟩
    rcases hOut with hTheta | ⟨hBalOut,T,Y,hTout,hT⟩
    · exact h.no_removable_of_theta_outside (G.unbalancedThetaOn_mono hSout hTheta) hC
    have hCbal : G.BalancedOn C := by
      apply G.balancedOn_mono _ hIn
      intro e he
      obtain ⟨_,e0,e1⟩ := G.mem_edgesInside.mp (hC.2.1.inside he)
      exact G.mem_edgesInside.mpr ⟨hC.1 he,hXS e0,hXS e1⟩
    have hCzero := G.negativeParityOn_zero_of_balancedOn C hCbal
      (G.circuitOn_even_degree hC.2.1)
    have hBad := G.unbalanced_of_watering_witness
      ((wateringTargetAllowed_some G.WateringWitnessOn A k).mp h.allowed)
    obtain ⟨p,q,hpq,hEq⟩ := Finset.card_eq_two.mp hCut
    have hBalErase : G.BalancedOn (A.erase q) :=
      G.balanced_erase_of_two_balanced_shores A S hIn
        ((G.outside_eq_inside_compl A S) ▸ hBalOut) p q hpq hEq
    have has_q_of_no {D : Finset E} (hDA : D ⊆ A) (hd : ¬ G.BalancedOn D) :
        q ∈ D := by
      by_contra hn
      apply hd
      apply G.balancedOn_mono _ hBalErase
      intro e he
      exact Finset.mem_erase.mpr ⟨fun heq => hn (heq ▸ he),hDA he⟩
    obtain ⟨D₀,hD₀A,X₀,hD₀,hOdd⟩ :=
      G.exists_oddCircuit_of_unbalanced A h.shrubbery.subcubic hBad
    have hD₀No := G.unbalanced_of_even_support_odd_neg D₀ (G.circuitOn_even_degree hD₀) hOdd
    have hq₀ := has_q_of_no hD₀A hD₀No
    have hA₀bal : G.BalancedOn (G.outsideSupport A X₀) := by
      apply G.balancedOn_mono _ hBalErase
      intro e he
      obtain ⟨hA,e0,_⟩ := Finset.mem_filter.mp he
      exact Finset.mem_erase.mpr ⟨fun heq => e0 (heq.symm ▸
        (G.mem_edgesInside.mp (hD₀.inside hq₀)).2.1),hA⟩
    have hpar₀ : G.negativeParityOn D₀ = 1 := hOdd.natCast_zmod_two
    have hk1 : k ≠ 1 := by
      intro he
      exact h.no_removable_of_balanced_outside hA₀bal (hpar₀.trans he.symm)
        ⟨hD₀A,hD₀,Or.inl hD₀No⟩
    have hk0 : k = 0 := by
      fin_cases k
      · rfl
      · exact (hk1 rfl).elim
    have hAfterNo : ¬ G.BalancedOn (G.outsideSupport A X) := by
      intro hb
      exact h.no_removable_of_balanced_outside hb (hCzero.trans hk0.symm) hC
    have hOA : G.outsideSupport A X ⊆ A := G.outsideSupport_subset A X
    obtain ⟨D,hDO,Z,hD,hDOdd⟩ := G.exists_oddCircuit_of_unbalanced (G.outsideSupport A X)
      (fun v => (G.subgraphDegree_mono hOA v).trans (h.shrubbery.subcubic v)) hAfterNo
    have hDA := hDO.trans hOA
    have hDNo := G.unbalanced_of_even_support_odd_neg D (G.circuitOn_even_degree hD) hDOdd
    have hqD := has_q_of_no hDA hDNo
    have hpD := G.circuit_contains_two_cut hD hDA hpq hEq hqD
    have hOC := G.connectedOn_outside_of_two_cut hAv hConn hBr hS hSV hCut
    have hΘ : G.UnbalancedThetaOn (D ∪ G.outsideSupport A S) :=
      G.theta_of_crossing_circuit_outside hAv h.shrubbery.subcubic hBr hOC hpq hEq
        hDA hD hDNo hpD hqD hTout hT
    exact h.no_removable_of_theta_outside
      (G.unbalancedThetaOn_mono (Finset.union_subset hDO hSout) hΘ) hC

end MinimalBadWatering

end Flow8.SignedGraph
