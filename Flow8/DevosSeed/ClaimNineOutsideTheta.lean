import Flow8.DevosSeed.ClaimNineTrace

/-! A pair of intersecting distinct quotient circuits, one unbalanced,
gives the exterior theta certificate for the corresponding fibre. -/

namespace Flow8.SignedGraph

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

lemma bridgelessOn_union {C D : Finset E} (hC : G.BridgelessOn C) (hD : G.BridgelessOn D) : G.BridgelessOn (C ∪ D) := by
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · exact (hC e h).mono' (G.underlyingOn_mono_finite (Finset.erase_subset_erase _ Finset.subset_union_left))
  · exact (hD e h).mono' (G.underlyingOn_mono_finite (Finset.erase_subset_erase _ Finset.subset_union_right))

lemma connected_union_circuits {C D : Finset E} {X Y : Finset V} {z : V}
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y) (hzX : z ∈ X) (hzY : z ∈ Y) :
    G.ConnectedOn (C ∪ D) (X ∪ Y) := by
  have hIns : C ∪ D ⊆ G.edgesInside (C ∪ D) (X ∪ Y) := by
    intro e he
    refine G.mem_edgesInside.mpr ⟨he,?_⟩
    rcases Finset.mem_union.mp he with h | h
    · have h := (G.mem_edgesInside.mp (hC.inside h)).2
      exact ⟨Finset.mem_union_left _ h.1,Finset.mem_union_left _ h.2⟩
    · have h := (G.mem_edgesInside.mp (hD.inside h)).2
      exact ⟨Finset.mem_union_right _ h.1,Finset.mem_union_right _ h.2⟩
  have reach (v : V) (hv : v ∈ X ∪ Y) : (G.underlyingOn (↑(C ∪ D) : Set E)).Reachable z v := by
    rcases Finset.mem_union.mp hv with h | h
    · exact (G.reachable_of_connectedOn hC.connected hzX h).mono' (G.underlyingOn_mono_finite Finset.subset_union_left)
    · exact (G.reachable_of_connectedOn hD.connected hzY h).mono' (G.underlyingOn_mono_finite Finset.subset_union_right)
  exact G.connectedOn_of_reachable_inside ⟨z,Finset.mem_union_left _ hzX⟩ hIns
    (fun _ hu _ hv => (reach _ hu).symm.trans (reach _ hv))

variable {A B F : Finset E}

/-- The signed pair-of-circuits certificate lifts outside an avoided
fibre, as required before ruling out a nontrivial degree-two fibre. -/
theorem unbalancedTheta_outside_of_quotient_circuit_pair
    (hA : B ∪ F = A) (hBF : Disjoint B F)
    (hBBr : G.BridgelessOn B) (hBP : ∀ e ∈ B, ¬ G.negative e)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3) (k : G.supportComponent B)
    {C D : Finset ↥F} {X Y : Finset (G.supportComponent B)} {z : G.supportComponent B}
    (hC : (G.supportQuotient B F).CircuitOn C X) (hD : (G.supportQuotient B F).CircuitOn D Y)
    (hCU : ¬ (G.supportQuotient B F).BalancedOn C) (hCD : C ≠ D)
    (hzX : z ∈ X) (hzY : z ∈ Y) (hkX : k ∉ X) (hkY : k ∉ Y) :
    G.UnbalancedThetaOn (G.outsideSupport A (G.supportFibre B k)) := by
  classical
  letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
  let Q := G.supportQuotient B F
  let L := traceSupport C
  let U := traceSupport (C ∪ D)
  let S := G.fibreUnion B (X ∪ Y)
  have hBr : Q.BridgelessOn (C ∪ D) := Q.bridgelessOn_union
    (Q.bridgelessOn_of_evenOn (hC.even_degrees Q)) (Q.bridgelessOn_of_evenOn (hD.even_degrees Q))
  have hIn : C ∪ D ⊆ Q.edgesInside (C ∪ D) (X ∪ Y) := by
    intro e he
    rcases Finset.mem_union.mp he with hc | hd
    · have hi := (Q.mem_edgesInside.mp (hC.inside hc)).2
      exact Q.mem_edgesInside.mpr ⟨he,Finset.mem_union_left _ hi.1,Finset.mem_union_left _ hi.2⟩
    · have hi := (Q.mem_edgesInside.mp (hD.inside hd)).2
      exact Q.mem_edgesInside.mpr ⟨he,Finset.mem_union_right _ hi.1,Finset.mem_union_right _ hi.2⟩
  have hInc : C ⊂ C ∪ D := by
    apply Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,?_⟩
    intro hEq
    have hs : D ⊆ C := hEq.symm ▸ Finset.subset_union_right
    exact hCD ((hD.eq_of_subset_circuit Q hC hs).1.symm)
  have hC' := G.circuitOn_traceSupport hC
  have hCU' : ¬ (G.supportQuotient B L).BalancedOn Finset.univ := by
    rintro ⟨s,hs,h⟩
    apply hCU
    refine ⟨s,hs,?_⟩
    intro e he
    let f : ↥L := ⟨e.val,(mem_traceSupport _ _).mpr ⟨e,he,rfl⟩⟩
    exact h f (Finset.mem_univ f)
  have hOutside : G.edgesInside B S ∪ U ⊆ G.outsideSupport A (G.supportFibre B k) := by
    intro e he
    rcases Finset.mem_union.mp he with hi | hu
    · obtain ⟨heB,h₀,h₁⟩ := G.mem_edgesInside.mp hi
      have hn (b : Bool) (hb : G.vertex e b ∈ S) : G.vertex e b ∉ G.supportFibre B k := by
        intro hm
        have hh := G.mem_fibreUnion.mp hb
        rw [G.mem_supportFibre.mp hm] at hh
        exact (Finset.mem_union.mp hh).elim hkX hkY
      exact Finset.mem_filter.mpr ⟨hA ▸ Finset.mem_union_left F heB,hn false h₀,hn true h₁⟩
    · obtain ⟨e',he',rfl⟩ := (mem_traceSupport _ _).mp hu
      have hEnd := (Q.mem_edgesInside.mp (hIn he')).2
      have hn (b : Bool) (hb : Q.vertex e' b ∈ X ∪ Y) : G.vertex e'.val b ∉ G.supportFibre B k := by
        intro hm
        change G.supportComponentOf B (G.vertex e'.val b) ∈ X ∪ Y at hb
        rw [G.mem_supportFibre.mp hm] at hb
        exact (Finset.mem_union.mp hb).elim hkX hkY
      exact Finset.mem_filter.mpr ⟨hA ▸ Finset.mem_union_right B e'.property,hn false hEnd.1,hn true hEnd.2⟩
  have hConn : (G.supportQuotient B U).ConnectedOn Finset.univ (X ∪ Y) := by
    unfold ConnectedOn
    rw [G.underlyingOn_traceSupport_univ (C ∪ D)]
    exact Q.connected_union_circuits hC hD hzX hzY
  apply G.lift_unbalancedTheta_of_proper_circuit (hBF.mono_right (traceSupport_subset _)) hBBr hBP hOutside
    (fun v => (G.subgraphDegree_mono (G.outsideSupport_subset _ _) v).trans (hMax v)) hConn
    (G.endpoint_inside_traceSupport hIn) (G.bridgelessOn_traceSupport hBr)
    (traceSupport_ssubset hInc) Finset.subset_union_left hC' hCU'

end Flow8.SignedGraph
