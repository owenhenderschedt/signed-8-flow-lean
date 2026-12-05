import Flow8.DevosSeed.LLZFinalDegreeBase

/-! Each ordered minor terminal regains exactly one potential extra
incidence. Other core vertices regain none, and restored vertices
keep their original subcubic degrees. -/
namespace Flow8.SignedGraph.PositiveBridgeReduction

open Flow8.DevosSeed.LinkageObstruction
open SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (Q : G.PositiveBridgeReduction A)
variable {k : ℕ} (F : Fin k → ↥A) (hNeg : ∀ i, G.negative (F i).val)
variable (M : OrderedPairMinor Q.quotient Q.PosEdges (Q.terminals F hNeg))

theorem finalCore_degree_le_three
    (hAll : ∀ e : ↥A, G.negative e.val → ∃ i, F i = e)
    (v : Fin M.vertexCount) :
    (G.supportQuotient (Q.contracted M) (Q.retained M)).subgraphDegree Finset.univ
      (Q.minorVertex M v) ≤ 3 := by
  classical
  let H := G.supportQuotient (Q.contracted M) (Q.retained M)
  let K := quotientBy Q.quotient M.owner M.retained
  let R := G.bridgeRetained A
  let I := (Q.quotient.negEdges.product (Finset.univ : Finset Bool)).filter
    (fun a => M.owner (Q.quotient.atVertex a) = v)
  have hEq := H.subgraphDegree_union (Q.finalCoreExtra_disjoint M) (Q.minorVertex M v)
  rw [Q.finalCoreExtra_union M,Q.finalCoreEdges_degree M,Q.finalExtraEdges_degree M] at hEq
  change H.subgraphDegree Finset.univ (Q.minorVertex M v) = K.degree v + I.card at hEq
  have hDecode (a : Incidence ↥R) (ha : a ∈ I) :
      ∃ z : Fin k × Bool, (Q.liftNegative (F z.1) (hNeg z.1),z.2) = a ∧
        M.owner (Q.terminals F hNeg z) = v := by
    obtain ⟨hF,hV⟩ := Finset.mem_filter.mp ha
    have hN : G.negative a.1.val.val := (Q.quotient.mem_negEdges _).mp (Finset.mem_product.mp hF).1
    obtain ⟨i,hi⟩ := hAll a.1.val hN
    have he : Q.liftNegative (F i) (hNeg i) = a.1 := Subtype.ext hi
    refine ⟨(i,a.2),Prod.ext he rfl,?_⟩
    change M.owner (Q.quotient.vertex (Q.liftNegative (F i) (hNeg i)) a.2) = v
    rwa [he]
  by_cases hT : ∃ a, M.owner (Q.terminals F hNeg a) = v
  · obtain ⟨a,ha⟩ := hT
    let pick : Incidence ↥R := (Q.liftNegative (F a.1) (hNeg a.1),a.2)
    have hSub : I ⊆ {pick} := by
      intro d hd
      obtain ⟨z,hz,hzV⟩ := hDecode d hd
      have hZA := Q.terminal_owner_injective F hNeg M (hzV.trans ha.symm)
      exact Finset.mem_singleton.mpr (by simpa only [pick,hZA] using hz.symm)
    have hIC := Finset.card_le_card hSub
    rw [Finset.card_singleton] at hIC
    have hKD : K.degree v = 2 := ha ▸ M.terminalDegree a
    rw [hEq,hKD]
    omega
  · have hI : I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨z,_,hz⟩ := hDecode e he
      exact hT ⟨z,hz⟩
    have hKD : K.degree v = 3 := M.otherDegree v (fun a ha => hT ⟨a,ha⟩)
    rw [hEq,hKD,hI,Finset.card_empty]

theorem final_quotient_subcubic
    {t : Option (ZMod 2)} (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hAll : ∀ e : ↥A, G.negative e.val → ∃ i, F i = e)
    (v : G.supportComponent (Q.contracted M)) :
    (G.supportQuotient (Q.contracted M) (Q.retained M)).subgraphDegree Finset.univ v ≤ 3 := by
  classical
  let B := Q.contracted M
  let R := Q.retained M
  let H := G.supportQuotient B R
  induction v using ConnectedComponent.ind
  rename_i u
  change H.subgraphDegree Finset.univ (G.supportComponentOf B u) ≤ 3
  by_cases hu : u ∈ Q.core
  · have hEq : G.supportComponentOf B u = Q.minorVertex M (M.owner ⟨u,hu⟩) := by
      apply (Q.componentEquiv M).injective
      change Q.liftedOwner M u =
        (Q.componentEquiv M) ((Q.componentEquiv M).symm (.inl (M.owner ⟨u,hu⟩)))
      rw [Equiv.apply_symm_apply]
      exact Q.liftedOwner_core M ⟨u,hu⟩
    rw [hEq]
    exact Q.finalCore_degree_le_three F hNeg M hAll _
  · rw [H.subgraphDegree_univ,Q.degree_restored_outside F hNeg M hu]
    exact bad.shrubbery.subcubic u

end Flow8.SignedGraph.PositiveBridgeReduction
