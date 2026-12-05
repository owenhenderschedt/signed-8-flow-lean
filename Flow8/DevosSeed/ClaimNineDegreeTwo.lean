import Flow8.DevosSeed.ClaimNineThetaLift
import Flow8.DevosSeed.ClaimThreePath

/-! A degree-two vertex of the contracted graph has a singleton fibre
whenever its outside has a theta. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {A B F : Finset E}

lemma card_boundary_eq_degree_of_fibre (hA : B ∪ F = A)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (k : G.supportComponent B) :
    (G.boundaryOn A (G.supportFibre B k)).card = (G.supportQuotient B F).subgraphDegree Finset.univ k := by
  classical
  have h := G.degree_projectSupport_eq_boundary hA hF (Finset.Subset.refl A) k
  have hEq : projectSupport F A = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro e
    exact mem_projectSupport.mpr (hA ▸ Finset.mem_union_right B e.property)
  rwa [hEq,eq_comm] at h

/-- Claim 9's preliminary singleton argument. With a bridgeless fibre,
the balanced degree-two shore forced by Claim 3 cannot have a
nonempty internal path. -/
theorem singleton_supportFibre_of_degree_two_of_theta_outside
    (bad : G.MinimalBadWatering G.WateringWitnessOn A (some 0))
    (hA : B ∪ F = A)
    (hF : ∀ e ∈ F, G.supportComponentOf B (G.vertex e false) ≠ G.supportComponentOf B (G.vertex e true))
    (hBP : ∀ e ∈ B, ¬ G.negative e) (hBr : G.BridgelessOn B)
    (k : G.supportComponent B) (hDeg : (G.supportQuotient B F).subgraphDegree Finset.univ k = 2)
    (hTheta : G.UnbalancedThetaOn (G.outsideSupport A (G.supportFibre B k))) :
    ∃ v : V, G.supportFibre B k = {v} ∧ G.subgraphDegree A v = 2 := by
  classical
  let S := G.supportFibre B k
  let I := G.edgesInside B S
  obtain ⟨r,hr⟩ := G.supportFibre_nonempty B k
  have hCut : (G.boundaryOn A S).card = 2 := (G.card_boundary_eq_degree_of_fibre hA hF k).trans hDeg
  have hBA : B ⊆ A := hA ▸ Finset.subset_union_left
  have hEq : G.edgesInside A S = I := G.edgesInside_eq_of_cross_fibres hA hF k
  have hSingleton : S = {r} := by
    by_contra hn
    have hs : 2 ≤ S.card := by
      by_contra! hn'
      exact hn (Finset.eq_singleton_iff_unique_mem.mpr ⟨hr,fun v hv => by
        by_contra hne
        exact (not_le_of_gt (Finset.one_lt_card.mpr ⟨v,hv,r,hr,hne⟩)) (by omega)⟩)
    have hI := G.supportFibre_connected B k
    have hSB : S ⊆ G.wateringVertices A := by
      intro v hv
      obtain ⟨e,he,b,hb⟩ := G.exists_incident_of_connectedOn hI hs hv
      exact G.mem_wateringVertices.mpr (hb ▸ G.supportDegree_pos_of_end (hBA (G.mem_edgesInside.mp he).1) b)
    have hSS : S ⊂ G.wateringVertices A := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨hSB,?_⟩
      intro h
      obtain ⟨C,Y,hC,hCir,_⟩ := hTheta
      obtain ⟨v,hv⟩ := hCir.nonempty
      obtain ⟨e,he,b,hb⟩ := hCir.incident_at G hv
      have hh := Finset.mem_filter.mp (hC he)
      have heS := h.symm ▸ G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end hh.1 b)
      cases b
      · exact hh.2.1 heS
      · exact hh.2.2 heS
    have hBal : G.BalancedOn (G.edgesInside A S) := by
      rw [hEq]
      exact G.balancedOn_of_all_positive (fun e he => hBP e (G.mem_edgesInside.mp he).1)
    have hD (x : V) (hx : x ∈ S) : G.subgraphDegree A x = 2 :=
      bad.balanced_twoCut_degree_two (S := S) hSS hCut hBal (Or.inl hTheta) hx
    have hV : ∃ f ∈ G.boundaryOn A S, True := by
      obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (G.boundaryOn A S).card by omega)
      exact ⟨f,hf,trivial⟩
    obtain ⟨f,hf,_⟩ := hV
    have hEnds := G.mem_boundaryOn.mp hf
    have hx : ∃ b, G.vertex f b ∈ S := by
      by_contra! h
      exact hEnds.2 (propext ⟨fun hv => (h false hv).elim,fun hv => (h true hv).elim⟩)
    obtain ⟨b,hb⟩ := hx
    have hfB : f ∉ B := by
      intro h
      have hc := G.supportComponent_edge B f h false
      change G.supportComponentOf B (G.vertex f false) = G.supportComponentOf B (G.vertex f true) at hc
      apply hEnds.2
      change (G.vertex f false ∈ G.supportFibre B k) = (G.vertex f true ∈ G.supportFibre B k)
      simp only [G.mem_supportFibre,hc]
    obtain ⟨e,he,c,hc⟩ := G.exists_incident_of_connectedOn hI hs hb
    have hDB := G.two_le_degree_of_incident_of_bridgelessOn hBr (G.mem_edgesInside.mp he).1 c
    rw [hc] at hDB
    have hsD := hD _ hb
    have hEqD : G.subgraphDegree B (G.vertex f b) = G.subgraphDegree A (G.vertex f b) := by
      have hh := G.subgraphDegree_mono hBA (G.vertex f b)
      omega
    exact hfB (G.endpoint_mem_of_same_subgraphDegree hBA hEnds.1 b hEqD)
  refine ⟨r,hSingleton,?_⟩
  have hD := G.supportDegree_eq_singleton_shores A r
  have hn : G.insideSupport A ({r} : Finset V) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heA,hf,ht⟩ := Finset.mem_filter.mp he
    exact bad.loopless heA ((Finset.mem_singleton.mp hf).trans (Finset.mem_singleton.mp ht).symm)
  rw [G.supportDegree_eq_subgraphDegree,hn,G.borderSupport_eq_boundaryOn,← hSingleton,hCut] at hD
  simpa using hD

end Flow8.SignedGraph
