import Flow8.DevosSeed.LLZBridgePath

/-! The bridgeless positive core. Removing every positive bridge of a
minimum bad watering leaves a unique core containing all positive
cycles and all cubic vertices. -/
namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

noncomputable def positiveCycleCore (A : Finset E) : Finset E := by
  classical
  let B := G.positiveOn A
  exact B.filter fun e =>
    (G.underlyingOn (↑(B.erase e) : Set E)).Reachable (G.vertex e false) (G.vertex e true)

@[simp] theorem mem_positiveCycleCore {A : Finset E} {e : E} :
    e ∈ G.positiveCycleCore A ↔ e ∈ G.positiveOn A ∧
      (G.underlyingOn (↑((G.positiveOn A).erase e) : Set E)).Reachable
        (G.vertex e false) (G.vertex e true) := by
  classical
  simp [positiveCycleCore]

theorem circuit_subset_positiveCycleCore {A C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (hCB : C ⊆ G.positiveOn A) : C ⊆ G.positiveCycleCore A := by
  intro e he
  have h := G.bridgelessOn_of_evenOn (hC.even_degrees G) e he
  exact G.mem_positiveCycleCore.mpr ⟨hCB he,
    h.mono' (G.underlyingOn_mono_finite (Finset.erase_subset_erase _ hCB))⟩

theorem exists_positive_circuit_of_mem_positiveCycleCore {A : Finset E} {e : E}
    (he : e ∈ G.positiveCycleCore A) :
    ∃ C X, e ∈ C ∧ C ⊆ G.positiveOn A ∧ G.CircuitOn C X := by
  obtain ⟨heB,hB⟩ := G.mem_positiveCycleCore.mp he
  obtain ⟨p,hPV,hPE,hp⟩ := G.exists_actual_path_of_reachable ((G.positiveOn A).erase e) hB
  have heP : e ∉ p.edges := fun h => Finset.notMem_erase _ _ (hp e h)
  exact ⟨_,_,Finset.mem_insert_self _ _,Finset.insert_subset heB
    (fun f hf => Finset.mem_of_mem_erase (hp f (List.mem_toFinset.mp hf))),
    G.circuitOn_insert_closing e p hPV hPE heP⟩

theorem positiveCycleCore_bridgeless (A : Finset E) : G.BridgelessOn (G.positiveCycleCore A) := by
  intro e he
  obtain ⟨C,X,heC,hC,hCir⟩ := G.exists_positive_circuit_of_mem_positiveCycleCore he
  have hSub := G.circuit_subset_positiveCycleCore hCir hC
  have h := G.bridgelessOn_of_evenOn (hCir.even_degrees G) e heC
  exact h.mono' (G.underlyingOn_mono_finite (Finset.erase_subset_erase _ hSub))

theorem no_circuit_in_degree_two_shore
    {A C : Finset E} {W S X : Finset V}
    (hConn : G.ConnectedOn A W) (hSW : S ⊂ W)
    (hDeg : ∀ v ∈ S, G.subgraphDegree A v = 2)
    (hCA : C ⊆ A) (hC : G.CircuitOn C X) (hXS : X ⊆ S) : False := by
  classical
  have hCut := G.boundaryOn_card_pos_of_connectedOn A hConn hC.nonempty
    (lt_of_le_of_lt hXS hSW)
  have noExit (v : V) (hv : v ∈ X) (f : E) (hf : f ∈ A) (b : Bool)
      (hfv : G.vertex f b = v) : f ∈ C := by
    by_contra hn
    have hDis : Disjoint C ({f} : Finset E) := (Finset.disjoint_singleton_left.mpr hn).symm
    have hI : C ∪ {f} ⊆ A := Finset.union_subset hCA (Finset.singleton_subset_iff.mpr hf)
    have h := G.subgraphDegree_mono hI v
    rw [G.subgraphDegree_union hDis,hDeg v (hXS hv),hC.degree v hv] at h
    have hp := G.subgraphDegree_pos_of_endpoint (Finset.mem_singleton_self f) b
    rw [hfv] at hp
    omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hCut
  obtain ⟨b,hb,hb'⟩ := G.exists_port_end hf
  have hfC := noExit _ hb f (G.mem_boundaryOn.mp hf).1 b rfl
  have hSide := (G.mem_edgesInside.mp (hC.inside hfC)).2
  cases b
  · exact hb' hSide.2
  · exact hb' hSide.1

/-- Endpoints of every positive core edge lie in the connected component
of any ambient cubic vertex. The same component contains all cubic
vertices. -/
theorem positiveCycleCore_reachable_from_cubic
    {A : Finset E} {t : Option (ZMod 2)}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hm : G.IsMinimumSignatureOn A) (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hN : 2 ≤ G.negCount A)
    {r : V} (hr : r ∈ G.wateringVertices A) (hrD : G.subgraphDegree A r = 3)
    {x : V} (hx : x ∈ G.wateringVertices A)
    (hStrong : G.subgraphDegree A x = 3 ∨
      ∃ e ∈ G.positiveCycleCore A, ∃ b, G.vertex e b = x) :
    (G.underlyingOn (↑(G.positiveCycleCore A) : Set E)).Reachable r x := by
  classical
  let W := G.wateringVertices A
  let B := G.positiveOn A
  let P := G.positiveCycleCore A
  have hAW : A ⊆ G.edgesInside A W := MinimalBadWatering.active_inside
  have hBW : B ⊆ G.edgesInside B W := by
    intro e he
    exact G.mem_edgesInside.mpr ⟨he,(G.mem_edgesInside.mp (hAW (G.mem_positiveOn.mp he).1)).2⟩
  have hPconn := G.positiveOn_connected hm hAW bad.connected_active
  have hRX := G.reachable_of_connectedOn hPconn hr hx
  obtain ⟨w,_,hwE,hw⟩ := G.exists_actual_path_of_reachable B hRX
  apply G.reachable_of_actualWalk P w
  intro d hd
  apply G.mem_positiveCycleCore.mpr
  refine ⟨hw d hd,?_⟩
  by_contra! hdBr
  obtain ⟨S,q,hS,hSW,hq,hdq,hCutA,hCutB,_,hDeg,_⟩ :=
    G.positive_bridge_splits_degree_two_shore bad hm hNo hN (hw d hd) hdBr
  have hdC : d ∈ G.boundaryOn B S := by simp [B,hCutB]
  obtain ⟨b,hIn,hOut⟩ := G.exists_port_end hdC
  have hrS : r ∉ S := fun h => by have hh := hDeg r h; omega
  have hxS : x ∈ S := by
    by_contra hxS
    let T := W \ S
    have hCutBT : G.boundaryOn B T = {d} := (G.boundaryOn_compl_in_support hBW).trans hCutB
    have hCutBT' : G.boundaryOn B T ⊆ {d} := by rw [hCutBT]
    have hdOutW : G.vertex d (!b) ∈ W := by
      have hw' := (G.mem_edgesInside.mp (hBW (hw d hd))).2
      cases b <;> simp_all
    have hvT : G.vertex d (!b) ∈ T := Finset.mem_sdiff.mpr ⟨hdOutW,hOut⟩
    have hvNotT : G.vertex d (!(!b)) ∉ T := by
      simp only [Bool.not_not]
      exact fun hp => (Finset.mem_sdiff.mp hp).2 hIn
    have hrT : r ∈ T := Finset.mem_sdiff.mpr ⟨hr,hrS⟩
    have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨hx,hxS⟩
    have hTreach := G.reachable_inside_shore_of_single_cut hBW Finset.sdiff_subset
      hCutBT' (!b) hvT hvNotT hrT hxT hRX
    have hSub : G.edgesInside B T ⊆ B.erase d := by
      intro e he
      obtain ⟨heB,he0,he1⟩ := G.mem_edgesInside.mp he
      exact Finset.mem_erase.mpr ⟨fun heq => by
        subst e
        exact (G.mem_boundaryOn.mp hdC).2
          (propext ⟨fun h => ((Finset.mem_sdiff.mp he0).2 h).elim,
            fun h => ((Finset.mem_sdiff.mp he1).2 h).elim⟩),heB⟩
    exact hdBr (G.reachable_bridge_of_path_and_alternate w hwE hw hd
      (hTreach.mono' (G.underlyingOn_mono_finite hSub)))
  rcases hStrong with hX3 | ⟨e,he,j,rfl⟩
  · have h := hDeg x hxS
    omega
  · obtain ⟨C,X,heC,hCB,hCir⟩ := G.exists_positive_circuit_of_mem_positiveCycleCore he
    have hCP := G.circuit_subset_positiveCycleCore hCir hCB
    have hdN : d ∉ C := fun h => hdBr (G.mem_positiveCycleCore.mp (hCP h)).2
    have heX : G.vertex e j ∈ X := by
      have hE := (G.mem_edgesInside.mp (hCir.inside heC)).2
      cases j <;> simp_all
    have hXS : X ⊆ S := by
      intro v hv
      have hPath := G.reachable_of_connectedOn hCir.connected heX hv
      have hNoCut (f : E) (hf : f ∈ (↑C : Set E)) : f ∉ G.boundaryOn B S := by
        intro h
        rw [hCutB,Finset.mem_singleton] at h
        exact hdN (h ▸ hf)
      exact (G.reach_preserves_mem_of_no_boundary S (↑C : Set E)
        (fun _ h => hCB h) hNoCut hPath).mp hxS
    exact G.no_circuit_in_degree_two_shore bad.connected_active hSW hDeg
      (hCB.trans (fun f hf => (G.mem_positiveOn.mp hf).1)) hCir hXS

/-- The full positive cyclic core has a connected vertex support
containing every ambient cubic vertex. -/
theorem exists_connected_positiveCycleCore
    {A : Finset E} {t : Option (ZMod 2)}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hm : G.IsMinimumSignatureOn A) (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hN : 2 ≤ G.negCount A) :
    ∃ U ⊆ G.wateringVertices A, G.ConnectedOn (G.positiveCycleCore A) U ∧
      G.positiveCycleCore A ⊆ G.edgesInside (G.positiveCycleCore A) U ∧
      ∀ v, G.subgraphDegree A v = 3 → v ∈ U := by
  classical
  obtain ⟨r,hrD⟩ := bad.exists_degree_three
  let W := G.wateringVertices A
  let P := G.positiveCycleCore A
  have hr : r ∈ W := by
    apply G.mem_wateringVertices.mpr
    rw [G.supportDegree_eq_subgraphDegree,hrD]
    decide
  let U := G.componentShore P W (G.supportComponentOf P r)
  have hU (v : V) (hv : v ∈ W) (h : G.subgraphDegree A v = 3 ∨
      ∃ e ∈ P, ∃ b, G.vertex e b = v) : v ∈ U :=
    G.mem_componentShore.mpr ⟨hv,SimpleGraph.ConnectedComponent.sound
      (G.positiveCycleCore_reachable_from_cubic bad hm hNo hN hr hrD hv h).symm⟩
  have hEnd (e : E) (he : e ∈ P) (b : Bool) : G.vertex e b ∈ W :=
    G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end
      (G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp he).1).1 b)
  have hInside : P ⊆ G.edgesInside P U := fun e he => G.mem_edgesInside.mpr
    ⟨he,hU _ (hEnd e he false) (Or.inr ⟨e,he,false,rfl⟩),
      hU _ (hEnd e he true) (Or.inr ⟨e,he,true,rfl⟩)⟩
  have hEq : G.edgesInside P U = P :=
    Finset.Subset.antisymm (Finset.filter_subset _ _) hInside
  have hc := G.connectedOn_componentShore hEnd (show U.Nonempty from ⟨r,
    G.mem_componentShore.mpr ⟨hr,rfl⟩⟩)
  refine ⟨U,Finset.filter_subset _ _,(show G.ConnectedOn P U from by rwa [hEq] at hc),hInside,fun v hv => hU v ?_ (Or.inl hv)⟩
  apply G.mem_wateringVertices.mpr
  rw [G.supportDegree_eq_subgraphDegree,hv]
  decide

end Flow8.SignedGraph
