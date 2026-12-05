import Flow8.DevosSeed.LLZActiveGraph

/-! The complete positive-core pre-contraction for the ordered-pair
linkage theorem. Every original negative edge survives, bridge fibres
have a unique core representative, and degree is preserved there. -/
namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

noncomputable def bridgeRetained (A : Finset E) : Finset ↥A :=
  activeEdges A (A \ G.positiveBridges A)

@[simp] theorem mem_bridgeRetained {A : Finset E} {e : ↥A} :
    e ∈ G.bridgeRetained A ↔ e.val ∉ G.positiveBridges A := by
  classical
  simp [bridgeRetained,mem_activeEdges,e.property]

/-- Structural data from deleting bridges of the positive selection. -/
structure PositiveBridgeReduction (A : Finset E) where
  core : Finset V
  core_subset : core ⊆ G.wateringVertices A
  owner : ↥(G.wateringVertices A) → ↥core
  fixes_core : ∀ v : ↥core, owner ⟨v.val,core_subset v.property⟩ = v
  owner_eq_iff : ∀ u v, owner u = owner v ↔
    (G.underlyingOn (↑(G.positiveBridges A) : Set E)).Reachable u.val v.val
  contraction : (G.activeGraph A).SupportContraction Finset.univ owner (G.bridgeRetained A)
  deleted_positive : ∀ e : ↥A, e ∉ G.bridgeRetained A → ¬ (G.activeGraph A).negative e
  loopless : ∀ e : ↥(G.bridgeRetained A),
    (quotientBy (G.activeGraph A) owner (G.bridgeRetained A)).vertex e false ≠
      (quotientBy (G.activeGraph A) owner (G.bridgeRetained A)).vertex e true
  degree_eq : ∀ v, (quotientBy (G.activeGraph A) owner (G.bridgeRetained A)).degree v =
    G.subgraphDegree A v.val
  subcubic : ∀ v, (quotientBy (G.activeGraph A) owner (G.bridgeRetained A)).degree v ≤ 3
  minSign : (quotientBy (G.activeGraph A) owner (G.bridgeRetained A)).IsMinimumSignature
  core_has_cubics : ∀ v, G.subgraphDegree A v = 3 → v ∈ core
  core_conn : G.ConnectedOn (G.positiveCycleCore A) core
  core_inside : G.positiveCycleCore A ⊆ G.edgesInside (G.positiveCycleCore A) core
  pos_underlying :
    let Q := quotientBy (G.activeGraph A) owner (G.bridgeRetained A)
    Q.underlyingOn (↑(Q.positiveOn Finset.univ) : Set ↥(G.bridgeRetained A)) =
      (G.underlyingOn (↑(G.positiveCycleCore A) : Set E)).induce (↑core : Set V)

namespace PositiveBridgeReduction

variable {G} {A : Finset E}

noncomputable abbrev quotient (Q : G.PositiveBridgeReduction A) :=
  quotientBy (G.activeGraph A) Q.owner (G.bridgeRetained A)

theorem owner_surjective (Q : G.PositiveBridgeReduction A) : Function.Surjective Q.owner :=
  fun w => ⟨⟨w.val,Q.core_subset w.property⟩,Q.fixes_core w⟩

noncomputable def liftNegative (_Q : G.PositiveBridgeReduction A) (e : ↥A)
    (he : G.negative e.val) : ↥(G.bridgeRetained A) :=
  ⟨e,G.mem_bridgeRetained.mpr (fun h => (G.mem_positiveOn.mp (G.mem_positiveBridges.mp h).1).2 he)⟩

theorem terminal_injective (Q : G.PositiveBridgeReduction A) {k : ℕ}
    (F : Fin k → ↥A) (hF : Function.Injective F) (hNeg : ∀ i, G.negative (F i).val) :
    Function.Injective (fun a : Fin k × Bool =>
      Q.quotient.vertex (Q.liftNegative (F a.1) (hNeg a.1)) a.2) := by
  let f (i : Fin k) := Q.liftNegative (F i) (hNeg i)
  have hf : Function.Injective f := fun _ _ h => hF (congrArg Subtype.val h)
  exact Q.quotient.negative_terminals_injective_of_minimum f hf Q.minSign Q.subcubic hNeg (fun i => Q.loopless (f i))

end PositiveBridgeReduction

/-- Contract exactly the positive bridges, with all statements phrased on
the active subgraph of the original support. -/
theorem exists_positiveBridgeReduction
    {A : Finset E} {t : Option (ZMod 2)}
    (bad : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hm : G.IsMinimumSignatureOn A) (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hN : 2 ≤ G.negCount A) : Nonempty (G.PositiveBridgeReduction A) := by
  classical
  obtain ⟨U,hUW,hUConn,hPu,hUCub⟩ := G.exists_connected_positiveCycleCore bad hm hNo hN
  let W := G.wateringVertices A
  let P := G.positiveCycleCore A
  let B := G.positiveOn A
  let F := G.positiveBridges A
  let H := G.activeGraph A
  let R := G.bridgeRetained A
  have hAW : A ⊆ G.edgesInside A W := MinimalBadWatering.active_inside
  have hPConn := G.positiveOn_connected hm hAW bad.connected_active
  have hFA : F ⊆ A := fun e he => (G.mem_positiveOn.mp (G.mem_positiveBridges.mp he).1).1
  obtain ⟨f,hProj,hf⟩ := G.exists_positiveBridge_projection hPu hUConn hUW hPConn
  let Q := quotientBy H f R
  have hDel (e : ↥A) (he : e ∉ R) : e.val ∈ F := by
    by_contra hn
    exact he (G.mem_bridgeRetained.mpr hn)
  have hPos (e : ↥A) (he : e ∉ R) : ¬ H.negative e :=
    (G.mem_positiveOn.mp (G.mem_positiveBridges.mp (hDel e he)).1).2
  have hCon : H.SupportContraction Finset.univ f R := by
    refine ⟨Finset.subset_univ _,fun e _ he => ?_,fun x y h => ?_⟩
    · apply (hf ..).mpr
      exact G.reachable_step_of_mem F e.val (hDel e he) false
    · have hxy := G.reachable_activeGraph_of_reachableOn A F hFA x y ((hf x y).mp h)
      obtain ⟨p,_,_,hp⟩ := H.exists_actual_path_of_reachable (activeEdges A F) hxy
      exact ⟨p,fun e he => ⟨Finset.mem_univ _,
        fun hRet => (G.mem_bridgeRetained.mp hRet) (mem_activeEdges.mp (hp e he))⟩⟩
  have hFix (e : ↥R) (b : Bool) (heP : e.val.val ∈ P) :
      (Q.vertex e b).val = G.vertex e.val.val b := by
    have heEnds := (G.mem_edgesInside.mp (hPu heP)).2
    have heU : G.vertex e.val.val b ∈ U := by cases b <;> simp_all
    have hF := hProj (⟨G.vertex e.val.val b,heU⟩ : ↥U)
    exact congrArg Subtype.val hF
  have hPmem (e : ↥R) (he : ¬ Q.negative e) : e.val.val ∈ P := by
    have hE : e.val.val ∈ B := G.mem_positiveOn.mpr ⟨e.val.property,he⟩
    by_contra hn
    exact (G.mem_bridgeRetained.mp e.property) (Finset.mem_sdiff.mpr ⟨hE,hn⟩)
  have hLoop (e : ↥R) : Q.vertex e false ≠ Q.vertex e true := by
    intro he
    by_cases hn : G.negative e.val.val
    · exact G.negative_ends_not_positiveBridge_reachable hm bad.bridgelessOn hAW hPConn
        bad.shrubbery.subcubic hNo hN e.val.property hn
        ((hf (H.vertex e.val false) (H.vertex e.val true)).mp he)
    · have hp : e.val.val ∈ P := hPmem e hn
      have eq := congrArg Subtype.val he
      rw [hFix e false hp,hFix e true hp] at eq
      exact bad.loopless e.val.property eq
  have hDegree (w : ↥U) : Q.degree w = G.subgraphDegree A w.val := by
    let X := SupportContraction.pullbackShore f ({w} : Finset ↥U)
    let S := G.componentShore F W (G.supportComponentOf F w.val)
    have hX : X.map (Function.Embedding.subtype _) = S := by
      ext v
      simp only [Finset.mem_map,Function.Embedding.subtype_apply,S,G.mem_componentShore]
      constructor
      · rintro ⟨x,hx,rfl⟩
        have hxF : f x = w := Finset.mem_singleton.mp ((SupportContraction.mem_pullbackShore ..).mp hx)
        have hRF := (hf x ⟨w.val,hUW w.property⟩).mp (hxF.trans (hProj w).symm)
        exact ⟨x.property,SimpleGraph.ConnectedComponent.sound hRF⟩
      · rintro ⟨hv,hvR⟩
        let x : ↥W := ⟨v,hv⟩
        refine ⟨x,(SupportContraction.mem_pullbackShore ..).mpr (Finset.mem_singleton.mpr ?_),rfl⟩
        exact ((hf x ⟨w.val,hUW w.property⟩).mpr
          (SimpleGraph.ConnectedComponent.exact hvR)).trans (hProj w)
    have hQcard := hCon.card_boundary_pullback ({w} : Finset ↥U)
    have hHcut : H.boundaryOn Finset.univ X = H.boundary X := by
      ext e
      simp [H.mem_boundaryOn,H.mem_boundary_iff]
    have hHcard : (H.boundary X).card = (G.boundaryOn A S).card := by
      have := G.boundary_selectedGraph_card A W (fun e he b =>
        G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end he b)) X
      rwa [hX] at this
    have hQcut : Q.boundaryOn Finset.univ {w} = Q.boundary {w} := by
      ext e
      simp [Q.mem_boundaryOn,Q.mem_boundary_iff]
    have hD := Q.boundaryOn_singleton_card_eq_of_no_loop Finset.univ w (fun e _ => hLoop e)
    rw [Q.subgraphDegree_univ,hQcut] at hD
    change (Q.boundary {w}).card = (H.boundaryOn Finset.univ X).card at hQcard
    rw [hHcut,hHcard,G.positiveBridge_fibre_boundary_card bad hm hNo hN hUW hUConn hPu hUCub w.property] at hQcard
    exact hD.symm.trans hQcard
  have hPosGraph :
      Q.underlyingOn (↑(Q.positiveOn Finset.univ) : Set ↥R) =
        (G.underlyingOn (↑P : Set E)).induce (↑U : Set V) := by
    ext x y
    constructor
    · rintro ⟨hn,e,he,b,hx,hy⟩
      have hEP := hPmem e (Q.mem_positiveOn.mp he).2
      have hx' : G.vertex e.val.val b = x.val := (hFix e b hEP).symm.trans (congrArg Subtype.val hx)
      have hy' : G.vertex e.val.val (!b) = y.val := (hFix e (!b) hEP).symm.trans (congrArg Subtype.val hy)
      exact ⟨fun h => hn (Subtype.ext h),e.val.val,hEP,b,hx',hy'⟩
    · rintro ⟨hn,e,he,b,hx,hy⟩
      let a : ↥A := ⟨e,(G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp he).1).1⟩
      let d : ↥R := ⟨a,G.mem_bridgeRetained.mpr (fun h => (Finset.mem_sdiff.mp h).2 he)⟩
      refine ⟨fun h => hn (congrArg Subtype.val h),d,
        Q.mem_positiveOn.mpr ⟨Finset.mem_univ _,(G.mem_positiveOn.mp (G.mem_positiveCycleCore.mp he).1).2⟩,
        b,Subtype.ext ((hFix d b he).trans hx),Subtype.ext ((hFix d (!b) he).trans hy)⟩
  have hMin := hCon.isMinimumSignature_positive_quotient (fun e _ he => hPos e he)
    ((H.isMinimumSignatureOn_univ).mpr (G.minimumSignature_activeGraph hm))
  exact ⟨⟨U,hUW,f,hProj,hf,hCon,hPos,hLoop,hDegree,
    fun v => (hDegree v).trans_le (bad.shrubbery.subcubic _),hMin,hUCub,hUConn,hPu,hPosGraph⟩⟩

end Flow8.SignedGraph
