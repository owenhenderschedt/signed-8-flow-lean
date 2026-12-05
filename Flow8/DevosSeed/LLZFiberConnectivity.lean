import Flow8.DevosSeed.LLZLocalDegree
import Flow8.DevosSeed.LinkageFiberBridge

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage
open Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data.Walk
set_option linter.unusedSectionVars false

variable {V E W : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq W]
variable (G : SignedGraph V E)

theorem fiberGraph_loopless {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R) (x : W)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true) :
    ∀ f, (G.fiberGraph h x).vertex f false ≠ (G.fiberGraph h x).vertex f true :=
  fun f heq => hLoop f.val ((G.mem_fiberEdges h x f.val).mp f.property).1
    (congrArg Subtype.val heq)

theorem fiberGraph_bridgeless {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R) (x : W)
    (hBr : G.BridgelessOn (G.fiberEdges h x)) :
    (G.fiberGraph h x).BridgelessOn Finset.univ := by
  let F := G.fiberGraph h x
  intro f _
  obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable _
    (hBr f.val f.property)
  obtain ⟨q,hq⟩ := G.exists_restrict_fiber_walk h x p
    (fun e he => Finset.mem_of_mem_erase (hp e he))
    (G.own_fiber_edge f.property false) (G.own_fiber_edge f.property true)
  apply F.reachable_of_actualWalk (Finset.univ.erase f) q
  intro e he
  apply Finset.mem_erase.mpr
  refine ⟨?_,Finset.mem_univ e⟩
  intro hEq
  have hd : f.val ∈ p.edges := hq ▸ List.mem_map_of_mem (f := Subtype.val) (hEq ▸ he)
  exact Finset.notMem_erase _ _ (hp _ hd)

private theorem fiberGraph_underlying_univ {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R) (x : W) :
    (G.fiberGraph h x).underlyingOn (↑(Finset.univ : Finset ↥(G.fiberEdges h x)) : Set _) =
      (G.fiberGraph h x).underlying := by
  ext a b
  simp [underlyingOn,underlying,Adj]

theorem fiberGraph_cut_ge_two {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R) (x : W)
    (hBr : G.BridgelessOn (G.fiberEdges h x)) :
    ∀ S : Finset (OwnerFiber owner x), S.Nonempty → S ≠ Finset.univ →
      2 ≤ ((G.fiberGraph h x).boundary S).card := by
  classical
  let F := G.fiberGraph h x
  intro S hS hN
  obtain ⟨u,hu⟩ := hS
  have hOut : ∃ v, v ∉ S := by
    by_contra! hn
    exact hN (Finset.eq_univ_of_forall hn)
  obtain ⟨v,hv⟩ := hOut
  have hr := h.fiberGraph_preconnected x v u
  rw [← G.fiberGraph_underlying_univ h x] at hr
  exact F.boundaryOn_card_ge_two_of_reachable (G.fiberGraph_bridgeless h x hBr) hr hv hu

theorem fiberGraph_min_degree_two {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R) (x : W)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hBr : G.BridgelessOn (G.fiberEdges h x))
    (hSize : 2 ≤ Fintype.card (OwnerFiber owner x)) :
    ∀ u, 2 ≤ (G.fiberGraph h x).degree u := by
  classical
  intro u
  have hNe : ({u} : Finset (OwnerFiber owner x)) ≠ Finset.univ := by
    intro h
    have heq := congrArg Finset.card h
    simp only [Finset.card_singleton,Finset.card_univ] at heq
    omega
  have hd := G.fiberGraph_cut_ge_two h x hBr {u} (Finset.singleton_nonempty _) hNe
  change 2 ≤ ((G.fiberGraph h x).boundaryOn Finset.univ {u}).card at hd
  rw [(G.fiberGraph h x).boundaryOn_singleton_card_eq_of_no_loop _ u
    (fun f _ => G.fiberGraph_loopless h x hLoop f),(G.fiberGraph h x).subgraphDegree_univ] at hd
  exact hd

theorem fiberGraph_twoConnected {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R) (x : W)
    (hSub : ∀ v, G.subgraphDegree A v ≤ 3)
    (hBr : G.BridgelessOn (G.fiberEdges h x))
    (hSize : 3 ≤ Fintype.card (OwnerFiber owner x)) :
    TwoConnected (G.fiberGraph h x).underlying := by
  classical
  have hN : Nonempty (OwnerFiber owner x) := Fintype.card_pos_iff.mp (by omega)
  letI := hN
  apply (G.fiberGraph h x).underlying_twoConnected_of_subcubic_twoEdgeCuts
  · exact ⟨h.fiberGraph_preconnected x⟩
  · intro u v huv
    by_contra! hn
    have hU : ({u,v} : Finset (OwnerFiber owner x)) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro w
      by_cases hu : w = u
      · simp [hu]
      · simp [(hn w hu)]
    have hC := congrArg Finset.card hU
    simp [Finset.card_insert_of_notMem,huv] at hC
    omega
  · intro u
    have hD := G.subgraphDegree_eq_fiberGraph_add_retained h x u
    have hA := hSub u.val
    omega
  · exact G.fiberGraph_cut_ge_two h x hBr

end Flow8.SignedGraph
