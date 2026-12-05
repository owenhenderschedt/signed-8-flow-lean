import Flow8.DevosSeed.ClaimFiveOdd
import Flow8.DevosSeed.LinkageBarrierPaths
import Flow8.DevosSeed.SeriesCuts

/-! The first step of Claim 6: a cubic vertex outside a pair of disjoint
unbalanced circuits has a two-edge cut separating it from both. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.Linkage

set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem theta_of_fan_ends_on_left
    {A C : Finset E} {X Y S : Finset V} {x : V}
    (F : Fan (G.underlyingOn (↑A : Set E)) x S 3)
    (hx : x ∉ S) (hXS : X ⊆ S) (hYS : Y ⊆ S) (hCA : C ⊆ A) (hC : G.CircuitOn C X)
    (hUn : ¬ G.BalancedOn C) (hXY : Disjoint X Y)
    {i j : Fin 3} (hij : i ≠ j) (hi : F.terminal i ∈ X) (hj : F.terminal j ∈ X) :
    G.UnbalancedThetaOn (G.outsideSupport A Y) := by
  let H := G.underlyingOn (↑A : Set E)
  let r := (F.path i).reverse.append (F.path j)
  have hR : r.IsPath := path_append_of_common_endpoint H (F.isPath i).reverse (F.isPath j)
    (fun z hz hz' => F.disjoint i j hij z (by simpa using hz) hz')
  obtain ⟨p,hpV,hpE,hp⟩ := G.exists_lift_supported_walk A r
  have hIJ : F.terminal i ≠ F.terminal j := by
    intro h
    have he := F.disjoint i j hij (F.terminal i) (F.path i).end_mem_support
      (h.symm ▸ (F.path j).end_mem_support)
    exact hx (he ▸ F.terminal_mem i)
  have hMeet {z : V} (hz : z ∈ p.vertices) (hzXY : z ∈ S) :
      z = F.terminal i ∨ z = F.terminal j := by
    rw [hpV] at hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · exact Or.inl (F.firstHit i z (by simpa using h) hzXY)
    · exact Or.inr (F.firstHit j z h hzXY)
  have hAvoid {z : V} (hz : z ∈ p.vertices) : z ∉ Y := by
    intro h
    rcases hMeet hz (hYS h) with hEq | hEq
    · exact Finset.disjoint_left.mp hXY hi (hEq ▸ h)
    · exact Finset.disjoint_left.mp hXY hj (hEq ▸ h)
  refine ⟨C,X,?_,hC,hUn,_,_,p,hi,hj,hIJ,hpV ▸ hR.support_nodup,?_,?_,?_⟩
  · intro e he
    have h := (G.mem_edgesInside.mp (hC.inside he)).2
    exact Finset.mem_filter.mpr ⟨hCA he, Finset.disjoint_left.mp hXY h.1,
      Finset.disjoint_left.mp hXY h.2⟩
  · apply List.Nodup.of_map G.unorderedEnds
    rw [hpE]
    exact hR.isTrail.edges_nodup
  · intro e he
    refine ⟨Finset.mem_filter.mpr ⟨hp e he,hAvoid (p.end_mem_vertices_of_edge he false),
      hAvoid (p.end_mem_vertices_of_edge he true)⟩,?_⟩
    intro heC
    have hEnds := (G.mem_edgesInside.mp (hC.inside heC)).2
    have hS (k : Fin 3) (hk : G.unorderedEnds e ∈ (F.path k).edges) : False := by
      have hk' : s(G.vertex e false,G.vertex e true) ∈ (F.path k).edges := hk
      have h₀ := F.firstHit k _ ((F.path k).fst_mem_support_of_mem_edges hk')
        (hXS hEnds.1)
      have h₁ := F.firstHit k _ ((F.path k).snd_mem_support_of_mem_edges hk')
        (hXS hEnds.2)
      exact ((F.path k).adj_of_mem_edges hk').ne (h₀.trans h₁.symm)
    have heR : G.unorderedEnds e ∈ r.edges := hpE ▸ List.mem_map_of_mem he
    simp only [r, Walk.edges_append, Walk.edges_reverse,List.mem_append,List.mem_reverse] at heR
    exact heR.elim (hS i) (hS j)
  · exact fun z hz hzX => hMeet hz (hXS hzX)

theorem no_three_fan_to_disjoint_unbalanced_circuits
    {A C D : Finset E} {X Y : Finset V} {x : V}
    (hx : x ∉ X ∪ Y) (hCA : C ⊆ A) (hDA : D ⊆ A)
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hCUn : ¬ G.BalancedOn C) (hDUn : ¬ G.BalancedOn D)
    (hXY : Disjoint X Y)
    (hNoX : ¬ G.UnbalancedThetaOn (G.outsideSupport A X))
    (hNoY : ¬ G.UnbalancedThetaOn (G.outsideSupport A Y)) :
    ¬ Nonempty (Fan (G.underlyingOn (↑A : Set E)) x (X ∪ Y) 3) := by
  rintro ⟨F⟩
  classical
  let side (i : Fin 3) : Bool := decide (F.terminal i ∈ X)
  have hNot : ¬ Function.Injective side := by
    intro hInj
    have h := Fintype.card_le_of_injective side hInj
    simp at h
  obtain ⟨i,j,hEq,hNe⟩ := Function.not_injective_iff.mp hNot
  by_cases hi : F.terminal i ∈ X
  · have hj : F.terminal j ∈ X := by
      have h : side j = true := hEq.symm.trans (by simp [side,hi])
      simpa [side] using h
    exact hNoY (G.theta_of_fan_ends_on_left F hx
      (fun _ h => Finset.mem_union_left Y h) (fun _ h => Finset.mem_union_right X h)
      hCA hC hCUn hXY hNe hi hj)
  · have hj : F.terminal j ∉ X := by
      have h : side j = false := hEq.symm.trans (by simp [side,hi])
      simpa [side] using h
    have hiY := (Finset.mem_union.mp (F.terminal_mem i)).resolve_left hi
    have hjY := (Finset.mem_union.mp (F.terminal_mem j)).resolve_left hj
    exact hNoX (G.theta_of_fan_ends_on_left F hx
      (fun _ h => Finset.mem_union_right X h) (fun _ h => Finset.mem_union_left Y h)
      hDA hD hDUn hXY.symm hNe hiY hjY)

end Flow8.SignedGraph
