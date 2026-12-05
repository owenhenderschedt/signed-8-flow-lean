import Flow8.DevosSeed.STCollarCrossing
import Flow8.DevosSeed.STSupportConnectivity
import Flow8.DevosSeed.CircularCrossings
import Flow8.DevosSeed.StructureInterval
import Flow8.DevosSeed.ClaimFiveLinks
import GraphMinor.GM06.Section3Dual

/-! Components of the off-perimeter graph cannot have alternating attachments
on the boundary of the disk in which they are drawn. -/

namespace Flow8.SignedGraph

open Set GraphMinor GraphMinor.Surface GraphMinor.GM11 unitInterval
open Flow8.DevosSeed.ST Flow8.DevosSeed.LinkageObstruction
open Flow8.DevosSeed.CircleInterval Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E S : Type*} [TopologicalSpace S] [T2Space S]
variable (G : SignedGraph V E) {A : Finset E}
variable (Γ : GraphDrawing (G.graphMinorOn A) S)

/-- A walk gives a connected compact drawn set, with every point lying on
one of the walk's drawn edges or at one of its drawn vertices. -/
theorem exists_drawn_connection {u v : V} (p : G.ActualWalk u v)
    (hp : ∀ e ∈ p.edges, e ∈ A) :
    ∃ K : Set S, IsCompact K ∧ IsConnected K ∧
      G.drawPoint Γ u ∈ K ∧ G.drawPoint Γ v ∈ K ∧ K ⊆ Γ.drawing.U ∧
      ∀ z ∈ K, (∃ x ∈ p.vertices, G.drawPoint Γ x = z) ∨
        ∃ e ∈ p.edges, z ∈ G.drawEdge Γ e := by
  let W := G.drawWalk Γ p hp
  let D := walkDrawing Γ.drawing W
  have hSub : D.IsSubdrawing Γ.drawing := walkDrawing_isSubdrawing _ _
  have hV : D.V = {x | x ∈ W.support} := walkDrawing_V _ _
  have hE : D.E = {e | e ∈ W.edges} := walkDrawing_E _ _
  obtain ⟨W',_,_⟩ := hSub.exists_walk_down W (fun x hx => hV.symm ▸ hx)
    (fun e he => hE.symm ▸ he)
  have hG : D.toGraph ≤ Γ.drawing.toGraph :=
    ⟨hSub.1,fun _ _ _ hl => (hSub.isLink_iff hl.1).mp hl⟩
  obtain ⟨K,hKc,hKconn,hu,hv,hKl,hKU,_⟩ := GM06.exists_compact_connected_of_walk Γ.drawing hG W'
  refine ⟨K,hKc,hKconn,hu,hv,hKU,?_⟩
  intro z hz
  rcases hKl hz with hzV | hzE
  · change z ∈ D.V at hzV
    rw [hV] at hzV
    have hh : z ∈ W.support := hzV
    rw [G.drawWalk_support Γ p hp] at hh
    exact Or.inl (List.mem_map.mp hh)
  · obtain ⟨e,he,hze⟩ := mem_iUnion₂.mp hzE
    change e ∈ D.E at he
    rw [hE] at he
    have hh : e ∈ W.edges := he
    rw [G.drawWalk_edges Γ p hp] at hh
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hh
    exact Or.inr ⟨f,hf,hze⟩

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Strictly increasing collar times certify that components drawn in the
bounded disk have noninterlacing contacts with the perimeter. The auxiliary
support B can be any subset of the original drawing. -/
theorem nonInterlacing_of_drawn_attachments (C : CircularFrame G)
    {B : Finset E} (hBA : B ⊆ A)
    (h : C(Circle × unitInterval,S)) (t : Fin C.n → ℝ) (ht : StrictMono t)
    (hTime : ∀ i, t i ∈ Ico (0:ℝ) 1)
    (hPoint : ∀ i, G.drawPoint Γ (C.v i) = collarCurve h (t i))
    (hInj : InjOn (collarCurve h) (Ico 0 1))
    {Δ : Set S} (hDisc : IsClosedDisc Δ) (hD : Γ.drawing.U ⊆ Δ)
    (hBd : discBd Δ = range (fun z : Circle => h (z,0))) :
    NonInterlacing (fun i =>
      (G.underlyingOn (↑B : Set E)).connectedComponentMk (C.v i)) := by
  intro i j k l hij hjk hkl hik hjl
  obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable B (SimpleGraph.ConnectedComponent.exact hik)
  obtain ⟨q,_,_,hq⟩ := G.exists_actual_path_of_reachable B (SimpleGraph.ConnectedComponent.exact hjl)
  obtain ⟨P,hPc,hPconn,hiP,hkP,hPU,hP⟩ := G.exists_drawn_connection Γ p
    (fun e he => hBA (hp e he))
  obtain ⟨Q,hQc,hQconn,hjQ,hlQ,hQU,hQ⟩ := G.exists_drawn_connection Γ q
    (fun e he => hBA (hq e he))
  have hcross := collar_pairsCrossOn h hBd.symm hInj (hTime i).1 (ht hij) (ht hjk) (ht hkl) (hTime l).2
  rw [← hPoint i,← hPoint j,← hPoint k,← hPoint l] at hcross
  obtain ⟨x,hxP,hxQ⟩ := disc_crossing Δ P Q _ _ _ _ hDisc
    (hPU.trans hD) (hQU.trans hD) hPc hQc hPconn hQconn hiP hkP hjQ hlQ hcross
  have hShared {z : V} (hzP : z ∈ p.vertices) (hzQ : z ∈ q.vertices) :
      (G.underlyingOn (↑B : Set E)).connectedComponentMk (C.v i) =
        (G.underlyingOn (↑B : Set E)).connectedComponentMk (C.v j) :=
    SimpleGraph.ConnectedComponent.sound
      ((G.actual_walk_reachable_of_mem p hp hzP).trans
        (G.actual_walk_reachable_of_mem q hq hzQ).symm)
  rcases hP x hxP with ⟨u,hu,rfl⟩ | ⟨e,he,hxe⟩ <;>
    rcases hQ _ hxQ with ⟨v,hv,hvEq⟩ | ⟨f,hf,hxf⟩
  · have heq := G.drawPoint_injective Γ hvEq
    exact hShared hu (heq ▸ hv)
  · exact ((G.drawEdge_mem Γ (hBA (hq f hf))).2.1 hxf).2 (G.drawPoint_mem Γ u) |>.elim
  · have hxV : x ∈ Γ.drawing.V := hvEq ▸ G.drawPoint_mem Γ v
    exact ((G.drawEdge_mem Γ (hBA (hp e he))).2.1 hxe).2 hxV |>.elim
  · have heA := hBA (hp e he)
    have hfA := hBA (hq f hf)
    have heq := G.drawEdge_injOn Γ heA hfA
      (drawing_edges_eq_of_common (G.drawEdge_mem Γ heA) (G.drawEdge_mem Γ hfA) hxe hxf)
    subst f
    exact hShared (p.end_mem_vertices_of_edge he false) (q.end_mem_vertices_of_edge hf false)

end Flow8.SignedGraph
