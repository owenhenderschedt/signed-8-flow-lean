import Flow8.DevosSeed.STUndrawWalk
import Flow8.DevosSeed.IndexedClosedTrail
import Flow8.DevosSeed.STCollarOrder

/-! The actual rim extracted from a face of the drawing. Its indices
agree with the increasing facial walk times, rather than an arbitrary
rotation of the underlying undirected circuit. -/

namespace Flow8.DevosSeed.ST

open Set GraphMinor.Surface GraphMinor.GM11
open Flow8.SignedGraph Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

variable {V E X : Type*} [TopologicalSpace X]
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} (D : GraphDrawing (G.graphMinorOn A) X)

structure FacialFrame (r : Set X) where
  frame : CircularFrame G
  subtree : frame.edgeSupport ⊆ A
  faces : ∀ v, v ∈ frame.vertexSupport ↔ G.drawPoint D v ∈ frontier r
  collar : C(Circle × unitInterval, X)
  bottom : range (fun z : Circle => collar (z,0)) = frontier r
  inj : InjOn (collarCurve collar) (Ico 0 1)
  stamp : Fin frame.n → ℝ
  stampOrder : StrictMono stamp
  stampIn : ∀ i, stamp i ∈ Ico (0 : ℝ) 1
  stampAt : ∀ i, G.drawPoint D (frame.v i) = collarCurve collar (stamp i)

theorem exists_facialFrame_of_trail {r : Set X} (W : FaceTrail D.drawing r)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3) : Nonempty (FacialFrame D r) := by
  classical
  have hStart := (G.endpoints_mem_D D W.walk).1
  obtain ⟨p,hPE,hPV,hPA⟩ := G.exists_concrete_walk_of_drawn_walk D W.walk hStart hStart
  have hPD : p.edges.Nodup := List.Nodup.of_map (G.drawEdge D) (hPE.symm ▸ W.simpleEdges)
  have hPN : p.edges ≠ [] := by
    intro h
    have hZ : W.walk.edges = [] := by simpa [h] using hPE.symm
    have hw := W.nonempty
    simp [GraphWalk.length,hZ] at hw
  obtain ⟨F,hE,hV⟩ := G.exists_circularFrame_of_closed_trail p hPN hPD hPA hMax
  have hN : F.n = p.edges.length := by
    simpa only [List.length_ofFn] using congrArg List.length hE
  obtain ⟨T,hPair,hHead,hLast,hMap⟩ := runsAlong_times_of_support W.walk W.runs
  have hL : T.length = F.n + 1 := by
    have h := congrArg List.length (hMap.trans hPV.symm)
    simp only [List.length_map] at h
    rw [h,p.length_vertices_eq_length_edges_succ,hN]
  let t (i : Fin F.n) : ℝ := T[i.val]'(by omega)
  have hT0 : T[0]'(by omega) = 0 := by
    have h := hHead
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega : 0 < T.length)] at h
    exact Option.some.inj h
  have hT1 : T[F.n]'(by omega) = 1 := by
    have h := hLast
    rw [List.getLast?_eq_getElem?] at h
    have heq : T.length - 1 = F.n := by omega
    rw [heq,List.getElem?_eq_getElem (by omega : F.n < T.length)] at h
    exact Option.some.inj h
  have tMono : StrictMono t := fun i j hij => List.pairwise_iff_getElem.mp hPair _ _ _ _ hij
  have ht (i : Fin F.n) : t i ∈ Ico (0 : ℝ) 1 := by
    have hlen := i.isLt
    constructor
    · by_cases heq : i.val = 0
      · have ht : t i = 0 := by simpa only [t,heq] using hT0
        exact le_of_eq ht.symm
      · have hlt : T[0]'(by omega) < t i := List.pairwise_iff_getElem.mp hPair _ _ _ _ (by omega)
        rw [hT0] at hlt
        exact hlt.le
    · have hlt : t i < T[F.n]'(by omega) := List.pairwise_iff_getElem.mp hPair _ _ _ _ hlen
      rwa [hT1] at hlt
  have hv (i : Fin F.n) : p.vertices[i.val]'(by rw [p.length_vertices_eq_length_edges_succ,← hN]; omega) = F.v i := by
    have h := congrArg (fun l : List V => l[i.val]?) hV
    have hp : i.val < p.vertices.dropLast.length := by
      rw [← hV,List.length_ofFn]
      exact i.isLt
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt),
      List.getElem?_eq_getElem hp,List.getElem_ofFn,List.getElem_dropLast] at h
    exact (Option.some.inj h).symm
  have hAt (i : Fin F.n) : G.drawPoint D (F.v i) = collarCurve W.collar (t i) := by
    have h := congrArg (fun l : List X => l[i.val]?) (hPV.trans hMap.symm)
    have hi : i.val < p.vertices.length := by rw [p.length_vertices_eq_length_edges_succ,← hN]; omega
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by omega : i.val < T.length),Option.map_some,Option.map_some,hv] at h
    exact Option.some.inj h
  have hDrop : W.walk.support.dropLast.Nodup := by
    rw [← hPV,← List.map_dropLast,← hV]
    exact (List.nodup_ofFn_ofInjective F.inj_v).map (G.drawPoint_injective D)
  have hInj := runsAlong_injOn_Ico W.walk W.runs W.simpleEdges hDrop
  have hOut (e : E) (he : e ∈ F.edgeSupport) : e ∈ A := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    apply hPA
    rw [← hE]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hFaces (v : V) : v ∈ F.vertexSupport ↔ G.drawPoint D v ∈ frontier r := by
    constructor
    · intro hv'
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv'
      rw [hAt,W.bottom.symm]
      exact ⟨_,rfl⟩
    · intro hB
      have h := W.coverage _ ⟨G.drawPoint_mem D v,hB⟩
      rw [← hPV] at h
      obtain ⟨w,hw,hwV⟩ := List.mem_map.mp h
      have hwv : w = v := (G.drawPoint_injective D) hwV
      subst w
      obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hw
      by_cases hJ : j < F.n
      · have h := (hv ⟨j,hJ⟩).symm.trans heq
        exact Finset.mem_image.mpr ⟨⟨j,hJ⟩,Finset.mem_univ _,h⟩
      · have hLen := p.length_vertices_eq_length_edges_succ
        have hEq : j = p.edges.length := by omega
        subst j
        have hu := p.vertices_getElem_length_edges
        have hf := (hv ⟨0,F.count⟩).symm.trans (p.vertices_getElem_zero.trans (hu.symm.trans heq))
        exact Finset.mem_image.mpr ⟨⟨0,F.count⟩,Finset.mem_univ _,hf⟩
  exact ⟨⟨F,hOut,hFaces,W.collar,W.bottom,hInj,t,tMono,ht,hAt⟩⟩

end Flow8.DevosSeed.ST
