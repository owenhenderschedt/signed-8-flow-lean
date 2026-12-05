import Flow8.DevosSeed.STFacialFrame
import Flow8.DevosSeed.STAttachmentOrder
import Flow8.DevosSeed.STSphereDiscComplement
import Flow8.DevosSeed.CircularOrderedBoundary

/-! A spherical drawing of a bridgeless subcubic graph with all terminals
on one face gives the exact ordered weak-linkage obstruction. -/

namespace Flow8.DevosSeed.ST

open Set GraphMinor.Surface GraphMinor.GM11
open Flow8.SignedGraph Flow8.DevosSeed.LinkageObstruction
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E X : Type*} [TopologicalSpace X]
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E}

/-- The rim comes from the common face. Even when other edges have the
same endpoints as rim edges, the retained edge IDs remain distinct. -/
theorem orderedBoundary_of_cofacial_drawing
    (D : GraphDrawing (G.graphMinorOn Finset.univ) X) (r : Set X)
    (hSphere : IsSphere X) (hr : r ∈ D.drawing.R)
    (hConn : (G.underlyingOn (↑(Finset.univ : Finset E) : Set E)).Connected)
    (hBr : G.BridgelessOn Finset.univ)
    (hMax : ∀ v, G.subgraphDegree Finset.univ v ≤ 3)
    {k : ℕ} (hk : 2 ≤ k) (T : PairTerminals V k)
    (hT : Function.Injective T) (hM : ∀ i, G.drawPoint D (T i) ∈ frontier r)
    (hNo : ¬ HasWeakTwoLinks G Finset.univ T) :
    Nonempty (OrderedBoundary G T) := by
  classical
  obtain ⟨hClosed,hCS⟩ := GraphMinor.GM11.IsSphere.isClosedSurface hSphere
  let _ : T2Space X := hClosed.2.1
  let _ : ConnectedSpace X := hCS
  let i : Fin k := ⟨0,by omega⟩
  let _ : Nonempty X := ⟨G.drawPoint D (T (i,false))⟩
  have hSep : T (i,false) ≠ T (i,true) :=
    fun h => Bool.false_ne_true (congrArg Prod.snd (hT h))
  have hR := hConn.preconnected (T (i,false)) (T (i,true))
  obtain ⟨p,_,_,hP⟩ := G.exists_actual_path_of_reachable Finset.univ hR
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil p.edges (p.edges_ne_nil_of_endpoints_ne hSep)
  have hE : D.drawing.E.Nonempty := ⟨G.drawEdge D e,G.drawEdge_mem D (hP e he)⟩
  have hCell : (PaintingOrDrawing.drawing D.drawing).IsTwoCell :=
    G.draw_twoCell_of_connected_sphere D hSphere hConn
  obtain ⟨γ,hγ⟩ := GraphMinor.GM11.exists_edgePar D.drawing
  have hSide (d : Set X) (hd : d ∈ D.drawing.E) : ¬ IsTwoSided r d := by
    obtain ⟨f,hf,rfl⟩ := G.exists_drawEdge_eq D hd
    exact G.draw_not_isTwoSided_of_reachable D hSphere hγ hf (hBr f hf) hr
  obtain ⟨W⟩ := exists_faceTrail D.drawing r hClosed hSphere hCell hE hr hSide
  obtain ⟨F⟩ := exists_facialFrame_of_trail D W hMax
  have hO : IsOArc (frontier r) := ⟨collarBoundaryHomeomorph F.collar (frontier r) F.bottom F.inj⟩
  obtain ⟨hD,hBd,hU⟩ := sphere_region_closedDisc_complement hSphere hr hO
  have hNI := G.nonInterlacing_of_drawn_attachments D F.frame
    (B := Finset.univ \ F.frame.edgeSupport) Finset.sdiff_subset
    F.collar F.stamp F.stampOrder F.stampIn F.stampAt F.inj hD hU (hBd.trans F.bottom.symm)
  exact ⟨F.frame.toOrderedBoundary hT (fun i => (F.faces _).mpr (hM i)) hNo hNI⟩

end Flow8.DevosSeed.ST
