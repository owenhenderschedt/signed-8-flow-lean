import Flow8.DevosSeed.STSupportConnectivity
import Flow8.DevosSeed.STFaceTrail

/-! Transfer the facial walk back to the concrete multigraph, without
changing its vertex sequence or original edge labels. -/

namespace Flow8.SignedGraph

open Set GraphMinor GraphMinor.Surface
open Flow8.Remaining.Data.Walk

set_option linter.unusedSectionVars false

variable {V E X : Type*} [TopologicalSpace X]
variable (G : SignedGraph V E) {A : Finset E} (D : GraphDrawing (G.graphMinorOn A) X)

noncomputable def undrawPoint {x : X} (hx : x ∈ D.drawing.V) : V :=
  (D.iso.vertexEquiv.symm ⟨x,hx⟩).val

theorem drawPoint_undrawPoint {x : X} (hx : x ∈ D.drawing.V) :
    G.drawPoint D (G.undrawPoint D hx) = x :=
  congrArg Subtype.val (D.iso.vertexEquiv.apply_symm_apply ⟨x,hx⟩)

lemma endpoints_mem_D {x y : X} (W : GraphWalk D.drawing.toGraph x y) :
    x ∈ D.drawing.V ∧ y ∈ D.drawing.V := by
  induction W with
  | nil hx => exact ⟨hx,hx⟩
  | cons h _ ih => exact ⟨h.left_mem,ih.2⟩

/-- Preserve the entire directed sequence given by a drawn walk, including
parallel edge identities. -/
theorem exists_concrete_walk_of_drawn_walk {x y : X} (W : GraphWalk D.drawing.toGraph x y)
    (hx : x ∈ D.drawing.V) (hy : y ∈ D.drawing.V) :
    ∃ p : G.ActualWalk (G.undrawPoint D hx) (G.undrawPoint D hy),
      p.edges.map (G.drawEdge D) = W.edges ∧ p.vertices.map (G.drawPoint D) = W.support ∧
      ∀ e ∈ p.edges, e ∈ A := by
  classical
  induction W with
  | nil =>
    refine ⟨.nil _,rfl,?_,?_⟩
    · simp [vertices,GraphWalk.support,G.drawPoint_undrawPoint]
    · simp [edges]
  | @cons x m y d hd W ih =>
    have hm : m ∈ D.drawing.V := hd.right_mem
    obtain ⟨q,hqE,hqV,hqA⟩ := ih hm hy
    let e := D.iso.edgeEquiv.symm (⟨d,hd.1⟩ : ↥D.drawing.E)
    have hE : e.val ∈ A := e.property
    have hMapped : G.drawEdge D e.val = d := by
      rw [G.drawEdge_eq D hE]
      exact congrArg Subtype.val (D.iso.edgeEquiv.apply_symm_apply ⟨d,hd.1⟩)
    let xx := D.iso.vertexEquiv.symm (⟨x,hx⟩ : ↥D.drawing.V)
    let mm := D.iso.vertexEquiv.symm (⟨m,hm⟩ : ↥D.drawing.V)
    have hLink : (G.graphMinorOn A).IsLink e.val xx.val mm.val := by
      apply (D.iso.isLink_iff e xx mm).mpr
      change D.drawing.toGraph.IsLink (D.iso.edgeEquiv e).val (D.iso.vertexEquiv xx).val (D.iso.vertexEquiv mm).val
      have hd' : (D.iso.edgeEquiv e).val = d :=
        congrArg Subtype.val (D.iso.edgeEquiv.apply_symm_apply ⟨d,hd.1⟩)
      have hx' : (D.iso.vertexEquiv xx).val = x :=
        congrArg Subtype.val (D.iso.vertexEquiv.apply_symm_apply ⟨x,hx⟩)
      have hm' : (D.iso.vertexEquiv mm).val = m :=
        congrArg Subtype.val (D.iso.vertexEquiv.apply_symm_apply ⟨m,hm⟩)
      rwa [hd',hx',hm']
    obtain ⟨_,b,hx',hm'⟩ := G.graphMinorOn_isLink.mp hLink
    have hx' : G.vertex e.val b = G.undrawPoint D hx := hx'
    have hm' : G.vertex e.val (!b) = G.undrawPoint D hm := hm'
    let p : G.ActualWalk (G.undrawPoint D hx) (G.undrawPoint D hy) :=
      (Flow8.Remaining.Data.Walk.cons e.val b (q.cast hm'.symm rfl)).cast hx' rfl
    have hOldE : p.edges = e.val :: q.edges := by simp [p,edges]
    have hOldV : p.vertices = G.undrawPoint D hx :: q.vertices := by simp [p,vertices,hx']
    refine ⟨p,?_,?_,?_⟩
    · rw [hOldE,List.map_cons,hMapped,hqE]
      rfl
    · rw [hOldV,List.map_cons,G.drawPoint_undrawPoint,hqV]
      rfl
    · intro f hf
      rw [hOldE] at hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hE
      · exact hqA f hf

end Flow8.SignedGraph
