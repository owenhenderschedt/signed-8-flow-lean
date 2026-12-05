import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM16.FiniteLineGraphDrawing

/-! Compress a finite subdivision in an existing plane drawing. The
new drawing is carried by the old one and does not move the surviving
vertices. In particular, boundary terminals stay on their disc. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Set Topology GraphMinor Graph GraphMinor.Surface GraphMinor.GM09

/-- A vertex-injective collection of edge-disjoint drawing paths, with
no extra centre vertices or shared interior vertices, yields a plane
drawing of the graph they subdivide. -/
theorem planeDrawing_of_subdivision
    {α β γ δ : Type*} {G : Graph α β} {H : Graph γ δ}
    (Γ : GraphDrawing H EuclideanPlane) (hVG : G.vertexSet.Finite) (hEG : G.edgeSet.Finite)
    (hLoop : ∀ e v, ¬ G.IsLoopAt e v)
    (p : α → γ) (hp : Set.InjOn p G.vertexSet) (hpV : Set.MapsTo p G.vertexSet H.vertexSet)
    (P : G.edgeSet → Graph γ δ)
    (hPath : ∀ (e : G.edgeSet) a b, G.IsLink e.val a b →
      IsGraphPathWithEnds H (P e) (p a) (p b) ∧
        (P e).vertexSet ∩ p '' G.vertexSet = {p a,p b})
    (hInter : ∀ (e f : G.edgeSet), e ≠ f →
      Disjoint (P e).edgeSet (P f).edgeSet ∧ (P e).vertexSet ∩ (P f).vertexSet ⊆ p '' G.vertexSet) :
    ∃ Δ : GraphDrawing G EuclideanPlane,
      Δ.drawing.U ⊆ Γ.drawing.U ∧
      ∀ (v : G.vertexSet), (Δ.iso.vertexEquiv v).val =
        (Γ.iso.vertexEquiv ⟨p v.val,hpV v.property⟩).val := by
  classical
  let f (v : α) : EuclideanPlane :=
    if hv : p v ∈ H.vertexSet then (Γ.iso.vertexEquiv ⟨p v,hv⟩).val else 0
  have hf_eq (v : α) (hv : v ∈ G.vertexSet) :
      f v = (Γ.iso.vertexEquiv ⟨p v,hpV hv⟩).val := dif_pos (hpV hv)
  have hf (a : α) (ha : a ∈ G.vertexSet) : f a ∈ Γ.drawing.V :=
    hf_eq a ha ▸ (Γ.iso.vertexEquiv ⟨p a,hpV ha⟩).property
  have hf_mem (a : α) (ha : a ∈ G.vertexSet) : f a ∈ graphDrawingVertexSet Γ (p a) :=
    ⟨hpV ha,(hf_eq a ha).symm⟩
  have hfInj : Set.InjOn f G.vertexSet := by
    intro a ha b hb hab
    exact hp ha hb (graphDrawingVertexSet_inj Γ (hf_mem a ha) (hab.symm ▸ hf_mem b hb))
  let L (e : β) : Set EuclideanPlane :=
    if he : e ∈ G.edgeSet then graphDrawingSubgraphU Γ (P ⟨e,he⟩) else ∅
  have hL_eq (e : β) (he : e ∈ G.edgeSet) : L e = graphDrawingSubgraphU Γ (P ⟨e,he⟩) := dif_pos he
  have hPL (e : G.edgeSet) : P e ≤ H := by
    obtain ⟨a,b,hl⟩ := G.exists_isLink_of_mem_edgeSet e.property
    exact (hPath e a b hl).1.le
  obtain ⟨Δ,hV,hFV,hFE⟩ := GraphMinor.GM16.exists_graphDrawing_of_finite_lines
    G hVG hEG f hfInj L hLoop (by
      intro e he a b hl
      rw [hL_eq e he,hf_eq a hl.left_mem,hf_eq b hl.right_mem]
      have hne : p a ≠ p b := fun h => hLoop e b (hp hl.left_mem hl.right_mem h ▸ hl)
      exact (isLineWithEnds_graphDrawingSubgraphU Γ (hPath ⟨e,he⟩ a b hl).1 hne).1) (by
      intro e he v hv hLv
      obtain ⟨a,b,hl⟩ := G.exists_isLink_of_mem_edgeSet he
      rw [hL_eq e he] at hLv
      obtain ⟨w,hw,hfw⟩ := graphDrawingSubgraphU_inter_V Γ (hPL ⟨e,he⟩) hLv (hf v hv)
      have hvw := graphDrawingVertexSet_inj Γ (hf_mem v hv) hfw
      have hPairs : p v ∈ ({p a,p b} : Set γ) :=
        (hPath ⟨e,he⟩ a b hl).2 ▸ ⟨hvw.symm ▸ hw,mem_image_of_mem _ hv⟩
      rcases hPairs with h | h
      · exact hp hv hl.left_mem h ▸ hl.inc_left
      · rw [mem_singleton_iff] at h
        exact hp hv hl.right_mem h ▸ hl.inc_right) (by
      intro e he d hd hne
      let u : G.edgeSet := ⟨e,he⟩
      let v : G.edgeSet := ⟨d,hd⟩
      have hUV := hInter u v (fun h => hne (congrArg Subtype.val h))
      rw [hL_eq e he,hL_eq d hd,graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ
        (hPL u) (hPL v) hUV.1]
      rintro x hx
      obtain ⟨w,hw,hxW⟩ := mem_iUnion₂.mp hx
      obtain ⟨a,ha,rfl⟩ := hUV.2 hw
      refine ⟨a,ha,?_⟩
      rw [graphDrawingVertexSet_eq_singleton Γ (hpV ha),mem_singleton_iff] at hxW
      exact (hf_eq a ha).trans hxW.symm)
  refine ⟨Δ,?_,fun v => (hFV v).trans (hf_eq v.val v.property)⟩
  rw [Δ.drawing.U_eq,hV]
  rintro x (⟨v,hv,rfl⟩ | hx)
  · exact Γ.drawing.V_subset_U (hf v hv)
  · obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp hx
    let e := Δ.iso.edgeEquiv.symm ⟨a,ha⟩
    have he : (Δ.iso.edgeEquiv e).val = a := congrArg Subtype.val (Δ.iso.edgeEquiv.apply_symm_apply ⟨a,ha⟩)
    have hEq := hFE e
    rw [he,hL_eq e.val e.property] at hEq
    exact graphDrawingSubgraphU_subset_drawing_U Γ _ (hEq ▸ hxa)

end Flow8.DevosSeed.LinkageObstruction
