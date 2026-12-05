import Flow8.DevosSeed.STSphereDiscComplement
import GraphMinor.GM16.FiniteLineGraphDrawing
import GraphMinor.GM09.ArcSides
import GraphMinor.GM11.GlueDiscs
import GraphMinor.GM11.RadialCorners
import GraphMinor.GM09.Defs

/-! The one-point compactification transports a plane drawing and sends
every marked vertex on its enclosing disc to the frontier of the single
region containing infinity. -/

namespace Flow8.DevosSeed.ST

open GraphMinor Graph GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM09 Set Topology

/-- Transfer a vertex-labelled loopless plane drawing into the sphere,
without changing any of its points except by the canonical embedding. -/
theorem sphereDrawing_of_planeDrawing
    {V E : Type*} {H : Graph V E} (Γ : GraphDrawing H EuclideanPlane)
    (hV : H.vertexSet.Finite) (hE : H.edgeSet.Finite)
    (hLoop : ∀ e v, ¬ H.IsLoopAt e v) :
    ∃ Δ : GraphDrawing H (OnePoint EuclideanPlane),
      Δ.drawing.U ⊆ ((↑) : EuclideanPlane → OnePoint EuclideanPlane) '' Γ.drawing.U ∧
      ∀ v : H.vertexSet, (Δ.iso.vertexEquiv v).val =
        ((Γ.iso.vertexEquiv v).val : OnePoint EuclideanPlane) := by
  classical
  let j : EuclideanPlane → OnePoint EuclideanPlane := (↑)
  let p (v : V) : EuclideanPlane :=
    if hv : v ∈ H.vertexSet then (Γ.iso.vertexEquiv ⟨v,hv⟩).val else 0
  let a (e : E) : Set EuclideanPlane :=
    if he : e ∈ H.edgeSet then (Γ.iso.edgeEquiv ⟨e,he⟩).val else ∅
  have hp (v : V) (hv : v ∈ H.vertexSet) : p v = (Γ.iso.vertexEquiv ⟨v,hv⟩).val :=
    dite_eq_left hv
  have ha (e : E) (he : e ∈ H.edgeSet) : a e = (Γ.iso.edgeEquiv ⟨e,he⟩).val :=
    dite_eq_left he
  have hpV (v : V) (hv : v ∈ H.vertexSet) : p v ∈ Γ.drawing.V :=
    hp v hv ▸ (Γ.iso.vertexEquiv ⟨v,hv⟩).property
  have hpSurj {x : EuclideanPlane} (hx : x ∈ Γ.drawing.V) :
      ∃ v ∈ H.vertexSet, p v = x := by
    let v := Γ.iso.vertexEquiv.symm ⟨x,hx⟩
    exact ⟨v.val,v.property,(hp v.val v.property).trans
      (congrArg Subtype.val (Γ.iso.vertexEquiv.apply_symm_apply ⟨x,hx⟩))⟩
  have hpi : InjOn p H.vertexSet := by
    intro u hu v hv h
    rw [hp u hu,hp v hv] at h
    exact congrArg Subtype.val (Γ.iso.vertexEquiv.injective (Subtype.ext h))
  have haE (e : E) (he : e ∈ H.edgeSet) : a e ∈ Γ.drawing.E :=
    ha e he ▸ (Γ.iso.edgeEquiv ⟨e,he⟩).property
  have hai : InjOn a H.edgeSet := by
    intro e he d hd h
    rw [ha e he,ha d hd] at h
    exact congrArg Subtype.val (Γ.iso.edgeEquiv.injective (Subtype.ext h))
  have hLink {e : E} {u v : V} (hl : H.IsLink e u v) :
      Γ.drawing.toGraph.IsLink (a e) (p u) (p v) := by
    rw [ha e hl.edge_mem,hp u hl.left_mem,hp v hl.right_mem]
    exact (Γ.iso.isLink_iff ⟨e,hl.edge_mem⟩ ⟨u,hl.left_mem⟩ ⟨v,hl.right_mem⟩).mp hl
  have hLine {e : E} {u v : V} (hl : H.IsLink e u v) :
      IsLineWithEnds (closure (a e)) (p u) (p v) := by
    have hl' := hLink hl
    rcases Γ.drawing.edge_cond (a e) hl'.1 with ⟨x,y,_,hPair,hL⟩ | ⟨x,hSingle,_⟩
    · rcases Set.pair_eq_pair_iff.mp (hPair.symm.trans hl'.2.2.2) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hL
      · exact GM11.IsLineWithEnds.symm hL
    · have hPa : ({p u,p v} : Set EuclideanPlane) = {x,x} := by
        rw [pair_eq_singleton,← hSingle]
        exact hl'.2.2.2.symm
      obtain ⟨h₁,h₂⟩ := (Set.pair_eq_pair_iff.mp hPa).elim id id
      have huv := hpi hl.left_mem hl.right_mem (h₁.trans h₂.symm)
      exact (hLoop e v (huv ▸ hl)).elim
  let L (e : E) := j '' closure (a e)
  obtain ⟨Δ,hΔV,hΔp,hΔE⟩ := GraphMinor.GM16.exists_graphDrawing_of_finite_lines
    H hV hE (j ∘ p) (fun _ hu _ hv h => hpi hu hv (OnePoint.coe_injective h))
    L hLoop
    (fun _ _ _ _ hl => IsLineWithEnds.image_of_injOn (hLine hl)
      OnePoint.continuous_coe.continuousOn OnePoint.coe_injective.injOn) (by
      intro e he v hv hve
      obtain ⟨u,w,hl⟩ := H.exists_isLink_of_mem_edgeSet he
      obtain ⟨x,hxe,hxv⟩ := hve
      have hx : x = p v := OnePoint.coe_injective hxv
      have hmem : p v ∈ closure (a e) ∩ Γ.drawing.V := ⟨hx ▸ hxe,hpV v hv⟩
      rw [(hLink hl).2.2.2] at hmem
      rcases Set.mem_insert_iff.mp hmem with h | h
      · exact (hpi hv hl.left_mem h).symm ▸ hl.inc_left
      · exact (hpi hv hl.right_mem (Set.mem_singleton_iff.mp h)).symm ▸ hl.inc_right) (by
      intro e he d hd hne z hz
      obtain ⟨x,hxe,rfl⟩ := hz.1
      obtain ⟨y,hyd,hyx⟩ := hz.2
      have hxy : y = x := OnePoint.coe_injective hyx
      have hxV : x ∈ Γ.drawing.V := GM11.closure_inter_subset_V (haE e he) (haE d hd)
        (fun heq => hne (hai he hd heq)) ⟨hxe,hxy ▸ hyd⟩
      obtain ⟨v,hv,rfl⟩ := hpSurj hxV
      exact mem_image_of_mem (j ∘ p) hv)
  refine ⟨Δ,?_,fun v => (hΔp v).trans (congrArg j (hp v.val v.property))⟩
  rw [Δ.drawing.U_eq,hΔV]
  rintro z (⟨v,hv,rfl⟩ | hz)
  · exact mem_image_of_mem j (Γ.drawing.V_subset_U (hpV v hv))
  · obtain ⟨d,hd,hzd⟩ := mem_iUnion₂.mp hz
    let e := Δ.iso.edgeEquiv.symm ⟨d,hd⟩
    have hde : (Δ.iso.edgeEquiv e).val = d :=
      congrArg Subtype.val (Δ.iso.edgeEquiv.apply_symm_apply ⟨d,hd⟩)
    have hEq := hΔE e
    rw [hde] at hEq
    obtain ⟨x,hx,rfl⟩ := hEq ▸ hzd
    exact mem_image_of_mem j (Γ.drawing.closure_subset_U (haE e.val e.property) hx)

/-- A plane drawing enclosed by a closed disc has a sphere drawing
whose exterior face contains every original disc-boundary vertex on
its frontier. -/
theorem sphereDrawing_and_exterior_face_of_planeDisc
    {V E : Type*} {H : Graph V E} (Γ : GraphDrawing H EuclideanPlane)
    (hV : H.vertexSet.Finite) (hE : H.edgeSet.Finite)
    (hLoop : ∀ e v, ¬ H.IsLoopAt e v)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (hΓD : Γ.drawing.U ⊆ D) :
    ∃ (Δ : GraphDrawing H (OnePoint EuclideanPlane)) (r : Set (OnePoint EuclideanPlane)),
      r ∈ Δ.drawing.R ∧
      ∀ v : H.vertexSet, (Γ.iso.vertexEquiv v).val ∈ discBd D →
        (Δ.iso.vertexEquiv v).val ∈ frontier r := by
  let j : EuclideanPlane → OnePoint EuclideanPlane := (↑)
  let Ω := j '' D
  let hSphere : IsSphere (OnePoint EuclideanPlane) := ⟨Homeomorph.refl _⟩
  obtain ⟨Δ,hΔU,hΔp⟩ := sphereDrawing_of_planeDrawing Γ hV hE hLoop
  have hSub : Δ.drawing.U ⊆ Ω := hΔU.trans (image_mono hΓD)
  obtain ⟨hΩ,hΩB⟩ := GM11.isClosedDisc_image hD
    OnePoint.continuous_coe.continuousOn OnePoint.coe_injective.injOn
  obtain ⟨hPre,hClosure⟩ := sphere_closedDisc_exterior hSphere hΩ
  have hInf : (OnePoint.infty : OnePoint EuclideanPlane) ∈ Ωᶜ :=
    OnePoint.infty_notMem_image_coe
  obtain ⟨r,hr,hIr⟩ := exists_region_of_notMem (fun hi => hInf (hSub hi))
  have hOutside : Ωᶜ ⊆ r :=
    subset_region hr hPre (disjoint_left.mpr fun _ ho hu => ho (hSub hu)) hInf hIr
  refine ⟨Δ,r,hr,?_⟩
  intro v hv
  have hB : (Δ.iso.vertexEquiv v).val ∈ discBd Ω := by
    rw [hΔp v,hΩB]
    exact mem_image_of_mem j hv
  exact ⟨closure_mono hOutside (hClosure hB),fun hrInt => region_subset hr
    (interior_subset hrInt) (Δ.drawing.V_subset_U (Δ.iso.vertexEquiv v).property)⟩

end Flow8.DevosSeed.ST
