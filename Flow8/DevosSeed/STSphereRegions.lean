import GraphMinor.Surface.OpenDisc
import GraphMinor.Surface.SphereDisc
import GraphMinor.GM11.Section4c
import GraphMinor.GM11.EvenCircuit
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM06.Defs

/-! A connected drawing in the sphere has disc regions. An edge on a
drawing circuit cannot lie on both sides of one region. These lemmas
use the checked sphere-disc, open-disc and edge local topology. -/
namespace Flow8.DevosSeed.ST

open GraphMinor GraphMinor.Surface GraphMinor.GM11 Set Topology unitInterval

set_option linter.unusedSectionVars false

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S]

/-- A nonempty preconnected set missing the Jordan curve is entirely
inside one of the two complementary components. -/
theorem subset_one_sphere_side {T F D₁ D₂ : Set S}
    (hT : IsPreconnected T) (hTn : T.Nonempty) (hTF : Disjoint T F)
    (hcomp : componentsIn (univ \ F) = {D₁ \ F, D₂ \ F}) :
    T ⊆ D₁ \ F ∨ T ⊆ D₂ \ F := by
  classical
  obtain ⟨x,hx⟩ := hTn
  have hSub : T ⊆ univ \ F := fun z hz => ⟨mem_univ _,disjoint_left.mp hTF hz⟩
  have hU := hT.subset_connectedComponentIn hx hSub
  have hC : connectedComponentIn (univ \ F) x ∈ componentsIn (univ \ F) :=
    ⟨x,hSub hx,rfl⟩
  rw [hcomp] at hC
  rcases Set.mem_insert_iff.mp hC with h | h
  · exact Or.inl (h ▸ hU)
  · exact Or.inr ((Set.mem_singleton_iff.mp h) ▸ hU)

/-- A circular curve in a region of a connected drawing bounds a whole
closed disc contained in that region. -/
theorem exists_disc_inside_region {Γ : Drawing S} {r F : Set S}
    (hS : IsSphere S) (hU : IsPreconnected Γ.U) (hUn : Γ.U.Nonempty)
    (hr : r ∈ Γ.R) (hF : IsOArc F) (hFr : F ⊆ r) :
    ∃ D : Set S, D ⊆ r ∧ IsClosedDisc D ∧ discBd D = F := by
  classical
  obtain ⟨D₁,D₂,_,hD₁,hD₂,hb₁,hb₂,_,hI,hComp,_⟩ := sphere_disc S hS F hF
  have hUF : Disjoint Γ.U F := disjoint_left.mpr
    (fun x hxU hxF => region_subset hr (hFr hxF) hxU)
  obtain ⟨φ⟩ := hF
  let x : S := (φ 1).val
  have hxF : x ∈ F := (φ 1).property
  have hMake (D : Set S) (hd : IsClosedDisc D) (hb : discBd D = F)
      (hoff : Disjoint D Γ.U) : D ⊆ r ∧ IsClosedDisc D ∧ discBd D = F := by
    have hxBd : x ∈ discBd D := by rwa [hb]
    exact ⟨subset_region hr hd.isPathConnected.isConnected.isPreconnected hoff
      (Surface.discBd_subset D hxBd) (hFr hxF),hd,hb⟩
  rcases subset_one_sphere_side hU hUn hUF hComp with h | h
  · refine ⟨D₂,hMake D₂ hD₂ hb₂ (disjoint_left.mpr fun z hz hzU => (h hzU).2 ?_)⟩
    rw [← hI]
    exact ⟨(h hzU).1,hz⟩
  · refine ⟨D₁,hMake D₁ hD₁ hb₁ (disjoint_left.mpr fun z hz hzU => (h hzU).2 ?_)⟩
    rw [← hI]
    exact ⟨hz,(h hzU).1⟩

/-- A nonempty connected drawing in a sphere is two-cell. -/
theorem drawing_twoCell_of_preconnected_sphere {Γ : Drawing S}
    (hSurface : IsClosedSurface S) (hConnected : ConnectedSpace S)
    (hSphere : IsSphere S) (hU : IsPreconnected Γ.U) (hUn : Γ.U.Nonempty) :
    Γ.IsTwoCell := by
  have : LocallyConnectedSpace S := GM11.IsClosedSurface.locallyConnectedSpace hSurface
  refine ⟨hConnected,fun r hr => ?_⟩
  rcases open_disc S r hSurface hConnected
    ⟨region_nonempty hr,region_isPreconnected hr⟩ (region_isOpen hr)
    (fun F hFr hF => exists_disc_inside_region hSphere hU hUn hr hF hFr) with h | h
  · obtain ⟨x,hx⟩ := hUn
    have hxr : x ∈ r := by rw [h.2]; exact mem_univ _
    exact (region_subset hr hxr hx).elim
  · exact h


/-- A graph walk joins its endpoints in a preconnected subset of the
point set of the drawing. -/
theorem drawing_walk_has_preconnected_set {Γ : Drawing S} {u v : S}
    (w : GraphWalk Γ.toGraph u v) :
    ∃ A : Set S, A ⊆ Γ.U ∧ u ∈ A ∧ v ∈ A ∧ IsPreconnected A := by
  induction w with
  | @nil a ha =>
    refine ⟨{a},?_,mem_singleton _,mem_singleton _,isPreconnected_singleton⟩
    exact singleton_subset_iff.mpr (Γ.V_subset_U ha)
  | @cons a m b e hlink w ih =>
    obtain ⟨A,hAU,hmA,hbA,hAc⟩ := ih
    have ha : a ∈ closure e ∩ Γ.V := by rw [hlink.2.2.2]; simp
    have hm : m ∈ closure e ∩ Γ.V := by rw [hlink.2.2.2]; simp
    have he : IsPreconnected (closure e) := hlink.1.2.2.1.isConnected.isPreconnected.closure
    exact ⟨closure e ∪ A,union_subset (Γ.closure_subset_U hlink.1) hAU,
      Or.inl ha.1,Or.inr hbA,he.union' ⟨m,hm.1,hmA⟩ hAc⟩

/-- Combinatorial connectivity implies point-set connectivity. -/
theorem drawing_preconnected_of_graph_connected {Γ : Drawing S}
    (hΓ : GM06.IsGraphConnected Γ.toGraph) : IsPreconnected Γ.U := by
  obtain ⟨a,ha⟩ := hΓ.1
  apply isPreconnected_of_forall a
  intro x hx
  by_cases hxV : x ∈ Γ.V
  · exact drawing_walk_has_preconnected_set (hΓ.2 a ha x hxV).some
  · obtain ⟨e,he,hxe⟩ := Γ.exists_edge_of_mem hx hxV
    have hVert : ∃ z, z ∈ closure e ∧ z ∈ Γ.V := by
      rcases Γ.edge_cond e he with ⟨y,z,_,hyz,_⟩ | ⟨y,hy,_⟩
      · exact ⟨y,by change y ∈ closure e ∩ Γ.V; rw [hyz]; simp⟩
      · exact ⟨y,by change y ∈ closure e ∩ Γ.V; rw [hy]; simp⟩
    obtain ⟨z,hze,hzv⟩ := hVert
    obtain ⟨A,hAU,haA,hzA,hAc⟩ := drawing_walk_has_preconnected_set (hΓ.2 a ha z hzv).some
    exact ⟨A ∪ closure e,union_subset hAU (Γ.closure_subset_U he),Or.inl haA,
      Or.inr (subset_closure hxe),hAc.union' ⟨z,hzA,hze⟩ he.2.2.1.isConnected.isPreconnected.closure⟩

/-- A graph-connected drawing in a sphere is two-cell. -/
theorem drawing_twoCell_of_graph_connected_sphere {Γ : Drawing S}
    (hSphere : IsSphere S) (hΓ : GM06.IsGraphConnected Γ.toGraph) : Γ.IsTwoCell := by
  obtain ⟨hS,hConn⟩ := GM11.IsSphere.isClosedSurface hSphere
  have hU : Γ.U.Nonempty := hΓ.1.mono Γ.V_subset_U
  exact drawing_twoCell_of_preconnected_sphere hS hConn hSphere
    (drawing_preconnected_of_graph_connected hΓ) hU

/-- On a drawing circuit of a sphere, an edge has at most one side in
each region. A two-sided neighborhood would put that region on both
sides of the circuit's Jordan curve. -/
theorem not_isTwoSided_of_circuit_edge_sphere {Γ C : Drawing S}
    (hSphere : IsSphere S) (hC : C.IsCircuit) (hCΓ : C.IsSubdrawing Γ)
    {e r : Set S} (he : e ∈ C.E) (hr : r ∈ Γ.R) :
    ¬ IsTwoSided r e := by
  classical
  intro hs
  obtain ⟨p,hpe,hpi⟩ := hs
  have hpU : p ∈ C.U := (he.2.1 hpe).1
  obtain ⟨D₁,D₂,_,hD₁,hD₂,hb₁,hb₂,_,hI,hComp,_⟩ :=
    sphere_disc S hSphere C.U (IsCircuit.isOArc_U hC)
  have hFind (D : Set S) (hd : IsClosedDisc D) (hb : discBd D = C.U) :
      ∃ x ∈ r, x ∈ D := by
    have hpBd : p ∈ discBd D := by rwa [hb]
    have hNo := closedDisc_not_subset_edge hd isOpen_interior hpi
      (Surface.discBd_subset D hpBd) Γ (hCΓ.2 he)
    obtain ⟨x,⟨hxW,hxD⟩,hxe⟩ := not_subset.mp hNo
    exact ⟨x,(interior_subset hxW).resolve_right hxe,hxD⟩
  obtain ⟨x,hxr,hxD⟩ := hFind D₁ hD₁ hb₁
  obtain ⟨y,hyr,hyD⟩ := hFind D₂ hD₂ hb₂
  have hDis : Disjoint r C.U :=
    disjoint_left.mpr fun z hz hzC => region_subset hr hz (hCΓ.U_subset hzC)
  rcases subset_one_sphere_side (region_isPreconnected hr) (region_nonempty hr) hDis hComp with h | h
  · exact (h hyr).2 (hI ▸ (show y ∈ D₁ ∩ D₂ from ⟨(h hyr).1,hyD⟩))
  · exact (h hxr).2 (hI ▸ (show x ∈ D₁ ∩ D₂ from ⟨hxD,(h hxr).1⟩))

/-- It is enough to give an alternate graph walk avoiding the edge. -/
theorem not_isTwoSided_of_alternate_graphWalk_sphere {Γ : Drawing S}
    (hSphere : IsSphere S) {γ : Set S → I → S} (hγ : EdgePar Γ γ)
    {e r : Set S} (he : e ∈ Γ.E) (hr : r ∈ Γ.R)
    (hReach : Nonempty (GraphWalk (Γ.deleteEdge e).toGraph
      (γ e (endOf false)) (γ e (endOf true)))) :
    ¬ IsTwoSided r e := by
  obtain ⟨C,hC,hCΓ,heC⟩ := exists_circuit_of_reach hγ
    (show Γ.IsSubdrawing Γ from ⟨Subset.rfl,Subset.rfl⟩) he hReach
  exact not_isTwoSided_of_circuit_edge_sphere hSphere hC hCΓ heC hr

end Flow8.DevosSeed.ST
