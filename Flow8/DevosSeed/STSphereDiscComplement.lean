import Flow8.DevosSeed.STSphereRegions

/-! A closed disc in a sphere has one complementary open disc. If a
drawing face has a simple closed frontier, its complement is a closed
disc containing the drawing. -/

namespace Flow8.DevosSeed.ST

open GraphMinor GraphMinor.Surface GraphMinor.GM11 Set Topology

variable {S : Type*} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
private theorem side_subset_open_of_nonempty_inter {O F A : Set S}
    (hO : IsOpen O) (hFront : closure O \ O = F)
    (hA : IsPreconnected A) (hAF : Disjoint A F) (hmeet : (A ∩ O).Nonempty) :
    A ⊆ O := by
  have hC : A ⊆ O ∪ (closure O)ᶜ := by
    intro x hx
    by_cases hxO : x ∈ O
    · exact Or.inl hxO
    · exact Or.inr (fun hxC => disjoint_left.mp hAF hx (hFront ▸ ⟨hxC,hxO⟩))
  exact hA.subset_left_of_subset_union hO isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun _ hx hn => hn (subset_closure hx)) hC
    hmeet

/-- Each nonempty connected open set whose frontier is the Jordan curve
is one of the two entire complementary sides. -/
theorem open_eq_one_sphere_side {O F D₁ D₂ : Set S}
    (hO : IsOpen O) (hOn : O.Nonempty) (hOc : IsPreconnected O)
    (hFront : frontier O = F) (h₁ : IsPreconnected (D₁ \ F))
    (h₂ : IsPreconnected (D₂ \ F))
    (hComp : componentsIn (univ \ F) = {D₁ \ F,D₂ \ F}) :
    O = D₁ \ F ∨ O = D₂ \ F := by
  have hFr : closure O \ O = F := by simpa [frontier,hO.interior_eq] using hFront
  have hDis : Disjoint O F := disjoint_left.mpr fun x hx hxf => (hFr.symm ▸ hxf).2 hx
  rcases subset_one_sphere_side hOc hOn hDis hComp with h | h
  · refine Or.inl (h.antisymm (side_subset_open_of_nonempty_inter hO hFr h₁ ?_ ?_))
    · exact disjoint_left.mpr fun _ hx hz => hx.2 hz
    · obtain ⟨x,hx⟩ := hOn
      exact ⟨x,h hx,hx⟩
  · refine Or.inr (h.antisymm (side_subset_open_of_nonempty_inter hO hFr h₂ ?_ ?_))
    · exact disjoint_left.mpr fun _ hx hz => hx.2 hz
    · obtain ⟨x,hx⟩ := hOn
      exact ⟨x,h hx,hx⟩

/-- The complement of a spherical closed disc is preconnected, and the
disc boundary lies in the closure of its complement. -/
theorem sphere_closedDisc_exterior (hSphere : IsSphere S)
    {D : Set S} (hD : IsClosedDisc D) :
    IsPreconnected Dᶜ ∧ discBd D ⊆ closure Dᶜ := by
  let F := discBd D
  obtain ⟨hS,_⟩ := GM11.IsSphere.isClosedSurface hSphere
  obtain ⟨D₁,D₂,_,hD₁,hD₂,hb₁,hb₂,hUnion,hInter,hComp,_⟩ :=
    sphere_disc S hSphere F hD.isOArc_discBd
  have hpre₁ : IsPreconnected (D₁ \ F) := by
    rw [← hb₁]
    exact hD₁.isPreconnected_discInt
  have hpre₂ : IsPreconnected (D₂ \ F) := by
    rw [← hb₂]
    exact hD₂.isPreconnected_discInt
  have hO : IsOpen (discInt D) := hD.isOpen_discInt fun x => (hS.2.2 x).isManifoldPoint
  have hCl : closure (discInt D) = D :=
    (closure_minimal (discInt_subset D) hD.isClosed).antisymm hD.subset_closure_discInt
  have hFr : frontier (discInt D) = F := by
    rw [frontier,hCl,hO.interior_eq,discInt]
    ext x
    have hsub (hx : x ∈ F) : x ∈ D := Surface.discBd_subset D hx
    change (x ∈ D ∧ ¬ (x ∈ D ∧ x ∉ F)) ↔ x ∈ F
    tauto
  have hD₁Close : closure (D₁ \ F) = D₁ := by
    rw [← hb₁]
    exact (closure_minimal (discInt_subset D₁) hD₁.isClosed).antisymm hD₁.subset_closure_discInt
  have hD₂Close : closure (D₂ \ F) = D₂ := by
    rw [← hb₂]
    exact (closure_minimal (discInt_subset D₂) hD₂.isClosed).antisymm hD₂.subset_closure_discInt
  have hDiff₁ : D₁ᶜ = D₂ \ F := by
    ext x
    constructor
    · intro hx
      have hU : x ∈ D₁ ∪ D₂ := hUnion ▸ mem_univ _
      exact ⟨hU.resolve_left hx,fun h => hx (hInter.symm ▸ h).1⟩
    · exact fun hx hx₁ => hx.2 (hInter ▸ ⟨hx₁,hx.1⟩)
  have hDiff₂ : D₂ᶜ = D₁ \ F := by
    ext x
    constructor
    · intro hx
      have hU : x ∈ D₁ ∪ D₂ := hUnion ▸ mem_univ _
      exact ⟨hU.resolve_right hx,fun h => hx (hInter.symm ▸ h).2⟩
    · exact fun hx hx₂ => hx.2 (hInter ▸ ⟨hx.1,hx₂⟩)
  have hDne : (discInt D).Nonempty := by
    by_contra! h
    rw [h,closure_empty] at hCl
    exact hD.isPathConnected.nonempty.ne_empty hCl.symm
  rcases open_eq_one_sphere_side hO hDne hD.isPreconnected_discInt
      hFr hpre₁ hpre₂ hComp with h | h
  · have hEq : D = D₁ := hCl.symm.trans ((congrArg closure h).trans hD₁Close)
    rw [hEq,hDiff₁,hD₂Close]
    exact ⟨hpre₂,fun _ hx => Surface.discBd_subset D₂ (hb₂.symm ▸ (hb₁ ▸ hx))⟩
  · have hEq : D = D₂ := hCl.symm.trans ((congrArg closure h).trans hD₂Close)
    rw [hEq,hDiff₂,hD₁Close]
    exact ⟨hpre₁,fun _ hx => Surface.discBd_subset D₁ (hb₁.symm ▸ (hb₂ ▸ hx))⟩

/-- A spherical face with an O-arc frontier has a closed-disc complement. -/
theorem sphere_region_closedDisc_complement {Γ : Drawing S} {r : Set S}
    (hSphere : IsSphere S) (hr : r ∈ Γ.R) (hF : IsOArc (frontier r)) :
    IsClosedDisc rᶜ ∧ discBd rᶜ = frontier r ∧ Γ.U ⊆ rᶜ := by
  obtain ⟨hS,_⟩ := GM11.IsSphere.isClosedSurface hSphere
  let _ : LocallyConnectedSpace S := GM11.IsClosedSurface.locallyConnectedSpace hS
  let F := frontier r
  obtain ⟨D₁,D₂,_,hD₁,hD₂,hb₁,hb₂,hUnion,hInter,hComp,_⟩ :=
    sphere_disc S hSphere F hF
  have hpre₁ : IsPreconnected (D₁ \ F) := by
    rw [← hb₁]
    exact hD₁.isPreconnected_discInt
  have hpre₂ : IsPreconnected (D₂ \ F) := by
    rw [← hb₂]
    exact hD₂.isPreconnected_discInt
  have hEq (A B : Set S) (hc : A ∪ B = univ) (hi : A ∩ B = F) (h : r = A \ F) :
      rᶜ = B := by
    rw [h]
    ext x
    constructor
    · intro hx
      by_contra hb
      have hU : x ∈ A ∪ B := hc ▸ mem_univ _
      have ha := hU.resolve_right hb
      exact hx ⟨ha,fun hf => hb (hi.symm ▸ hf).2⟩
    · exact fun hx hxn => hxn.2 (hi ▸ ⟨hxn.1,hx⟩)
  refine ⟨?_,?_,fun _ hΓ hrx => region_subset hr hrx hΓ⟩ <;>
    rcases open_eq_one_sphere_side (region_isOpen hr) (region_nonempty hr)
      (region_isPreconnected hr) (show frontier r = F from rfl) hpre₁ hpre₂ hComp with h | h
  · rw [hEq D₁ D₂ hUnion hInter h]
    exact hD₂
  · rw [hEq D₂ D₁ ((union_comm _ _).trans hUnion) ((inter_comm _ _).trans hInter) h]
    exact hD₁
  · rw [hEq D₁ D₂ hUnion hInter h]
    exact hb₂
  · rw [hEq D₂ D₁ ((union_comm _ _).trans hUnion) ((inter_comm _ _).trans hInter) h]
    exact hb₁

end Flow8.DevosSeed.ST
