import Flow8.DevosSeed.STSociety
import Flow8.DevosSeed.TwoPairReducedSimple

/-! The cells of a rural division of a reduced subcubic obstruction are
small. A private cubic vertex is the centre of a star; a cell without a
private vertex contains at most one original edge. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Set GraphMinor GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM13
open Flow8.SignedGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {T : PairTerminals V 2} {hT : Function.Injective T}

abbrev CellPrivate (P : Graph V E) := P.vertexSet \ divBoundary (fourSociety G A T hT) P

/-- The local valence and minimality hypotheses used to compress a division. -/
structure ReducedTwoPair (G : SignedGraph V E) (A : Finset E) (T : PairTerminals V 2) : Prop where
  connected : (G.underlyingOn (↑A : Set E)).Connected
  bridgeless : G.BridgelessOn A
  degreeMax : ∀ v, G.subgraphDegree A v ≤ 3
  terminalDegree : ∀ i, G.subgraphDegree A (T i) = 2
  loopless : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true
  minimal : G.NoContractibleMarkedShore A T

section Division

variable {𝒜 : Set (Graph V E)} (hD : IsSocietyDivision (fourSociety G A T hT) 𝒜)

include hD in
theorem division_exists_cell_vertex (v : V) : ∃ P ∈ 𝒜, v ∈ P.vertexSet := by
  have h := congrArg Graph.vertexSet hD.sUnion_eq
  rw [vertexSet_subgraphSUnion] at h
  obtain ⟨P,hP,hv⟩ := mem_iUnion₂.mp
    (h.symm ▸ (show v ∈ (fourSociety G A T hT).G.vertexSet from Set.mem_univ _))
  exact ⟨P,hP,hv⟩

include hD in
theorem division_exists_cell_edge (e : E) (he : e ∈ A) : ∃ P ∈ 𝒜, e ∈ P.edgeSet := by
  have h := congrArg Graph.edgeSet hD.sUnion_eq
  rw [edgeSet_subgraphSUnion hD.sub_of_mem] at h
  obtain ⟨P,hP,heP⟩ := mem_iUnion₂.mp
    (h.symm ▸ (show e ∈ (fourSociety G A T hT).G.edgeSet from he))
  exact ⟨P,hP,heP⟩

include hD in
theorem private_in_not_totalBoundary
    {P : Graph V E} (hP : P ∈ 𝒜) {v : V}
    (hv : v ∈ CellPrivate (G := G) (A := A) (hT := hT) P) :
    v ∉ divTotalBoundary (fourSociety G A T hT) 𝒜 := by
  intro h
  obtain ⟨Q,hQ,hvQ⟩ := mem_iUnion₂.mp h
  by_cases heq : P = Q
  · exact hv.2 (heq.symm ▸ hvQ)
  · have hh := hD.vertex_inter_eq hP hQ heq
    exact hv.2 ((hh ▸ (show v ∈ P.vertexSet ∩ Q.vertexSet from ⟨hv.1,hvQ.1⟩)).1)

theorem edge_mem_cell_of_private_endpoint {P : Graph V E} {v : V}
    (hv : v ∈ CellPrivate (G := G) (A := A) (hT := hT) P)
    {e : E} (he : e ∈ A) (b : Bool) (hvb : G.vertex e b = v) : e ∈ P.edgeSet := by
  by_contra h
  apply hv.2
  refine ⟨hv.1,Or.inr ⟨e,⟨he,h⟩,G.vertex e (!b),?_⟩⟩
  exact G.graphMinorOn_isLink.mpr ⟨he,b,hvb,rfl⟩

include hD in
theorem cell_has_at_most_one_private (R : ReducedTwoPair G A T)
    {P : Graph V E} (hP : P ∈ 𝒜) :
    (CellPrivate (G := G) (A := A) (hT := hT) P).ncard ≤ 1 := by
  classical
  let S := fourSociety G A T hT
  let C : Finset V := (Set.toFinite (P.vertexSet \ divBoundary S P)).toFinset
  let B : Finset V := (Set.toFinite (divBoundary S P)).toFinset
  have hC : ∀ v, v ∈ C ↔ v ∈ P.vertexSet ∧ v ∉ divBoundary S P := fun v => Set.Finite.mem_toFinset _
  have hB : ∀ v, v ∈ B ↔ v ∈ divBoundary S P := fun v => Set.Finite.mem_toFinset _
  have hDisj : Disjoint C B := Finset.disjoint_left.mpr (fun {_} h₁ h₂ => ((hC _).mp h₁).2 ((hB _).mp h₂))
  have hBcard : B.card ≤ 3 := by rw [← Set.ncard_eq_toFinset_card]; exact hD.boundary_ncard_le_three hP
  have hExit : ∀ e ∈ A, ∀ b, G.vertex e b ∈ C → G.vertex e (!b) ∉ C → G.vertex e (!b) ∈ B := by
    intro e he b hv hw
    have heP := edge_mem_cell_of_private_endpoint ((hC _).mp hv) he b rfl
    obtain ⟨x,y,hxy⟩ := P.exists_isLink_of_mem_edgeSet heP
    obtain ⟨_,c,hx,hy⟩ := G.graphMinorOn_isLink.mp (hxy.mono (hD.sub_of_mem hP))
    have hV : G.vertex e (!b) ∈ P.vertexSet := by cases b <;> cases c <;> simp_all [hxy.left_mem,hxy.right_mem]
    exact (hB _).mpr (by by_contra hn; exact hw ((hC _).mpr ⟨hV,hn⟩))
  have hMark : ∀ i, T i ∉ C := by
    intro i hi
    obtain ⟨hV,hN⟩ := (hC (T i)).mp hi
    exact hN ⟨hV,Or.inl (by rw [fourSociety_bar]; exact Set.mem_range_self i)⟩
  have h := G.portal_bag_small_of_noContractibleMarkedShore (by decide : 2 ≤ 2) hDisj hBcard hExit
    R.connected R.bridgeless R.degreeMax hT R.terminalDegree hMark R.minimal
  rw [Set.ncard_eq_toFinset_card]
  exact h.1

theorem cell_endpoint_mem {P : Graph V E} (hP : P ≤ G.graphMinorOn A)
    {e : E} (he : e ∈ P.edgeSet) (b : Bool) : G.vertex e b ∈ P.vertexSet := by
  obtain ⟨x,y,hxy⟩ := P.exists_isLink_of_mem_edgeSet he
  obtain ⟨_,c,hx,hy⟩ := G.graphMinorOn_isLink.mp (hxy.mono hP)
  cases b <;> cases c <;> simp_all [hxy.left_mem,hxy.right_mem]

include hD in
/-- All portals of a cell with a private vertex are neighbours of that vertex. -/
theorem cell_private_adjacent_to_all_portals (R : ReducedTwoPair G A T)
    {P : Graph V E} (hP : P ∈ 𝒜) {v z : V}
    (hv : v ∈ CellPrivate (G := G) (A := A) (hT := hT) P)
    (hz : z ∈ divBoundary (fourSociety G A T hT) P) :
    (G.underlyingOn (↑A : Set E)).Adj v z := by
  classical
  let S := fourSociety G A T hT
  let B : Finset V := (Set.toFinite (divBoundary S P)).toFinset
  have hB : ∀ w, w ∈ B ↔ w ∈ divBoundary S P := fun w => Set.Finite.mem_toFinset _
  have hBcard : B.card ≤ 3 := by rw [← Set.ncard_eq_toFinset_card]; exact hD.boundary_ncard_le_three hP
  have hV₂ := cell_has_at_most_one_private hD R hP
  have hTerm : ∀ i, T i ≠ v := by
    intro i hi
    exact hv.2 ⟨hv.1,Or.inl (by rw [← hi,fourSociety_bar]; exact Set.mem_range_self i)⟩
  have hVC := G.cubic_of_unmarked_noContractibleMarkedShore (by decide : 2 ≤ 2)
    R.connected R.bridgeless R.degreeMax hT R.terminalDegree R.minimal v hTerm
  let J : Finset (Incidence E) := (A.product (Finset.univ : Finset Bool)).filter (fun p => G.atVertex p = v)
  have hJ : J.card = 3 := hVC
  have hPorts (a : ↥J) : G.vertex a.val.1 (!a.val.2) ∈ B := by
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp a.property
    have he : a.val.1 ∈ A := (Finset.mem_product.mp hm).1
    change G.vertex a.val.1 a.val.2 = v at ha
    have heP := edge_mem_cell_of_private_endpoint hv he a.val.2 ha
    have han : G.vertex a.val.1 (!a.val.2) ≠ v := by
      intro h
      apply R.loopless _ he
      have hSame := ha.trans h.symm
      generalize a.val.2 = b at hSame
      cases b
      · exact hSame
      · exact hSame.symm
    apply (hB _).mpr
    by_contra h
    have hP₂ := cell_endpoint_mem (hD.sub_of_mem hP) heP (!a.val.2)
    have hv₂ : G.vertex a.val.1 (!a.val.2) ∈ CellPrivate (G := G) (A := A) (hT := hT) P := ⟨hP₂,h⟩
    exact han ((Set.ncard_le_one_iff_subsingleton.mp hV₂) hv₂ hv)
  let f (a : ↥J) : ↥B := ⟨G.vertex a.val.1 (!a.val.2),hPorts a⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨e,b⟩,he⟩ ⟨⟨d,c⟩,hd⟩ hfEq
    obtain ⟨heA,hvE⟩ := Finset.mem_filter.mp he
    obtain ⟨hdA,hvD⟩ := Finset.mem_filter.mp hd
    have he' : e ∈ A := (Finset.mem_product.mp heA).1
    have hd' : d ∈ A := (Finset.mem_product.mp hdA).1
    change G.vertex e b = v at hvE
    change G.vertex d c = v at hvD
    have hEnds : G.vertex e (!b) = G.vertex d (!c) := congrArg Subtype.val hfEq
    have hEnds₀ : G.vertex d false ∈ ({G.vertex e false,G.vertex e true} : Finset V) := by
      cases b <;> cases c <;> simp_all
    have hEnds₁ : G.vertex d true ∈ ({G.vertex e false,G.vertex e true} : Finset V) := by
      cases b <;> cases c <;> simp_all
    have heq := G.edge_unique_of_noContractibleMarkedShore (by decide : 2 ≤ 2)
      R.connected R.bridgeless R.degreeMax hT R.terminalDegree R.minimal he' hd' (R.loopless e he') hEnds₀ hEnds₁
    subst d
    have hbc : b = c := by
      by_contra h
      apply R.loopless e he'
      cases b <;> cases c <;> simp_all
    subst c
    rfl
  have hFin : Fintype.card ↥J = 3 := by simpa using hJ
  have hBFin : Fintype.card ↥B ≤ Fintype.card ↥J := by simpa [hFin] using hBcard
  have hs := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,le_antisymm (Fintype.card_le_of_injective f hf) hBFin⟩
  obtain ⟨a,ha⟩ := hs.surjective ⟨z,(hB _).mpr hz⟩
  obtain ⟨heA,heV⟩ := Finset.mem_filter.mp a.property
  exact ⟨fun h => hv.2 (h.symm ▸ hz),a.val.1,(Finset.mem_product.mp heA).1,a.val.2,heV,congrArg Subtype.val ha⟩

/-- A path with only its two distinct endpoints as vertices is one edge. -/
private theorem adj_of_two_vertex_path {P : Graph V E} {x y : V} (hxy : x ≠ y)
    (hP : IsGraphPathWithEnds (G.graphMinorOn A) P x y) (hV : P.vertexSet ⊆ {x,y}) :
    (G.underlyingOn (↑A : Set E)).Adj x y := by
  obtain ⟨hSub,p,hPath,hP,_⟩ := hP
  have hNext : ∃ e, P.IsLink e x y := by
    cases p with
    | nil _ => exact (hxy rfl).elim
    | @cons x z y e hl p =>
      have hne : x ≠ z := fun h => (List.nodup_cons.mp hPath).1 (h.symm ▸ p.start_mem_support)
      have hz : z ∈ P.vertexSet := hl.right_mem
      have heq : z = y := by
        have hz' := hV hz
        rcases hz' with h | h
        · exact (hne h.symm).elim
        · exact Set.mem_singleton_iff.mp h
      exact ⟨e,heq ▸ hl⟩
  obtain ⟨e,he⟩ := hNext
  obtain ⟨heA,b,hxb,hyb⟩ := G.graphMinorOn_isLink.mp (he.mono hSub)
  exact ⟨hxy,e,heA,b,hxb,hyb⟩

include hD in
/-- If an edge joins two portals, its cell contains precisely that edge
and its endpoints, with no private vertex. -/
theorem cell_of_portal_edge_is_single (R : ReducedTwoPair G A T)
    {P : Graph V E} (hP : P ∈ 𝒜) {e : E} (he : e ∈ P.edgeSet)
    (h₀ : G.vertex e false ∈ divBoundary (fourSociety G A T hT) P)
    (h₁ : G.vertex e true ∈ divBoundary (fourSociety G A T hT) P) :
    P.vertexSet = {G.vertex e false,G.vertex e true} ∧ P.edgeSet = {e} := by
  classical
  let S := fourSociety G A T hT
  let x := G.vertex e false
  let y := G.vertex e true
  have heA : e ∈ A := (hD.sub_of_mem hP).edgeSet_mono he
  have hxy := R.loopless e heA
  have hEdge : (G.underlyingOn (↑A : Set E)).Adj x y := ⟨hxy,e,heA,false,rfl,rfl⟩
  have hPortal : P.vertexSet = divBoundary S P := by
    apply Set.Subset.antisymm _ (fun _ h => h.1)
    intro z hz
    by_contra hn
    have hv : z ∈ CellPrivate (G := G) (A := A) (hT := hT) P := ⟨hz,hn⟩
    have hzx := cell_private_adjacent_to_all_portals hD R hP hv h₀
    have hzy := cell_private_adjacent_to_all_portals hD R hP hv h₁
    exact G.triangle_free_of_noContractibleMarkedShore (by decide : 2 ≤ 2)
      R.connected R.bridgeless R.degreeMax hT R.terminalDegree R.minimal hEdge hzy.symm hzx
  have hVP : P.vertexSet = {x,y} := by
    apply Set.Subset.antisymm _ (by
      intro z hz
      rcases hz with h | h
      · exact h.symm ▸ h₀.1
      · exact (Set.mem_singleton_iff.mp h).symm ▸ h₁.1)
    intro z hz
    by_contra hNZ
    have hzx : z ≠ x := fun h => hNZ (Or.inl h)
    have hzy : z ≠ y := fun h => hNZ (Or.inr h)
    have hzB : z ∈ divBoundary S P := hPortal ▸ hz
    have hAdj (u : V) (hu : u ∈ divBoundary S P) (hne : u ≠ z) :
        (G.underlyingOn (↑A : Set E)).Adj u z := by
      obtain ⟨Q,hQ,hIn⟩ := hD.internal_path hP u hu z hzB
      have hV : Q.vertexSet ⊆ {u,z} := by
        intro a ha
        exact hIn ⟨ha,hPortal ▸ hQ.le.vertexSet_mono ha⟩
      exact adj_of_two_vertex_path hne (hQ.mono (hD.sub_of_mem hP)) hV
    exact G.triangle_free_of_noContractibleMarkedShore (by decide : 2 ≤ 2)
      R.connected R.bridgeless R.degreeMax hT R.terminalDegree R.minimal hEdge (hAdj y h₁ hzy.symm) (hAdj x h₀ hzx.symm).symm
  refine ⟨hVP,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr he)⟩
  intro d hd
  have hdA : d ∈ A := (hD.sub_of_mem hP).edgeSet_mono hd
  have h₀' := hVP ▸ cell_endpoint_mem (hD.sub_of_mem hP) hd false
  have h₁' := hVP ▸ cell_endpoint_mem (hD.sub_of_mem hP) hd true
  have h₀'' : G.vertex d false ∈ ({x,y} : Finset V) := by simpa using h₀'
  have h₁'' : G.vertex d true ∈ ({x,y} : Finset V) := by simpa using h₁'
  exact Set.mem_singleton_iff.mpr (G.edge_unique_of_noContractibleMarkedShore (by decide : 2 ≤ 2)
    R.connected R.bridgeless R.degreeMax hT R.terminalDegree R.minimal heA hdA hxy h₀'' h₁'')

end Division
end Flow8.DevosSeed.LinkageObstruction
