import Flow8.DevosSeed.STDivisionStructure
import Flow8.DevosSeed.STSubdivisionDrawing

/-! Draw a reduced two-pair obstruction in its rural disc. Each cell
with a private vertex is used directly as a star. Each two-portal
edge-only cell is suppressed along its two-edge drawing path. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Set Topology GraphMinor GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM13
open Flow8.SignedGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {A : Finset E} {T : PairTerminals V 2} {hT : Function.Injective T}
variable {𝒜 : Set (Graph V E)} (hD : IsSocietyDivision (fourSociety G A T hT) 𝒜)

local notation "S" => fourSociety G A T hT
local notation "Bip" => divisionBipartiteGraph S 𝒜
local notation "Portals" => divTotalBoundary S 𝒜

private noncomputable def vertexCell (v : V) : Graph V E :=
  (division_exists_cell_vertex hD v).choose

private theorem vertexCell_spec (v : V) : vertexCell hD v ∈ 𝒜 ∧ v ∈ (vertexCell hD v).vertexSet :=
  (division_exists_cell_vertex hD v).choose_spec

private noncomputable def edgeCell (e : ↥A) : Graph V E :=
  (division_exists_cell_edge hD e.val e.property).choose

private theorem edgeCell_spec (e : ↥A) : edgeCell hD e ∈ 𝒜 ∧ e.val ∈ (edgeCell hD e).edgeSet :=
  (division_exists_cell_edge hD e.val e.property).choose_spec

private theorem edgeCell_endpoint (e : ↥A) (b : Bool) : G.vertex e.val b ∈ (edgeCell hD e).vertexSet :=
  cell_endpoint_mem (hD.sub_of_mem (edgeCell_spec hD e).1) (edgeCell_spec hD e).2 b

private noncomputable def centre (v : V) : Graph V E ⊕ V := by
  classical
  exact if v ∈ Portals then .inr v else .inl (vertexCell hD v)

private theorem centre_of_portal {v : V} {P : Graph V E} (hP : P ∈ 𝒜)
    (hv : v ∈ divBoundary S P) : centre hD v = Sum.inr v := by
  classical
  have hv' : v ∈ Portals := mem_iUnion₂.mpr ⟨P,hP,hv⟩
  simp [centre,hv']

private theorem centre_of_private {v : V} {P : Graph V E} (hP : P ∈ 𝒜)
    (hv : v ∈ CellPrivate (G := G) (A := A) (hT := hT) P) : centre hD v = Sum.inl P := by
  classical
  have hVo := private_in_not_totalBoundary hD hP hv
  simp only [centre,hVo,ite_false,Sum.inl.injEq]
  by_contra hDiff
  have hC := vertexCell_spec hD v
  have hInt := hD.vertex_inter_eq hC.1 hP hDiff
  exact hv.2 ((hInt ▸ (show v ∈ (vertexCell hD v).vertexSet ∩ P.vertexSet from ⟨hC.2,hv.1⟩)).2)

private theorem centre_inj (R : ReducedTwoPair G A T) : Function.Injective (centre hD) := by
  classical
  intro v w heq
  by_cases hv : v ∈ Portals <;> by_cases hw : w ∈ Portals <;> simp only [centre,hv,hw,ite_true,ite_false,
    Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at heq
  · exact heq
  · obtain ⟨hP,hPv⟩ := vertexCell_spec hD v
    have hPw : w ∈ (vertexCell hD v).vertexSet := heq.symm ▸ (vertexCell_spec hD w).2
    have hs := Set.ncard_le_one_iff_subsingleton.mp (cell_has_at_most_one_private hD R hP)
    exact hs ⟨hPv,fun h => hv (mem_iUnion₂.mpr ⟨_,hP,h⟩)⟩
      ⟨hPw,fun h => hw (mem_iUnion₂.mpr ⟨_,hP,h⟩)⟩

private theorem centre_mem (v : V) : centre hD v ∈ (Bip).vertexSet := by
  classical
  by_cases hv : v ∈ Portals
  · simp only [centre,hv,ite_true]
    exact Or.inr ⟨v,Or.inl hv,rfl⟩
  · simp only [centre,hv,ite_false]
    exact Or.inl ⟨_,(vertexCell_spec hD v).1,rfl⟩

private theorem middle_not_centre {P : Graph V E} (hP : P ∈ 𝒜) (hAll : P.vertexSet ⊆ divBoundary S P) :
    Sum.inl P ∉ Set.range (centre hD) := by
  rintro ⟨v,hv⟩
  classical
  by_cases hV : v ∈ Portals <;> simp only [centre,hV,ite_true,ite_false,reduceCtorEq,Sum.inl.injEq] at hv
  have hMem : v ∈ P.vertexSet := hv ▸ (vertexCell_spec hD v).2
  exact hV (mem_iUnion₂.mpr ⟨P,hP,hAll hMem⟩)

private theorem branch_link {P : Graph V E} (hP : P ∈ 𝒜) {v : V} (hv : v ∈ divBoundary S P) :
    (Bip).IsLink (P,v) (Sum.inl P) (Sum.inr v) := ⟨hP,hv,Or.inl ⟨rfl,rfl⟩⟩

private structure RuralEdgeRoute (c : V → Graph V E ⊕ V) (C : Graph V E) (e : E) where
  path : Graph (Graph V E ⊕ V) (Graph V E × V)
  good : IsGraphPathWithEnds Bip path (c (G.vertex e false)) (c (G.vertex e true))
  centreEnds : path.vertexSet ∩ Set.range c = {c (G.vertex e false),c (G.vertex e true)}
  branch : ∀ r ∈ path.edgeSet, r.1 = C ∧ r.2 ∈ ({G.vertex e false,G.vertex e true} : Set V)
  middle : ∀ z ∈ path.vertexSet, z ∉ Set.range c → z = Sum.inl C ∧ C.edgeSet = {e}

private theorem exists_edge_route (R : ReducedTwoPair G A T) (e : ↥A) :
    Nonempty (RuralEdgeRoute (G := G) (A := A) (hT := hT) (𝒜 := 𝒜) (centre hD) (edgeCell hD e) e.val) := by
  classical
  let C := edgeCell hD e
  let x := G.vertex e.val false
  let y := G.vertex e.val true
  have hx := edgeCell_endpoint hD e false
  have hy := edgeCell_endpoint hD e true
  have hC := (edgeCell_spec hD e).1
  have hE := (edgeCell_spec hD e).2
  have hxy : x ≠ y := R.loopless e.val e.property
  by_cases hxB : x ∈ divBoundary S C <;> by_cases hyB : y ∈ divBoundary S C
  · have hX : centre hD x = Sum.inr x := centre_of_portal hD hC hxB
    have hY : centre hD y = Sum.inr y := centre_of_portal hD hC hyB
    have hSingle := cell_of_portal_edge_is_single hD R hC hE hxB hyB
    have hAll : C.vertexSet ⊆ divBoundary S C := by
      intro v hv
      rw [hSingle.1] at hv
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact hxB
      · exact hyB
    have hMid := middle_not_centre hD hC hAll
    let l₀ := (branch_link (𝒜 := 𝒜) hC hxB).symm
    let l₁ := branch_link (𝒜 := 𝒜) hC hyB
    let W : GraphWalk Bip (Sum.inr x) (Sum.inr y) :=
      .cons l₀ (.cons l₁ (.nil l₁.right_mem))
    have hs : W.IsSimple := by simp [W,GraphWalk.IsSimple,GraphWalk.support,hxy]
    refine ⟨⟨walkSubgraph W,?_,?_,?_,?_⟩⟩
    · change IsGraphPathWithEnds Bip _ (centre hD x) (centre hD y)
      rw [hX,hY]
      exact isGraphPathWithEnds_walkSubgraph hs
    · change (walkSubgraph W).vertexSet ∩ Set.range (centre hD) = {centre hD x,centre hD y}
      rw [vertexSet_walkSubgraph,hX,hY]
      ext z
      have hx' : Sum.inr x ∈ Set.range (centre hD) := ⟨x,hX⟩
      have hy' : Sum.inr y ∈ Set.range (centre hD) := ⟨y,hY⟩
      simp only [W,GraphWalk.support,Set.mem_inter_iff,Set.mem_ofPred_eq,List.mem_cons,
        List.not_mem_nil,or_false,Set.mem_insert_iff,Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz | hz | hz,hCen⟩
        · exact Or.inl hz
        · exact (hMid (hz ▸ hCen)).elim
        · exact Or.inr hz
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl,hx'⟩
        · exact ⟨Or.inr (Or.inr rfl),hy'⟩
    · intro r hr
      rw [edgeSet_walkSubgraph] at hr
      simp only [W,GraphWalk.edges,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> simp [x,y]
    · intro z hz hn
      rw [vertexSet_walkSubgraph] at hz
      simp only [W,GraphWalk.support,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact (hn ⟨x,hX⟩).elim
      · exact ⟨rfl,hSingle.2⟩
      · exact (hn ⟨y,hY⟩).elim
  · have hX : centre hD x = Sum.inr x := centre_of_portal hD hC hxB
    have hY : centre hD y = Sum.inl C := centre_of_private hD hC ⟨hy,hyB⟩
    let l := (branch_link (𝒜 := 𝒜) hC hxB).symm
    let W : GraphWalk Bip (Sum.inr x) (Sum.inl C) := .cons l (.nil l.right_mem)
    have hs : W.IsSimple := by simp [W,GraphWalk.IsSimple,GraphWalk.support]
    refine ⟨⟨walkSubgraph W,?_,?_,?_,?_⟩⟩
    · change IsGraphPathWithEnds Bip _ (centre hD x) (centre hD y)
      rw [hX,hY]
      exact isGraphPathWithEnds_walkSubgraph hs
    · change (walkSubgraph W).vertexSet ∩ Set.range (centre hD) = {centre hD x,centre hD y}
      rw [vertexSet_walkSubgraph,hX,hY]
      ext z
      have hx' : Sum.inr x ∈ Set.range (centre hD) := ⟨x,hX⟩
      have hy' : Sum.inl C ∈ Set.range (centre hD) := ⟨y,hY⟩
      simp only [W,GraphWalk.support,Set.mem_inter_iff,Set.mem_ofPred_eq,List.mem_cons,
        List.not_mem_nil,or_false,Set.mem_insert_iff,Set.mem_singleton_iff]
      exact ⟨And.left,by rintro (rfl | rfl); exact ⟨Or.inl rfl,hx'⟩; exact ⟨Or.inr rfl,hy'⟩⟩
    · intro r hr
      rw [edgeSet_walkSubgraph] at hr
      have hr' : r = (C,x) := by simpa [W,GraphWalk.edges] using hr
      subst r
      simp [C,x]
    · intro z hz hn
      rw [vertexSet_walkSubgraph] at hz
      simp only [W,GraphWalk.support,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact (hn ⟨x,hX⟩).elim
      · exact (hn ⟨y,hY⟩).elim
  · have hX : centre hD x = Sum.inl C := centre_of_private hD hC ⟨hx,hxB⟩
    have hY : centre hD y = Sum.inr y := centre_of_portal hD hC hyB
    let l := branch_link (𝒜 := 𝒜) hC hyB
    let W : GraphWalk Bip (Sum.inl C) (Sum.inr y) := .cons l (.nil l.right_mem)
    have hs : W.IsSimple := by simp [W,GraphWalk.IsSimple,GraphWalk.support]
    refine ⟨⟨walkSubgraph W,?_,?_,?_,?_⟩⟩
    · change IsGraphPathWithEnds Bip _ (centre hD x) (centre hD y)
      rw [hX,hY]
      exact isGraphPathWithEnds_walkSubgraph hs
    · change (walkSubgraph W).vertexSet ∩ Set.range (centre hD) = {centre hD x,centre hD y}
      rw [vertexSet_walkSubgraph,hX,hY]
      ext z
      have hx' : Sum.inl C ∈ Set.range (centre hD) := ⟨x,hX⟩
      have hy' : Sum.inr y ∈ Set.range (centre hD) := ⟨y,hY⟩
      simp only [W,GraphWalk.support,Set.mem_inter_iff,Set.mem_ofPred_eq,List.mem_cons,
        List.not_mem_nil,or_false,Set.mem_insert_iff,Set.mem_singleton_iff]
      exact ⟨And.left,by rintro (rfl | rfl); exact ⟨Or.inl rfl,hx'⟩; exact ⟨Or.inr rfl,hy'⟩⟩
    · intro r hr
      rw [edgeSet_walkSubgraph] at hr
      have hr' : r = (C,y) := by simpa [W,GraphWalk.edges] using hr
      subst r
      simp [C,y]
    · intro z hz hn
      rw [vertexSet_walkSubgraph] at hz
      simp only [W,GraphWalk.support,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · exact (hn ⟨x,hX⟩).elim
      · exact (hn ⟨y,hY⟩).elim
  · have hs := Set.ncard_le_one_iff_subsingleton.mp (cell_has_at_most_one_private hD R hC)
    exact (hxy (hs ⟨hx,hxB⟩ ⟨hy,hyB⟩)).elim

include hD in
private theorem cell_edge_unique_at_shared_portal (R : ReducedTwoPair G A T)
    {C : Graph V E} (hC : C ∈ 𝒜) {e d : E} (he : e ∈ C.edgeSet) (hd : d ∈ C.edgeSet)
    {v : V} (hv : v ∈ divBoundary S C)
    (b c : Bool) (heV : G.vertex e b = v) (hdV : G.vertex d c = v) : e = d := by
  have hSub := hD.sub_of_mem hC
  have heA : e ∈ A := hSub.edgeSet_mono he
  have hdA : d ∈ A := hSub.edgeSet_mono hd
  by_cases heB : G.vertex e (!b) ∈ divBoundary S C
  · have h₀ : G.vertex e false ∈ divBoundary S C := by cases b <;> simp_all
    have h₁ : G.vertex e true ∈ divBoundary S C := by cases b <;> simp_all
    exact (Set.mem_singleton_iff.mp ((cell_of_portal_edge_is_single hD R hC he h₀ h₁).2 ▸ hd)).symm
  by_cases hdB : G.vertex d (!c) ∈ divBoundary S C
  · have h₀ : G.vertex d false ∈ divBoundary S C := by cases c <;> simp_all
    have h₁ : G.vertex d true ∈ divBoundary S C := by cases c <;> simp_all
    exact Set.mem_singleton_iff.mp ((cell_of_portal_edge_is_single hD R hC hd h₀ h₁).2 ▸ he)
  have hFew := Set.ncard_le_one_iff_subsingleton.mp (cell_has_at_most_one_private hD R hC)
  have h₁ : G.vertex e (!b) = G.vertex d (!c) :=
    hFew ⟨cell_endpoint_mem hSub he (!b),heB⟩ ⟨cell_endpoint_mem hSub hd (!c),hdB⟩
  have hEnds₀ : G.vertex d false ∈ ({G.vertex e false,G.vertex e true} : Finset V) := by
    cases b <;> cases c <;> simp_all
  have hEnds₁ : G.vertex d true ∈ ({G.vertex e false,G.vertex e true} : Finset V) := by
    cases b <;> cases c <;> simp_all
  exact (G.edge_unique_of_noContractibleMarkedShore (by decide : 2 ≤ 2)
    R.connected R.bridgeless R.degreeMax hT R.terminalDegree R.minimal heA hdA (R.loopless e heA) hEnds₀ hEnds₁).symm

private theorem edge_routes_disjoint (R : ReducedTwoPair G A T) (e d : ↥A) (hne : e ≠ d)
    (U : RuralEdgeRoute (G := G) (A := A) (hT := hT) (𝒜 := 𝒜) (centre hD) (edgeCell hD e) e.val)
    (W : RuralEdgeRoute (G := G) (A := A) (hT := hT) (𝒜 := 𝒜) (centre hD) (edgeCell hD d) d.val) :
    Disjoint U.path.edgeSet W.path.edgeSet ∧ U.path.vertexSet ∩ W.path.vertexSet ⊆ Set.range (centre hD) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro r hrU hrW
    have hrE := U.good.le.edgeSet_mono hrU
    have hrB : r.2 ∈ divBoundary S r.1 := hrE.2
    obtain ⟨heC,heV⟩ := U.branch r hrU
    obtain ⟨hdC,hdV⟩ := W.branch r hrW
    have he : e.val ∈ r.1.edgeSet := heC.symm ▸ (edgeCell_spec hD e).2
    have hd : d.val ∈ r.1.edgeSet := hdC.symm ▸ (edgeCell_spec hD d).2
    have hC : r.1 ∈ 𝒜 := heC.symm ▸ (edgeCell_spec hD e).1
    have hBit {f : E} (h : r.2 ∈ ({G.vertex f false,G.vertex f true} : Set V)) :
        ∃ b : Bool, G.vertex f b = r.2 := by
      rcases h with h | h
      · exact ⟨false,h.symm⟩
      · exact ⟨true,(Set.mem_singleton_iff.mp h).symm⟩
    obtain ⟨b,hb⟩ := hBit heV
    obtain ⟨c,hc⟩ := hBit hdV
    exact hne (Subtype.ext (cell_edge_unique_at_shared_portal hD R hC he hd hrB b c hb hc))
  · rintro z ⟨hzU,hzW⟩
    by_contra hNot
    obtain ⟨hz₀,heC⟩ := U.middle z hzU hNot
    obtain ⟨hz₁,hdC⟩ := W.middle z hzW hNot
    have hC : edgeCell hD e = edgeCell hD d := Sum.inl.inj (hz₀.symm.trans hz₁)
    have hSame : ({e.val} : Set E) = {d.val} := heC.symm.trans (hC ▸ hdC)
    exact hne (Subtype.ext (Set.singleton_eq_singleton_iff.mp hSame))

/-- A reduced weak two-link obstruction has a drawing inside a closed
disc, with all four marked vertices on the boundary. -/
theorem exists_disc_drawing_of_reduced_obstruction (G : SignedGraph V E)
    {A : Finset E} {T : PairTerminals V 2} (hT : Function.Injective T)
    (R : ReducedTwoPair G A T) (hNo : ¬ HasWeakTwoLinks G A T) :
    ∃ (Δ : GraphDrawing (G.graphMinorOn A) EuclideanPlane) (D : Set EuclideanPlane),
      IsClosedDisc D ∧ Δ.drawing.U ⊆ D ∧ ∀ i, graphDrawingVertexSet Δ (T i) ⊆ subBd D := by
  classical
  let S₀ := fourSociety G A T hT
  obtain ⟨𝒜,hRural⟩ := fourSociety_exists_ruralDivision G hT hNo
  let hD := hRural.isDivision
  obtain ⟨hV,hE,hBar,hRural'⟩ := hRural.isRuralBipartite
  let B : Society (Graph V E ⊕ V) (Graph V E × V) :=
    ⟨divisionBipartiteGraph S₀ 𝒜,liftCyclicPermInr S₀.Ω,hV,hE,hBar⟩
  obtain ⟨Γ,D,φ,hDisc,_,hU,_,hBarPts,_⟩ := exists_clean_disc_drawing_of_isRuralSociety B hRural'
  let r (e : ↥A) := Classical.choice (exists_edge_route hD R e)
  let c := centre hD
  have hC : Set.MapsTo c (G.graphMinorOn A).vertexSet B.G.vertexSet := fun v _ => centre_mem hD v
  obtain ⟨Δ,hSub,hPts⟩ := planeDrawing_of_subdivision (G := G.graphMinorOn A) Γ S₀.finite_V S₀.finite_E
    (G.graphMinorOn_noLoop R.loopless) c (centre_inj hD R).injOn hC (fun e => (r e).path) (by
      intro e u v h
      obtain ⟨_,b,hu,hv⟩ := G.graphMinorOn_isLink.mp h
      cases b
      · rw [← hu,← hv]
        refine ⟨(r e).good,?_⟩
        rw [G.graphMinorOn_vertexSet,Set.image_univ]
        exact (r e).centreEnds
      · rw [← hu,← hv]
        refine ⟨(r e).good.symm,?_⟩
        rw [G.graphMinorOn_vertexSet,Set.image_univ]
        exact (r e).centreEnds.trans (Set.pair_comm _ _)) (by
      intro e f hne
      simpa only [G.graphMinorOn_vertexSet,Set.image_univ] using edge_routes_disjoint hD R e f hne (r e) (r f))
  refine ⟨Δ,D,hDisc,hSub.trans hU,?_⟩
  intro i x hx
  obtain ⟨C,hC',hi⟩ := division_exists_cell_vertex hD (T i)
  have hTi : T i ∈ S₀.Ω.bar := by rw [fourSociety_bar]; exact Set.mem_range_self i
  have hc : c (T i) = Sum.inr (T i) := centre_of_portal hD hC' ⟨hi,Or.inl hTi⟩
  have hB : c (T i) ∈ B.Ω.bar := by
    rw [hc]
    exact ⟨T i,hTi,rfl⟩
  obtain ⟨hv,rfl⟩ := hx
  rw [hPts ⟨T i,hv⟩]
  exact (hBarPts _ (centre_mem hD (T i))).mpr hB ⟨centre_mem hD (T i),rfl⟩

end Flow8.DevosSeed.LinkageObstruction
