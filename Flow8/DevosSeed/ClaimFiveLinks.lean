import Flow8.DevosSeed.ClaimFiveEven
import Flow8.DevosSeed.WateringClaimOneConnectivity
import Flow8.DevosSeed.WateringClaimOneDegrees

/-! The connecting paths needed in Claim 5. For a cubic vertex of either
unbalanced circuit, the extra edge must start a path to the other circuit.
A path returning to its own circuit would instead be a forbidden ear. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- For a concrete path with endpoints outside the other circuit, a common
generic packaging of the two vertex and edge support conditions. -/
structure CircuitLink (A C D : Finset E) (X Y : Finset V) (x y : V) where
  walk : G.ActualWalk x y
  vertices_nodup : walk.vertices.Nodup
  edges_nodup : walk.edges.Nodup
  edges_mem : ∀ e ∈ walk.edges, e ∈ A ∧ e ∉ C ∧ e ∉ D
  meet_left : ∀ v ∈ walk.vertices, v ∈ X → v = x
  meet_right : ∀ v ∈ walk.vertices, v ∈ Y → v = y

/-- Starting with an extra edge at a vertex of a circuit, stop at the
first subsequent hit of either of two disjoint circuits. -/
theorem exists_first_link_path_from_cubic
    {A C D : Finset E} {X Y : Finset V} {x : V}
    (hCA : C ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hXY : Disjoint X Y) (hx : x ∈ X) (hx3 : G.subgraphDegree A x = 3)
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hLoopless : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hBridge : G.BridgelessOn A) :
    ∃ (y : V) (p : G.ActualWalk x y), y ∈ X ∪ Y ∧ x ≠ y ∧
      p.vertices.Nodup ∧ p.edges.Nodup ∧
      (∀ e ∈ p.edges, e ∈ A ∧ e ∉ C ∧ e ∉ D) ∧
      (∀ v ∈ p.vertices, v ∈ X ∪ Y → v = x ∨ v = y) := by
  classical
  obtain ⟨f,hf,hfC,b,hfb⟩ := G.extra_edge_at_circuit_vertex hCA (hC.degree x hx) hx3
  let z := G.vertex f (!b)
  have hzx : z ≠ x := by
    intro h
    apply hLoopless f hf
    cases b with
    | false => exact hfb.trans h.symm
    | true => exact h.trans hfb.symm
  have hfD : f ∉ D := by
    intro h
    have hIn := (G.mem_edgesInside.mp (hD.inside h)).2
    apply Finset.disjoint_left.mp hXY hx
    cases b with
    | false => exact hfb ▸ hIn.1
    | true => exact hfb ▸ hIn.2
  by_cases hz : z ∈ X ∪ Y
  · let p : G.ActualWalk x z := (Remaining.Data.Walk.cons f b (.nil _)).cast hfb rfl
    refine ⟨z,p,hz,hzx.symm,?_,?_,?_,?_⟩
    · simpa [p,Remaining.Data.Walk.vertices,hfb] using hzx.symm
    · simp [p,Remaining.Data.Walk.edges]
    · intro e he
      have he' : e = f := by simpa [p,Remaining.Data.Walk.edges] using he
      exact he'.symm ▸ ⟨hf,hfC,hfD⟩
    · intro v hv _
      simpa [p,Remaining.Data.Walk.vertices,hfb] using hv
  · have hReach : (G.underlyingOn (↑(A.erase f) : Set E)).Reachable z (G.vertex f b) := by
      cases b
      · exact (hBridge f hf).symm
      · exact hBridge f hf
    obtain ⟨w,hwV,hwE,hw⟩ := G.exists_actual_path_of_reachable (A.erase f) hReach
    have hx' : G.vertex f b ∈ X ∪ Y := hfb ▸ Finset.mem_union_left Y hx
    obtain ⟨y,q,hy,hqV,hqE,hq,z',hz',i,hi,hi'⟩ := w.exists_first_hit (X ∪ Y) hz hx'
    have hqA : ∀ e ∈ q.edges, e ∈ A.erase f := fun e he => hw e (hqE.subset he)
    have hSkip (K : Finset E) (U : Finset V) (hK : G.CircuitOn K U) (hU : U ⊆ X ∪ Y) :
        ∀ e ∈ q.edges, e ∉ K := by
      intro e he hE
      have hEnds := (G.mem_edgesInside.mp (hK.inside hE)).2
      have h₀ := hq _ (q.end_mem_vertices_of_edge he false) (hU hEnds.1)
      have h₁ := hq _ (q.end_mem_vertices_of_edge he true) (hU hEnds.2)
      exact hLoopless e (Finset.mem_of_mem_erase (hqA e he)) (h₀.trans h₁.symm)
    have hz'C : z' ∉ C := hSkip C X hC (fun _ ha => Finset.mem_union_left Y ha) z' hz'
    have hyx : y ≠ x := by
      intro hyx
      have hEq := G.other_incidence_unique hCA (hC.degree x hx) (hmax x)
        hf (Finset.mem_of_mem_erase (hqA z' hz')) hfC hz'C hfb (hi.trans hyx)
      exact (Finset.ne_of_mem_erase (hqA z' hz')) (congrArg Prod.fst hEq).symm
    let p : G.ActualWalk x y := (Remaining.Data.Walk.cons f b q).cast hfb rfl
    refine ⟨y,p,hy,hyx.symm,?_,?_,?_,?_⟩
    · simp only [p, Remaining.Data.Walk.vertices_cast, Remaining.Data.Walk.vertices, hfb,
        List.nodup_cons]
      exact ⟨fun hm => hyx (hq x hm (Finset.mem_union_left Y hx)).symm, hqV.nodup hwV⟩
    · simp only [p, Remaining.Data.Walk.edges_cast, Remaining.Data.Walk.edges, List.nodup_cons]
      exact ⟨fun hm => (Finset.ne_of_mem_erase (hqA f hm)) rfl, hqE.nodup hwE⟩
    · intro e he
      have he' : e = f ∨ e ∈ q.edges := by simpa [p,Remaining.Data.Walk.edges] using he
      rcases he' with rfl | he'
      · exact ⟨hf,hfC,hfD⟩
      · exact ⟨Finset.mem_of_mem_erase (hqA e he'),
          hSkip C X hC (fun _ ha => Finset.mem_union_left Y ha) e he',
          hSkip D Y hD (fun _ ha => Finset.mem_union_right X ha) e he'⟩
    · intro v hv hvXY
      have h : v = x ∨ v ∈ q.vertices := by
        simpa [p, Remaining.Data.Walk.vertices, hfb] using hv
      exact h.imp_right (fun hm => hq v hm hvXY)

/-- When the graph outside the other circuit contains no unbalanced
theta, the previous path must end on the other circuit. -/
theorem exists_circuitLink_from_cubic
    {A C D : Finset E} {X Y : Finset V} {x : V}
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hUn : ¬ G.BalancedOn C) (hNo : ¬ G.UnbalancedThetaOn (G.outsideSupport A Y))
    (hXY : Disjoint X Y) (hx : x ∈ X) (hx3 : G.subgraphDegree A x = 3)
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hLoopless : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hBridge : G.BridgelessOn A) :
    ∃ y ∈ Y, G.subgraphDegree A y = 3 ∧ Nonempty (G.CircuitLink A C D X Y x y) := by
  obtain ⟨y,p,hy,hxy,hpV,hpE,hp,hMeet⟩ :=
    G.exists_first_link_path_from_cubic hCA hC hD hXY hx hx3 hmax hLoopless hBridge
  have hyX : y ∉ X := by
    intro hyX
    have hCross (v : V) (hv : v ∈ p.vertices) : v ∉ Y := by
      intro hvY
      rcases hMeet v hv (Finset.mem_union_right X hvY) with rfl | rfl
      · exact Finset.disjoint_left.mp hXY hx hvY
      · exact Finset.disjoint_left.mp hXY hyX hvY
    apply hNo
    refine ⟨C,X,?_,hC,hUn,x,y,p,hx,hyX,hxy,hpV,hpE,?_,?_⟩
    · intro e he
      have h := (G.mem_edgesInside.mp (hC.inside he)).2
      exact Finset.mem_filter.mpr ⟨hCA he, Finset.disjoint_left.mp hXY h.1,
        Finset.disjoint_left.mp hXY h.2⟩
    · intro e he
      exact ⟨Finset.mem_filter.mpr ⟨(hp e he).1,
        hCross _ (p.end_mem_vertices_of_edge he false),
        hCross _ (p.end_mem_vertices_of_edge he true)⟩, (hp e he).2.1⟩
    · exact fun v hv hvX => hMeet v hv (Finset.mem_union_left Y hvX)
  have hyY := (Finset.mem_union.mp hy).resolve_left hyX
  have hy3 : G.subgraphDegree A y = 3 := by
    classical
    have hpD : Disjoint p.edges.toFinset D :=
      Finset.disjoint_left.mpr (fun e he => (hp e (List.mem_toFinset.mp he)).2.2)
    have hLe := G.subgraphDegree_mono
      (Finset.union_subset (fun e he => (hp e (List.mem_toFinset.mp he)).1) hDA) y
    rw [G.subgraphDegree_union hpD, hD.degree y hyY] at hLe
    have h := G.actual_path_degree p hpV hpE y
    rw [if_neg hxy, if_pos rfl, if_pos p.end_mem_vertices] at h
    have hHi := hmax y
    omega
  refine ⟨y,hyY,hy3,⟨p,hpV,hpE,hp,?_,?_⟩⟩
  · intro v hv hvX
    exact (hMeet v hv (Finset.mem_union_left Y hvX)).resolve_right
      (fun he => hyX (he ▸ hvX))
  · intro v hv hvY
    exact (hMeet v hv (Finset.mem_union_right X hvY)).resolve_left
      (fun he => Finset.disjoint_left.mp hXY hx (he ▸ hvY))

/-- Every vertex of a concrete walk is reachable from its start after
suppressing edge identities and parallelism. -/
theorem actual_walk_reachable_of_mem {A : Finset E} {u v : V}
    (p : G.ActualWalk u v) (hA : ∀ e ∈ p.edges, e ∈ A)
    {z : V} (hz : z ∈ p.vertices) : (G.underlyingOn (↑A : Set E)).Reachable u z := by
  induction p with
  | nil x =>
    have h : z = x := by simpa [Remaining.Data.Walk.vertices] using hz
    subst z
    exact .refl _
  | @cons e b w t ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact .refl _
    · have hE := hA e List.mem_cons_self
      have hT := ih (fun f hf => hA f (List.mem_cons_of_mem _ hf)) hz
      by_cases h : G.vertex e b = G.vertex e (!b)
      · exact h.symm ▸ hT
      · exact (show (G.underlyingOn (↑A : Set E)).Adj _ _ from
          ⟨h,e,hE,b,rfl,rfl⟩).reachable.trans hT

/-- All incidences of the link in the residual network are exhausted by
its own path edges. -/
theorem CircuitLink.degree_eq_residual
    {A C D : Finset E} {X Y : Finset V} {x y : V}
    (L : G.CircuitLink A C D X Y x y)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hx : x ∈ X) (hy : y ∈ Y) (hxy : x ≠ y)
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hCover : ∀ v, G.subgraphDegree A v = 3 → v ∈ X ∪ Y)
    {v : V} (hv : v ∈ L.walk.vertices) :
    G.subgraphDegree L.walk.edges.toFinset v =
      G.subgraphDegree (A \ (C ∪ D)) v := by
  classical
  let R := A \ (C ∪ D)
  let P := L.walk.edges.toFinset
  change G.subgraphDegree P v = G.subgraphDegree R v
  have hSub : P ⊆ R := fun e he => by
    have h := L.edges_mem e (List.mem_toFinset.mp he)
    exact Finset.mem_sdiff.mpr ⟨h.1,fun hh => (Finset.mem_union.mp hh).elim h.2.1 h.2.2⟩
  have hLe := G.subgraphDegree_mono hSub v
  have hRA : R ⊆ A := Finset.sdiff_subset
  have hHi := G.subgraphDegree_mono hRA v
  have hDg := G.actual_path_degree L.walk L.vertices_nodup L.edges_nodup v
  rw [if_pos hv] at hDg
  change G.subgraphDegree P v + _ + _ = _ at hDg
  have hL (B : Finset E) (hB : B ⊆ A) (hd : Disjoint R B) :
      G.subgraphDegree R v + G.subgraphDegree B v ≤ G.subgraphDegree A v := by
    rw [← G.subgraphDegree_union hd]
    exact G.subgraphDegree_mono (Finset.union_subset hRA hB) v
  by_cases hvx : x = v
  · have hvy : y ≠ v := fun h => hxy (hvx.trans h.symm)
    have hvX : v ∈ X := hvx ▸ hx
    have h := hL C hCA (Finset.disjoint_left.mpr (fun e he hC =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left _ hC)))
    rw [hC.degree v hvX] at h
    simp only [hvx,hvy,if_true,if_false] at hDg
    have hm := hmax v
    omega
  · by_cases hvy : y = v
    · have hvY : v ∈ Y := hvy ▸ hy
      have h := hL D hDA (Finset.disjoint_left.mpr (fun e he hD =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_union_right _ hD)))
      rw [hD.degree v hvY] at h
      simp only [hvx,hvy,if_false,if_true] at hDg
      have hm := hmax v
      omega
    · have hne : G.subgraphDegree A v ≠ 3 := by
        intro he
        rcases Finset.mem_union.mp (hCover v he) with hvX | hvY
        · exact hvx (L.meet_left v hv hvX).symm
        · exact hvy (L.meet_right v hv hvY).symm
      have hA := hmax v
      simp only [hvx,hvy,if_false] at hDg
      omega

/-- Distinct links from two distinct vertices on the same circuit are
vertex-disjoint, because each is saturated in the residual selection. -/
theorem CircuitLink.disjoint_vertices_of_distinct
    {A C D : Finset E} {X Y : Finset V} {x x' y y' : V}
    (L : G.CircuitLink A C D X Y x y) (L' : G.CircuitLink A C D X Y x' y')
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hx : x ∈ X) (hy : y ∈ Y) (hx' : x' ∈ X) (hxy : x ≠ y) (hxx : x ≠ x')
    (hmax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hCover : ∀ v, G.subgraphDegree A v = 3 → v ∈ X ∪ Y) :
    ∀ v ∈ L.walk.vertices, v ∉ L'.walk.vertices := by
  classical
  let R := A \ (C ∪ D)
  have hPath {a b : V} (p : G.CircuitLink A C D X Y a b) :
      ∀ e ∈ p.walk.edges, e ∈ R := fun e he => by
    have h := p.edges_mem e he
    exact Finset.mem_sdiff.mpr ⟨h.1,fun hh => (Finset.mem_union.mp hh).elim h.2.1 h.2.2⟩
  have hP : L.walk.edges.toFinset ⊆ R := fun e he => hPath L e (List.mem_toFinset.mp he)
  have hAdj {a b : V} (h : (G.underlyingOn (↑R : Set E)).Adj a b)
      (ha : a ∈ L.walk.vertices) : b ∈ L.walk.vertices := by
    obtain ⟨_, e, he, i, hi, hOther⟩ := h
    have hSat := L.degree_eq_residual G hCA hDA hC hD hx hy hxy hmax hCover ha
    have hEq : G.subgraphDegree L.walk.edges.toFinset (G.vertex e i) =
        G.subgraphDegree R (G.vertex e i) := hi.symm ▸ hSat
    have he' := G.endpoint_mem_of_same_subgraphDegree hP he i hEq
    exact hOther ▸ L.walk.end_mem_vertices_of_edge (List.mem_toFinset.mp he') (!i)
  have hWalk {a b : V} (p : (G.underlyingOn (↑R : Set E)).Walk a b) :
      a ∈ L.walk.vertices → b ∈ L.walk.vertices := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hAdj h ha)
  intro z hz hz'
  obtain ⟨p⟩ := (G.actual_walk_reachable_of_mem L'.walk (hPath L') hz').symm
  exact hxx (L.meet_left x' (hWalk p hz) hx').symm

theorem CircuitOn.vertices_subset_wateringVertices {A C : Finset E} {X : Finset V}
    (hC : G.CircuitOn C X) (hCA : C ⊆ A) : X ⊆ G.wateringVertices A := by
  intro v hv
  apply G.mem_wateringVertices.mpr
  rw [G.supportDegree_eq_subgraphDegree]
  have h := G.subgraphDegree_mono hCA v
  rw [hC.degree v hv] at h
  omega

/-- Each of two disjoint circuits in a minimal bad support has at least
two distinct ambient cubic vertices. -/
theorem MinimalBadWatering.two_cubic_vertices_on_circuit_of_disjoint
    {A C D : Finset E} {X Y : Finset V} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering G.WateringWitnessOn A t)
    (hCA : C ⊆ A) (hDA : D ⊆ A) (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hXY : Disjoint X Y) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ G.subgraphDegree A x = 3 ∧ G.subgraphDegree A y = 3 := by
  obtain ⟨a,ha⟩ := hC.nonempty
  obtain ⟨b,hb⟩ := hD.nonempty
  have hB := h.border_nonempty_of_active_opposite
    (hC.vertices_subset_wateringVertices G hCA ha) (hD.vertices_subset_wateringVertices G hDA hb)
    ha (fun h => Finset.disjoint_left.mp hXY h hb)
  have hOne := h.no_single_cut X
  have hTwo : 1 < (G.borderSupport A X).card := by
    have hPos := Finset.card_pos.mpr hB
    omega
  obtain ⟨e,he,f,hf,hef⟩ := Finset.one_lt_card.mp hTwo
  let i := !(G.outsideEnd X e)
  let j := !(G.outsideEnd X f)
  have hi : G.vertex e i ∈ X := G.outsideEnd_other_inside he
  have hj : G.vertex f j ∈ X := G.outsideEnd_other_inside hf
  have heA := G.borderSupport_subset A X he
  have hfA := G.borderSupport_subset A X hf
  have hOut {e : E} (he : e ∈ G.borderSupport A X) : e ∉ C := by
    intro hE
    have h := (G.mem_edgesInside.mp (hC.inside hE)).2
    exact (Finset.mem_filter.mp he).2 (propext ⟨fun _ => h.2,fun _ => h.1⟩)
  have hDg {e : E} (he : e ∈ G.borderSupport A X) :
      G.subgraphDegree A (G.vertex e (!(G.outsideEnd X e))) = 3 := by
    have hMin := G.subgraphDegree_mono hCA (G.vertex e (!(G.outsideEnd X e)))
    have hi := G.outsideEnd_other_inside he
    rw [hC.degree _ hi] at hMin
    have hm := h.shrubbery.subcubic (G.vertex e (!(G.outsideEnd X e)))
    by_contra hn
    have hEq : G.subgraphDegree C (G.vertex e (!(G.outsideEnd X e))) =
        G.subgraphDegree A (G.vertex e (!(G.outsideEnd X e))) := by
      rw [hC.degree _ hi]
      omega
    exact hOut he (G.endpoint_mem_of_same_subgraphDegree hCA
      (G.borderSupport_subset A X he) _ hEq)
  refine ⟨_,hi,_,hj,?_,hDg he,hDg hf⟩
  intro hEq
  have hE := G.other_incidence_unique hCA (hC.degree _ hi) (h.shrubbery.subcubic _)
    heA hfA (hOut he) (hOut hf) rfl hEq.symm
  exact hef (congrArg Prod.fst hE)

end Flow8.SignedGraph
