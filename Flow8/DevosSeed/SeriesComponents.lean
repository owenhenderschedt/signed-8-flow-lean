import Flow8.DevosSeed.SeriesQuotient

/-! Fibres of the cyclic quotient for Claim 6. The nontrivial pieces retain
bridgelessness, and their two ports are counted as concrete edge IDs. -/

namespace Flow8.SignedGraph

open SimpleGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

noncomputable def supportFibre (B : Finset E) (k : G.supportComponent B) : Finset V :=
  Finset.univ.filter fun v => G.supportComponentOf B v = k

omit [DecidableEq V] [DecidableEq E] in
@[simp] theorem mem_supportFibre {B : Finset E} {k : G.supportComponent B} {v : V} :
    v ∈ G.supportFibre B k ↔ G.supportComponentOf B v = k := by
  simp [supportFibre]

lemma supportFibre_nonempty (B : Finset E) (k : G.supportComponent B) :
    (G.supportFibre B k).Nonempty := by
  induction k using ConnectedComponent.ind with
  | h v => exact ⟨v,G.mem_supportFibre.mpr rfl⟩

lemma supportComponent_edge (B : Finset E) (e : E) (he : e ∈ B) (b : Bool) :
    G.supportComponentOf B (G.vertex e b) = G.supportComponentOf B (G.vertex e (!b)) :=
  ConnectedComponent.sound (G.reachable_step_of_mem B e he b)

lemma actualWalk_verts_in_supportFibre (B : Finset E) (k : G.supportComponent B)
    {u v : V} (p : G.ActualWalk u v) (hu : u ∈ G.supportFibre B k)
    (hB : ∀ e ∈ p.edges, e ∈ B) : ∀ v ∈ p.vertices, v ∈ G.supportFibre B k := by
  induction p with
  | nil u =>
    intro v hv
    have he : v = u := by
      change v ∈ [u] at hv
      simpa using hv
    exact he.symm ▸ hu
  | cons e b q ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hu
    · have hu' : G.vertex e (!b) ∈ G.supportFibre B k := G.mem_supportFibre.mpr
        ((G.supportComponent_edge B e (hB e List.mem_cons_self) b).symm.trans
          (G.mem_supportFibre.mp hu))
      exact ih hu' (fun e he => hB e (List.mem_cons_of_mem _ he)) _ hv

/-- Each fibre is connected on its retained concrete edges. -/
theorem supportFibre_connected (B : Finset E) (k : G.supportComponent B) :
    G.ConnectedOn (G.edgesInside B (G.supportFibre B k)) (G.supportFibre B k) := by
  classical
  let S := G.supportFibre B k
  let I := G.edgesInside B S
  have hpre : ∀ u v : (↑S : Set V), ((G.underlyingOn (↑I : Set E)).induce (↑S : Set V)).Reachable u v := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩
    have hr : (G.underlyingOn (↑B : Set E)).Reachable u v :=
      ConnectedComponent.exact ((G.mem_supportFibre.mp hu).trans (G.mem_supportFibre.mp hv).symm)
    obtain ⟨p,_,_,hB⟩ := G.exists_actual_path_of_reachable B hr
    have hS := G.actualWalk_verts_in_supportFibre B k p hu hB
    have hI (e : E) (he : e ∈ p.edges) : e ∈ I := G.mem_edgesInside.mpr
      ⟨hB _ he,hS _ (p.end_mem_vertices_of_edge he false), hS _ (p.end_mem_vertices_of_edge he true)⟩
    exact G.actual_walk_reachable_inside p I S hI hS v p.end_mem_vertices
  obtain ⟨u,hu⟩ := G.supportFibre_nonempty B k
  letI : Nonempty (↑S : Set V) := ⟨⟨u,hu⟩⟩
  exact ⟨hpre⟩

/-- Paths witnessing that an edge is not a bridge may be confined to its
retained component. -/
theorem supportFibre_bridgeless {B : Finset E} (hBr : G.BridgelessOn B) (k : G.supportComponent B) :
    G.BridgelessOn (G.edgesInside B (G.supportFibre B k)) := by
  classical
  let S := G.supportFibre B k
  let I := G.edgesInside B S
  intro e he
  obtain ⟨heB,h₀,_⟩ := G.mem_edgesInside.mp he
  obtain ⟨p,_,_,hP⟩ := G.exists_actual_path_of_reachable (B.erase e) (hBr e heB)
  have hB (f : E) (hf : f ∈ p.edges) : f ∈ B := (Finset.mem_erase.mp (hP f hf)).2
  have hS := G.actualWalk_verts_in_supportFibre B k p h₀ hB
  apply G.reachable_of_actualWalk (I.erase e) p
  intro f hf
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hP f hf)).1, G.mem_edgesInside.mpr
    ⟨hB f hf, hS _ (p.end_mem_vertices_of_edge hf false), hS _ (p.end_mem_vertices_of_edge hf true)⟩⟩

lemma seriesClass_congr {A : Finset E} {e f : E} (h : G.SameCycleCoordinate A e f) :
    G.seriesClass A e = G.seriesClass A f := by
  ext t
  simp only [G.mem_seriesClass]
  constructor
  · rintro ⟨ha,ht⟩
    exact ⟨ha,G.sameCycleCoordinate_trans (G.sameCycleCoordinate_symm h) ht⟩
  · rintro ⟨ha,ht⟩
    exact ⟨ha,G.sameCycleCoordinate_trans h ht⟩

/-- A series class with two or more members has no edge internal to a
retained component. Without the size hypothesis a class of one edge
could yield a loop in the quotient. -/
theorem series_quotient_no_loop {A : Finset E} (e : E)
    (hSize : 2 ≤ (G.seriesClass A e).card) :
    let F := G.seriesClass A e
    let Q := G.supportQuotient (A \ F) F
    ∀ f, Q.vertex f false ≠ Q.vertex f true := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  let Q := G.supportQuotient B F
  change ∀ f, Q.vertex f false ≠ Q.vertex f true
  intro f hloop
  have fA := (G.mem_seriesClass.mp f.property).1
  have fEq := (G.mem_seriesClass.mp f.property).2
  have hG : ∃ g ∈ F, g ≠ f.val := by
    by_contra! h
    have hl := Finset.card_le_card (show F ⊆ {f.val} from fun g hg => Finset.mem_singleton.mpr (h g hg))
    rw [Finset.card_singleton] at hl
    change 2 ≤ F.card at hSize
    omega
  obtain ⟨g,hg,hgf⟩ := hG
  have hg' : g ∈ G.seriesClass A f.val := G.seriesClass_congr fEq ▸ hg
  have hB : (G.underlyingOn (↑B : Set E)).Reachable (G.vertex f.val false) (G.vertex f.val true) :=
    ConnectedComponent.exact hloop
  apply G.not_reachable_avoiding_series_pair fA hg' hgf.symm
  apply hB.mono'
  apply G.underlyingOn_mono_finite
  intro d hd
  obtain ⟨hdA,hdF⟩ := Finset.mem_sdiff.mp hd
  exact Finset.mem_erase.mpr ⟨fun h => hdF (h.symm ▸ hg),
    Finset.mem_erase.mpr ⟨fun h => hdF (h.symm ▸ f.property),hdA⟩⟩

/-- The ambient boundary of a retained component counts exactly the
degree of its quotient vertex. Every surviving quotient endpoint is a
unique port at that component. -/
theorem series_fibre_boundary_card {A : Finset E} (e : E)
    (hSize : 2 ≤ (G.seriesClass A e).card) (k : G.supportComponent (A \ G.seriesClass A e)) :
    let F := G.seriesClass A e
    let B := A \ F
    let Q := G.supportQuotient B F
    (G.boundaryOn A (G.supportFibre B k)).card = Q.subgraphDegree Finset.univ k := by
  classical
  let F := G.seriesClass A e
  let B := A \ F
  let Q := G.supportQuotient B F
  let S := G.supportFibre B k
  have noLoop (f : ↥F) : Q.vertex f false ≠ Q.vertex f true :=
    G.series_quotient_no_loop e hSize f
  have edgeF (f : E) (hf : f ∈ G.boundaryOn A S) : f ∈ F := by
    obtain ⟨hfa,hc⟩ := G.mem_boundaryOn.mp hf
    by_contra h
    have he := G.supportComponent_edge B f (Finset.mem_sdiff.mpr ⟨hfa,h⟩) false
    apply hc
    change (G.vertex f false ∈ G.supportFibre B k) = (G.vertex f true ∈ G.supportFibre B k)
    simp only [G.mem_supportFibre]
    exact congrArg (· = k) he
  change (G.boundaryOn A S).card = Q.subgraphDegree Finset.univ k
  symm
  unfold subgraphDegree
  rw [Finset.product_eq_sprod,Finset.univ_product_univ]
  apply Finset.card_bij (fun (d : Incidence (↥F)) _ => d.1.val)
  · rintro ⟨f,b⟩ hf
    have hk : Q.vertex f b = k := (Finset.mem_filter.mp hf).2
    have hNk : Q.vertex f (!b) ≠ k := by
      intro h
      apply noLoop f
      cases b
      · exact hk.trans h.symm
      · exact h.trans hk.symm
    apply G.mem_boundaryOn.mpr
    refine ⟨(G.mem_seriesClass.mp f.property).1, ?_⟩
    change (G.vertex f.val false ∈ G.supportFibre B k) ≠
      (G.vertex f.val true ∈ G.supportFibre B k)
    simp only [G.mem_supportFibre]
    change (Q.vertex f false = k) ≠ (Q.vertex f true = k)
    cases b
    · exact fun hh => hNk (hh ▸ hk)
    · exact fun hh => hNk (hh.symm ▸ hk)
  · rintro ⟨f,b⟩ hf ⟨g,c⟩ hg he
    have heq : f = g := Subtype.ext he
    subst g
    have hk : Q.vertex f b = k := (Finset.mem_filter.mp hf).2
    have hh : Q.vertex f c = k := (Finset.mem_filter.mp hg).2
    have hbc : b = c := by
      cases b <;> cases c <;> try rfl
      · exact (noLoop f (hk.trans hh.symm)).elim
      · exact (noLoop f (hh.trans hk.symm)).elim
    exact Prod.ext rfl hbc
  · intro f hf
    let g : ↥F := ⟨f,edgeF f hf⟩
    have hc := (G.mem_boundaryOn.mp hf).2
    change (G.vertex f false ∈ G.supportFibre B k) ≠
      (G.vertex f true ∈ G.supportFibre B k) at hc
    simp only [G.mem_supportFibre] at hc
    change (Q.vertex g false = k) ≠ (Q.vertex g true = k) at hc
    by_cases h : Q.vertex g false = k
    · exact ⟨(g,false), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    · have h' : Q.vertex g true = k := by
        by_contra hn
        exact hc (propext ⟨fun ht => (h ht).elim, fun ht => (hn ht).elim⟩)
      exact ⟨(g,true),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩,rfl⟩

end Flow8.SignedGraph
