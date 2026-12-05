import Flow8.DevosSeed.LLZPrecontractMinimum

/-! Reindex the minimal bad support by its active vertices and selected
edges. Paths, signed cuts and minimum signatures keep their concrete IDs. -/
namespace Flow8.SignedGraph

open Flow8.DevosSeed.LinkageObstruction
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

noncomputable def activeGraph (A : Finset E) : SignedGraph ↥(G.wateringVertices A) ↥A :=
  G.selectedGraph A (G.wateringVertices A) (fun e he b =>
    G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end he b))

theorem degree_activeGraph (A : Finset E) (v : ↥(G.wateringVertices A)) :
    (G.activeGraph A).degree v = G.subgraphDegree A v.val :=
  G.degree_selectedGraph _ _ _ _

noncomputable def activeEdges (A D : Finset E) : Finset ↥A := by
  classical
  exact Finset.univ.filter (fun e => e.val ∈ D)

@[simp] theorem mem_activeEdges {A D : Finset E} {e : ↥A} :
    e ∈ activeEdges A D ↔ e.val ∈ D := by
  classical
  simp [activeEdges]

theorem underlyingOn_activeGraph (A D : Finset E) (hDa : D ⊆ A) :
    (G.activeGraph A).underlyingOn (↑(activeEdges A D) : Set ↥A) =
      (G.underlyingOn (↑D : Set E)).induce (↑(G.wateringVertices A) : Set V) := by
  ext x y
  constructor
  · rintro ⟨h,e,he,b,hx,hy⟩
    exact ⟨fun hh => h (Subtype.ext hh),e.val,mem_activeEdges.mp he,b,
      congrArg Subtype.val hx,congrArg Subtype.val hy⟩
  · rintro ⟨h,e,he,b,hx,hy⟩
    exact ⟨fun hh => h (congrArg Subtype.val hh),⟨e,hDa he⟩,
      mem_activeEdges.mpr he,b,Subtype.ext hx,Subtype.ext hy⟩

theorem reachable_activeGraph_of_reachableOn (A D : Finset E) (hDa : D ⊆ A)
    (x y : ↥(G.wateringVertices A)) (h : (G.underlyingOn (↑D : Set E)).Reachable x.val y.val) :
    ((G.activeGraph A).underlyingOn (↑(activeEdges A D) : Set ↥A)).Reachable x y := by
  rw [G.underlyingOn_activeGraph _ _ hDa]
  obtain ⟨p,_,_,hp⟩ := G.exists_actual_path_of_reachable D h
  have hz (z : V) (hz : z ∈ p.vertices) : z ∈ G.wateringVertices A := by
    have aux : ∀ {u v : V} (w : G.ActualWalk u v), u ∈ G.wateringVertices A →
        (∀ e ∈ w.edges, e ∈ A) → ∀ z ∈ w.vertices, z ∈ G.wateringVertices A := by
      intro u v w
      induction w with
      | nil u =>
        intro h _ z hz
        have hz' : z = u := by simpa [Remaining.Data.Walk.vertices] using hz
        exact hz'.symm ▸ h
      | cons e b t ih =>
        intro hu hMem z hz
        rcases List.mem_cons.mp hz with rfl | hh
        · exact hu
        · exact ih (G.mem_wateringVertices.mpr (G.supportDegree_pos_of_end
            (hMem e List.mem_cons_self) (!b))) (fun f hf => hMem f (List.mem_cons_of_mem _ hf)) z hh
    exact aux p x.property (fun e he => hDa (hp e he)) z hz
  exact G.actual_walk_reachable_inside p D (G.wateringVertices A) hp hz _ p.end_mem_vertices

theorem minimumSignature_activeGraph {A : Finset E} (hm : G.IsMinimumSignatureOn A) :
    (G.activeGraph A).IsMinimumSignature := by
  classical
  let H := G.activeGraph A
  have hLift (s : ↥(G.wateringVertices A) → Bool) :
      ∃ t : V → Bool, (∀ v : ↥(G.wateringVertices A), t v.val = s v) ∧
        (H.switchBool s).negEdges.card = (G.switchBool t).negCount A := by
    let t (v : V) := if h : v ∈ G.wateringVertices A then s ⟨v,h⟩ else false
    have ht (v : ↥(G.wateringVertices A)) : t v.val = s v := dif_pos v.property
    refine ⟨t,ht,?_⟩
    let H' := H.switchBool s
    let G' := G.switchBool t
    have hNeg (e : ↥A) : H'.negative e ↔ G'.negative e.val := by
      unfold H' G' negative switchBool
      simp only [H,activeGraph,selectedGraph]
      rw [show t (G.vertex e.val false) = s (H.vertex e false) from ht (H.vertex e false),
        show t (G.vertex e.val true) = s (H.vertex e true) from ht (H.vertex e true)]
      rfl
    change H'.negEdges.card = (A.filter G'.negative).card
    apply Finset.card_bij (fun (e : ↥A) _ => e.val)
    · intro e he
      exact Finset.mem_filter.mpr ⟨e.property,(hNeg e).mp ((H'.mem_negEdges e).mp he)⟩
    · intro e he f hf heq
      exact Subtype.ext heq
    · intro e he
      obtain ⟨heA,heN⟩ := Finset.mem_filter.mp he
      exact ⟨⟨e,heA⟩,(H'.mem_negEdges _).mpr ((hNeg _).mpr heN),rfl⟩
  have hC : H.negEdges.card = G.negCount A := by
    -- The original edge signs are unchanged by taking the active support.
    change (H.negEdges).card = (A.filter G.negative).card
    apply Finset.card_bij (fun (e : ↥A) _ => e.val)
    · intro e he
      exact Finset.mem_filter.mpr ⟨e.property,(H.mem_negEdges e).mp he⟩
    · intro e he f hf heq
      exact Subtype.ext heq
    · intro e he
      obtain ⟨heA,heN⟩ := Finset.mem_filter.mp he
      exact ⟨⟨e,heA⟩,(H.mem_negEdges _).mpr heN,rfl⟩
  intro s
  obtain ⟨t,_,hc⟩ := hLift s
  change H.negEdges.card ≤ (H.switchBool s).negEdges.card
  rw [hC,hc]
  exact hm t

/-- A weak linkage between two distinct ambient negative pairs would
produce two disjoint odd circuits in the selected support. -/
theorem activeGraph_no_weakPositiveLinks
    {A : Finset E} (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    {k : ℕ} (F : Fin k → ↥A) (hF : Function.Injective F)
    (hNeg : ∀ i, G.negative (F i).val) :
    let H := G.activeGraph A
    ¬ HasWeakTwoLinks H (H.positiveOn Finset.univ) (fun a => H.vertex (F a.1) a.2) := by
  classical
  let H := G.activeGraph A
  change ¬ HasWeakTwoLinks H (H.positiveOn Finset.univ) (fun a => H.vertex (F a.1) a.2)
  intro hLinks
  obtain ⟨i,j,hij,p,q,_,_,hp,hq,hPQ⟩ := hLinks
  let P := traceSupport p.edges.toFinset
  let Q := traceSupport q.edges.toFinset
  have hP : P ⊆ G.positiveOn A := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := (mem_traceSupport _ _).mp he
    exact G.mem_positiveOn.mpr ⟨d.property,(H.mem_positiveOn.mp (hp d (List.mem_toFinset.mp hd))).2⟩
  have hQ : Q ⊆ G.positiveOn A := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := (mem_traceSupport _ _).mp he
    exact G.mem_positiveOn.mpr ⟨d.property,(H.mem_positiveOn.mp (hq d (List.mem_toFinset.mp hd))).2⟩
  have hExport (D : Finset ↥A) {u v : ↥(G.wateringVertices A)}
      (w : H.ActualWalk u v) (hw : ∀ e ∈ w.edges, e ∈ D) :
      (G.underlyingOn (↑(traceSupport D) : Set E)).Reachable u.val v.val := by
    let φ : (H.underlyingOn (↑D : Set ↥A)) →g (G.underlyingOn (↑(traceSupport D) : Set E)) :=
      { toFun := Subtype.val
        map_rel' := by
          rintro a b ⟨hne,e,he,j,ha,hb⟩
          exact ⟨fun hh => hne (Subtype.ext hh),e.val,(mem_traceSupport _ _).mpr ⟨e,he,rfl⟩,j,
            congrArg Subtype.val ha,congrArg Subtype.val hb⟩ }
    exact (H.reachable_of_actualWalk D w hw).map φ
  obtain ⟨C,X,_,hCP,hCA,hC⟩ := G.exists_oddCircuit_closing_positive_route
    (F i).property (hNeg i) hP (hExport _ p (fun e he => List.mem_toFinset.mpr he))
  obtain ⟨D,Y,_,hDQ,hDA,hD⟩ := G.exists_oddCircuit_closing_positive_route
    (F j).property (hNeg j) hQ (hExport _ q (fun e he => List.mem_toFinset.mpr he))
  have hCD : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro e heC heD
    rcases Finset.mem_insert.mp (hCP heC) with h | h
    · rcases Finset.mem_insert.mp (hDQ heD) with h' | h'
      · exact hij (hF (Subtype.ext (h.symm.trans h')))
      · exact (G.mem_positiveOn.mp (hQ h')).2 (h.symm ▸ hNeg i)
    · rcases Finset.mem_insert.mp (hDQ heD) with h' | h'
      · exact (G.mem_positiveOn.mp (hP h)).2 (h'.symm ▸ hNeg j)
      · obtain ⟨ep,hep,hep'⟩ := (mem_traceSupport _ _).mp h
        obtain ⟨eq,heq,heq'⟩ := (mem_traceSupport _ _).mp h'
        have hh : ep = eq := Subtype.ext (hep'.trans heq'.symm)
        exact hPQ ep (List.mem_toFinset.mp hep) (hh.symm ▸ List.mem_toFinset.mp heq)
  exact hNo C X D Y hCA hDA hC.1 hD.1 (hC.unbalanced G) (hD.unbalanced G)
    (G.circuitOn_disjoint_vertices_of_disjoint hMax hCA hDA hC.1 hD.1 hCD)

end Flow8.SignedGraph
