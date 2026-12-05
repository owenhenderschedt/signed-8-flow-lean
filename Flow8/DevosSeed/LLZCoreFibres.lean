import Flow8.DevosSeed.LLZPositiveCore

/-! Positive bridge fibres each have a unique representative in the
positive cyclic core. The removal does not turn a retained negative edge
into a loop. -/
namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

noncomputable def positiveBridges (A : Finset E) : Finset E :=
  G.positiveOn A \ G.positiveCycleCore A

@[simp] theorem mem_positiveBridges {A : Finset E} {e : E} :
    e ∈ G.positiveBridges A ↔ e ∈ G.positiveOn A ∧
      ¬ (G.underlyingOn (↑((G.positiveOn A).erase e) : Set E)).Reachable
        (G.vertex e false) (G.vertex e true) := by
  classical
  simp only [positiveBridges,Finset.mem_sdiff,G.mem_positiveCycleCore]
  tauto

/-- Following a positive path until its first core edge gives a
bridge-only path to some core vertex. -/
theorem exists_positiveBridge_reachable_to_core
    {A : Finset E} {U W : Finset V}
    (hCore : G.positiveCycleCore A ⊆ G.edgesInside (G.positiveCycleCore A) U)
    (hU : U.Nonempty) (hUW : U ⊆ W)
    (hConn : G.ConnectedOn (G.positiveOn A) W) {v : V} (hv : v ∈ W) :
    ∃ u ∈ U, (G.underlyingOn (↑(G.positiveBridges A) : Set E)).Reachable v u := by
  classical
  obtain ⟨r,hr⟩ := hU
  obtain ⟨p⟩ := G.reachable_of_connectedOn hConn hv (hUW hr)
  clear hv
  induction p with
  | nil => exact ⟨_,hr,.refl _⟩
  | cons he p ih =>
    obtain ⟨_,e,he,b,h₀,h₁⟩ := he
    by_cases h : e ∈ G.positiveCycleCore A
    · have hE := (G.mem_edgesInside.mp (hCore h)).2
      refine ⟨_,?_,.refl _⟩
      cases b
      · exact h₀ ▸ hE.1
      · exact h₀ ▸ hE.2
    · obtain ⟨u,hu,hu'⟩ := ih hr
      have heJ : e ∈ G.positiveBridges A := Finset.mem_sdiff.mpr ⟨he,h⟩
      exact ⟨u,hu,(h₀ ▸ h₁ ▸ G.reachable_step_of_mem _ e heJ b).trans hu'⟩

/-- A bridge-only route cannot connect two distinct core vertices. -/
theorem eq_of_positiveBridge_reachable_between_core
    {A : Finset E} {U : Finset V} (hConn : G.ConnectedOn (G.positiveCycleCore A) U)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U)
    (hUV : (G.underlyingOn (↑(G.positiveBridges A) : Set E)).Reachable u v) : u = v := by
  classical
  by_contra hne
  obtain ⟨w,_,hwE,hw⟩ := G.exists_actual_path_of_reachable (G.positiveBridges A) hUV
  have hC := G.reachable_of_connectedOn hConn hu hv
  cases w with
  | nil => exact hne rfl
  | @cons d b v' p =>
    have hd := hw d List.mem_cons_self
    have hdP := (G.mem_positiveBridges.mp hd).1
    have hSub : G.positiveCycleCore A ⊆ (G.positiveOn A).erase d := by
      intro f hf
      refine Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hd).2 (h ▸ hf),
        (G.mem_positiveCycleCore.mp hf).1⟩
    exact (G.mem_positiveBridges.mp hd).2
      (G.reachable_bridge_of_path_and_alternate (.cons d b p) hwE
        (fun e he => (G.mem_positiveBridges.mp (hw e he)).1)
        List.mem_cons_self (hC.mono' (G.underlyingOn_mono_finite hSub)))

/-- A bridge-only component meets the positive core in exactly one vertex.
This provides a quotient map on the actual supported vertices, without
assigning unsupported isolated ambient vertices to an invented component. -/
theorem exists_positiveBridge_projection
    {A : Finset E} {U W : Finset V}
    (hCore : G.positiveCycleCore A ⊆ G.edgesInside (G.positiveCycleCore A) U)
    (hConn : G.ConnectedOn (G.positiveCycleCore A) U) (hUW : U ⊆ W)
    (hP : G.ConnectedOn (G.positiveOn A) W) :
    ∃ f : ↥W → ↥U,
      (∀ u : ↥U, f ⟨u.val,hUW u.property⟩ = u) ∧
      ∀ u v, f u = f v ↔
        (G.underlyingOn (↑(G.positiveBridges A) : Set E)).Reachable u.val v.val := by
  classical
  have hU : U.Nonempty := by
    haveI := hConn.nonempty
    exact ⟨(Classical.arbitrary (↑U : Set V)).val,(Classical.arbitrary (↑U : Set V)).property⟩
  have hAccess (v : ↥W) := G.exists_positiveBridge_reachable_to_core hCore hU hUW hP v.property
  let f (v : ↥W) : ↥U := ⟨(hAccess v).choose,(hAccess v).choose_spec.1⟩
  have hf (v : ↥W) : (G.underlyingOn (↑(G.positiveBridges A) : Set E)).Reachable v.val (f v).val :=
    (hAccess v).choose_spec.2
  refine ⟨f,fun u => ?_,fun u v => ⟨?_,?_⟩⟩
  · apply Subtype.ext
    exact G.eq_of_positiveBridge_reachable_between_core hConn (f _).property u.property (hf _).symm
  · intro h
    exact (hf u).trans (h ▸ (hf v).symm)
  · intro h
    apply Subtype.ext
    exact G.eq_of_positiveBridge_reachable_between_core hConn (f u).property (f v).property
      ((hf u).symm.trans (h.trans (hf v)))

/-- With at least two negative edges and no disjoint odd circuits,
a negative edge's ends cannot belong to a single bridge-only fibre. -/
theorem negative_ends_not_positiveBridge_reachable
    {A : Finset E} {W : Finset V}
    (hm : G.IsMinimumSignatureOn A) (hBr : G.BridgelessOn A)
    (hAW : A ⊆ G.edgesInside A W) (hP : G.ConnectedOn (G.positiveOn A) W)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hNo : G.NoDisjointUnbalancedCircuitsOn A) (hN : 2 ≤ G.negCount A)
    {q : E} (hqA : q ∈ A) (hq : G.negative q) :
    ¬ (G.underlyingOn (↑(G.positiveBridges A) : Set E)).Reachable
      (G.vertex q false) (G.vertex q true) := by
  classical
  intro hqR
  let B := G.positiveOn A
  let F := G.positiveBridges A
  have hF : F ⊆ B := Finset.sdiff_subset
  obtain ⟨C,X,hqC,hCF,hCA,hC⟩ := G.exists_oddCircuit_closing_positive_route hqA hq hF hqR
  have hOther : ∃ r ∈ A, G.negative r ∧ r ≠ q := by
    by_contra! hn
    have hZ : A.filter G.negative ⊆ {q} := fun e he =>
      Finset.mem_singleton.mpr (hn e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2)
    have hc := Finset.card_le_card hZ
    rw [Finset.card_singleton] at hc
    change 2 ≤ (A.filter G.negative).card at hN
    omega
  obtain ⟨r,hrA,hr,hrq⟩ := hOther
  have hrW := (G.mem_edgesInside.mp (hAW hrA)).2
  obtain ⟨p,hPV,hPE,hp⟩ := G.exists_actual_path_of_reachable B
    (G.reachable_of_connectedOn hP hrW.1 hrW.2)
  have hrp : r ∉ p.edges := fun h => (G.mem_positiveOn.mp (hp r h)).2 hr
  let K := insert r p.edges.toFinset
  let Y := p.vertices.toFinset
  have hK : G.CircuitOn K Y := G.circuitOn_insert_closing r p hPV hPE hrp
  have hKA : K ⊆ A := Finset.insert_subset hrA (fun f hf =>
    (G.mem_positiveOn.mp (hp f (List.mem_toFinset.mp hf))).1)
  have hKneg : ¬ G.BalancedOn K := by
    apply G.unbalanced_of_even_support_odd_neg K (hK.even_degrees G)
    have hEq : K.filter G.negative = {r} := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨he,heN⟩
        rcases Finset.mem_insert.mp he with hh|hh
        · exact hh
        · exact ((G.mem_positiveOn.mp (hp e (List.mem_toFinset.mp hh))).2 heN).elim
      · rintro rfl
        exact ⟨Finset.mem_insert_self _ _,hr⟩
    rw [negCount,hEq,Finset.card_singleton]
    decide
  have hDisj : Disjoint C K := by
    apply Finset.disjoint_left.mpr
    intro d hdC hdK
    have hdF : d ∈ F := by
      rcases Finset.mem_insert.mp (hCF hdC) with hh|hh
      · subst d
        rcases Finset.mem_insert.mp hdK with hh|hh
        · exact (hrq hh.symm).elim
        · exact ((G.mem_positiveOn.mp (hp q (List.mem_toFinset.mp hh))).2 hq).elim
      · exact hh
    obtain ⟨hdB,hdBr⟩ := G.mem_positiveBridges.mp hdF
    have hqsep : ¬ (G.underlyingOn (↑(B.erase d) : Set E)).Reachable
      (G.vertex q false) (G.vertex q true) := by
      intro hh
      obtain ⟨L,Z,hqL,hLD,hLA,hL⟩ := G.exists_oddCircuit_closing_positive_route hqA hq
        (Finset.erase_subset d B) hh
      -- Every circuit from q using only positives must traverse this
      -- bridge, because its companion cut edge is the lone negative.
      obtain ⟨S,n,_,_,_,hn,hdn,hCut,_⟩ := G.exists_positive_bridge_shore hm hBr hAW hdB hdBr
      have hnC : n ∈ C := G.circuit_contains_two_cut hC.1 hCA hdn.symm
        (Finset.pair_comm d n ▸ hCut) hdC
      have hnq : n = q := by
        rcases Finset.mem_insert.mp (hCF hnC) with hh|hh
        · exact hh
        · exact ((G.mem_positiveOn.mp (hF hh)).2 hn).elim
      subst n
      have hdL := G.circuit_contains_two_cut hL.1 hLA hdn hCut hqL
      rcases Finset.mem_insert.mp (hLD hdL) with hh|hh
      · exact hdn hh
      · exact Finset.notMem_erase _ _ hh
    obtain ⟨n,_,_,hUnique⟩ := G.negative_of_positive_bridge_separation hm hBr hAW hP hdB hdBr
    have hrsep : ¬ (G.underlyingOn (↑(B.erase d) : Set E)).Reachable
      (G.vertex r false) (G.vertex r true) := by
      intro hh
      have hdP : d ∈ p.edges := by
        rcases Finset.mem_insert.mp hdK with hh|hh
        · exact ((G.mem_positiveOn.mp hdB).2 (hh.symm ▸ hr)).elim
        · exact List.mem_toFinset.mp hh
      exact hdBr (G.reachable_bridge_of_path_and_alternate p hPE hp hdP hh)
    exact hrq ((hUnique r hrA hr hrsep).trans (hUnique q hqA hq hqsep).symm)
  exact hNo C X K Y hCA hKA hC.1 hK (hC.unbalanced G) hKneg
    (G.circuitOn_disjoint_vertices_of_disjoint hMax hCA hKA hC.1 hK hDisj)

end Flow8.SignedGraph
