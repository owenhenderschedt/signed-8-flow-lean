import Flow8.DevosSeed.LLZProjectCircuit
import Flow8.DevosSeed.LLZPositiveBridge

/-! In a minimum signature with no packing of odd circuits, a
positive bridge with a negative edge on one side has an unbalanced
theta on that side. -/

namespace Flow8.SignedGraph

open SimpleGraph
set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
universe u
variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

theorem boundaryOn_compl_in_support {A : Finset E} {W S : Finset V}
    (hAw : A ⊆ G.edgesInside A W) :
    G.boundaryOn A (W \ S) = G.boundaryOn A S := by
  classical
  ext e
  simp only [G.mem_boundaryOn]
  by_cases he : e ∈ A
  · have h := (G.mem_edgesInside.mp (hAw he)).2
    simp only [he,true_and,Finset.mem_sdiff,h.1,h.2]
    by_cases h₀ : G.vertex e false ∈ S <;> by_cases h₁ : G.vertex e true ∈ S <;> simp [h₀,h₁]
  · simp [he]

theorem reachable_inside_shore_of_single_cut {B : Finset E} {W S : Finset V}
    (hBW : B ⊆ G.edgesInside B W) (hSW : S ⊆ W) {p : E}
    (hCut : G.boundaryOn B S ⊆ {p}) (b : Bool)
    (hp₀ : G.vertex p b ∈ S) (hp₁ : G.vertex p (!b) ∉ S)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hReach : (G.underlyingOn (↑B : Set E)).Reachable u v) :
    (G.underlyingOn (↑(G.edgesInside B S) : Set E)).Reachable u v := by
  classical
  let T := W \ S
  have huT : u ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hu
  have hvT : v ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hv
  have hPort (e : E) (he : e ∈ G.boundaryOn B T) (c : Bool)
      (hc : G.vertex e c ∉ T) : G.vertex e c = G.vertex p b := by
    have he' : e ∈ G.boundaryOn B S := (G.boundaryOn_compl_in_support (S := S) hBW) ▸ he
    have hEq : e = p := Finset.mem_singleton.mp (hCut he')
    subst e
    have hpB : p ∈ B := (G.mem_boundaryOn.mp he').1
    have hW := (G.mem_edgesInside.mp (hBW hpB)).2
    have hbit : c = b ∨ c = !b := by cases b <;> cases c <;> decide
    rcases hbit with rfl | rfl
    · rfl
    · exact (hc (Finset.mem_sdiff.mpr ⟨by cases b <;> simp_all,hp₁⟩)).elim
  have h := G.reachable_inside_complement_of_single_cut hBW (G.vertex p b) hPort huT hvT hReach
  have hEq : W \ T = S := by
    ext a
    simp only [T,Finset.mem_sdiff]
    constructor
    · rintro ⟨ha,hn⟩
      by_contra hp
      exact hn ⟨ha,hp⟩
    · intro ha
      exact ⟨hSW ha,fun h => h.2 ha⟩
  rwa [hEq] at h

theorem edgeSupport_inside_mono {A B : Finset E} {X : Finset V} (h : A ⊆ B) :
    G.edgesInside A X ⊆ G.edgesInside B X := by
  intro e he
  obtain ⟨hA,hV⟩ := G.mem_edgesInside.mp he
  exact G.mem_edgesInside.mpr ⟨h hA,hV⟩

theorem exists_oddCircuit_closing_positive_route {A D : Finset E} {e : E}
    (he : e ∈ A) (hn : G.negative e) (hD : D ⊆ G.positiveOn A)
    (hR : (G.underlyingOn (↑D : Set E)).Reachable (G.vertex e false) (G.vertex e true)) :
    ∃ C X, e ∈ C ∧ C ⊆ insert e D ∧ C ⊆ A ∧ G.OddCircuitOn C X := by
  classical
  obtain ⟨p,hV,hE,hp⟩ := G.exists_actual_path_of_reachable D hR
  have heP : e ∉ p.edges := fun h => (G.mem_positiveOn.mp (hD (hp e h))).2 hn
  let C := insert e p.edges.toFinset
  have heC : e ∈ C := Finset.mem_insert_self _ _
  have hSub : C ⊆ insert e D :=
    Finset.insert_subset (Finset.mem_insert_self _ _) (fun f hf =>
      Finset.mem_insert_of_mem (hp f (List.mem_toFinset.mp hf)))
  have hA : C ⊆ A := hSub.trans
    (Finset.insert_subset he (fun f hf => (G.mem_positiveOn.mp (hD hf)).1))
  have hN : C.filter G.negative = {e} := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hf,hnf⟩
      rcases Finset.mem_insert.mp hf with h | hf
      · exact h
      · exact ((G.mem_positiveOn.mp (hD (hp f (List.mem_toFinset.mp hf)))).2 hnf).elim
    · rintro rfl
      exact ⟨heC,hn⟩
  refine ⟨C,p.vertices.toFinset,heC,hSub,hA,
    G.circuitOn_insert_closing e p hV hE heP,?_⟩
  unfold negCount
  rw [hN,Finset.card_singleton]
  decide

/-- In a subcubic support, two edge-disjoint concrete circuits are
vertex-disjoint. -/
theorem circuitOn_disjoint_vertices_of_disjoint {A C D : Finset E} {X Y : Finset V}
    (hdeg : ∀ v, G.subgraphDegree A v ≤ 3)
    (hCA : C ⊆ A) (hDA : D ⊆ A)
    (hC : G.CircuitOn C X) (hD : G.CircuitOn D Y)
    (hcd : Disjoint C D) : Disjoint X Y := by
  apply Finset.disjoint_left.mpr
  intro v hvx hvy
  have h := (G.subgraphDegree_mono (Finset.union_subset hCA hDA) v).trans (hdeg v)
  rw [G.subgraphDegree_union hcd,hC.degree v hvx,hD.degree v hvy] at h
  omega

/-- Any negative pair separated by a positive bridge is its unique
negative companion. -/
theorem negative_of_positive_bridge_separation
    {A : Finset E} {W : Finset V}
    (hm : G.IsMinimumSignatureOn A) (hBr : G.BridgelessOn A)
    (hAw : A ⊆ G.edgesInside A W) (hPcon : G.ConnectedOn (G.positiveOn A) W)
    {p : E} (hp : p ∈ G.positiveOn A)
    (hP : ¬ (G.underlyingOn (↑((G.positiveOn A).erase p) : Set E)).Reachable
      (G.vertex p false) (G.vertex p true)) :
    ∃ q ∈ A, G.negative q ∧
      ∀ r ∈ A, G.negative r →
        (¬ (G.underlyingOn (↑((G.positiveOn A).erase p) : Set E)).Reachable
          (G.vertex r false) (G.vertex r true)) → r = q := by
  classical
  obtain ⟨S,q,_,_,_,hq,hne,hCut,_⟩ := G.exists_positive_bridge_shore hm hBr hAw hp hP
  have hqC : q ∈ G.boundaryOn A S := by simp [hCut]
  refine ⟨q,(G.mem_boundaryOn.mp hqC).1,hq,?_⟩
  intro r hrA hr hrR
  have hrW := (G.mem_edgesInside.mp (hAw hrA)).2
  let B := G.positiveOn A
  obtain ⟨w,hWV,hWE,hw⟩ := G.exists_actual_path_of_reachable B
    (G.reachable_of_connectedOn hPcon hrW.1 hrW.2)
  have hrw : r ∉ w.edges := fun hh => (G.mem_positiveOn.mp (hw r hh)).2 hr
  let D := insert r w.edges.toFinset
  have hD := G.circuitOn_insert_closing r w hWV hWE hrw
  have hDA : D ⊆ A := Finset.insert_subset hrA (fun e he =>
    (G.mem_positiveOn.mp (hw e (List.mem_toFinset.mp he))).1)
  have hpD : p ∈ D := by
    by_contra hn
    apply hrR
    apply G.reachable_of_actualWalk (B.erase p) w
    intro e he
    refine Finset.mem_erase.mpr ⟨fun heq => hn ?_,hw e he⟩
    exact heq ▸ Finset.mem_insert_of_mem (List.mem_toFinset.mpr he)
  have hqD : q ∈ D := by
    apply G.circuit_contains_two_cut hD hDA hne.symm (q := p)
    · rwa [Finset.pair_comm]
    · exact hpD
  rcases Finset.mem_insert.mp hqD with h | h
  · exact h.symm
  · exact ((G.mem_positiveOn.mp (hw q (List.mem_toFinset.mp h))).2 hq).elim


/-- An internally negative shore of a positive bridge's ambient two-cut
contains an unbalanced theta, provided odd circuits cannot pack. -/
theorem theta_in_negative_positive_bridge_shore
    {A : Finset E} {W S : Finset V}
    (hm : G.IsMinimumSignatureOn A) (hBr : G.BridgelessOn A)
    (hAW : A ⊆ G.edgesInside A W)
    (hPConn : G.ConnectedOn (G.positiveOn A) W)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hNo : G.NoDisjointUnbalancedCircuitsOn A)
    (hSW : S ⊆ W)
    {p q r : E} (hQ : q ∈ G.boundaryOn A S) (hq : G.negative q)
    (hCut : G.boundaryOn (G.positiveOn A) S = {p})
    (hr : r ∈ G.edgesInside A S) (hrN : G.negative r) :
    G.UnbalancedThetaOn (G.edgesInside A S) := by
  classical
  by_contra hTheta
  let B := G.positiveOn A
  let T := G.edgesInside A S
  have hBW : B ⊆ G.edgesInside B W := by
    intro e he
    exact G.mem_edgesInside.mpr ⟨he,(G.mem_edgesInside.mp (hAW (G.mem_positiveOn.mp he).1)).2⟩
  have hpCut : p ∈ G.boundaryOn B S := by simp [B,hCut]
  obtain ⟨b,hb,hb'⟩ := G.exists_port_end hpCut
  have hRwf := G.mem_edgesInside.mp hr
  have hrA := hRwf.1
  have hrReach := G.reachable_of_connectedOn hPConn (hSW hRwf.2.1) (hSW hRwf.2.2)
  have hR := G.reachable_inside_shore_of_single_cut hBW hSW
    (show G.boundaryOn B S ⊆ {p} by simpa only [B,hCut] using (Finset.Subset.refl ({p} : Finset E))) b hb hb' hRwf.2.1 hRwf.2.2 hrReach
  obtain ⟨C,X,hrC,hCR,hCA,hC⟩ := G.exists_oddCircuit_closing_positive_route hrA hrN
    (Finset.filter_subset _ _) hR
  have hCT : C ⊆ T := hCR.trans (Finset.insert_subset hr
    (G.edgeSupport_inside_mono (fun f hf => (G.mem_positiveOn.mp hf).1)))
  have hXS : X ⊆ S := G.circuitOn_vertices_subset_shore hC.1 (hCT.trans
    (G.edgeSupport_inside_mono (Finset.subset_univ A)))
  have hCneg := hC.unbalanced G
  have hProjUnique (u : V) (hu : u ∈ X) (v : V) (hv : v ∈ X)
      (hUV : (G.underlyingOn (↑(B \ C) : Set E)).Reachable u v) : u = v := by
    let D := B \ C
    have hDB : D ⊆ B := Finset.sdiff_subset
    have hDW : D ⊆ G.edgesInside D W := fun f hf =>
      G.mem_edgesInside.mpr ⟨hf,(G.mem_edgesInside.mp (hBW (hDB hf))).2⟩
    have hCutD : G.boundaryOn D S ⊆ {p} := by
      rw [← hCut]
      exact G.boundaryOn_mono hDB S
    have hD : (G.underlyingOn (↑(G.edgesInside D S) : Set E)).Reachable u v :=
      G.reachable_inside_shore_of_single_cut hDW hSW hCutD b hb hb' (hXS hu) (hXS hv) hUV
    have hSub : G.edgesInside D S ⊆ T \ C := by
      intro f hf
      obtain ⟨hfD,hf0,hf1⟩ := G.mem_edgesInside.mp hf
      obtain ⟨hfB,hfC⟩ := Finset.mem_sdiff.mp hfD
      exact Finset.mem_sdiff.mpr ⟨G.mem_edgesInside.mpr
        ⟨(G.mem_positiveOn.mp hfB).1,hf0,hf1⟩,hfC⟩
    exact G.eq_of_reachable_sdiff_circuit_of_no_theta hTheta hCT hC.1 hCneg hu hv
      (hD.mono' (G.underlyingOn_mono_finite hSub))
  obtain ⟨R,_,hFix,hFlat,_⟩ := G.exists_circuit_projection hC.1 hProjUnique
  have hqA := (G.mem_boundaryOn.mp hQ).1
  have hqW := (G.mem_edgesInside.mp (hAW hqA)).2
  have hqr : q ≠ r := by
    intro hh
    have h := (G.mem_boundaryOn.mp hQ).2
    rw [hh] at h
    exact h (propext ⟨fun _ => hRwf.2.2,fun _ => hRwf.2.1⟩)
  have hqNotC : q ∉ C := by
    intro hh
    have hf := (G.mem_edgesInside.mp (hCT hh)).2
    exact (G.mem_boundaryOn.mp hQ).2 (propext ⟨fun _ => hf.2,fun _ => hf.1⟩)
  obtain ⟨w,hwV,hwE,hw⟩ := G.exists_actual_path_of_reachable B
    (G.reachable_of_connectedOn hPConn hqW.1 hqW.2)
  have hqw : q ∉ w.edges := fun hh => (G.mem_positiveOn.mp (hw q hh)).2 hq
  let K := insert q w.edges.toFinset
  let Y := w.vertices.toFinset
  have hK : G.CircuitOn K Y := G.circuitOn_insert_closing q w hwV hwE hqw
  have hKA : K ⊆ A := Finset.insert_subset hqA (fun f hf =>
    (G.mem_positiveOn.mp (hw f (List.mem_toFinset.mp hf))).1)
  have hKneg : ¬ G.BalancedOn K := by
    apply G.unbalanced_of_even_support_odd_neg K (hK.even_degrees G)
    have heq : K.filter G.negative = {q} := by
      ext f
      simp only [Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨hF,hFn⟩
        rcases Finset.mem_insert.mp hF with h | h
        · exact h
        · exact ((G.mem_positiveOn.mp (hw f (List.mem_toFinset.mp h))).2 hFn).elim
      · rintro rfl
        exact ⟨Finset.mem_insert_self _ _,hq⟩
    rw [negCount,heq,Finset.card_singleton]
    decide
  have hMeet : ∃ d ∈ w.edges, d ∈ C := by
    by_contra hn
    have hDis : Disjoint C K := by
      apply Finset.disjoint_left.mpr
      intro f hF hKf
      rcases Finset.mem_insert.mp hKf with rfl | h
      · exact hqNotC hF
      · exact hn ⟨f,List.mem_toFinset.mp h,hF⟩
    exact hNo C X K Y hCA hKA hC.1 hK hCneg hKneg
      (G.circuitOn_disjoint_vertices_of_disjoint hMax hCA hKA hC.1 hK hDis)
  obtain ⟨d,hdw,hdC⟩ := hMeet
  have hdB := hw d hdw
  have hdne : d ≠ r := fun hf => (G.mem_positiveOn.mp hdB).2 (hf.symm ▸ hrN)
  let D := B.erase d
  let J := D ∩ C
  have hDB : D ⊆ B := Finset.erase_subset _ _
  have hJC : J ⊆ C := Finset.inter_subset_right
  have hdJ : d ∉ J := fun he => Finset.notMem_erase _ _ (Finset.mem_inter.mp he).1
  have hrJ : r ∉ J := fun he => (G.mem_positiveOn.mp (hDB (Finset.mem_inter.mp he).1)).2 hrN
  have hAvoid (e f : E) (he : e ∈ C) (hf : f ∈ C) (hen : e ∉ J) (hfn : f ∉ J) (hne : f ≠ e)
      (h : (G.underlyingOn (↑D : Set E)).Reachable (G.vertex e false) (G.vertex e true)) : False := by
    have hExt := G.reachable_project_circuit hC.1 hDB R hFix hFlat h
    have hhE := (G.mem_edgesInside.mp (hC.1.inside he)).2
    rw [hFix _ hhE.1,hFix _ hhE.2] at hExt
    obtain ⟨w',hv,hw',hMem⟩ := G.exists_actual_path_of_reachable J hExt
    let L := insert e w'.edges.toFinset
    have hL : G.CircuitOn L w'.vertices.toFinset :=
      G.circuitOn_insert_closing e w' hv hw' (fun h' => hen (hMem e h'))
    have hLC : L ⊆ C := Finset.insert_subset he
      (fun f hf => hJC (hMem f (List.mem_toFinset.mp hf)))
    have hEq := G.circuit_eq_of_circuit_subset hL hC.1 hLC
    have hIn : f ∈ L := hEq.symm ▸ hf
    rcases Finset.mem_insert.mp hIn with hh|hh
    · exact hne hh
    · exact hfn (hMem f (List.mem_toFinset.mp hh))
  have hdBr : ¬ (G.underlyingOn (↑D : Set E)).Reachable (G.vertex d false) (G.vertex d true) :=
    hAvoid d r hdC hrC hdJ hrJ hdne.symm
  have hrBr : ¬ (G.underlyingOn (↑D : Set E)).Reachable (G.vertex r false) (G.vertex r true) :=
    hAvoid r d hrC hdC hrJ hdJ hdne
  have hqBr : ¬ (G.underlyingOn (↑D : Set E)).Reachable (G.vertex q false) (G.vertex q true) :=
    fun h => hdBr (G.reachable_bridge_of_path_and_alternate w hwE hw hdw h)
  obtain ⟨n,_,_,hUnique⟩ := G.negative_of_positive_bridge_separation hm hBr hAW hPConn hdB hdBr
  exact hqr ((hUnique q hqA hq hqBr).trans (hUnique r hrA hrN hrBr).symm)

end Flow8.SignedGraph
