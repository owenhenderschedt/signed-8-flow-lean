import Flow8.DevosSeed.ClaimNineOutside

/-! Lifting a bridgeless connected quotient with an unbalanced circuit
and an extra edge produces an ambient unbalanced theta. This avoids
arbitrary choices of three simultaneous paths inside a fibre. -/

namespace Flow8.SignedGraph

open SimpleGraph
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)
variable {B : Finset E}

noncomputable def fibreUnion (B : Finset E) (X : Finset (G.supportComponent B)) : Finset V := by
  classical
  exact Finset.univ.filter fun v => G.supportComponentOf B v ∈ X

@[simp] theorem mem_fibreUnion {X : Finset (G.supportComponent B)} {v : V} :
    v ∈ G.fibreUnion B X ↔ G.supportComponentOf B v ∈ X := by
  classical
  simp [fibreUnion]

/-- Lift connectivity through a family of fibres while retaining only the
concrete quotient edges selected by `D`. -/
theorem reachable_fibreUnion {F : Finset E} {D : Finset ↥F} {X : Finset (G.supportComponent B)}
    (hD : D ⊆ (G.supportQuotient B F).edgesInside D X) {u v : V}
    (hu : G.supportComponentOf B u ∈ X) (_hv : G.supportComponentOf B v ∈ X)
    (h : ((G.supportQuotient B F).underlyingOn (↑D : Set ↥F)).Reachable
      (G.supportComponentOf B u) (G.supportComponentOf B v)) :
    let S := G.fibreUnion B X
    (G.underlyingOn (↑(G.edgesInside B S ∪ traceSupport D) : Set E)).Reachable u v := by
  classical
  let S := G.fibreUnion B X
  let Q := G.supportQuotient B F
  let I := G.edgesInside B S
  let P := I ∪ traceSupport D
  let q := G.supportComponentOf B
  have same {a b : V} (ha : q a ∈ X) (heq : q a = q b) :
      (G.underlyingOn (↑P : Set E)).Reachable a b := by
    let T := G.supportFibre B (q a)
    have hT : T ⊆ S := fun x hx => G.mem_fibreUnion.mpr ((G.mem_supportFibre.mp hx).symm ▸ ha)
    exact (G.reachable_of_connectedOn (G.supportFibre_connected B (q a)) (G.mem_supportFibre.mpr rfl)
      (G.mem_supportFibre.mpr heq.symm)).mono' (G.underlyingOn_mono_finite (fun e he =>
        let hh := G.mem_edgesInside.mp he
        Finset.mem_union.mpr (Or.inl (G.mem_edgesInside.mpr ⟨hh.1,hT hh.2.1,hT hh.2.2⟩))))
  obtain ⟨walk⟩ := h
  have go {i j : G.supportComponent B} (p : (Q.underlyingOn (↑D : Set ↥F)).Walk i j) :
      ∀ a b : V, q a = i → q b = j → i ∈ X →
        (G.underlyingOn (↑P : Set E)).Reachable a b := by
    induction p with
    | nil => intro a b h₀ h₁ hi; exact same (h₀.symm ▸ hi) (h₀.trans h₁.symm)
    | cons h₀ _ ih =>
      intro a b ha hb hi
      obtain ⟨_,e,he,o,h₀,h₁⟩ := h₀
      have hE : e.val ∈ P := Finset.mem_union.mpr (Or.inr ((mem_traceSupport D _).mpr ⟨e,he,rfl⟩))
      have hEnd := (Q.mem_edgesInside.mp (hD he)).2
      have hEnd' : Q.vertex e (!o) ∈ X := by cases o; exact hEnd.2; exact hEnd.1
      exact (same (ha.symm ▸ hi) (ha.trans h₀.symm)).trans
        ((G.reachable_step_of_mem P e.val hE o).trans (ih _ _ h₁ hb (h₁ ▸ hEnd')))
  exact go walk u v rfl rfl hu

@[simp] lemma traceSupport_univ (F : Finset E) : traceSupport (Finset.univ : Finset ↥F) = F := by
  ext e
  constructor
  · intro he
    obtain ⟨f,_,rfl⟩ := (mem_traceSupport _ _).mp he
    exact f.property
  · intro he
    exact (mem_traceSupport _ _).mpr ⟨⟨e,he⟩,Finset.mem_univ _,rfl⟩

lemma traceSupport_erase_univ {F : Finset E} (f : ↥F) :
    traceSupport ((Finset.univ : Finset ↥F).erase f) = F.erase f.val := by
  classical
  ext e
  simp only [mem_traceSupport,Finset.mem_erase,Finset.mem_univ, and_true]
  exact ⟨fun ⟨g,hg,he⟩ => ⟨fun h => hg (Subtype.ext (he.trans h)),he ▸ g.property⟩,
    fun ⟨hn,h⟩ => ⟨⟨e,h⟩,fun hh => hn (congrArg Subtype.val hh),rfl⟩⟩

/-- Restrict the original graph to the visited fibres and the explicit
quotient support. The quotient's bridgelessness then lifts. -/
theorem bridgeless_fibreUnion {F : Finset E} {X : Finset (G.supportComponent B)}
    (hBF : Disjoint B F) (hB : G.BridgelessOn B)
    (hF : (G.supportQuotient B F).BridgelessOn Finset.univ)
    (hIn : (Finset.univ : Finset ↥F) ⊆ (G.supportQuotient B F).edgesInside Finset.univ X) :
    G.BridgelessOn (G.edgesInside B (G.fibreUnion B X) ∪ F) := by
  classical
  let Q := G.supportQuotient B F
  let S := G.fibreUnion B X
  let I := G.edgesInside B S
  intro e he
  rcases Finset.mem_union.mp he with hI | hf
  · obtain ⟨hbe,h₀,h₁⟩ := G.mem_edgesInside.mp hI
    let k := G.supportComponentOf B (G.vertex e false)
    have hT : G.supportFibre B k ⊆ S := fun v hv => G.mem_fibreUnion.mpr
      ((G.mem_supportFibre.mp hv).symm ▸ G.mem_fibreUnion.mp h₀)
    have hE : e ∈ G.edgesInside B (G.supportFibre B k) := G.mem_edgesInside.mpr
      ⟨hbe,G.mem_supportFibre.mpr rfl,G.mem_supportFibre.mpr (G.supportComponent_edge B e hbe false).symm⟩
    apply ((G.supportFibre_bridgeless hB k) _ hE).mono'
    apply G.underlyingOn_mono_finite
    intro f hff
    obtain ⟨hn,hd⟩ := Finset.mem_erase.mp hff
    have hh := G.mem_edgesInside.mp hd
    exact Finset.mem_erase.mpr ⟨hn,Finset.mem_union.mpr (Or.inl (G.mem_edgesInside.mpr ⟨hh.1,hT hh.2.1,hT hh.2.2⟩))⟩
  · let f : ↥F := ⟨e,hf⟩
    let D := (Finset.univ : Finset ↥F).erase f
    have hD : D ⊆ Q.edgesInside D X := by
      intro g hg
      exact Q.mem_edgesInside.mpr ⟨hg,(Q.mem_edgesInside.mp (hIn (Finset.mem_univ g))).2⟩
    have hEnds := (Q.mem_edgesInside.mp (hIn (Finset.mem_univ f))).2
    have hh := G.reachable_fibreUnion hD hEnds.1 hEnds.2 (hF f (Finset.mem_univ f))
    change (G.underlyingOn (↑(I ∪ traceSupport D) : Set E)).Reachable _ _ at hh
    rw [traceSupport_erase_univ] at hh
    apply hh.mono'
    apply G.underlyingOn_mono_finite
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp hBF (G.mem_edgesInside.mp hg).1
        (heq.symm ▸ hf),Finset.mem_union.mpr (Or.inl hg)⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1,Finset.mem_union.mpr (Or.inr (Finset.mem_of_mem_erase hg))⟩

/-- Parity does not change when an actual edge is assigned new endpoints
by contraction. -/
lemma negativeParityOn_quotient_univ (B P : Finset E) :
    (G.supportQuotient B P).negativeParityOn Finset.univ = G.negativeParityOn P := by
  classical
  simp only [negativeParityOn_eq_sum]
  rw [← Finset.sum_coe_sort P]
  apply Fintype.sum_congr
  intro e
  rfl

lemma actualWalk_vertices_inside_of_supported {P : Finset E} {S : Finset V} {u v : V}
    (p : G.ActualWalk u v) (hu : u ∈ S) (h : ∀ e ∈ p.edges, e ∈ G.edgesInside P S) :
    ∀ x ∈ p.vertices, x ∈ S := by
  induction p with
  | nil u => intro x hx; simpa [Remaining.Data.Walk.vertices] using (List.mem_singleton.mp hx).symm ▸ hu
  | cons e b t ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · have hV := (G.mem_edgesInside.mp (h e List.mem_cons_self)).2
      exact ih (by cases b; exact hV.2; exact hV.1) (fun e he => h e (List.mem_cons_of_mem _ he)) _ hx

lemma connectedOn_of_reachable_inside {P : Finset E} {S : Finset V}
    (hS : S.Nonempty) (hI : P ⊆ G.edgesInside P S)
    (hC : ∀ u ∈ S, ∀ v ∈ S, (G.underlyingOn (↑P : Set E)).Reachable u v) : G.ConnectedOn P S := by
  obtain ⟨r,hr⟩ := hS
  letI : Nonempty (↑S : Set V) := ⟨⟨r,hr⟩⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p,_,_,hP⟩ := G.exists_actual_path_of_reachable P (hC u.val u.property v.val v.property)
  exact G.actual_walk_reachable_inside p P S hP
    (G.actualWalk_vertices_inside_of_supported p u.property (fun _ he => hI (hP _ he))) _ p.end_mem_vertices

/-- The positive contraction cannot create an unbalanced theta out of
nothing. A certificate consisting of a bridgeless connected part with a
proper unbalanced circuit suffices. -/
theorem lift_unbalancedTheta_of_proper_circuit
    {A F L : Finset E} {X Y : Finset (G.supportComponent B)}
    (hBF : Disjoint B F) (hBBr : G.BridgelessOn B) (hBP : ∀ e ∈ B, ¬ G.negative e)
    (hA : G.edgesInside B (G.fibreUnion B X) ∪ F ⊆ A)
    (hMax : ∀ v, G.subgraphDegree A v ≤ 3)
    (hConn : (G.supportQuotient B F).ConnectedOn Finset.univ X)
    (hI : (Finset.univ : Finset ↥F) ⊆ (G.supportQuotient B F).edgesInside Finset.univ X)
    (hBr : (G.supportQuotient B F).BridgelessOn Finset.univ)
    (hLF : L ⊂ F) (hYX : Y ⊆ X)
    (hC : (G.supportQuotient B L).CircuitOn Finset.univ Y)
    (hCUn : ¬ (G.supportQuotient B L).BalancedOn Finset.univ) : G.UnbalancedThetaOn A := by
  classical
  let S := G.fibreUnion B X
  let P := G.edgesInside B S ∪ F
  let Q := G.supportQuotient B F
  have hI' : P ⊆ G.edgesInside P S := by
    intro e he
    refine G.mem_edgesInside.mpr ⟨he,?_⟩
    rcases Finset.mem_union.mp he with hB | hF
    · exact (G.mem_edgesInside.mp hB).2
    · have hh := (Q.mem_edgesInside.mp (hI (Finset.mem_univ (⟨e,hF⟩ : ↥F)))).2
      exact ⟨G.mem_fibreUnion.mpr hh.1,G.mem_fibreUnion.mpr hh.2⟩
  have hNon : S.Nonempty := by
    obtain ⟨k,hk⟩ := hC.nonempty
    obtain ⟨v,hv⟩ := G.supportFibre_nonempty B k
    exact ⟨v,G.mem_fibreUnion.mpr ((G.mem_supportFibre.mp hv).symm ▸ hYX hk)⟩
  have hConn' : G.ConnectedOn P S := by
    apply G.connectedOn_of_reachable_inside hNon hI'
    intro u hu v hv
    have hu' := G.mem_fibreUnion.mp hu
    have hv' := G.mem_fibreUnion.mp hv
    have hr := G.reachable_fibreUnion hI hu' hv' (Q.reachable_of_connectedOn hConn hu' hv')
    change (G.underlyingOn (↑(G.edgesInside B S ∪ traceSupport (Finset.univ : Finset ↥F)) : Set E)).Reachable u v at hr
    rwa [traceSupport_univ] at hr
  have hBBr' := G.bridgeless_fibreUnion hBF hBBr hBr hI
  have hR (k : ↥Y) : Nonempty (G.QuotientRoute B L k) := G.exists_quotientRoute B L k (hC.degree _ k.property)
  let R (k : ↥Y) := Classical.choice (hR k)
  let C := G.routeEdges R ∪ L
  have hCir := G.circuitOn_of_routes R hC (hBF.mono_right hLF.le)
  have hCP : C ⊆ P := by
    intro e he
    rcases Finset.mem_union.mp he with hE | hL
    · obtain ⟨k,heR⟩ := G.mem_routeEdges.mp hE
      have hEnd (b : Bool) : G.vertex e b ∈ S := G.mem_fibreUnion.mpr
        (((R k).confined _ ((R k).walk.end_mem_vertices_of_edge heR b)).symm ▸ hYX k.property)
      exact Finset.mem_union.mpr (Or.inl (G.mem_edgesInside.mpr ⟨(R k).kept e heR,hEnd false,hEnd true⟩))
    · exact Finset.mem_union.mpr (Or.inr (hLF.le hL))
  have hCU : ¬ G.BalancedOn C := by
    letI : Fintype (G.supportComponent B) := Fintype.ofFinite _
    have hParL := hC.negativeParity_one_of_unbalanced (G.supportQuotient B L) hCUn
    rw [G.negativeParityOn_quotient_univ B L] at hParL
    have hParityB : G.negativeParityOn (G.routeEdges R) = 0 := by
      rw [G.negativeParityOn_eq_sum]
      exact Finset.sum_eq_zero (fun e he => by simp only [hBP e (G.routeEdges_subset R he),if_false])
    have hParity : G.negativeParityOn C = 1 := by
      change G.negativeParityOn (G.routeEdges R ∪ L) = 1
      rw [G.negativeParityOn_union ((hBF.mono_right hLF.le).mono_left (G.routeEdges_subset R)),hParityB,zero_add,hParL]
    have hOdd : Odd (G.negCount C) := by
      by_contra hn
      have hZero : G.negativeParityOn C = 0 := (Nat.not_odd_iff_even.mp hn).natCast_zmod_two
      exact zero_ne_one (hZero.symm.trans hParity)
    exact G.unbalanced_of_even_support_odd_neg C (hCir.even_degrees G) hOdd
  by_contra hn
  have hpUn : ¬ G.BalancedOn P := fun ⟨s,hs,h⟩ => hCU ⟨s,hs,fun e he => h e (hCP he)⟩
  have hpNo : ¬ G.UnbalancedThetaOn P := fun h => hn (G.unbalancedThetaOn_mono hA h)
  have hpCir := G.circuitOn_of_unbalanced_noTheta hI' hConn'
    (fun v => (G.subgraphDegree_mono hA v).trans (hMax v)) hBBr' hpUn hpNo
  have heq := (hCir.eq_of_subset_circuit G hpCir hCP).1
  obtain ⟨e,heF,heL⟩ := Finset.exists_of_ssubset hLF
  have heP : e ∈ P := Finset.mem_union.mpr (Or.inr heF)
  have heC : e ∉ C := fun heC => (Finset.mem_union.mp heC).elim
    (fun he' => Finset.disjoint_left.mp hBF (G.routeEdges_subset R he') heF) heL
  apply heC
  change e ∈ G.routeEdges R ∪ L
  rwa [heq]

end Flow8.SignedGraph
