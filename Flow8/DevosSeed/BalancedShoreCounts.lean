import Flow8.DevosSeed.Shrubbery
import Flow8.DevosSeed.Theta

/-! Count degree-two vertices on a small balanced shore, and check that
both shores of a cut of size two or three are connected in a bridgeless
support. These are preliminary facts for the structural watering claims. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

def degreeTwoIn (A : Finset E) (X : Finset V) : Finset V :=
  X.filter (fun v => G.subgraphDegree A v = 2)

/-- A balanced induced connected shore with at least two vertices has
at least four total exits and degree-two vertices, provided the ambient
support has minimum degree at least two on the shore. -/
theorem balanced_shore_boundary_degreeTwo
    {A : Finset E} (hA : G.ShrubberyOn A) (X : Finset V)
    (hX : 2 ≤ X.card) (hConn : G.ConnectedOn (G.edgesInside A X) X)
    (hBal : G.BalancedOn (G.edgesInside A X))
    (hMin : ∀ v ∈ X, 2 ≤ G.subgraphDegree A v) :
    4 ≤ (G.boundaryOn A X).card + (G.degreeTwoIn A X).card := by
  classical
  obtain ⟨s,hs,hcomp⟩ := hBal
  have hDens := hA.density (G.edgesInside A X) X s (Finset.Subset.refl _) hConn hX hs hcomp
  have h := (G.shrubbery_density_iff A X s
    (fun v _ => hA.subcubic v)).mp hDens
  have hBad : G.incompatibleInside A X s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp he
    exact hn (hcomp e hi)
  rw [hBad,Finset.card_empty,mul_zero,add_zero] at h
  have hCount : (∑ v ∈ X, (3 - G.subgraphDegree A v)) = (G.degreeTwoIn A X).card := by
    unfold degreeTwoIn
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro v hv
    have hLo := hMin v hv
    have hHi := hA.subcubic v
    split <;> omega
  rwa [hCount] at h

theorem reach_preserves_mem_of_no_boundary {A : Finset E} (Y : Finset V)
    (F : Set E) (hF : F ⊆ ↑A)
    (hNo : ∀ e ∈ F, e ∉ G.boundaryOn A Y)
    {u v : V} (p : (G.underlyingOn F).Reachable u v) : (u ∈ Y ↔ v ∈ Y) := by
  obtain ⟨q⟩ := p
  induction q with
  | nil => rfl
  | cons h q ih =>
    obtain ⟨_,e,he,b,hu,hv⟩ := h
    have hm : (G.vertex e false ∈ Y) = (G.vertex e true ∈ Y) := by
      by_contra hn
      exact hNo e he (G.mem_boundaryOn.mpr ⟨hF he,hn⟩)
    have hθ : (G.vertex e b ∈ Y) ↔ (G.vertex e (!b) ∈ Y) := by
      cases b
      · exact Iff.of_eq hm
      · exact Iff.of_eq hm.symm
    rw [hu,hv] at hθ
    exact hθ.trans ih

/-- Connectivity on an explicit support rules out a zero-edge cut
between nonempty parts of that support. -/
theorem boundaryOn_card_pos_of_connectedOn (A : Finset E) {V₀ Y : Finset V}
    (hc : G.ConnectedOn A V₀) (hy : Y.Nonempty) (hYY : Y ⊂ V₀) :
    0 < (G.boundaryOn A Y).card := by
  classical
  by_contra hzero
  have hz : G.boundaryOn A Y = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨u,hu⟩ := hy
  have hOther : (V₀ \ Y).Nonempty := Finset.sdiff_nonempty.mpr
    (fun he => (ne_of_lt hYY) (Finset.Subset.antisymm hYY.le he))
  obtain ⟨v,hv⟩ := hOther
  have hvin := (Finset.mem_sdiff.mp hv).1
  have hvnot := (Finset.mem_sdiff.mp hv).2
  let incl : ((G.underlyingOn (↑A : Set E)).induce (↑V₀ : Set V)) →g
      (G.underlyingOn (↑A : Set E)) :=
    { toFun := Subtype.val
      map_rel' := id }
  have hp := (hc.preconnected ⟨u,hYY.le hu⟩ ⟨v,hvin⟩).map incl
  exact hvnot ((G.reach_preserves_mem_of_no_boundary Y (↑A : Set E) (Set.Subset.rfl)
    (fun e _ => by simp [hz]) hp).mp hu)

/-- Reachability after removing every edge forbids every one-edge cut,
even if the selected support has isolated ambient vertices. -/
theorem boundaryOn_card_ne_one_of_bridgeless [DecidableEq E] {A : Finset E}
    (hA : G.BridgelessOn A) (Y : Finset V) : (G.boundaryOn A Y).card ≠ 1 := by
  classical
  intro h
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp h
  have hem : e ∈ G.boundaryOn A Y := by simp [he]
  obtain ⟨hemA,hemCross⟩ := G.mem_boundaryOn.mp hem
  have hSide := G.reach_preserves_mem_of_no_boundary Y (↑(A.erase e) : Set E)
    (fun _ h => Finset.mem_of_mem_erase h)
    (fun d h hd => (Finset.ne_of_mem_erase h) (by simpa [he] using hd))
    (hA e hemA)
  exact hemCross (propext hSide)

theorem connectedOn_inside_of_small_boundary [DecidableEq E]
    {A : Finset E} {V₀ S : Finset V}
    (hconn : G.ConnectedOn A V₀) (hBr : G.BridgelessOn A)
    (hS : S.Nonempty) (hSV : S ⊂ V₀)
    (hcard : (G.boundaryOn A S).card ≤ 3) :
    G.ConnectedOn (G.edgesInside A S) S := by
  classical
  let H := (G.underlyingOn (↑A : Set E)).induce (↑S : Set V)
  have hH : H.Connected := by
    obtain ⟨u,hu⟩ := hS
    let C := H.connectedComponentMk (⟨u,hu⟩ : LeftShore S)
    let U := S.filter fun v => ∃ hv : v ∈ S, (⟨v,hv⟩ : LeftShore S) ∈ C
    let W := S \ U
    have hUS : U ⊆ S := Finset.filter_subset _ _
    have hUn : U.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu,hu,rfl⟩⟩
    have hUmem (v : LeftShore S) : v.val ∈ U ↔ v ∈ C := by
      constructor
      · intro hh
        obtain ⟨_,hv,hc⟩ := Finset.mem_filter.mp hh
        exact hc
      · intro hc
        exact Finset.mem_filter.mpr ⟨v.property,v.property,hc⟩
    have hUeq : U = S := by
      by_contra hne
      have hWn : W.Nonempty := Finset.sdiff_nonempty.mpr
        (fun h => hne (Finset.Subset.antisymm hUS h))
      have hWS : W ⊆ S := Finset.sdiff_subset
      have hDis (a b : V) (hd : a ∈ U) (hs : b ∈ S)
          (hadj : (G.underlyingOn (↑A : Set E)).Adj a b) : b ∈ U := by
        let a' : LeftShore S := ⟨a,hUS hd⟩
        let b' : LeftShore S := ⟨b,hs⟩
        have haC := (hUmem a').mp hd
        have hbC := C.mem_supp_of_adj_mem_supp haC (show H.Adj a' b' from hadj)
        exact (hUmem b').mpr hbC
      have hBorder (e : E) (b : Bool) (he : e ∈ A) (hin : G.vertex e b ∈ U)
          (hOut : G.vertex e (!b) ∉ U) :
          G.vertex e (!b) ∉ S := by
        intro hf
        have hn : G.vertex e b ≠ G.vertex e (!b) := fun heq => hOut (heq ▸ hin)
        exact hOut (hDis _ _ hin hf ⟨hn,e,he,b,rfl,rfl⟩)
      have hUsub : G.boundaryOn A U ⊆ G.boundaryOn A S := by
        intro e he
        obtain ⟨hem,hcross⟩ := G.mem_boundaryOn.mp he
        apply G.mem_boundaryOn.mpr
        refine ⟨hem,?_⟩
        by_cases h0 : G.vertex e false ∈ U
        · have h1 : G.vertex e true ∉ U := fun h => hcross (propext ⟨fun _ => h, fun _ => h0⟩)
          have hOut := hBorder e false hem h0 h1
          exact fun h => hOut (h ▸ hUS h0)
        · have h1 : G.vertex e true ∈ U := by
            by_contra hn
            exact hcross (propext ⟨fun z => (h0 z).elim,fun z => (hn z).elim⟩)
          have hOut := hBorder e true hem h1 h0
          exact fun h => hOut (h.symm ▸ hUS h1)
      have hWsub : G.boundaryOn A W ⊆ G.boundaryOn A S := by
        intro e he
        obtain ⟨hem,hcross⟩ := G.mem_boundaryOn.mp he
        have crosses (b : Bool) (h0 : G.vertex e b ∈ W) (h1 : G.vertex e (!b) ∉ W) :
            G.vertex e (!b) ∉ S := by
          intro hs
          have hu : G.vertex e (!b) ∈ U := by
            by_contra hn
            exact h1 (Finset.mem_sdiff.mpr ⟨hs,hn⟩)
          have hbar := hBorder e (!b) hem hu (by simpa using (Finset.mem_sdiff.mp h0).2)
          exact hbar (by simpa using hWS h0)
        apply G.mem_boundaryOn.mpr
        refine ⟨hem,?_⟩
        by_cases h0 : G.vertex e false ∈ W
        · have h1 : G.vertex e true ∉ W := fun h => hcross (propext ⟨fun _ => h,fun _ => h0⟩)
          exact fun h => crosses false h0 h1 (h ▸ hWS h0)
        · have h1 : G.vertex e true ∈ W := by
            by_contra hn
            exact hcross (propext ⟨fun z => (h0 z).elim,fun z => (hn z).elim⟩)
          exact fun h => crosses true h1 h0 (h.symm ▸ hWS h1)
      have hDisj : Disjoint (G.boundaryOn A U) (G.boundaryOn A W) := by
        apply Finset.disjoint_left.mpr
        intro e heU heW
        obtain ⟨he,hcross⟩ := G.mem_boundaryOn.mp heU
        obtain ⟨_,hcrossW⟩ := G.mem_boundaryOn.mp heW
        by_cases h0 : G.vertex e false ∈ U
        · have h1 : G.vertex e true ∉ U := fun h => hcross (propext ⟨fun _ => h,fun _ => h0⟩)
          have ho := hBorder e false he h0 h1
          exact hcrossW (propext ⟨fun q => ((Finset.mem_sdiff.mp q).2 h0).elim,
            fun q => (ho (hWS q)).elim⟩)
        · have h1 : G.vertex e true ∈ U := by
            by_contra hn
            exact hcross (propext ⟨fun z => (h0 z).elim,fun z => (hn z).elim⟩)
          have ho := hBorder e true he h1 h0
          exact hcrossW (propext ⟨fun q => (ho (hWS q)).elim,
            fun q => ((Finset.mem_sdiff.mp q).2 h1).elim⟩)
      have hu1 := G.boundaryOn_card_pos_of_connectedOn A hconn hUn (lt_of_le_of_lt hUS hSV)
      have hw1 := G.boundaryOn_card_pos_of_connectedOn A hconn hWn (lt_of_le_of_lt hWS hSV)
      have hu2 := G.boundaryOn_card_ne_one_of_bridgeless hBr U
      have hw2 := G.boundaryOn_card_ne_one_of_bridgeless hBr W
      have hle := Finset.card_le_card (Finset.union_subset hUsub hWsub)
      rw [Finset.card_union_of_disjoint hDisj] at hle
      omega
    letI : Nonempty (LeftShore S) := ⟨⟨u,hu⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ C := (hUmem a).mp (hUeq.symm ▸ a.property)
    have hb : b ∈ C := (hUmem b).mp (hUeq.symm ▸ b.property)
    exact SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
  let incl : H →g ((G.underlyingOn (↑(G.edgesInside A S) : Set E)).induce (↑S : Set V)) :=
    { toFun := id
      map_rel' := by
        rintro a b ⟨hne,e,he,bit,ha,hb⟩
        have hLeft : G.vertex e bit ∈ S := ha.symm ▸ a.property
        have hRight : G.vertex e (!bit) ∈ S := hb.symm ▸ b.property
        refine ⟨hne,e, G.mem_edgesInside.mpr ⟨he,?_⟩,bit,ha,hb⟩
        cases bit
        · exact ⟨hLeft,hRight⟩
        · exact ⟨hRight,hLeft⟩ }
  exact hH.map incl Function.surjective_id

end Flow8.SignedGraph
