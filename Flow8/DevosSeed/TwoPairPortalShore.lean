import Flow8.DevosSeed.TwoPairSmallContraction

/-! A piece that only talks to at most three portals can be reduced
to a star in a subcubic obstruction. Include any portal carrying two
or more incidences into the piece, and charge at most one cut edge
to each portal. A swallowed degree-two terminal contributes no cut edge. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.LinkageObstruction

set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem oriented_edge_on_boundary
    {A : Finset E} {X : Finset V} {e : E} (he : e ∈ G.boundaryOn A X) :
    ∃ b : Bool, G.vertex e b ∈ X ∧ G.vertex e (!b) ∉ X := by
  have h := (G.mem_boundaryOn.mp he).2
  by_cases h₀ : G.vertex e false ∈ X
  · exact ⟨false,h₀,fun h₁ => h (propext ⟨fun _ => h₁,fun _ => h₀⟩)⟩
  · have h₁ : G.vertex e true ∈ X := by
      by_contra h₁
      exact h (propext ⟨fun ht => (h₀ ht).elim,fun ht => (h₁ ht).elim⟩)
    exact ⟨true,h₁,h₀⟩

/-- Incidences at a specified portal whose other endpoint lies in the bag. -/
def portalIncidences (A : Finset E) (C : Finset V) (v : V) : Finset (Incidence E) :=
  ((A.product (Finset.univ : Finset Bool)).filter (fun a => G.atVertex a = v)).filter
    (fun a => G.vertex a.1 (!a.2) ∈ C)

/-- Any terminal-free bag attached to at most three portal vertices
can be enlarged to a connected safe contracting shore. The result
also covers pieces attached by parallel original edges. -/
theorem exists_small_contractible_shore_of_portal_bag
    {A : Finset E} {C P : Finset V} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k) (hC : C.Nonempty) (hP : P.card ≤ 3)
    (hPortal : ∀ e ∈ A, ∀ b, G.vertex e b ∈ C → G.vertex e (!b) ∉ C →
      G.vertex e (!b) ∈ P)
    (hConn : (G.underlyingOn (↑A : Set E)).Connected)
    (hBr : G.BridgelessOn A) (hD : ∀ v, G.subgraphDegree A v ≤ 3)
    (hT : Function.Injective T) (hTD : ∀ i, G.subgraphDegree A (T i) = 2)
    (hTC : ∀ i, T i ∉ C) :
    ∃ W, C ⊆ W ∧ W ⊆ C ∪ P ∧ G.ConnectedOn (G.edgesInside A W) W ∧
      (G.boundaryOn A W).card ≤ 3 ∧
      (∀ i j, T i ∈ W → T j ∈ W → i = j) ∧
      (∀ i, T i ∈ W → (G.boundaryOn A W).card = 2) ∧
      (∀ v ∈ P, 2 ≤ (G.portalIncidences A C v).card → v ∈ W) := by
  classical
  let allI (v : V) : Finset (Incidence E) :=
    (A.product (Finset.univ : Finset Bool)).filter (fun a => G.atVertex a = v)
  let into (v : V) := (allI v).filter (fun a => G.vertex a.1 (!a.2) ∈ C)
  let M := P.filter (fun v => 2 ≤ (into v).card)
  let W := C ∪ M
  let P₀ := P.filter (fun v => ¬ (v ∈ M ∧ ∃ i, T i = v))
  let charge (v : V) :=
    if v ∈ M then allI v \ into v else into v
  have hI (v : V) : (allI v).card = G.subgraphDegree A v := rfl
  have hSub (v : V) : into v ⊆ allI v := Finset.filter_subset _ _
  have hm (v : V) : v ∈ M ↔ v ∈ P ∧ 2 ≤ (into v).card := Finset.mem_filter
  have h₀ (v : V) : v ∈ P₀ ↔ v ∈ P ∧ ¬ (v ∈ M ∧ ∃ i, T i = v) := Finset.mem_filter
  have hW : W ⊆ C ∪ P := Finset.union_subset_union (Finset.Subset.refl _) (Finset.filter_subset _ _)
  have hCount (v : V) (hv : v ∈ P) : (charge v).card ≤ 1 := by
    by_cases hM : v ∈ M
    · have hIm := ((hm v).mp hM).2
      have hMax := hD v
      simp only [charge,hM,if_true,Finset.card_sdiff_of_subset (hSub v),hI]
      omega
    · have hSmall : ¬ 2 ≤ (into v).card := fun h => hM ((hm v).mpr ⟨hv,h⟩)
      simp only [charge,hM,if_false]
      omega
  have hMarkedZero (i : Fin k × Bool) (hi : T i ∈ M) : (charge (T i)).card = 0 := by
    have hIm := ((hm (T i)).mp hi).2
    simp only [charge,hi,if_true,Finset.card_sdiff_of_subset (hSub _),hI,hTD]
    omega
  have pick (e : E) (he : e ∈ G.boundaryOn A W) :
      ∃ v ∈ P₀, ∃ b : Bool, (e,b) ∈ charge v := by
    obtain ⟨b,hb,hB⟩ := G.oriented_edge_on_boundary he
    have heA := (G.mem_boundaryOn.mp he).1
    have inc (d : Bool) : (e,d) ∈ allI (G.vertex e d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨heA,Finset.mem_univ _⟩,rfl⟩
    have hOutC : G.vertex e (!b) ∉ C := fun h => hB (Finset.mem_union_left M h)
    have hOutM : G.vertex e (!b) ∉ M := fun h => hB (Finset.mem_union_right C h)
    rcases Finset.mem_union.mp hb with hBC | hBM
    · have hBPa := hPortal e heA b hBC hOutC
      refine ⟨_,(h₀ _).mpr ⟨hBPa,fun h => hOutM h.1⟩,!b,?_⟩
      rw [show charge (G.vertex e (!b)) = into (G.vertex e (!b)) from if_neg hOutM]
      exact Finset.mem_filter.mpr ⟨inc (!b),by simpa only [Bool.not_not] using hBC⟩
    · have hh : (e,b) ∈ charge (G.vertex e b) := by
        rw [show charge (G.vertex e b) = allI (G.vertex e b) \ into (G.vertex e b) from if_pos hBM]
        exact Finset.mem_sdiff.mpr ⟨inc b,fun h => hOutC (Finset.mem_filter.mp h).2⟩
      refine ⟨_,(h₀ _).mpr ⟨((hm _).mp hBM).1,?_⟩,b,hh⟩
      rintro ⟨hM,i,hi⟩
      have hc := hMarkedZero i (hi.symm ▸ hM)
      have hPos := Finset.card_pos.mpr ⟨(e,b),hh⟩
      rw [hi] at hc
      omega
  let assign (e : ↥(G.boundaryOn A W)) : ↥P₀ :=
    ⟨(pick e.val e.property).choose,(pick e.val e.property).choose_spec.1⟩
  have hInj : Function.Injective assign := by
    intro e f h
    apply Subtype.ext
    by_contra hn
    have heq : (assign e).val = (assign f).val := congrArg Subtype.val h
    obtain ⟨b,hb⟩ := (pick e.val e.property).choose_spec.2
    obtain ⟨c,hc⟩ := (pick f.val f.property).choose_spec.2
    have hb' : (e.val,b) ∈ charge (assign e).val := hb
    have hc' : (f.val,c) ∈ charge (assign e).val := heq.symm ▸ hc
    have hNe : (e.val,b) ≠ (f.val,c) := fun he => hn (congrArg Prod.fst he)
    have hBig := Finset.one_lt_card.mpr ⟨_,hb',_,hc',hNe⟩
    have hSm := hCount (assign e).val ((h₀ _).mp (assign e).property).1
    omega
  have hLe : (G.boundaryOn A W).card ≤ P₀.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective assign hInj
  have hP₀ : P₀ ⊆ P := Finset.filter_subset _ _
  have hBound := hLe.trans ((Finset.card_le_card hP₀).trans hP)
  have hOutside : ∃ i, T i ∉ C ∪ P := by
    by_contra! h
    let f (i : Fin k × Bool) : ↥P :=
      ⟨T i,(Finset.mem_union.mp (h i)).resolve_left (hTC i)⟩
    have hf : Function.Injective f := fun i j h => hT (congrArg Subtype.val h)
    have hCard := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] at hCard
    omega
  obtain ⟨i,hi⟩ := hOutside
  obtain ⟨u,hu⟩ := hC
  have hUW : u ∈ W := Finset.mem_union_left M hu
  have hiW : T i ∉ W := fun h => hi (hW h)
  have hGe := G.boundaryOn_card_ge_two_of_reachable hBr (hConn (T i) u) hiW hUW
  have hMarked (i : Fin k × Bool) (hIn : T i ∈ W) : T i ∈ P ∧ T i ∉ P₀ := by
    have hM := (Finset.mem_union.mp hIn).resolve_left (hTC i)
    exact ⟨((hm _).mp hM).1,fun h => ((h₀ _).mp h).2 ⟨hM,i,rfl⟩⟩
  have hFew (i j : Fin k × Bool) (hi : T i ∈ W) (hj : T j ∈ W) : i = j := by
    by_contra h
    have hNe : T i ≠ T j := fun hEq => h (hT hEq)
    have hi' := hMarked i hi
    have hj' := hMarked j hj
    have hAdd : insert (T i) (insert (T j) P₀) ⊆ P :=
      Finset.insert_subset hi'.1 (Finset.insert_subset hj'.1 hP₀)
    have hMiss : T i ∉ insert (T j) P₀ := fun hm =>
      (Finset.mem_insert.mp hm).elim hNe hi'.2
    have hIns := Finset.card_le_card hAdd
    rw [Finset.card_insert_of_notMem hMiss,Finset.card_insert_of_notMem hj'.2] at hIns
    omega
  have hTerminal (i : Fin k × Bool) (hi : T i ∈ W) :
      (G.boundaryOn A W).card = 2 := by
    have hTi := hMarked i hi
    have hLe' := Finset.card_le_card (Finset.insert_subset hTi.1 hP₀)
    rw [Finset.card_insert_of_notMem hTi.2] at hLe'
    omega
  have hGoodConn : G.ConnectedOn A (Finset.univ : Finset V) := by
    letI : Nonempty (↑((Finset.univ : Finset V) : Set V)) :=
      ⟨⟨u,Finset.mem_univ _⟩⟩
    refine ⟨?_⟩
    intro x y
    obtain ⟨p⟩ := hConn x.val y.val
    exact ⟨p.induce (↑(Finset.univ : Finset V) : Set V) (fun _ _ => Finset.mem_univ _)⟩
  have hProper : W ⊂ (Finset.univ : Finset V) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ W,
      fun h => hiW (h.symm ▸ Finset.mem_univ _)⟩
  have hConnected := G.connectedOn_inside_of_small_boundary hGoodConn hBr ⟨u,hUW⟩ hProper hBound
  refine ⟨W,Finset.subset_union_left,hW,hConnected,hBound,hFew,hTerminal,?_⟩
  intro v hv hTall
  exact Finset.mem_union_right C ((hm v).mpr ⟨hv,hTall⟩)

def NoContractibleMarkedShore {k : ℕ} (A : Finset E) (T : PairTerminals V k) : Prop :=
  ∀ W : Finset V, G.ConnectedOn (G.edgesInside A W) W →
    (G.boundaryOn A W).card ≤ 3 →
    (∀ i j, T i ∈ W → T j ∈ W → i = j) →
    (∀ i, T i ∈ W → (G.boundaryOn A W).card = 2) → W.card ≤ 1

/-- In a reduced obstruction, a small-portal cell has at most one
private vertex, and none of its portals has more than one incident
edge into that private part. -/
theorem portal_bag_small_of_noContractibleMarkedShore
    {A : Finset E} {C P : Finset V} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k) (hCP : Disjoint C P) (hP : P.card ≤ 3)
    (hPortal : ∀ e ∈ A, ∀ b, G.vertex e b ∈ C → G.vertex e (!b) ∉ C →
      G.vertex e (!b) ∈ P)
    (hConn : (G.underlyingOn (↑A : Set E)).Connected)
    (hBr : G.BridgelessOn A) (hD : ∀ v, G.subgraphDegree A v ≤ 3)
    (hT : Function.Injective T) (hTD : ∀ i, G.subgraphDegree A (T i) = 2)
    (hTC : ∀ i, T i ∉ C) (hMin : G.NoContractibleMarkedShore A T) :
    C.card ≤ 1 ∧ ∀ v ∈ P, (G.portalIncidences A C v).card ≤ 1 := by
  by_cases hN : C.Nonempty
  · obtain ⟨W,hCW,_,hConnW,hBound,hFew,hCut,hPortalW⟩ :=
      G.exists_small_contractible_shore_of_portal_bag hk hN hP hPortal hConn hBr hD hT hTD hTC
    have hSm := hMin W hConnW hBound hFew hCut
    refine ⟨(Finset.card_le_card hCW).trans hSm,?_⟩
    intro v hv
    by_contra! h
    obtain ⟨w,hw⟩ := hN
    have hne : v ≠ w := fun he => Finset.disjoint_left.mp hCP (he.symm ▸ hw) hv
    have hBig := Finset.one_lt_card.mpr ⟨v,hPortalW v hv (by omega),w,hCW hw,hne⟩
    omega
  · have hC : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hN
    simp [hC,portalIncidences]

end Flow8.SignedGraph
