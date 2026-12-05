import Flow8.DevosSeed.TwoPairReduced

/-! A reduced two-pair obstruction is simple and triangle-free. This allows
rural cells to be realized as subdivisions, stars, or edge contractions. -/

namespace Flow8.SignedGraph

open SimpleGraph
open Flow8.DevosSeed.LinkageObstruction
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem exists_mark_outside_small {k : ℕ} {T : PairTerminals V k} {W : Finset V}
    (hk : 2 ≤ k) (hInj : Function.Injective T) (hSmall : W.card ≤ 3) : ∃ i, T i ∉ W := by
  by_contra! h
  let f (i : Fin k × Bool) : ↥W := ⟨T i,h i⟩
  have hCard := Fintype.card_le_of_injective f (fun i j he => hInj (congrArg Subtype.val he))
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe] at hCard
  omega

/-- A nontrivial shore on at most three vertices that contains at least as
many edges as vertices would allow another contraction. In particular,
this rules out a doubled edge and a triangle. -/
theorem no_dense_small_shore_of_noContractibleMarkedShore
    {A : Finset E} {W : Finset V} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k) (hW : 2 ≤ W.card) (hSmall : W.card ≤ 3)
    (hInside : W.card ≤ (G.edgesInside A W).card)
    (hConn : (G.underlyingOn (↑A : Set E)).Connected)
    (hBr : G.BridgelessOn A) (hD : ∀ v, G.subgraphDegree A v ≤ 3)
    (hT : Function.Injective T) (hTD : ∀ i, G.subgraphDegree A (T i) = 2)
    (hMin : G.NoContractibleMarkedShore A T) : False := by
  classical
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  obtain ⟨i,hi⟩ := exists_mark_outside_small hk hT hSmall
  have hGe := G.boundaryOn_card_ge_two_of_reachable hBr (hConn (T i) u) hi hu
  have hSum := G.sum_subgraphDegree_eq_inside_boundary A W
  have hDegSum (X : Finset V) : ∑ v ∈ X, G.subgraphDegree A v ≤ 3 * X.card := by
    calc
      _ ≤ ∑ _ ∈ X, (3 : ℕ) := Finset.sum_le_sum (fun v _ => hD v)
      _ = _ := by simp [Nat.mul_comm]
  have hBound : (G.boundaryOn A W).card ≤ 3 := by
    have hs := hDegSum W
    omega
  have hCut (j : Fin k × Bool) (hj : T j ∈ W) : (G.boundaryOn A W).card = 2 := by
    have hs := hDegSum (W.erase (T j))
    rw [Finset.card_erase_of_mem hj] at hs
    have hf := Finset.sum_erase_add W (G.subgraphDegree A) hj
    rw [hTD] at hf
    omega
  have hFew (j l : Fin k × Bool) (hj : T j ∈ W) (hl : T l ∈ W) : j = l := by
    by_contra h
    have hDiff : T l ≠ T j := fun e => h (hT e.symm)
    have hl' := Finset.mem_erase.mpr ⟨hDiff,hl⟩
    have hs := hDegSum ((W.erase (T j)).erase (T l))
    rw [Finset.card_erase_of_mem hl',Finset.card_erase_of_mem hj] at hs
    have hf := Finset.sum_erase_add W (G.subgraphDegree A) hj
    have hg := Finset.sum_erase_add (W.erase (T j)) (G.subgraphDegree A) hl'
    rw [hTD] at hf hg
    omega
  letI : Nonempty (↑((Finset.univ : Finset V) : Set V)) := ⟨⟨u,Finset.mem_univ _⟩⟩
  have hUniv : G.ConnectedOn A (Finset.univ : Finset V) := by
    refine ⟨?_⟩
    intro x y
    obtain ⟨p⟩ := hConn x.val y.val
    exact ⟨p.induce _ (fun _ _ => Finset.mem_univ _)⟩
  have hProper : W ⊂ (Finset.univ : Finset V) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ W,fun e => hi (e.symm ▸ Finset.mem_univ _)⟩
  have hCW := G.connectedOn_inside_of_small_boundary hUniv hBr ⟨u,hu⟩ hProper hBound
  have hOne := hMin W hCW hBound hFew hCut
  omega

/-- A chosen edge is the only edge connecting its unordered endpoints. -/
theorem edge_unique_of_noContractibleMarkedShore
    {A : Finset E} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k)
    (hConn : (G.underlyingOn (↑A : Set E)).Connected)
    (hBr : G.BridgelessOn A) (hD : ∀ v, G.subgraphDegree A v ≤ 3)
    (hT : Function.Injective T) (hTD : ∀ i, G.subgraphDegree A (T i) = 2)
    (hMin : G.NoContractibleMarkedShore A T)
    {e f : E} (he : e ∈ A) (hf : f ∈ A) (hLoop : G.vertex e false ≠ G.vertex e true)
    (h₀ : G.vertex f false ∈ ({G.vertex e false,G.vertex e true} : Finset V))
    (h₁ : G.vertex f true ∈ ({G.vertex e false,G.vertex e true} : Finset V)) : f = e := by
  by_contra hNe
  let W : Finset V := {G.vertex e false,G.vertex e true}
  have hW : W.card = 2 := by simp [W,hLoop]
  have heI : e ∈ G.edgesInside A W := G.mem_edgesInside.mpr
    ⟨he,Finset.mem_insert_self _ _,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hfI : f ∈ G.edgesInside A W := G.mem_edgesInside.mpr ⟨hf,h₀,h₁⟩
  have hIn := Finset.one_lt_card.mpr ⟨f,hfI,e,heI,hNe⟩
  exact G.no_dense_small_shore_of_noContractibleMarkedShore (W := W) hk (by omega) (by omega)
    (by omega) hConn hBr hD hT hTD hMin

/-- The three unordered sides of a triangle cannot all exist. -/
theorem triangle_free_of_noContractibleMarkedShore
    {A : Finset E} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k)
    (hConn : (G.underlyingOn (↑A : Set E)).Connected)
    (hBr : G.BridgelessOn A) (hD : ∀ v, G.subgraphDegree A v ≤ 3)
    (hT : Function.Injective T) (hTD : ∀ i, G.subgraphDegree A (T i) = 2)
    (hMin : G.NoContractibleMarkedShore A T)
    {x y z : V} (hxy : (G.underlyingOn (↑A : Set E)).Adj x y)
    (hyz : (G.underlyingOn (↑A : Set E)).Adj y z)
    (hzx : (G.underlyingOn (↑A : Set E)).Adj z x) : False := by
  obtain ⟨hnxy,e,he,b,hxb,hyb⟩ := hxy
  obtain ⟨hnyz,f,hf,c,hyc,hzc⟩ := hyz
  obtain ⟨hnzx,g,hg,d,hzd,hxd⟩ := hzx
  let W : Finset V := {x,y,z}
  have hW : W.card = 3 := by simp [W,hnxy,hnyz,hnzx.symm]
  have hEdge {j : E} {w v : V} (hj : j ∈ A) (a : Bool)
      (hja : G.vertex j a = w) (hjb : G.vertex j (!a) = v)
      (hw : w ∈ W) (hv : v ∈ W) : j ∈ G.edgesInside A W := by
    apply G.mem_edgesInside.mpr
    cases a <;> simp_all
  have hx : x ∈ W := by simp [W]
  have hy : y ∈ W := by simp [W]
  have hz : z ∈ W := by simp [W]
  have heI := hEdge he b hxb hyb hx hy
  have hfI := hEdge hf c hyc hzc hy hz
  have hgI := hEdge hg d hzd hxd hz hx
  have hEnds {a : E} {p q : V} {b c : Bool} (hP : G.vertex a b = p)
      (hQ : G.vertex a (!b) = q) : G.vertex a c = p ∨ G.vertex a c = q := by
    cases b <;> cases c <;> simp_all
  have hef : e ≠ f := by
    rintro rfl
    exact (hEnds (c := !c) hxb hyb).elim (fun h => hnzx (hzc.symm.trans h))
      (fun h => hnyz (h.symm.trans hzc))
  have hfg : f ≠ g := by
    rintro rfl
    exact (hEnds (c := !d) hyc hzc).elim (fun h => hnxy (hxd.symm.trans h))
      (fun h => hnzx (h.symm.trans hxd))
  have heg : e ≠ g := by
    rintro rfl
    exact (hEnds (c := d) hxb hyb).elim (fun h => hnzx (hzd.symm.trans h))
      (fun h => hnyz (h.symm.trans hzd))
  have hEFG : ({e,f,g} : Finset E) ⊆ G.edgesInside A W :=
    Finset.insert_subset heI (Finset.insert_subset hfI (Finset.singleton_subset_iff.mpr hgI))
  have hIn := Finset.card_le_card hEFG
  have hThree : ({e,f,g} : Finset E).card = 3 := by simp [hef,heg,hfg]
  rw [hThree] at hIn
  exact G.no_dense_small_shore_of_noContractibleMarkedShore (W := W) hk (by omega) (by omega)
    (by omega) hConn hBr hD hT hTD hMin

/-- Minimality also removes unmarked vertices of degree at most two:
they can be contracted together with any one of their neighbours. -/
theorem cubic_of_unmarked_noContractibleMarkedShore
    {A : Finset E} {k : ℕ} {T : PairTerminals V k}
    (hk : 2 ≤ k)
    (hConn : (G.underlyingOn (↑A : Set E)).Connected)
    (hBr : G.BridgelessOn A) (hD : ∀ v, G.subgraphDegree A v ≤ 3)
    (hT : Function.Injective T) (hTD : ∀ i, G.subgraphDegree A (T i) = 2)
    (hMin : G.NoContractibleMarkedShore A T)
    (v : V) (hv : ∀ i, T i ≠ v) : G.subgraphDegree A v = 3 := by
  classical
  by_contra hn
  have hvD := hD v
  let i : Fin k × Bool := (⟨0,by omega⟩,false)
  have hAdj : ∃ w, (G.underlyingOn (↑A : Set E)).Adj v w := by
    obtain ⟨p⟩ := hConn v (T i)
    exact ⟨p.snd,p.adj_snd (fun h => hv i h.eq.symm)⟩
  obtain ⟨w,hvw,e,he,b,hvE,hwE⟩ := hAdj
  let W : Finset V := {v,w}
  have hW : W.card = 2 := by simp [W,hvw]
  have hvW : v ∈ W := Finset.mem_insert_self _ _
  have hwW : w ∈ W := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hE : e ∈ G.edgesInside A W := by
    apply G.mem_edgesInside.mpr
    cases b
    · exact ⟨he,hvE.symm ▸ hvW,hwE.symm ▸ hwW⟩
    · exact ⟨he,hwE.symm ▸ hwW,hvE.symm ▸ hvW⟩
  have hIn := Finset.card_pos.mpr ⟨e,hE⟩
  have hSum := G.sum_subgraphDegree_eq_inside_boundary A W
  change (∑ u ∈ ({v,w} : Finset V), G.subgraphDegree A u) = _ at hSum
  rw [Finset.sum_insert (by simpa using hvw),Finset.sum_singleton] at hSum
  have hwD := hD w
  have hBound : (G.boundaryOn A W).card ≤ 3 := by omega
  have hMarks (j : Fin k × Bool) (hj : T j ∈ W) : T j = w :=
    Finset.mem_singleton.mp ((Finset.mem_insert.mp hj).resolve_left (hv j))
  obtain ⟨j,hj⟩ := exists_mark_outside_small hk hT (show W.card ≤ 3 by omega)
  have hGe := G.boundaryOn_card_ge_two_of_reachable hBr (hConn (T j) v) hj hvW
  have hCut (l : Fin k × Bool) (hl : T l ∈ W) : (G.boundaryOn A W).card = 2 := by
    have hd : G.subgraphDegree A w = 2 := hMarks l hl ▸ hTD l
    omega
  letI : Nonempty (↑((Finset.univ : Finset V) : Set V)) := ⟨⟨v,Finset.mem_univ _⟩⟩
  have hUniv : G.ConnectedOn A (Finset.univ : Finset V) := by
    refine ⟨?_⟩
    intro a z
    obtain ⟨p⟩ := hConn a.val z.val
    exact ⟨p.induce _ (fun _ _ => Finset.mem_univ _)⟩
  have hProper : W ⊂ (Finset.univ : Finset V) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ W,fun q => hj (q.symm ▸ Finset.mem_univ _)⟩
  have hCW := G.connectedOn_inside_of_small_boundary hUniv hBr ⟨v,hvW⟩ hProper hBound
  have hOne := hMin W hCW hBound (fun a z ha hz => hT ((hMarks a ha).trans (hMarks z hz).symm)) hCut
  omega

end Flow8.SignedGraph
