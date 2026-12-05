import Flow8.DevosSeed.LinkageK23Base

namespace Flow8.SignedGraph

open scoped BigOperators
set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

/-- If two degree-two vertices are joined by an edge, their pair has
boundary at most two. -/
theorem degreeTwo_adjacent_pair_cut_le_two {A : Finset E} {e : E}
    (he : e ∈ A) (b : Bool) {u v : V} (hu : G.vertex e b = u)
    (hv : G.vertex e (!b) = v) (huv : u ≠ v)
    (hu₂ : G.subgraphDegree A u = 2) (hv₂ : G.subgraphDegree A v = 2) :
    (G.boundaryOn A {u,v}).card ≤ 2 := by
  classical
  have hE : e ∈ G.edgesInside A {u,v} := by
    apply G.mem_edgesInside.mpr
    refine ⟨he,?_,?_⟩ <;> cases b <;> simp_all
  have hPos := Finset.card_pos.mpr ⟨e,hE⟩
  have hs := G.sum_subgraphDegree_eq_inside_boundary A {u,v}
  rw [Finset.sum_insert (by simpa using huv),Finset.sum_singleton,hu₂,hv₂] at hs
  omega

/-- Degree-two-terminal Watkins–Mesner when no two-edge cut has two
vertices on both shores. The singleton cuts require no suppression. -/
theorem k23_of_no_large_two_cut {A : Finset E} {W : Finset V}
    (hEnds : ∀ e ∈ A, ∀ b, G.vertex e b ∈ W)
    (hCut : ∀ X ⊂ W, X.Nonempty → 2 ≤ (G.boundaryOn A X).card)
    (hLarge : ∀ X ⊆ W, 2 ≤ X.card → 2 ≤ (W \ X).card → 3 ≤ (G.boundaryOn A X).card)
    (hLoop : ∀ e ∈ A, G.vertex e false ≠ G.vertex e true)
    (hDeg : ∀ v, G.subgraphDegree A v ≤ 3) (t : Fin 3 → V)
    (hInj : Function.Injective t) (hTwo : ∀ j, G.subgraphDegree A (t j) = 2)
    (hNo : ¬ ∃ C ⊆ A, ∃ X, G.CircuitOn C X ∧ ∀ j, t j ∈ X) :
    Nonempty (G.K23LayoutOn A t) := by
  classical
  have hNe := G.three_terminal_nonadjacent hEnds hCut hLoop hDeg t hTwo hNo
  let d (j : Fin 3) := Classical.choice (G.exists_degreeTwoIncidence hLoop (hTwo j))
  let p (j : Fin 3) := (d j).first
  have htW (j : Fin 3) : t j ∈ W := (d j).fst_at ▸ hEnds (p j) (d j).fst_mem (d j).fst_end
  have hAB {e : E} (he : e ∈ A) (b : Bool) : G.vertex e b ≠ G.vertex e (!b) := by
    cases b
    · exact hLoop e he
    · exact (hLoop e he).symm
  have hOther (j k : Fin 3) : G.vertex (p j) (!(d j).fst_end) ≠ t k := by
    by_cases hjk : j = k
    · subst k
      exact fun h => hAB (d j).fst_mem _ ((d j).fst_at.trans h.symm)
    · exact hNe j k hjk (p j) (d j).fst_mem _ (d j).fst_at
  have hPick : Function.Injective p := by
    intro i j hp
    by_contra hn
    have hSame : G.vertex (p i) (d j).fst_end = t j := by rw [hp]; exact (d j).fst_at
    have hBits : (d j).fst_end = !(d i).fst_end := by
      have hne : (d j).fst_end ≠ (d i).fst_end := by
        intro h
        rw [h,(d i).fst_at] at hSame
        exact hn (hInj hSame)
      exact Bool.eq_not_of_ne hne
    rw [hBits] at hSame
    exact hOther i j hSame
  have hW₄ : 4 ≤ W.card := by
    let T := Finset.univ.image t
    let q := G.vertex (p 0) (!(d 0).fst_end)
    have hq : q ∉ T := by
      intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact hOther 0 j hj.symm
    have hT : T.card = 3 := by simp [T,Finset.card_image_of_injective _ hInj]
    have hSub : insert q T ⊆ W := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hEnds _ (d 0).fst_mem _
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
        exact htW j
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_insert_of_notMem hq,hT] at hCard
    exact hCard
  have hAdj₂ {e : E} (he : e ∈ A) (b : Bool)
      (h₁ : G.subgraphDegree A (G.vertex e b) = 2)
      (h₂ : G.subgraphDegree A (G.vertex e (!b)) = 2) : False := by
    let u := G.vertex e b
    let v := G.vertex e (!b)
    let S : Finset V := {u,v}
    have hNE : u ≠ v := hAB he b
    have hCard : S.card = 2 := by simp [S,hNE,Finset.card_insert_of_notMem]
    have hS : S ⊆ W := by
      intro x hx
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
      exact hx.elim (fun h => h.symm ▸ hEnds e he b) (fun h => h.symm ▸ hEnds e he (!b))
    have hComp : 2 ≤ (W \ S).card := by rw [Finset.card_sdiff_of_subset hS,hCard]; omega
    have h₃ := hLarge S hS (by omega) hComp
    have h₄ := G.degreeTwo_adjacent_pair_cut_le_two he b rfl rfl hNE h₁ h₂
    change (G.boundaryOn A S).card ≤ 2 at h₄
    omega
  have hSecond (v : V) (hv : (G.boundaryOn A {v}).card = 2) {j : Fin 3}
      (hp : p j ∈ G.boundaryOn A {v}) : v = t j := by
    have hv₂ := (G.boundaryOn_singleton_card_eq_of_no_loop A v hLoop).symm.trans hv
    obtain ⟨ha,b,hb⟩ := (G.mem_boundaryOn_singleton_iff_incident hLoop (p j) v).mp hp
    by_cases h : b = (d j).fst_end
    · exact hb.symm.trans (h.symm ▸ (d j).fst_at)
    · have hh : b = !(d j).fst_end := Bool.eq_not_of_ne h
      have h' : G.subgraphDegree A (G.vertex (p j) (!(d j).fst_end)) = 2 := by
        rw [← hh,hb,hv₂]
      exact (hAdj₂ ha (d j).fst_end ((d j).fst_at.symm ▸ hTwo j) h').elim
  let L := Finset.univ.image p
  have hSmall (v : V) (hv : (G.boundaryOn A {v}).card = 2)
      (hSub : G.boundaryOn A {v} ⊆ L) : False := by
    obtain ⟨a,b,hab,h⟩ := Finset.card_eq_two.mp hv
    have ha : a ∈ G.boundaryOn A {v} := by simp [h]
    have hb : b ∈ G.boundaryOn A {v} := by simp [h]
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hSub ha)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hSub hb)
    have hEq := hInj ((hSecond v hv (hi.symm ▸ ha)).symm.trans (hSecond v hv (hj.symm ▸ hb)))
    exact hab (hi.symm.trans ((congrArg p hEq).trans hj))
  have hLA : L = {p 0,p 1,p 2} := by
    ext e
    simp only [L,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  have hMarkCut (X : Finset V) (hX : X ⊂ W) (hN : X.Nonempty)
      (hSub : G.boundaryOn A X ⊆ {p 0,p 1,p 2}) : 3 ≤ (G.boundaryOn A X).card := by
    by_contra hn
    have hc := hCut X hX hN
    have hTwo : (G.boundaryOn A X).card = 2 := by omega
    have hcL : G.boundaryOn A X ⊆ L := hLA.symm ▸ hSub
    have hNon : 0 < X.card := Finset.card_pos.mpr hN
    have hNR : 0 < (W \ X).card := by
      rw [Finset.card_sdiff_of_subset hX.le]
      have hh := Finset.card_lt_card hX
      omega
    by_cases h₁ : X.card = 1
    · obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp h₁
      exact hSmall v hTwo hcL
    by_cases h₂ : (W \ X).card = 1
    · obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h₂
      have hCompl := G.boundaryOn_complement_on (X := X) hEnds
      rw [hv] at hCompl
      exact hSmall v (hCompl.symm ▸ hTwo) (hCompl.symm ▸ hcL)
    exact hn (hLarge X hX.le (by omega) (by omega))
  have h01 : p 0 ≠ p 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hPick h)
  have h02 : p 0 ≠ p 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hPick h)
  have h12 : p 1 ≠ p 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hPick h)
  rcases G.circuit_through_three_or_marked_cut_of_large_cuts hEnds hLarge hLoop hDeg
    (d 0).fst_mem (d 1).fst_mem (d 2).fst_mem h01 h02 h12 hMarkCut
      with ⟨C,hC,X,hCirc,h₀,h₁,h₂⟩ | ⟨X,hX,hn,hEq⟩
  · exfalso
    apply hNo
    refine ⟨C,hC,X,hCirc,fun j => ?_⟩
    have hMark : p j ∈ C := by
      fin_cases j <;> assumption
    exact (d j).fst_at ▸ hCirc.vertex_mem_of_incident G hMark (d j).fst_end
  · exact G.k23Layout_of_three_terminal_cut t hInj hLoop d hNe (hEq.trans hLA.symm)

end Flow8.SignedGraph
