import Flow8.DevosSeed.LinkageK23LargeCuts
import Flow8.DevosSeed.LinkageCapGlue
import Flow8.DevosSeed.ClaimEight

/-! The prescribed degree-two form of Watkins–Mesner for loopless
subcubic incidence multigraphs. Cut sides are capped only when each
contains at least two vertices. The base case handles all singleton
two-cuts without smoothing parallel edges. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u

private theorem degreeTwoK23_aux (n : ℕ) :
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : SignedGraph V E) (A : Finset E) (W : Finset V), W.card = n →
    (∀ e ∈ A, ∀ b, G.vertex e b ∈ W) →
    (∀ X ⊂ W, X.Nonempty → 2 ≤ (G.boundaryOn A X).card) →
    (∀ e ∈ A, G.vertex e false ≠ G.vertex e true) →
    (∀ v, G.subgraphDegree A v ≤ 3) →
    ∀ (t : Fin 3 → V), Function.Injective t → (∀ j, G.subgraphDegree A (t j) = 2) →
      (¬ ∃ C ⊆ A, ∃ X, G.CircuitOn C X ∧ ∀ j, t j ∈ X) →
      Nonempty (G.K23LayoutOn A t) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ _ G A W hN hEnds hCut hLoop hDeg t hInj hTwo hNo
    classical
    by_cases hLarge : ∀ S ⊆ W, 2 ≤ S.card → 2 ≤ (W \ S).card →
        3 ≤ (G.boundaryOn A S).card
    · exact G.k23_of_no_large_two_cut hEnds hCut hLarge hLoop hDeg t hInj hTwo hNo
    have htW (j : Fin 3) : t j ∈ W := by
      obtain ⟨d⟩ := G.exists_degreeTwoIncidence hLoop (hTwo j)
      exact d.fst_at ▸ hEnds d.first d.fst_mem d.fst_end
    have comp_strict {S : Finset V} (hS : S ⊆ W) (hPos : 2 ≤ S.card) : W \ S ⊂ W := by
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
        ⟨x,hS hx,fun hh => (Finset.mem_sdiff.mp hh).2 hx⟩
    have comp_comp {S : Finset V} (hS : S ⊆ W) : W \ (W \ S) = S := by
      ext x
      simp only [Finset.mem_sdiff,not_and,not_not]
      exact ⟨fun h => h.2 h.1,fun h => ⟨hS h,fun _ => h⟩⟩
    have solve {S : Finset V} (hS : S ⊂ W) (hSizeS : 2 ≤ S.card)
        (hSizeT : 2 ≤ (W \ S).card) (hBorder : (G.boundaryOn A S).card = 2)
        (i j : Fin 3) (hij : i ≠ j) (hi : t i ∈ S) (hj : t j ∈ S) :
        Nonempty (G.K23LayoutOn A t) := by
      let T := W \ S
      let H := G.capGraph S
      let F := G.capSupport A S
      let U := capVertices S
      let s := capVertex S ∘ t
      have hAtMost (a b : Fin 3) (ha : t a ∈ T) (hb : t b ∈ T) : a = b := by
        by_contra hab
        have haS : t a ∉ S := (Finset.mem_sdiff.mp ha).2
        have hbS : t b ∉ S := (Finset.mem_sdiff.mp hb).2
        have hai : a ≠ i := fun h => haS (h.symm ▸ hi)
        have haj : a ≠ j := fun h => haS (h.symm ▸ hj)
        have hbi : b ≠ i := fun h => hbS (h.symm ▸ hi)
        have hbj : b ≠ j := fun h => hbS (h.symm ▸ hj)
        have hc : ({a,b,i,j} : Finset (Fin 3)).card = 4 := by
          simp [hab,hai,haj,hbi,hbj,hij,Finset.card_insert_of_notMem]
        have hLe := Finset.card_le_univ (s := ({a,b,i,j} : Finset (Fin 3)))
        simp [hc] at hLe
      have hSInj : Function.Injective s := by
        intro a b hab
        change capVertex S (t a) = capVertex S (t b) at hab
        by_cases ha : t a ∈ S
        · rw [capVertex_eq_some.mpr ⟨rfl,ha⟩] at hab
          exact (hInj (capVertex_eq_some.mp hab.symm).1).symm
        · rw [capVertex_eq_none.mpr ha] at hab
          have hb := capVertex_eq_none.mp hab.symm
          exact hAtMost a b (Finset.mem_sdiff.mpr ⟨htW a,ha⟩) (Finset.mem_sdiff.mpr ⟨htW b,hb⟩)
      have hCapTwo (j : Fin 3) : H.subgraphDegree F (s j) = 2 := by
        change H.subgraphDegree F (capVertex S (t j)) = 2
        by_cases hj : t j ∈ S
        · rw [capVertex_eq_some.mpr ⟨rfl,hj⟩,G.subgraphDegree_capGraph_some A S (t j) hj]
          exact hTwo j
        · rw [capVertex_eq_none.mpr hj,G.subgraphDegree_capGraph_none A S,hBorder]
      have hNot : ¬ ∃ C ⊆ F, ∃ Y, H.CircuitOn C Y ∧ ∀ j, s j ∈ Y := by
        rintro ⟨C,hC,Y,hCirc,hY⟩
        apply hNo
        by_cases hRoot : none ∈ Y
        · have hT : T ⊂ W := comp_strict hS.le hSizeS
          have hBorderT : (G.boundaryOn A T).card = 2 := by
            rw [show G.boundaryOn A T = G.boundaryOn A S from G.boundaryOn_complement_on hEnds]
            exact hBorder
          obtain ⟨D,hD,Z,hDcir,hZ,hMark⟩ :=
            G.exists_cap_circuit_with_marks_on_single_mark_side t hEnds hCut hLoop hDeg
              hTwo hT hBorderT hAtMost
          obtain ⟨p⟩ := G.exists_boundaryPair hBorder
          obtain ⟨Q,hQ,U,hU,hUV⟩ :=
            p.glue_cap_circuits G hEnds hLoop hDeg hCirc hC hRoot hDcir hD hZ
          refine ⟨Q,hQ,U,hU,fun j => hUV (t j) ?_⟩
          by_cases hj : t j ∈ S
          · apply Or.inl
            simpa only [s,Function.comp_apply,capVertex_eq_some.mpr ⟨rfl,hj⟩] using (hY j)
          · exact Or.inr (hMark j (Finset.mem_sdiff.mpr ⟨htW j,hj⟩))
        · obtain ⟨Q,hQ,U,hU,hLift⟩ := G.lift_cap_circuit_avoiding_root hDeg hCirc hC hRoot
          refine ⟨Q,hQ,U,hU,fun j => hLift (t j) ?_⟩
          have hj : t j ∈ S := by
            by_contra hn
            exact hRoot (by simpa only [s,Function.comp_apply,capVertex_eq_none.mpr hn] using (hY j))
          simpa only [s,Function.comp_apply,capVertex_eq_some.mpr ⟨rfl,hj⟩] using (hY j)
      have hSmall : U.card < n := by
        change (capVertices S).card < n
        rw [card_capVertices]
        rw [Finset.card_sdiff_of_subset hS.le] at hSizeT
        omega
      obtain ⟨Q⟩ := ih U.card hSmall (Option V) E H F U rfl
        (fun e _ b => G.capGraph_support_ends S e b) (G.capGraph_cut_ge_two hEnds hS hCut)
        (G.capGraph_loopless S hLoop) (G.capGraph_subcubic hDeg (by omega))
        s hSInj hCapTwo hNot
      exact ⟨Q.pullback_cap G⟩
    push Not at hLarge
    obtain ⟨S,hSW,hS₂,hT₂,hLess⟩ := hLarge
    let T := W \ S
    have hT : T ⊂ W := comp_strict hSW hS₂
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card from (by decide : 0 < 2).trans_le hT₂)
    have hS : S ⊂ W := (Finset.ssubset_iff_of_subset hSW).mpr ⟨x,(Finset.mem_sdiff.mp hx).1,
      (Finset.mem_sdiff.mp hx).2⟩
    have hLower := hCut S hS (Finset.card_pos.mp (by omega))
    have hBorder : (G.boundaryOn A S).card = 2 := by omega
    let c : Fin 3 → Bool := fun j => decide (t j ∈ S)
    have hn : ¬ Function.Injective c := by
      intro h
      have hh := Fintype.card_le_of_injective c h
      simp at hh
    obtain ⟨i,j,hc,hij⟩ := Function.not_injective_iff.mp hn
    have hc' : t i ∈ S ↔ t j ∈ S := decide_eq_decide.mp hc
    by_cases hi : t i ∈ S
    · exact solve hS hS₂ hT₂ hBorder i j hij hi (hc'.mp hi)
    · have hj : t j ∉ S := fun h => hi (hc'.mpr h)
      have hComp : 2 ≤ (W \ T).card := by
        change 2 ≤ (W \ (W \ S)).card
        rw [comp_comp hSW]
        exact hS₂
      have hBorderT : (G.boundaryOn A T).card = 2 := by
        rw [show G.boundaryOn A T = G.boundaryOn A S from G.boundaryOn_complement_on hEnds]
        exact hBorder
      exact solve hT hT₂ hComp hBorderT i j hij (Finset.mem_sdiff.mpr ⟨htW i,hi⟩)
        (Finset.mem_sdiff.mpr ⟨htW j,hj⟩)

/-- The concrete subcubic, degree-two terminal case of Watkins–Mesner
used in Claim 8 of the balanced mod-six proof. -/
theorem degreeTwoK23 : DegreeTwoK23Theorem.{u} := by
  intro V E _ _ _ _ G A W
  exact degreeTwoK23_aux W.card V E G A W rfl

end Flow8.SignedGraph
