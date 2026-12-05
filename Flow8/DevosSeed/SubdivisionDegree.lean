import Flow8.DevosSeed.EdgeSubdivision

/-! The incidence bijection for a one-edge subdivision at a kept vertex. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E W J : Type*} [Fintype E] [Fintype J]
variable [DecidableEq V] [DecidableEq W] [DecidableEq E]
variable (G : SignedGraph V E) (H : SignedGraph W J)

theorem degree_keep_of_subdivision
    (vert : V ↪ W) (edge : E ↪ J) (cut : E) (side : Bool)
    (mid : W) (extra : J) (extraSide : Bool)
    (hV : ∀ v, vert v ≠ mid) (hE : ∀ f, edge f ≠ extra)
    (hC : ∀ f, f = extra ∨ ∃ e, edge e = f)
    (hEnd : ∀ f b, H.vertex (edge f) b = if f = cut ∧ b = side then mid else vert (G.vertex f b))
    (hX : H.vertex extra extraSide = vert (G.vertex cut side))
    (hY : H.vertex extra (!extraSide) = mid) (v : V) :
    H.degree (vert v) = G.degree v := by
  classical
  symm
  unfold degree
  let phi (d : Incidence E) : Incidence J :=
    if d = (cut,side) then (extra,extraSide) else (edge d.1,d.2)
  apply Finset.card_bij (fun d _ => phi d)
  · rintro ⟨f,b⟩ hf
    have hf' : G.vertex f b = v := (Finset.mem_filter.mp hf).2
    have hf'' : H.atVertex (phi (f,b)) = vert v := by
      by_cases h : (f,b) = (cut,side)
      · have h₀ : f = cut := congrArg Prod.fst h
        have h₁ : b = side := congrArg (fun a : Incidence E => a.2) h
        change H.vertex (phi (f,b)).1 (phi (f,b)).2 = _
        simp only [phi,h,if_pos]
        rw [hX,← h₀,← h₁,hf']
      · have hn : ¬ (f = cut ∧ b = side) := fun h' => h (Prod.ext h'.1 h'.2)
        change H.vertex (phi (f,b)).1 (phi (f,b)).2 = _
        have hh : phi (f,b) = (edge f,b) := if_neg h
        rw [hh]
        change H.vertex (edge f) b = vert v
        rw [hEnd,if_neg hn,hf']
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf''⟩
  · rintro a ha b hb heq
    by_cases hA : a = (cut,side) <;> by_cases hB : b = (cut,side)
    · exact hA.trans hB.symm
    · obtain h := congrArg (fun d : Incidence J => d.1) heq
      simp only [phi,if_pos hA,if_neg hB] at h
      exact (hE _ h.symm).elim
    · obtain h := congrArg (fun d : Incidence J => d.1) heq
      simp only [phi,if_neg hA,if_pos hB] at h
      exact (hE _ h).elim
    · simp only [phi,if_neg hA,if_neg hB,Prod.mk.injEq] at heq
      exact Prod.ext (edge.injective heq.1) heq.2
  · rintro ⟨d,b⟩ hd
    have hD : H.vertex d b = vert v := (Finset.mem_filter.mp hd).2
    rcases hC d with rfl | ⟨f,hEq⟩
    · have hB : b = extraSide := by
        by_contra hn
        have heq : b = !extraSide := by cases b <;> cases extraSide <;> simp_all
        apply hV v
        rw [heq,hY] at hD
        exact hD.symm
      subst b
      have hOld : G.vertex cut side = v := vert.injective (hX.symm.trans hD)
      exact ⟨(cut,side),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOld⟩,by simp [phi]⟩
    · subst d
      have hn : ¬ (f = cut ∧ b = side) := by
        intro h
        rw [hEnd,if_pos h] at hD
        exact hV v hD.symm
      rw [hEnd,if_neg hn] at hD
      have h := vert.injective hD
      refine ⟨(f,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
      have hn' : (f,b) ≠ (cut,side) := fun h => hn (Prod.mk.inj h)
      simp [phi,hn']

end Flow8.SignedGraph
