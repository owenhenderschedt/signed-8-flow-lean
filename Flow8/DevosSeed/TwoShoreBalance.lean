import Flow8.DevosSeed.Shrubbery

/-! Switch two balanced shores independently, then choose their relative
sign to make one joining edge positive. This is the sign normalization
used in Claim 3 of DeVos et al. Lemma 6.13. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [DecidableEq V]
variable (G : SignedGraph V E)

private theorem signs_product (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha,hb]

private theorem signs_make_opp (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ a + k * b = 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨-1,Or.inr rfl,by decide⟩
  · exact ⟨1,Or.inl rfl,by decide⟩
  · exact ⟨1,Or.inl rfl,by decide⟩
  · exact ⟨-1,Or.inr rfl,by decide⟩

variable [Fintype V] [DecidableEq E]

/-- If both shores of a two-cut are balanced, one of the two crossing
edges can be removed so that the whole remaining selected support is
balanced. Either crossing edge can be the positive one that is kept. -/
theorem balanced_erase_of_two_balanced_shores (A : Finset E) (S : Finset V)
    (hIn : G.BalancedOn (G.edgesInside A S))
    (hOut : G.BalancedOn (G.edgesInside A (Finset.univ \ S)))
    (p q : E) (hpq : p ≠ q) (hcut : G.boundaryOn A S = {p,q}) :
    G.BalancedOn (A.erase q) := by
  classical
  obtain ⟨s,hs,hsp⟩ := hIn
  obtain ⟨t,ht,htp⟩ := hOut
  have hp : p ∈ G.boundaryOn A S := by simp [hcut]
  have hc := (G.mem_boundaryOn.mp hp).2
  have hor : ∃ b : Bool, G.vertex p b ∈ S ∧ G.vertex p (!b) ∉ S := by
    by_cases h0 : G.vertex p false ∈ S
    · exact ⟨false,h0,fun hh => hc (propext ⟨fun _ => hh,fun _ => h0⟩)⟩
    · have h1 : G.vertex p true ∈ S := by
        by_contra hn
        exact hc (propext ⟨fun z => (h0 z).elim, fun z => (hn z).elim⟩)
      exact ⟨true,h1,h0⟩
  obtain ⟨b,hb,hbf⟩ := hor
  let c₀ := s (G.vertex p b) * G.sign p b
  let c₁ := t (G.vertex p (!b)) * G.sign p (!b)
  obtain ⟨k,hk,hkEq⟩ := signs_make_opp c₀ c₁
    (signs_product _ _ (hs _) (G.sign_eq _ _))
    (signs_product _ _ (ht _) (G.sign_eq _ _))
  let sw (v : V) := if v ∈ S then s v else k * t v
  refine ⟨sw,fun v => ?_,fun e he => ?_⟩
  · by_cases hv : v ∈ S
    · simpa [sw,hv] using hs v
    · simpa [sw,hv] using signs_product _ _ hk (ht v)
  · by_cases heq : e = p
    · subst e
      cases b
      · change G.vertex p true ∉ S at hbf
        simpa [c₀,c₁,compatible,sw,hb,hbf,mul_assoc] using hkEq
      · change G.vertex p false ∉ S at hbf
        simpa [c₀,c₁,compatible,sw,hb,hbf,mul_assoc,add_comm] using hkEq
    · have hret := (Finset.mem_erase.mp he).2
      have hnq := (Finset.mem_erase.mp he).1
      have hn : e ∉ G.boundaryOn A S := by simp [hcut,heq,hnq]
      have hSame : (G.vertex e false ∈ S) = (G.vertex e true ∈ S) := by
        by_contra hh
        exact hn (G.mem_boundaryOn.mpr ⟨hret,hh⟩)
      by_cases h0 : G.vertex e false ∈ S
      · have h1 : G.vertex e true ∈ S := hSame ▸ h0
        have hInternal := G.mem_edgesInside.mpr ⟨hret,h0,h1⟩
        simpa [compatible,sw,h0,h1] using hsp e hInternal
      · have h1 : G.vertex e true ∉ S := hSame ▸ h0
        have hInternal : e ∈ G.edgesInside A (Finset.univ \ S) := by
          simp [G.mem_edgesInside,hret,h0,h1]
        have h := htp e hInternal
        unfold compatible at h
        simpa [compatible,sw,h0,h1,mul_assoc,mul_add] using congrArg (fun x : ℤ => k*x) h

/-- If the full selected support is unbalanced in this situation,
exactly one edge survives as negative after a switch, and it belongs
to the specified two-cut. -/
theorem switch_single_negative_of_two_balanced_shores (A : Finset E) (S : Finset V)
    (hIn : G.BalancedOn (G.edgesInside A S))
    (hOut : G.BalancedOn (G.edgesInside A (Finset.univ \ S)))
    (hcut : (G.boundaryOn A S).card = 2)
    (hUnbalanced : ¬ G.BalancedOn A) :
    ∃ q ∈ G.boundaryOn A S, ∃ s : V → ℤ,
      (∀ v, s v = 1 ∨ s v = -1) ∧
      ∀ e ∈ A, (G.switchBy s).negative e ↔ e = q := by
  classical
  obtain ⟨p,q,hpq,hEq⟩ := Finset.card_eq_two.mp hcut
  obtain ⟨s,hs,hS⟩ := G.balanced_erase_of_two_balanced_shores A S hIn hOut p q hpq hEq
  refine ⟨q,by simp [hEq],s,hs,fun e he => ?_⟩
  have good (f : E) (hf : f ∈ A) (hn : f ≠ q) : ¬ (G.switchBy s).negative f := by
    apply (G.compatible_iff_switchBy_positive s hs f).mp
    exact hS f (Finset.mem_erase.mpr ⟨hn,hf⟩)
  constructor
  · intro h
    by_contra hn
    exact good e he hn h
  · rintro rfl
    by_contra hn
    apply hUnbalanced
    refine ⟨s,hs,?_⟩
    intro f hf
    apply (G.compatible_iff_switchBy_positive s hs f).mpr
    by_cases h : f = e
    · simpa [h] using hn
    · exact good f hf h

end Flow8.SignedGraph
