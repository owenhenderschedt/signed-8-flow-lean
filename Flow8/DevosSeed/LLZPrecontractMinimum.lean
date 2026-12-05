import Flow8.DevosSeed.LLZPrecontractRoutes

/-! A positive contraction of a minimum signature is again minimum
and retains exactly all negative edge IDs. -/
namespace Flow8.SignedGraph

open scoped BigOperators
open Flow8.DevosSeed.LinkageObstruction
set_option linter.unusedSectionVars false
universe u
variable {V E W : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E}

theorem SupportContraction.negative_count_switch_pullback
    {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R)
    (hPos : ∀ e ∈ A, e ∉ R → ¬ G.negative e) (s : W → Bool) :
    ((quotientBy G owner R).switchBool s).negEdges.card =
      (G.switchBool (s ∘ owner)).negCount A := by
  classical
  let K := G.switchBool (s ∘ owner)
  let Q := (quotientBy G owner R).switchBool s
  have hN (e : ↥R) : Q.negative e ↔ K.negative e.val := Iff.rfl
  have hKeep (e : E) (heA : e ∈ A) (heN : K.negative e) : e ∈ R := by
    by_contra hDel
    have hEq := congrArg s (h.deletedInternal e heA hDel)
    have hn := hPos e heA hDel
    unfold K negative switchBool at heN
    simp only [Function.comp_apply] at heN
    rw [hEq] at heN
    cases hb : s (owner (G.vertex e true)) <;>
      cases h₀ : G.outward e false <;> cases h₁ : G.outward e true <;>
      simp [negative,hb,h₀,h₁] at hn heN
  change Q.negEdges.card = (A.filter K.negative).card
  apply Finset.card_bij (fun (e : ↥R) _ => e.val)
  · intro e he
    exact Finset.mem_filter.mpr ⟨h.retained_subset e.property,(hN e).mp ((Q.mem_negEdges e).mp he)⟩
  · intro e _ f _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨heA,heN⟩ := Finset.mem_filter.mp he
    let f : ↥R := ⟨e,hKeep e heA heN⟩
    exact ⟨f,(Q.mem_negEdges f).mpr ((hN f).mpr heN),rfl⟩

theorem SupportContraction.isMinimumSignature_positive_quotient
    {A R : Finset E} {owner : V → W}
    (h : G.SupportContraction A owner R)
    (hPos : ∀ e ∈ A, e ∉ R → ¬ G.negative e)
    (hm : G.IsMinimumSignatureOn A) :
    (quotientBy G owner R).IsMinimumSignature := by
  intro s
  have h₀ := h.negative_count_switch_pullback hPos (fun _ => false)
  simp only [switchBool_false] at h₀
  change (quotientBy G owner R).negEdges.card = (G.switchBool (fun _ => false)).negCount A at h₀
  rw [G.switchBool_false] at h₀
  rw [h₀,h.negative_count_switch_pullback hPos]
  exact hm (s ∘ owner)

end Flow8.SignedGraph
