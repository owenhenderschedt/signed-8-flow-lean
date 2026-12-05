import Flow8.CutPieceMixed
import Flow8.LightCap

open scoped BigOperators

namespace Flow8.SignedGraph

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : SignedGraph V E)

private theorem light_signed_abs (l : ℤ) (h : Light l) :
    2 ≤ |l| ∧ |l| ≤ 4 ∧ l % 2 = 0 := by
  rcases h with h | h
  · rcases (Int.natAbs_eq_natAbs_iff (b := (2 : ℤ))).mp h with h | h <;>
      subst l <;> decide
  · rcases (Int.natAbs_eq_natAbs_iff (b := (4 : ℤ))).mp h with h | h <;>
      subst l <;> decide

private theorem heavy_signed_abs (s : ℤ) (h : Heavy s) : |s| = 6 ∧ s % 2 = 0 := by
  rcases (Int.natAbs_eq_natAbs_iff (b := (6 : ℤ))).mp h with h | h <;> subst s <;> decide

/-- Mixed extension on the internal graph of a double cut-piece.
Port values are expressed as signed contributions at their incident
vertices. All the factor lifting and parity correction are proved here;
the nonzero modular-six seed is supplied by the stated published theorem. -/
theorem double_mixed_extension (hmod : DeVosBalancedSix.{u})
    (lightAt heavyAt : V) (hne : lightAt ≠ heavyAt)
    (hl hh : ℤ) (hlight : Light hl) (hheavy : Heavy hh)
    (hc : G.underlying.Connected)
    (hUnbalanced : ¬ ∃ s, G.SwitchesPositive Finset.univ s)
    (hcut2 : ∀ Y : Finset V, Y.Nonempty → Y ≠ Finset.univ → 2 ≤ (G.boundary Y).card)
    (hcut3 : ∀ Y : Finset V, Y.Nonempty → Y ≠ Finset.univ →
      lightAt ∉ Y → heavyAt ∉ Y → 3 ≤ (G.boundary Y).card) :
    ∃ z : E → ℤ,
      (∀ v, G.net z v + fixedPair lightAt heavyAt hl hh v = 0) ∧
      (∀ e, InRange 8 (z e)) := by
  classical
  letI : Nontrivial V := ⟨⟨lightAt,heavyAt,hne⟩⟩
  have hNo : ∀ Y : Finset V, (G.boundary Y).card ≠ 1 := by
    intro Y h
    have hY : Y.Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [he,boundary] at h
    have hYP : Y ≠ Finset.univ := by
      intro he
      simp [he,boundary] at h
    have ht := hcut2 Y hY hYP
    omega
  have hcap := G.lightCap_admissible lightAt hc hNo hUnbalanced
  obtain ⟨x, hx, hnet, hpar⟩ :=
    G.heavy_light_seed_with_parity hmod lightAt heavyAt hl hh hlight hheavy hcap
  have hlabs := light_signed_abs hl hlight
  have hhab := heavy_signed_abs hh hheavy
  let F := fixedPair lightAt heavyAt hl hh
  have hLightOrt : F lightAt = hl := by simp [F, fixedPair, hne.symm]
  have hHeavyOrt : F heavyAt = hh := by simp [F, fixedPair, hne]
  have hlNZ : hl ≠ 0 := by
    intro h
    simp [h] at hlabs
  have hhNZ : hh ≠ 0 := by
    intro h
    simp [h] at hhab
  have hsum : (∑ v, F v) = hl + hh := by
    simp [F,fixedPair,Finset.sum_add_distrib]
  have hsumHalf : (∑ v, F v) = 2 * ((hl+hh)/2) := by
    rw [hsum]
    omega
  have hfixedMin : ∀ v, F v = 0 ∨ 2 ≤ |F v| := by
    intro v
    by_cases hv : v = lightAt
    · right
      rw [hv, hLightOrt]
      exact hlabs.1
    · by_cases hw : v = heavyAt
      · right
        rw [hw, hHeavyOrt, hhab.1]
        decide
      · left
        simp [F,fixedPair,Ne.symm hv,Ne.symm hw]
  have hfixedMax : ∀ v, F v ≤ 6 := by
    intro v
    by_cases hv : v = lightAt
    · rw [hv,hLightOrt]
      exact (le_abs_self hl).trans (hlabs.2.1.trans (by decide))
    · by_cases hw : v = heavyAt
      · rw [hw,hHeavyOrt,← hhab.1]
        exact le_abs_self hh
      · simp [F,fixedPair,Ne.symm hv,Ne.symm hw]
  have hbudget : (∑ v, |F v|) ≤ 10 := by
    have hex (v : V) : |F v| = (if lightAt = v then |hl| else 0) +
        (if heavyAt = v then |hh| else 0) := by
      by_cases a : lightAt = v <;> by_cases b : heavyAt = v
      · exact (hne (a.trans b.symm)).elim
      · simp [F,fixedPair,a,b]
      · simp [F,fixedPair,a,b]
      · simp [F,fixedPair,a,b]
    simp only [hex,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    omega
  have hcut3' (Y : Finset V) (hY : Y.Nonempty) (hYP : Y ≠ Finset.univ)
      (hzero : ∀ v ∈ Y, F v = 0) : 3 ≤ (G.boundary Y).card := by
    apply hcut3 Y hY hYP
    · intro h
      exact hlNZ (hLightOrt.symm.trans (hzero lightAt h))
    · intro h
      exact hhNZ (hHeavyOrt.symm.trans (hzero heavyAt h))
  exact G.clipped_integer_lift x hx F hc hnet _ hsumHalf hpar hfixedMin hfixedMax
    ⟨lightAt, hLightOrt ▸ hlNZ⟩ hbudget hcut2 hcut3'

end Flow8.SignedGraph
