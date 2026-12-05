import Flow8.Remaining
import Flow8.FactorCriterion

namespace Flow8.Remaining.Data

open scoped BigOperators

variable {R E H L : Type*} (A : Data R E H L)

/-- A subdivision vertex can only have an original endpoint of its edge
as a neighbor. -/
theorem neighbor_middle {n : ℕ} {q : A.Edge n} {b : Bool}
    {e : A.Positive} (h : A.auxEnds q b = A.middle e) :
    ∃ b' : Bool, A.auxEnds q (!b) = A.original (A.ends e b') := by
  rcases q with q|q
  · cases b
    · simp [auxEnds, original, middle] at h
    · by_cases hp : A.positive q = true
      · have he : q = e.val := by
          simpa [auxEnds, hp, middle, Subtype.ext_iff] using h
        exact ⟨false, by simp [auxEnds, he]⟩
      · simp [auxEnds, hp, original, middle] at h
  rcases q with q|q
  · cases b
    · have he : q = e := by simpa [auxEnds, middle] using h
      exact ⟨true, by simp [auxEnds, he]⟩
    · simp [auxEnds, original, middle] at h
  rcases q with q|q
  · cases b <;> simp [auxEnds, original, middle] at h
  rcases q with q|q
  · cases b <;> simp [auxEnds, original, middle, terminal] at h
  · cases b <;> simp [auxEnds, middle, terminal] at h

variable [Fintype R] [Fintype E] [Fintype H] [Fintype L]
variable [DecidableEq R] [DecidableEq E]

section

variable {n : ℕ} (S T : Finset A.Vertex)

theorem profile_coherent : A.Coherent (n := n) ((A.network n).profile S T) := by
  intro e b c c' h0 h1
  let G := A.network n
  have hr : A.auxEnds e (!b) ∉ S ∪ T :=
    ((G.profile_inr_iff S T _ c').mp h1).choose
  have hp := G.profile_inr_of_edge S T hr (A.mult_pos n e) rfl rfl h0
  exact Sum.inr.inj (hp.symm.trans h1)

theorem profile_surj :
    ∀ c, ∃ v, (A.network n).profile S T v = .inr c := by
  intro c
  obtain ⟨v, hv⟩ := c.exists_rep
  exact ⟨v.val, ((A.network n).profile_inr_iff S T v.val c).mpr ⟨v.property, hv⟩⟩

theorem profile_card_le [Fintype ((A.network n).rest S T).ConnectedComponent] :
    Fintype.card ((A.network n).rest S T).ConnectedComponent ≤ Fintype.card A.Vertex := by
  classical
  have h := A.profile_surj (n := n) S T
  refine Fintype.card_le_of_injective (fun c => (h c).choose) ?_
  intro a b hab
  have ha := (h a).choose_spec
  have hb := (h b).choose_spec
  change (h a).choose = (h b).choose at hab
  exact Sum.inr.inj (ha.symm.trans ((congrArg ((A.network n).profile S T) hab).trans hb))

theorem profile_subdivision [Fintype ((A.network n).rest S T).ConnectedComponent]
    [DecidableEq ((A.network n).rest S T).ConnectedComponent]
    (hST : Disjoint S T) (d : A.Vertex → ℤ)
    (hbal : ∀ v, (A.network n).net v (A.network n).start + 6 * d v = 0)
    (c : ((A.network n).rest S T).ConnectedComponent)
    (hct : c ∈ (A.network n).counted ((A.network n).profile S T) d)
    (hn : ∀ r, ¬ A.originalCell ((A.network n).profile S T) c r)
    (hz : (A.network n).profile S T A.terminal ≠ .inr c) :
    6 ≤ (A.network n).weight ((A.network n).profile S T) c := by
  classical
  let G := A.network n
  let p := G.profile S T
  obtain ⟨v, hv⟩ := A.profile_surj (n := n) S T c
  cases v with
  | none => exact (hz hv).elim
  | some a =>
    cases a with
    | inl r => exact (hn r hv).elim
    | inr e =>
      change p (A.middle e) = .inr c at hv
      have hout (b : Bool) : A.original (A.ends e b) ∈ S ∪ T := by
        by_contra h
        apply hn (A.ends e b)
        cases b
        · exact G.profile_inr_of_edge S T h (A.mult_pos n (A.base e)) (b := true)
            (A.aux_base_true_positive (n := n) e) (A.aux_base_false (n := n) e) hv
        · exact G.profile_inr_of_edge S T h (A.mult_pos n (A.sub e)) (b := false)
            (A.aux_sub_false (n := n) e) (A.aux_sub_true (n := n) e) hv
      have hsingle (u : A.Vertex) : p u = .inr c ↔ u = A.middle e := by
        constructor
        · intro hu
          apply G.profile_inr_isolated S T hv hu
          intro q b _ hq
          obtain ⟨b', he⟩ := A.neighbor_middle (n := n) hq
          right
          change A.auxEnds q (!b) ∈ S ∪ T
          rw [he]
          exact hout b'
        · rintro rfl
          exact hv
      have hpaired (b : Bool) : ∃ s : Bool, p (A.original (A.ends e b)) = .inl s := by
        rcases Finset.mem_union.mp (hout b) with hS | hT
        · exact ⟨false, (G.profile_false S T _).mpr hS⟩
        · exact ⟨true, (G.profile_true S T hST _).mpr hT⟩
      exact A.component_weight_subdivision p d e c hsingle hpaired (hbal _) hct

end

/-- Remaining-component extension from a modular seed and the precise
finite multigraph factor criterion. This interface isolates the seed
construction, which is a separate application of modular-flow existence. -/
theorem extends_of_factor_criterion [Nonempty L] (hpaths : A.Routes)
    (hlarge : A.IsLargeCut) (hmod : A.SeedConserved)
    (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x)
    (hTutte : ∀ n : ℕ, ∀ d : A.Vertex → ℤ,
      (∀ v, 0 ≤ d v) →
      (∀ S T : Finset A.Vertex, Disjoint S T →
        ∀ [Fintype ((A.network n).rest S T).ConnectedComponent]
          [DecidableEq ((A.network n).rest S T).ConnectedComponent],
          0 ≤ (A.network n).delta ((A.network n).profile S T) d) →
      ∃ j : A.Edge n → ℕ, (A.network n).IsFactor d j) :
    ∃ (f : E → ℤ) (g : H → ℤ) (l : L → ℤ),
      (∀ e, InRange 8 (f e)) ∧ (∀ h, Heavy (g h)) ∧ (∀ e, Light (l e)) ∧
      ∀ r, A.remainderNet r f g l = 0 := by
  classical
  obtain ⟨n, hn, hEven⟩ := A.choose_slack hmod hlight
  let G := A.network n
  let d := A.required n
  have hbal := A.required_balance n hmod
  obtain ⟨j, hj⟩ := hTutte n d (A.required_nonneg n hmod hlight) (by
    intro S T hST iF iDec
    let p := G.profile S T
    have hcoh := A.profile_coherent (n := n) S T
    change 0 ≤ G.delta p d
    rcases hz : p A.terminal with s|z
    · exact A.delta_nonneg_terminal_outside p hmod hlight hn (A.profile_card_le (n := n) S T) s hz
    · apply A.delta_nonneg_terminal_inside p d z hz hcoh hpaths hlight hbal hEven
      intro c hct hne
      by_cases hx : ∃ r, A.originalCell p c r
      · exact A.component_weight_with_original p hlarge hlight hcoh hne hz hx
      · have hnR : ∀ r, ¬ A.originalCell p c r := fun r hr => hx ⟨r, hr⟩
        have hnz : p A.terminal ≠ .inr c := by simp [hz, Ne.symm hne]
        have hw := A.profile_subdivision (n := n) S T hST d hbal c hct hnR hnz
        change 6 ≤ G.weight p c at hw
        have hb : 0 ≤ FactorNetwork.partSum p (.inr c) G.budget := by
          apply Finset.sum_nonneg
          intro v _
          unfold FactorNetwork.budget
          split <;> simp
        have hh : (0 : ℤ) ≤ A.heavyCount (A.originalCell p c) := by positivity
        change 6 ≤ G.weight p c + FactorNetwork.partSum p (.inr c) G.budget +
          2 * (A.heavyCount (A.originalCell p c) : ℤ)
        omega)
  exact A.restores_from_factor n d j hj hbal

theorem extendFlow [Nonempty L] (hpaths : A.Routes)
    (hlarge : A.IsLargeCut) (hmod : A.SeedConserved)
    (hlight : ∀ r x, A.fixedPort = some (r,x) → Light x) :
    ∃ (f : E → ℤ) (g : H → ℤ) (l : L → ℤ),
      (∀ e, InRange 8 (f e)) ∧ (∀ h, Heavy (g h)) ∧ (∀ e, Light (l e)) ∧
      ∀ r, A.remainderNet r f g l = 0 := by
  refine A.extends_of_factor_criterion hpaths hlarge hmod hlight (fun n d hd hdelta => ?_)
  exact (A.network n).exists_factor d hd (fun S T hst => hdelta S T hst)

end Flow8.Remaining.Data
