import Flow8.DevosSeed.Removable
import Flow8.DevosSeed.WateringParity
import Flow8.DevosSeed.WateringGlue

/-! Minimal bad targets for the watering theorem and the removable-circuit
exclusions of Claim 2 of DeVos et al., Lemma 6.13. The distinguished
property of having an unbalanced theta or negative loop is left abstract. -/

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

/-- A working domain for the watering theorem. An isolated positive loop
has zero ternary net at degree two, so that loop must not be present. -/
def NoPositiveLoopsOn (A : Finset E) : Prop :=
  ∀ e ∈ A, G.vertex e false = G.vertex e true → G.negative e

theorem NoPositiveLoopsOn.mono {A B : Finset E}
    (hA : G.NoPositiveLoopsOn A) (hBA : B ⊆ A) : G.NoPositiveLoopsOn B :=
  fun e he => hA e (hBA he)

/-- `none` means no restriction on the binary support's sign. In the
parity-specific case, (0) is positive sign and (1) is negative sign. -/
def WateringTargetOn (A : Finset E) (t : Option (ZMod 2)) : Prop :=
  ∃ w : G.WateringOn A, ∀ p, t = some p → G.negativeParityOn w.binarySupport = p

theorem wateringTargetOn_none_iff (A : Finset E) :
    G.WateringTargetOn A none ↔ Nonempty (G.WateringOn A) := by
  constructor
  · rintro ⟨w, _⟩
    exact ⟨w⟩
  · rintro ⟨w⟩
    exact ⟨w,by simp⟩

theorem wateringTargetOn_some_iff (A : Finset E) (p : ZMod 2) :
    G.WateringTargetOn A (some p) ↔
      ∃ w : G.WateringOn A, G.negativeParityOn w.binarySupport = p := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w,hw p rfl⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, fun p' h => ?_⟩
    simpa only [Option.some.inj h] using hw

theorem wateringTargetOn_empty_none : G.WateringTargetOn (∅ : Finset E) none :=
  (G.wateringTargetOn_none_iff _).mpr ⟨G.emptyWatering⟩

/-- Parity is required only on subgraphs with a distinguished obstruction
to balance. The parameter allows the minimization argument to be reused
before the concrete theta definition is needed. -/
def WateringTargetAllowed (special : Finset E → Prop) (A : Finset E) :
    Option (ZMod 2) → Prop
  | none => True
  | some _ => special A

@[simp] theorem wateringTargetAllowed_none (special : Finset E → Prop) (A : Finset E) :
    WateringTargetAllowed special A none := trivial

@[simp] theorem wateringTargetAllowed_some (special : Finset E → Prop) (A : Finset E)
    (p : ZMod 2) : WateringTargetAllowed special A (some p) ↔ special A := Iff.rfl

/-- Minimum with respect to the number of selected edges. Every proper
edge deletion supports every one of its admitted targets, not just the
target at which the larger shrubbery fails. -/
structure MinimalBadWatering (special : Finset E → Prop) (A : Finset E)
    (t : Option (ZMod 2)) : Prop where
  shrubbery : G.ShrubberyOn A
  no_positive_loops : G.NoPositiveLoopsOn A
  allowed : WateringTargetAllowed special A t
  bad : ¬ G.WateringTargetOn A t
  smaller : ∀ B ⊂ A, ∀ t', WateringTargetAllowed special B t' → G.WateringTargetOn B t'

/-- Obtain a minimal bad target among edge subsets of the ambient shrubbery.
Proposition 6.1 and preservation of the loop restriction supply the
invariants of all those subgraphs. -/
theorem exists_minimalBadWatering (special : Finset E → Prop)
    {A : Finset E} {t : Option (ZMod 2)} (hSh : G.ShrubberyOn A)
    (hNL : G.NoPositiveLoopsOn A) (hAllowed : WateringTargetAllowed special A t)
    (hBad : ¬ G.WateringTargetOn A t) :
    ∃ B ⊆ A, ∃ t', G.MinimalBadWatering special B t' := by
  classical
  let Failed (n : ℕ) : Prop :=
    ∃ B ⊆ A, ∃ t', B.card = n ∧ WateringTargetAllowed special B t' ∧
      ¬ G.WateringTargetOn B t'
  have hExists : ∃ n, Failed n := ⟨A.card,A,Finset.Subset.refl _,t,rfl,hAllowed,hBad⟩
  obtain ⟨B,hBA,t',hCard,hAd,hNot⟩ := Nat.find_spec hExists
  refine ⟨B,hBA,t',⟨hSh.mono G hBA,hNL.mono G hBA,hAd,hNot,?_⟩⟩
  intro C hCB q hQ
  by_contra hC
  have hFound : Failed C.card := ⟨C,hCB.subset.trans hBA,q,rfl,hQ,hC⟩
  have hLe := Nat.find_min' hExists hFound
  have hLt := Finset.card_lt_card hCB
  omega

namespace MinimalBadWatering

variable {G} {special : Finset E → Prop}

theorem nonempty {A : Finset E} {t : Option (ZMod 2)}
    (h : G.MinimalBadWatering special A t) (hNoEmpty : ¬ special ∅) : A.Nonempty := by
  by_contra hA
  have hA' : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
  subst A
  cases t with
  | none => exact h.bad G.wateringTargetOn_empty_none
  | some p => exact hNoEmpty ((wateringTargetAllowed_some special ∅ p).mp h.allowed)

end MinimalBadWatering

/-- A removable circuit has at least one selected edge. Deleting its
vertices therefore makes a strict edge-subgraph. -/
theorem RemovableCircuitOn.outside_ssubset {A C : Finset E} {X : Finset V}
    (hC : G.RemovableCircuitOn A C X) :
    G.outsideSupport A X ⊂ A := by
  obtain ⟨x,hx⟩ := hC.2.1.nonempty
  have hCne : C.Nonempty := by
    by_contra hn
    have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
    have hd := hC.2.1.degree x hx
    simp [h0,subgraphDegree] at hd
  obtain ⟨e,he⟩ := hCne
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨G.outsideSupport_subset A X, fun hEq => ?_⟩
  have hc := G.circuitShore_of_circuitOn hC.2.1 hC.1
  exact hc.not_mem_outside he (hEq.symm ▸ hC.1 he)

variable [Fintype V]

namespace MinimalBadWatering

variable {G} {special : Finset E → Prop}

/-- Claim 2(1) in its stronger form. If the failure has no prescribed
parity, *every* removable circuit contradicts minimality. -/
theorem no_removable_of_none {A C : Finset E} {X : Finset V}
    (h : G.MinimalBadWatering special A none) :
    ¬ G.RemovableCircuitOn A C X := by
  intro hC
  have hsub := hC.outside_ssubset G
  obtain ⟨w⟩ := (G.wateringTargetOn_none_iff _).mp (h.smaller _ hsub none trivial)
  obtain ⟨f, _, _⟩ := G.watering_extend_removable hC w h.shrubbery.subcubic
  exact h.bad ((G.wateringTargetOn_none_iff _).mpr ⟨f⟩)

/-- In particular, a minimal bad shrubbery without the distinguished
witness has no removable circuit. -/
theorem no_removable_of_not_special {A C : Finset E} {X : Finset V}
    {t : Option (ZMod 2)} (h : G.MinimalBadWatering special A t) (hs : ¬ special A) :
    ¬ G.RemovableCircuitOn A C X := by
  cases t with
  | none => exact h.no_removable_of_none
  | some p => exact (hs ((wateringTargetAllowed_some special A p).mp h.allowed)).elim

/-- Claim 2(2a). If the deleted subgraph still has a distinguished
witness, prescribe the complementary sign there and extend. -/
theorem no_removable_of_special_outside {A C : Finset E} {X : Finset V} {p : ZMod 2}
    (h : G.MinimalBadWatering special A (some p))
    (hs : special (G.outsideSupport A X)) :
    ¬ G.RemovableCircuitOn A C X := by
  intro hC
  let B := G.outsideSupport A X
  let q := p - G.negativeParityOn C
  have hsub := hC.outside_ssubset G
  have hB := h.smaller B hsub (some q) ((wateringTargetAllowed_some special B q).mpr hs)
  obtain ⟨w, hw⟩ := (G.wateringTargetOn_some_iff B q).mp hB
  obtain ⟨f, _, hf⟩ := G.watering_extend_removable hC w h.shrubbery.subcubic
  have hShore := G.circuitShore_of_circuitOn hC.2.1 hC.1
  have hp := G.watering_extended_parity hShore w f hf
  rw [hw] at hp
  exact h.bad ((G.wateringTargetOn_some_iff A p).mpr ⟨f, hp.trans (sub_add_cancel ..)⟩)

/-- Claim 2(2b). A watering on the balanced deleted subgraph has positive
sign. The circuit therefore controls the sign of the extended watering. -/
theorem no_removable_of_balanced_outside {A C : Finset E} {X : Finset V} {p : ZMod 2}
    (h : G.MinimalBadWatering special A (some p))
    (hb : G.BalancedOn (G.outsideSupport A X)) (hParity : G.negativeParityOn C = p) :
    ¬ G.RemovableCircuitOn A C X := by
  intro hC
  have hsub := hC.outside_ssubset G
  obtain ⟨w⟩ := (G.wateringTargetOn_none_iff _).mp (h.smaller _ hsub none trivial)
  obtain ⟨f, _, hf⟩ := G.watering_extend_removable hC w h.shrubbery.subcubic
  have hShore := G.circuitShore_of_circuitOn hC.2.1 hC.1
  have hp := G.watering_extended_parity hShore w f hf
  rw [w.negativeParityOn_zero_of_balanced G hb, zero_add, hParity] at hp
  exact h.bad ((G.wateringTargetOn_some_iff A p).mpr ⟨f,hp⟩)

end MinimalBadWatering

end Flow8.SignedGraph
