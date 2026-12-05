import Flow8.ForestAssembly
import Flow8.PairedGraph

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)
variable {P : Finset (Finset V)} (hP : G.IsCutPieceFamily P)
variable (other : G.TerminalPort hP → G.TerminalPort hP)

abbrev RemainderLinkPort :=
  {a : G.TerminalPort hP // G.IsRemainderPart (P := P) (G.portOwner hP a.val) ∧
    G.IsRemainderPart (P := P) (G.portOwner hP (other a).val)}

noncomputable instance remainderLinkPortFintype : Fintype (G.RemainderLinkPort hP other) :=
  Fintype.ofFinite _

def remainderLinkMate (hInv : ∀ a, other (other a) = a)
    (a : G.RemainderLinkPort hP other) : G.RemainderLinkPort hP other :=
  ⟨other a.val, a.property.2, by rw [hInv]; exact a.property.1⟩

noncomputable def remainderLinkOwner (a : G.RemainderLinkPort hP other) :
    G.RemainderPart (P := P) :=
  ⟨G.portOwner hP a.val.val, a.property.1⟩

theorem remainderLinkMate_involutive (hInv : ∀ a, other (other a) = a)
    (a : G.RemainderLinkPort hP other) :
    G.remainderLinkMate hP other hInv (G.remainderLinkMate hP other hInv a) = a :=
  Subtype.ext (hInv a.val)

theorem remainderLinkMate_ne (hInv : ∀ a, other (other a) = a) (hNe : ∀ a, other a ≠ a)
    (a : G.RemainderLinkPort hP other) : G.remainderLinkMate hP other hInv a ≠ a :=
  fun he => hNe a.val (congrArg Subtype.val he)

variable (hInv : ∀ a, other (other a) = a)
variable (F : Flow8.PortForest (G.remainderLinkMate hP other hInv) (G.remainderLinkOwner hP other))

abbrev ActiveLinkPort := {a : G.RemainderLinkPort hP other // F.active a}

def activeTerminalHeavy (label : G.ActiveLinkPort hP other hInv F → Bool)
    (a : G.TerminalPort hP) : Prop :=
  ∃ p : G.ActiveLinkPort hP other hInv F, p.val.val = a ∧ label p = true

def activeTerminalUnused (a : G.TerminalPort hP) : Prop :=
  ∀ p : G.ActiveLinkPort hP other hInv F, p.val.val ≠ a

theorem not_heavy_from_unused
    (label : G.ActiveLinkPort hP other hInv F → Bool) (a : G.TerminalPort hP)
    (h : G.activeTerminalUnused hP other hInv F a) :
    ¬ G.activeTerminalHeavy hP other hInv F label a :=
  fun he => he.elim (fun p hp => h p hp.1)

/-- Convert the oriented forest and the opposite end-labels on its complement
into the wiring used by the local-to-global flow theorem. -/
noncomputable def makeRemainderWiring
    (label : G.ActiveLinkPort hP other hInv F → Bool)
    (hFlip : ∀ p : G.ActiveLinkPort hP other hInv F,
      label ⟨G.remainderLinkMate hP other hInv p.val, (F.active_mate p.val).mpr p.property⟩ =
        !(label p)) : G.RemainderWiring hP other := by
  classical
  let R := G.RemainderPart (P := P)
  let port := G.RemainderPort hP
  let own := G.remainderLinkOwner hP other
  let m := G.remainderLinkMate hP other hInv
  let incoming (p : G.RemainderLinkPort hP other) :=
    ¬ F.active p ∧ F.depth (own (m p)) < F.depth (own p)
  let mkInlet {r : R} (p : G.RemainderLinkPort hP other) (hp : own p = r) :
      Assembly.Inlet port r :=
    ⟨own (m p), ⟨(m p).val, rfl⟩, ⟨p.val, congrArg Subtype.val hp⟩⟩
  let inlet (r : R) : Option (Assembly.Inlet port r) :=
    if h : ∃ p, incoming p ∧ own p = r then some (mkInlet h.choose h.choose_spec.2) else none
  let heavy := G.activeTerminalHeavy hP other hInv F label
  let unused := G.activeTerminalUnused hP other hInv F
  have unused_of_inactive (p : G.RemainderLinkPort hP other) (h : ¬ F.active p) : unused p.val := by
    intro q hEq
    exact h ((Subtype.ext hEq : q.val = p) ▸ q.property)
  have at_inlet (r : R) (d : Assembly.Inlet port r) (hd : inlet r = some d) :
      ∃ (p : G.RemainderLinkPort hP other) (hp : incoming p ∧ own p = r),
        mkInlet p hp.2 = d := by
    unfold inlet at hd
    split at hd
    · rename_i hh
      exact ⟨hh.choose, hh.choose_spec, Option.some.inj hd⟩
    · contradiction
  have inlet_at (p : G.RemainderLinkPort hP other) (hp : incoming p) :
      ∃ d, inlet (own p) = some d ∧ d.source.val = (m p).val ∧ d.target.val = p.val := by
    have hex : ∃ q, incoming q ∧ own q = own p := ⟨p, hp, rfl⟩
    have heq : hex.choose = p := F.parent_unique hex.choose_spec.1.1 hp.1
      hex.choose_spec.1.2 hp.2 hex.choose_spec.2
    refine ⟨mkInlet hex.choose hex.choose_spec.2, ?_, ?_, ?_⟩
    · unfold inlet
      rw [dif_pos hex]
    · exact congrArg (fun p => (m p).val) heq
    · exact congrArg Subtype.val heq
  have heavy_iff (p : G.RemainderLinkPort hP other) (hp : F.active p) :
      heavy p.val ↔ label ⟨p, hp⟩ = true := by
    constructor
    · rintro ⟨q, heq, hh⟩
      have heq' : q = (⟨p, hp⟩ : G.ActiveLinkPort hP other hInv F) :=
        Subtype.ext (Subtype.ext heq)
      exact heq' ▸ hh
    · intro hh
      exact ⟨⟨p, hp⟩, rfl, hh⟩
  refine ⟨F.depth, inlet, heavy, unused, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r d hd
    obtain ⟨p, hp, rfl⟩ := at_inlet r d hd
    change F.depth (own (m p)) < F.depth r
    rw [← hp.2]
    exact hp.1.2
  · intro r d hd
    obtain ⟨p, hp, rfl⟩ := at_inlet r d hd
    have hi : ¬ F.active (m p) := fun h => hp.1.1 ((F.active_mate p).mp h)
    exact G.not_heavy_from_unused hP other hInv F label _ (unused_of_inactive (m p) hi)
  · intro r d hd
    obtain ⟨p, hp, rfl⟩ := at_inlet r d hd
    exact G.not_heavy_from_unused hP other hInv F label _ (unused_of_inactive p hp.1.1)
  · intro r d hd
    obtain ⟨p, hp, rfl⟩ := at_inlet r d hd
    exact unused_of_inactive p hp.1.1
  · rintro a ⟨p, hpa, _⟩
    rw [← hpa]
    exact p.val.property.2
  · intro a ha hb
    let p : G.RemainderLinkPort hP other := ⟨a, ha, hb⟩
    have hmp : (m p).val = other a := rfl
    have hmm : m (m p) = p := G.remainderLinkMate_involutive hP other hInv p
    by_cases hp : F.active p
    · have hp' : F.active (m p) := (F.active_mate p).mpr hp
      have hflip := hFlip ⟨p, hp⟩
      change label ⟨m p, hp'⟩ = !(label ⟨p, hp⟩) at hflip
      cases hl : label ⟨p, hp⟩ with
      | false =>
        apply Or.inr
        apply Or.inl
        constructor
        · intro h
          have ht := (heavy_iff p hp).mp h
          rw [hl] at ht
          contradiction
        · exact (heavy_iff (m p) hp').mpr (by rwa [hl] at hflip)
      | true =>
        apply Or.inl
        constructor
        · exact (heavy_iff p hp).mpr hl
        · intro h
          have ht := (heavy_iff (m p) hp').mp h
          rw [hl, ht] at hflip
          contradiction
    · have hp' : ¬ F.active (m p) := fun h => hp ((F.active_mate p).mp h)
      rcases lt_or_gt_of_ne (F.depths_ne p hp) with h | h
      · have hin : incoming (m p) := ⟨hp', by rw [hmm]; exact h⟩
        obtain ⟨d, hd, hsrc, htgt⟩ := inlet_at (m p) hin
        apply Or.inr
        apply Or.inr
        apply Or.inl
        exact ⟨own (m p), d, hd, by rw [hsrc, hmm], hmp.symm ▸ htgt⟩
      · have hin : incoming p := ⟨hp, h⟩
        obtain ⟨d, hd, hsrc, htgt⟩ := inlet_at p hin
        exact Or.inr (Or.inr (Or.inr ⟨own p, d, hd, hsrc, htgt⟩))

end Flow8.SignedGraph
