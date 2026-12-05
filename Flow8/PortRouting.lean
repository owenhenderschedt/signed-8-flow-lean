import Flow8.ActualPaths
import Flow8.Pairing
import Mathlib.Data.Fintype.EquivFin

/-! The heavy/light/fixed partition and paired-route inputs for the local
extension lemma. Active ports come from the even edge set, and fixed ports
come from the incoming complementary forest edge. -/

namespace Flow8

structure PortLabels (A P : Type*) where
  includePort : A ↪ P
  label : A → Bool
  fixed : P → Prop
  fixed_disjoint : ∀ a, ¬ fixed (includePort a)

namespace PortLabels

variable {A P : Type*} (X : PortLabels A P)

abbrev H := {a : A // X.label a = true}
abbrev D := {p : P // X.fixed p}
abbrev L := {p : P // ¬ X.fixed p ∧ ∀ a, X.label a = true → X.includePort a ≠ p}

noncomputable instance [Finite A] : Fintype X.H := Fintype.ofFinite _
noncomputable instance [Finite P] : Fintype X.D := Fintype.ofFinite _
noncomputable instance [Finite P] : Fintype X.L := Fintype.ofFinite _

def toPort : X.H ⊕ (X.L ⊕ X.D) → P
  | .inl h => X.includePort h.val
  | .inr (.inl l) => l.val
  | .inr (.inr d) => d.val

/-- The three classes partition the original ports, including the other
light ports not used in a heavy-light pairing. -/
noncomputable def portEquiv : X.H ⊕ (X.L ⊕ X.D) ≃ P := by
  classical
  refine Equiv.ofBijective X.toPort ⟨?_, ?_⟩
  · rintro (h | (l | d)) (h' | (l' | d')) he
    · exact congrArg Sum.inl (Subtype.ext (X.includePort.injective he))
    · exact (l'.2.2 h.val h.property he).elim
    · change X.includePort h.val = d'.val at he
      exact (X.fixed_disjoint h.val (he.symm ▸ d'.property)).elim
    · exact (l.2.2 h'.val h'.property he.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext he)
    · change l.val = d'.val at he
      exact (l.2.1 (he.symm ▸ d'.property)).elim
    · change d.val = X.includePort h'.val at he
      exact (X.fixed_disjoint h'.val (he ▸ d.property)).elim
    · change d.val = l'.val at he
      exact (l'.2.1 (he ▸ d.property)).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext he)
  · intro p
    by_cases hp : X.fixed p
    · exact ⟨.inr (.inr ⟨p, hp⟩), rfl⟩
    · by_cases hh : ∃ a, X.label a = true ∧ X.includePort a = p
      · obtain ⟨a, ha, he⟩ := hh
        exact ⟨.inl ⟨a, ha⟩, he⟩
      · exact ⟨.inr (.inl ⟨p, hp, fun a ha he => hh ⟨a, ha, he⟩⟩), rfl⟩

theorem fixed_subsingleton (h : ∀ p q, X.fixed p → X.fixed q → p = q) :
    Subsingleton X.D :=
  ⟨fun p q => Subtype.ext (h p.val q.val p.property q.property)⟩

theorem light_of_unfixed_inactive {p : P} (hp : ¬ X.fixed p)
    (hinactive : ∀ a, X.includePort a ≠ p) :
    Nonempty {l : X.L // l.val = p} :=
  ⟨⟨⟨p, hp, fun a _ => hinactive a⟩, rfl⟩⟩

/-- The paired end of a heavy port is light and is not the fixed port. -/
def pairedLight (swap : A → A) (hflip : ∀ a, X.label (swap a) = !(X.label a))
    (h : X.H) : X.L := by
  refine ⟨X.includePort (swap h.val), X.fixed_disjoint _, ?_⟩
  intro a ha he
  have he' := X.includePort.injective he
  have hl : X.label (swap h.val) = false := by simpa [h.property] using hflip h.val
  exact Bool.false_ne_true (hl.symm.trans (he' ▸ ha))

theorem pairedLight_injective (swap : A → A) (hflip : ∀ a, X.label (swap a) = !(X.label a))
    (hinv : ∀ a, swap (swap a) = a) :
    Function.Injective (X.pairedLight swap hflip) := by
  intro h k he
  have himg : X.includePort (swap h.val) = X.includePort (swap k.val) :=
    congrArg Subtype.val he
  have hs := congrArg swap (X.includePort.injective himg)
  apply Subtype.ext
  simpa only [hinv] using hs

private def changeEnds {V E : Type*} {s t : E → Bool → V} {u v : V} (h : s = t)
    (w : Remaining.Data.Walk s u v) : Remaining.Data.Walk t u v :=
  h ▸ w

@[simp] private theorem changeEnds_edges {V E : Type*} {s t : E → Bool → V}
    {u v : V} (h : s = t) (w : Remaining.Data.Walk s u v) :
    (changeEnds h w).edges = w.edges := by
  subst t
  rfl

/-- A certified paired-port labeling yields the route object expected by the
remaining-component factor proof. The endpoint equations allow transporting
to the local shore graph without changing any edges in the routes. -/
theorem remaining_routes {V E : Type*} (G : SignedGraph V E) (atPort : P → V)
    (Y : Remaining.Data V E X.H X.L) (hend : G.vertex = Y.ends)
    (hHeavy : ∀ h : X.H, atPort (X.includePort h.val) = Y.heavyAt h)
    (hLight : ∀ l : X.L, atPort l.val = Y.lightAt l)
    (swap : A → A) (hinv : ∀ a, swap (swap a) = a)
    (hflip : ∀ a, X.label (swap a) = !(X.label a))
    (hRoute : G.PairedRoutes (atPort ∘ X.includePort) swap) :
    Nonempty Y.Routes := by
  obtain ⟨r, _, hd⟩ := hRoute
  let pair := X.pairedLight swap hflip
  let route (h : X.H) : Remaining.Data.Walk Y.ends (Y.heavyAt h) (Y.lightAt (pair h)) :=
    (changeEnds hend (r h.val)).cast (hHeavy h) (hLight (pair h))
  refine ⟨⟨pair, X.pairedLight_injective swap hflip hinv, route, ?_⟩⟩
  intro h k hne e he
  have hneq : h.val ≠ k.val := fun eq => hne (Subtype.ext eq)
  have hmatch : swap h.val ≠ k.val := by
    intro heq
    have hf := hflip h.val
    rw [h.property, heq, k.property] at hf
    contradiction
  have dr := hd h.val k.val hneq hmatch e
  simpa [route] using dr (by simpa [route] using he)

end PortLabels

/-- Pick the local edge-disjoint pairings on even port fibres and label
their ports compatibly across crossing edges. -/
theorem exists_labelled_local_routes {R A : Type*} (owner : A → R) (eswap : A → A)
    (hEdge : ∀ a, eswap (eswap a) = a) (hEdgeNe : ∀ a, eswap a ≠ a)
    {V E : R → Type*} (localGraph : ∀ r, SignedGraph (V r) (E r))
    (atPort : ∀ r, {a : A // owner a = r} → V r)
    [finFamily : ∀ r : R, Fintype {a : A // owner a = r}]
    (hconn : ∀ r, (localGraph r).underlying.Preconnected)
    (heven : ∀ r, Even (Fintype.card {a : A // owner a = r})) :
    ∃ label : A → Bool, (∀ a, label (eswap a) = !(label a)) ∧
      ∀ r, ∃ swap : {a : A // owner a = r} → {a : A // owner a = r},
        (∀ a, swap (swap a) = a) ∧
          (localGraph r).PairedRoutes (atPort r) swap ∧
            ∀ a, label (swap a).val = !(label a.val) := by
  let cert (r : R) (swap : {a : A // owner a = r} → {a : A // owner a = r}) : Prop :=
    (∀ a, swap (swap a) = a) ∧ (localGraph r).PairedRoutes (atPort r) swap
  have hcert (r : R) : ∃ swap : {a : A // owner a = r} → {a : A // owner a = r},
      (∀ a, swap (swap a) = a) ∧ (∀ a, swap a ≠ a) ∧ cert r swap := by
    obtain ⟨swap, hinv, hne, hr⟩ :=
      (localGraph r).exists_pairing_with_routes (atPort r) (hconn r) (heven r)
    exact ⟨swap, hinv, hne, hinv, hr⟩
  obtain ⟨label, swap, hes, hloc⟩ :=
    exists_port_labels_of_local_pairings owner eswap hEdge hEdgeNe cert hcert
  exact ⟨label, hes, fun r => ⟨swap r, (hloc r).1.1, (hloc r).1.2, (hloc r).2⟩⟩

end Flow8
