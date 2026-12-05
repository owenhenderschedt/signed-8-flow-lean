import Flow8.CRT
import Flow8.Partition
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Contracting and restoring a positive shore

In the reduction to cubic shrubberies, one contracts the spanning positive
part of a balanced shore after switching. Negative edges internal to that
shore are retained as loops, not deleted. The cap used to restore the shore
has a new ordinary vertex, with a different port for each retained incidence
in the shore.
-/

namespace Flow8.DevosSeed

open scoped BigOperators

structure SmallShore (L R I O : Type*) where
  inside : SignedGraph L I
  retained : SignedGraph (L ⊕ R) O

namespace SmallShore

set_option linter.unusedSectionVars false

variable {L R I O : Type*} (X : SmallShore L R I O)

def endOnLeft (e : O) (b : Bool) : Bool :=
  (X.retained.vertex e b).elim (fun _ => true) (fun _ => false)

theorem endOnLeft_iff (e : O) (b : Bool) :
    X.endOnLeft e b = true ↔ ∃ v : L, X.retained.vertex e b = .inl v := by
  cases h : X.retained.vertex e b <;> simp [endOnLeft,h]

abbrev Port :=
  {a : O × Bool // ∃ v : L, X.retained.vertex a.1 a.2 = .inl v}

noncomputable def portAt (p : X.Port) : L := p.property.choose

theorem portAt_spec (p : X.Port) :
    X.retained.vertex p.val.1 p.val.2 = .inl (X.portAt p) :=
  p.property.choose_spec

theorem portAt_eq_iff (p : X.Port) (v : L) :
    X.portAt p = v ↔ X.retained.vertex p.val.1 p.val.2 = .inl v := by
  rw [X.portAt_spec, Sum.inl.injEq]

def original : SignedGraph (L ⊕ R) (I ⊕ O) where
  vertex
    | .inl e, b => .inl (X.inside.vertex e b)
    | .inr e, b => X.retained.vertex e b
  outward
    | .inl e, b => X.inside.outward e b
    | .inr e, b => X.retained.outward e b

/-- Preserve all retained edge identities and incidence signs. -/
def compressed : SignedGraph (Option R) O where
  vertex e b := (X.retained.vertex e b).elim (fun _ => none) some
  outward := X.retained.outward

/-- The port with index (e,b) remembers that specific end of e. -/
noncomputable def cap : SignedGraph (Option L) (I ⊕ X.Port) where
  vertex
    | .inl e, b => some (X.inside.vertex e b)
    | .inr p, false => some (X.portAt p)
    | .inr _, true => none
  outward
    | .inl e, b => X.inside.outward e b
    | .inr p, false => X.retained.outward p.val.1 p.val.2
    | .inr p, true => !X.retained.outward p.val.1 p.val.2

theorem cap_positive (hpos : ∀ e, ¬ X.inside.negative e) :
    ∀ e, ¬ X.cap.negative e := by
  rintro (e | p)
  · exact hpos e
  · change ¬ X.retained.outward p.val.1 p.val.2 = !X.retained.outward p.val.1 p.val.2
    cases X.retained.outward p.val.1 p.val.2 <;> decide

theorem root_ends (p : X.Port) : X.cap.vertex (.inr p) true = none := rfl
theorem root_no_loop (e : I ⊕ X.Port) : ¬ (X.cap.vertex e false = none ∧ X.cap.vertex e true = none) := by
  rcases e with e | p <;> simp [cap]

section Finite

variable [Fintype I] [Fintype O] [DecidableEq L] [DecidableEq R]

noncomputable instance : Fintype X.Port := Fintype.ofFinite _

private theorem sum_ports {A : Type*} [AddCommMonoid A] (f : O × Bool → A) :
    ∑ p : X.Port, f p.val =
      ∑ e : O, ∑ b : Bool, if X.endOnLeft e b then f (e,b) else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun p : O × Bool =>
    X.endOnLeft p.1 p.2)) (by simp [X.endOnLeft_iff]) f]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]

variable {A : Type*} [Ring A]

def portValues (g : O → A) : X.Port → A := fun p => g p.val.1

def portContribution (g : X.Port → A) (p : X.Port) : A :=
  (X.retained.sign p.val.1 p.val.2 : A) * g p

private theorem sum_ports_at (g : O → A) (v : L) :
    (∑ p : X.Port, if X.portAt p = v then X.portContribution (X.portValues g) p else 0) =
      (∑ e : O,
        ((if X.retained.vertex e false = .inl v then (X.retained.sign e false : A) * g e else 0) +
         (if X.retained.vertex e true = .inl v then (X.retained.sign e true : A) * g e else 0))) := by
  classical
  simp only [X.portAt_eq_iff, portContribution, portValues]
  rw [X.sum_ports (fun a =>
    if X.retained.vertex a.1 a.2 = .inl v then (X.retained.sign a.1 a.2 : A) * g a.1 else 0)]
  apply Finset.sum_congr rfl
  intro e _
  have drop (b : Bool) : (if X.endOnLeft e b then
      (if X.retained.vertex e b = .inl v then (X.retained.sign e b : A) * g e else 0) else 0) =
        if X.retained.vertex e b = .inl v then (X.retained.sign e b : A) * g e else 0 := by
    by_cases h : X.retained.vertex e b = .inl v
    · simp [endOnLeft,h]
    · simp [h]
  simp only [drop, Fintype.sum_bool]
  ac_rfl

theorem original_net_left (f : I → A) (g : O → A) (v : L) :
    X.original.modularNet (Sum.elim f g) (.inl v) =
      X.inside.modularNet f v +
        (∑ p : X.Port, if X.portAt p = v then X.portContribution (X.portValues g) p else 0) := by
  rw [X.sum_ports_at]
  simp [SignedGraph.modularNet, SignedGraph.sign, original, Fintype.sum_sum_type]

theorem original_net_right (f : I → A) (g : O → A) (v : R) :
    X.original.modularNet (Sum.elim f g) (.inr v) = X.compressed.modularNet g (some v) := by
  simp only [SignedGraph.modularNet, Fintype.sum_sum_type, original, compressed,
    SignedGraph.sign, Sum.elim_inl, Sum.elim_inr, reduceCtorEq,
    ite_false, add_zero, zero_add, Finset.sum_const_zero]
  apply Finset.sum_congr rfl
  intro e _
  cases X.retained.vertex e false <;> cases X.retained.vertex e true <;> simp

theorem cap_net_some (f : I → A) (g : X.Port → A) (v : L) :
    X.cap.modularNet (Sum.elim f g) (some v) =
      X.inside.modularNet f v + ∑ p : X.Port, if X.portAt p = v then X.portContribution g p else 0 := by
  simp [SignedGraph.modularNet, SignedGraph.sign, cap, Fintype.sum_sum_type, portContribution]

theorem cap_net_none (f : I → A) (g : X.Port → A) :
    X.cap.modularNet (Sum.elim f g) none = -(∑ p : X.Port, X.portContribution g p) := by
  simp only [SignedGraph.modularNet, Fintype.sum_sum_type, SignedGraph.sign, cap, portContribution,
    Sum.elim_inr, reduceCtorEq, ite_false, if_true, zero_add, add_zero, Finset.sum_const_zero]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases Bool.eq_false_or_eq_true (X.retained.outward p.val.1 p.val.2) with h | h <;> simp [h]

theorem compressed_net_none (g : O → A) :
    X.compressed.modularNet g none = ∑ p : X.Port, X.portContribution (X.portValues g) p := by
  classical
  simp only [portContribution, portValues]
  rw [X.sum_ports (fun a => (X.retained.sign a.1 a.2 : A) * g a.1)]
  unfold SignedGraph.modularNet
  apply Finset.sum_congr rfl
  intro e _
  have h (b : Bool) :
      (if X.compressed.vertex e b = none then (X.compressed.sign e b : A) * g e else 0) =
        if X.endOnLeft e b then (X.retained.sign e b : A) * g e else 0 := by
    cases h : X.retained.vertex e b <;> simp [compressed, SignedGraph.sign, endOnLeft, h]
  simp only [h,Fintype.sum_bool]
  ac_rfl

private theorem positive_net_sum [Fintype L] (f : I → A)
    (hpos : ∀ e, ¬ X.inside.negative e) : ∑ v, X.inside.modularNet f v = 0 := by
  unfold SignedGraph.modularNet
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true,← add_mul]
  have h : X.inside.sign e false + X.inside.sign e true = 0 := by
    have hn := hpos e
    cases hf : X.inside.outward e false <;> cases ht : X.inside.outward e true <;>
      simp_all [SignedGraph.sign,SignedGraph.negative]
  have h' := congrArg (fun x : ℤ => (x : A)) h
  have h'' : (X.inside.sign e false : A) + (X.inside.sign e true : A) = 0 := by
    simpa using h'
  rw [h'',zero_mul]

/-- The net at the contracted vertex is the sum of the nets on the shore. -/
theorem compressed_net_none_of_positive [Fintype L] (f : I → A) (g : O → A)
    (hpos : ∀ e, ¬ X.inside.negative e) :
    X.compressed.modularNet g none = ∑ v : L, X.original.modularNet (Sum.elim f g) (.inl v) := by
  rw [X.compressed_net_none]
  simp only [X.original_net_left]
  rw [Finset.sum_add_distrib, X.positive_net_sum f hpos, zero_add, Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem modularNet_int (G : SignedGraph L I) (f : I → ℤ) (v : L) :
    G.modularNet f v = G.net f v := by
  simp [SignedGraph.modularNet, SignedGraph.net, SignedGraph.contrib]

theorem compressed_admissible [Fintype L] (hpos : ∀ e, ¬ X.inside.negative e)
    (hA : X.original.FlowAdmissible) : X.compressed.FlowAdmissible := by
  obtain ⟨z,hz,hnz⟩ := hA
  let f (e : I) := z (.inl e)
  let g (e : O) := z (.inr e)
  have hjoin : Sum.elim f g = z := by funext e; cases e <;> rfl
  refine ⟨g,fun v => ?_,fun e => hnz (.inr e)⟩
  have fromNet := (fun v => (by
    simp only [SignedGraph.modularNet,SignedGraph.net,SignedGraph.contrib,Int.cast_id]
      : X.original.modularNet z v = X.original.net z v))
  have toNet := (fun v => (by
    simp only [SignedGraph.modularNet,SignedGraph.net,SignedGraph.contrib,Int.cast_id]
      : X.compressed.modularNet g v = X.compressed.net g v))
  rw [← toNet]
  cases v with
  | none =>
    rw [X.compressed_net_none_of_positive f g hpos, hjoin]
    simp only [fromNet]
    exact Finset.sum_eq_zero (fun v _ => hz (.inl v))
  | some v =>
    rw [← X.original_net_right f g v, hjoin, fromNet]
    exact hz (.inr v)

theorem cap_admissible [Fintype L] (hpos : ∀ e, ¬ X.inside.negative e)
    (hA : X.original.FlowAdmissible) : X.cap.FlowAdmissible := by
  obtain ⟨z,hz,hnz⟩ := hA
  let f (e : I) := z (.inl e)
  let g (e : O) := z (.inr e)
  have hjoin : Sum.elim f g = z := by funext e; cases e <;> rfl
  have fromNet := (fun v => (by
    simp only [SignedGraph.modularNet,SignedGraph.net,SignedGraph.contrib,Int.cast_id]
      : X.original.modularNet z v = X.original.net z v))
  have toNet := (fun v => (by
    simp only [SignedGraph.modularNet,SignedGraph.net,SignedGraph.contrib,Int.cast_id]
      : X.cap.modularNet (Sum.elim f (X.portValues g)) v = X.cap.net (Sum.elim f (X.portValues g)) v))
  refine ⟨Sum.elim f (X.portValues g),fun v => ?_,?_⟩
  · rw [← toNet]
    cases v with
    | none =>
      rw [X.cap_net_none, ← X.compressed_net_none, X.compressed_net_none_of_positive f g hpos, hjoin]
      simp only [fromNet]
      have hsum : ∑ v, X.original.net z (.inl v) = 0 :=
        Finset.sum_eq_zero (fun v _ => hz (.inl v))
      rw [hsum, neg_zero]
    | some v =>
      rw [X.cap_net_some, ← X.original_net_left, hjoin, fromNet]
      exact hz (.inl v)
  · rintro (e | p)
    · exact hnz (.inl e)
    · exact hnz (.inr p.val.1)


theorem compressed_degree_none :
    X.compressed.degree none = Fintype.card X.Port := by
  classical
  let p (a : O × Bool) := X.compressed.atVertex a = none
  have eq (a : O × Bool) : (∃ v : L, X.retained.vertex a.1 a.2 = .inl v) ↔ p a := by
    rcases a with ⟨e,b⟩
    cases h : X.retained.vertex e b <;>
      simp [p, SignedGraph.atVertex,compressed,h]
  have h := Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (O × Bool)) eq)
  calc
    X.compressed.degree none = (Finset.univ.filter p).card := rfl
    _ = Fintype.card {a // p a} := (Fintype.card_subtype p).symm
    _ = Fintype.card X.Port := h.symm

theorem cap_degree_none :
    X.cap.degree none = Fintype.card X.Port := by
  classical
  let p (a : (I ⊕ X.Port) × Bool) := X.cap.atVertex a = none
  let into : X.Port → {a // p a} := fun e => ⟨(.inr e,true),rfl⟩
  have hj : Function.Injective into := by
    intro a b he
    exact Sum.inr.inj (congrArg (fun x => x.val.1) he)
  have hs : Function.Surjective into := by
    rintro ⟨⟨e,b⟩,h⟩
    rcases e with e | e <;> cases b
    · simp [p, SignedGraph.atVertex,cap] at h
    · simp [p, SignedGraph.atVertex,cap] at h
    · simp [p, SignedGraph.atVertex,cap] at h
    · exact ⟨e,rfl⟩
  calc
    X.cap.degree none = (Finset.univ.filter p).card := rfl
    _ = Fintype.card {a // p a} := (Fintype.card_subtype p).symm
    _ = Fintype.card X.Port := (Fintype.card_congr (Equiv.ofBijective into ⟨hj,hs⟩)).symm

theorem cap_connected (hc : X.inside.underlying.Connected) [Nonempty X.Port] :
    X.cap.underlying.Connected := by
  let into : X.inside.underlying →g X.cap.underlying :=
    { toFun := some
      map_rel' := by
        rintro u v ⟨hne,e,b,hu,hv⟩
        exact ⟨fun h => hne (Option.some.inj h), .inl e,b,congrArg some hu,congrArg some hv⟩ }
  let p := Classical.choice (inferInstance : Nonempty X.Port)
  have hroot (v : Option L) : X.cap.underlying.Reachable none v := by
    cases v with
    | none => exact .refl _
    | some v =>
      have hadj : X.cap.underlying.Adj none (some (X.portAt p)) :=
        ⟨by simp, .inr p,true,rfl,rfl⟩
      exact hadj.reachable.trans ((hc.preconnected (X.portAt p) v).map into)
  exact ⟨fun v w => (hroot v).symm.trans (hroot w)⟩

/-- A positive cap obtained from an admissible graph has no cut of size one. -/
theorem cap_no_one_cut [Fintype L] (hpos : ∀ e, ¬ X.inside.negative e)
    (ha : X.original.FlowAdmissible) :
    ∀ S : Finset (Option L), (X.cap.boundary S).card ≠ 1 := by
  intro S hs
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hs
  apply X.cap.not_switch_positive_single he (X.cap_admissible hpos ha)
  refine ⟨fun _ => 1,fun _ _ => Or.inl rfl,?_⟩
  intro f _ _
  have hn := X.cap_positive hpos f
  cases h₀ : X.cap.outward f false <;> cases h₁ : X.cap.outward f true <;>
    simp_all [SignedGraph.negative, SignedGraph.sign]

theorem cap_two_cut [Fintype L] [Nonempty X.Port]
    (hpos : ∀ e, ¬ X.inside.negative e) (hc : X.inside.underlying.Connected)
    (ha : X.original.FlowAdmissible) :
    ∀ S : Finset (Option L), S.Nonempty → S ≠ Finset.univ → 2 ≤ (X.cap.boundary S).card := by
  intro S hs hpr
  have hpos' := X.cap.boundary_card_pos_of_connected (X.cap_connected hc) hs hpr
  have hnot := X.cap_no_one_cut hpos ha S
  omega

abbrev TwoThree := ZMod 2 × ZMod 3

/-- The information needed to invoke the ordinary loopless-star extension.
The prescribed function is zero on all nonport edges. -/
def capPrescription (g : O → TwoThree) : I ⊕ X.Port → TwoThree :=
  Sum.elim (fun _ => 0) (X.portValues g)

theorem capPrescription_conserved (g : O → TwoThree)
    (h : X.compressed.modularNet g none = 0) :
    X.cap.modularNet (X.capPrescription g) none = 0 := by
  rw [capPrescription, X.cap_net_none, ← X.compressed_net_none, h, neg_zero]

/-- Restore the positive shore from a cap flow having the same values
on its labelled half-edge ports as the contracted graph. This preserves
the exact count of negative edges with odd first coordinate. -/
theorem lift_cap_balancedTwoThree (hpos : ∀ e, ¬ X.inside.negative e)
    (hcomp : X.compressed.HasBalancedTwoThree)
    (fill : ∀ g : O → TwoThree, (∀ e, g e ≠ 0) → X.compressed.modularNet g none = 0 →
      ∃ y : I ⊕ X.Port → TwoThree, (∀ e, y e ≠ 0) ∧ (∀ v, X.cap.modularNet y v = 0) ∧
        (∀ p : X.Port, y (.inr p) = g p.val.1)) :
    X.original.HasBalancedTwoThree := by
  obtain ⟨g,hgnz,hg,hbal⟩ := hcomp
  obtain ⟨y,hynz,hy,hyPort⟩ := fill g hgnz (hg none)
  let f (e : I) := y (.inl e)
  have hyJoin : Sum.elim f (X.portValues g) = y := by
    funext e
    rcases e with e | e
    · rfl
    · exact (hyPort e).symm
  refine ⟨Sum.elim f g, ?_, ?_, ?_⟩
  · rintro (e | e)
    · exact hynz (.inl e)
    · exact hgnz e
  · rintro (v | v)
    · rw [X.original_net_left, ← X.cap_net_some, hyJoin]
      exact hy (some v)
    · rw [X.original_net_right]
      exact hg (some v)
  · let B := {e : O // X.compressed.negative e ∧ (g e).1 ≠ 0}
    let A := {e : I ⊕ O // X.original.negative e ∧ (Sum.elim f g e).1 ≠ 0}
    let into : B → A := fun e => ⟨.inr e.val,e.property⟩
    have hinj : Function.Injective into := by
      intro a b h
      exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val h))
    have hsurj : Function.Surjective into := by
      rintro ⟨e,h⟩
      rcases e with e | e
      · exact (hpos e h.1).elim
      · exact ⟨⟨e,h⟩,rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective into ⟨hinj,hsurj⟩)) ▸ hbal

end Finite

end SmallShore
end Flow8.DevosSeed
