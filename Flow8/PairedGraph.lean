import Flow8.Basic
import Flow8.ActualPaths
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.EquivFin

namespace Flow8

variable {P V : Type*} [Fintype P]

/-- Use the smaller of the two ports as the ID of their quotient edge.
    This keeps parallel edges and gives a loop two distinct indexed ends. -/
noncomputable def ChosenPort (m : P → P) :=
  {p : P // Fintype.equivFin P p < Fintype.equivFin P (m p)}

noncomputable instance (m : P → P) : Fintype (ChosenPort m) := by
  classical
  unfold ChosenPort
  infer_instance

noncomputable def chosenPortEnd (m : P → P) (e : ChosenPort m) (h : Bool) : P :=
  if h then m e.val else e.val

theorem chosenPortEnd_swap (m : P → P) (hi : ∀ p, m (m p) = p)
    (e : ChosenPort m) (h : Bool) : chosenPortEnd m e (!h) = m (chosenPortEnd m e h) := by
  cases h <;> simp [chosenPortEnd, hi]

/-- Each matched port is the unique end of its chosen quotient edge. -/
noncomputable def pairedPortEquiv (m : P → P) (hi : ∀ p, m (m p) = p)
    (hn : ∀ p, m p ≠ p) : ChosenPort m × Bool ≃ P where
  toFun p := chosenPortEnd m p.1 p.2
  invFun p := if h : Fintype.equivFin P p < Fintype.equivFin P (m p) then
    (⟨p,h⟩, false)
  else (⟨m p, by
    rw [hi]
    exact lt_of_le_of_ne (le_of_not_gt h)
      (fun he => hn p ((Fintype.equivFin P).injective he))⟩, true)
  left_inv := by
    rintro ⟨⟨e, he⟩, h⟩
    cases h
    · simp [chosenPortEnd, he]
    · have hm : ¬ Fintype.equivFin P (m e) < Fintype.equivFin P e := not_lt_of_ge he.le
      simp [chosenPortEnd, hm, hi]
  right_inv := by
    intro p
    dsimp only
    split <;> simp [chosenPortEnd, hi]

noncomputable def pairedGraph (m : P → P) (atPort : P → V) :
    SignedGraph V (ChosenPort m) where
  vertex e h := atPort (chosenPortEnd m e h)
  outward _ h := h

end Flow8

namespace Flow8

variable {P V : Type*} [Fintype P] [DecidableEq V]

/-- The Eulerian links and the parent relation, expressed on the original
    distinct ports rather than a graph's edge IDs. -/
structure PortForest (m : P → P) (atPort : P → V) where
  active : P → Prop
  active_mate : ∀ p, active (m p) ↔ active p
  even_active (v : V) : Even (Nat.card {p : P // active p ∧ atPort p = v})
  depth : V → ℕ
  depths_ne (p : P) : ¬ active p → depth (atPort p) ≠ depth (atPort (m p))
  parent_unique {p q : P} : ¬ active p → ¬ active q →
    depth (atPort (m p)) < depth (atPort p) →
    depth (atPort (m q)) < depth (atPort q) → atPort p = atPort q → p = q

/-- The non-Eulerian quotient links form a forest, so at most one of them
    arrives at a given component. -/
theorem paired_port_forest (m : P → P) (atPort : P → V)
    (hi : ∀ p, m (m p) = p) (hn : ∀ p, m p ≠ p) : Nonempty (PortForest m atPort) := by
  classical
  let G := pairedGraph m atPort
  let q := pairedPortEquiv m hi hn
  obtain ⟨A,hA,depth,src,hdir,huniq⟩ := G.exists_even_subgraph_rooted_complement
  let active (p : P) := (q.symm p).1 ∈ A
  have hv (e : ChosenPort m) (b : Bool) : G.vertex e b = atPort (q (e,b)) := rfl
  have hm (e : ChosenPort m) (b : Bool) : q (e,!b) = m (q (e,b)) :=
    chosenPortEnd_swap m hi e b
  have hact (e : ChosenPort m) (b : Bool) : active (q (e,b)) ↔ e ∈ A := by simp [active]
  have hmate (p : P) : active (m p) ↔ active p := by
    obtain ⟨⟨e,b⟩,rfl⟩ := q.surjective p
    rw [← hm, hact, hact]
  refine ⟨⟨active, hmate, ?_, depth, ?_, ?_⟩⟩
  · intro v
    let T := (A.product (Finset.univ : Finset Bool)).filter (fun a => G.atVertex a = v)
    let qT : T ≃ {p : P // active p ∧ atPort p = v} :=
      { toFun := fun p => ⟨q p.val, by
          have h := Finset.mem_filter.mp p.property
          exact ⟨(hact _ _).mpr (Finset.mem_product.mp h.1).1, h.2⟩⟩
        invFun := fun p => ⟨q.symm p.val, by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_product.mpr ⟨p.property.1, Finset.mem_univ _⟩, by
            change atPort (q (q.symm p.val)) = v
            simpa using p.property.2⟩⟩
        left_inv := fun p => Subtype.ext (q.symm_apply_apply p.val)
        right_inv := fun p => Subtype.ext (q.apply_symm_apply p.val) }
    have heq := Nat.card_congr qT
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at heq
    rw [← heq]
    exact hA v
  · intro p hp
    obtain ⟨⟨e,b⟩,rfl⟩ := q.surjective p
    rw [← hm, ← hv, ← hv]
    have hh := hdir e (fun h => hp ((hact e b).mpr h))
    cases b <;> cases hd : src e <;> simp only [hd, Bool.not_false, Bool.not_true] at hh ⊢ <;> omega
  · intro p r hp hr hpd hrd hpr
    obtain ⟨⟨e,a⟩,rfl⟩ := q.surjective p
    obtain ⟨⟨f,b⟩,rfl⟩ := q.surjective r
    have he : e ∉ A := fun h => hp ((hact _ _).mpr h)
    have hf : f ∉ A := fun h => hr ((hact _ _).mpr h)
    rw [← hm, ← hv, ← hv] at hpd hrd
    have hEnd (d : ChosenPort m) (hd : d ∉ A) (c : Bool)
        (hc : depth (G.vertex d (!c)) < depth (G.vertex d c)) : c = !src d := by
      have h := hdir d hd
      cases c <;> cases hd' : src d <;> simp only [hd', Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] at hc h ⊢ <;> omega
    have h₀ := hEnd e he a hpd
    have h₁ := hEnd f hf b hrd
    rw [h₀,h₁,← hv,← hv] at hpr
    have hef := huniq he hf hpr
    subst f
    rw [h₀,h₁]

end Flow8
