import Flow8.Cubic
import Flow8.Statements
import Flow8.Reduction
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Fintype.BigOperators

/-! The seed theorem's graph class can be reduced to connected cubic
graphs. This is only a reduction of the published dependency, not a proof
of its connected cubic case. -/

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- The added vertex-ring edges are positive. Projecting a balanced modular
six seed therefore preserves the count of negative edges with odd value. -/
theorem hasBalancedModSix_of_cubicExpansion [DecidableEq E]
    (h : G.cubicExpansion.HasBalancedModSix) : G.HasBalancedModSix := by
  classical
  obtain ⟨x, hx, hnet, hpar⟩ := h
  refine ⟨fun e => x (.inl e), fun e => hx (.inl e),
    fun v => G.dvd_net_of_cubicExpansion 6 x hnet v, ?_⟩
  let A := {e : E // G.negative e ∧ Odd (x (.inl e))}
  let B := {e : E ⊕ Incidence E // G.cubicExpansion.negative e ∧ Odd (x e)}
  let into : A → B := fun e => ⟨.inl e.val, e.property⟩
  have hinj : Function.Injective into := by
    intro e f h
    apply Subtype.ext
    exact Sum.inl.inj (congrArg Subtype.val h)
  have hsurj : Function.Surjective into := by
    rintro ⟨e, he⟩
    cases e with
    | inl e => exact ⟨⟨e, he⟩, rfl⟩
    | inr a =>
      have hh : false = true := he.1.symm
      contradiction
  have heq := Nat.card_congr (Equiv.ofBijective into ⟨hinj, hsurj⟩)
  change Even (Nat.card A)
  rw [heq]
  exact hpar

/-- Seeds on connected components combine into a seed on the full graph.
The balance parity is additive under a disjoint union of edge sets. -/
theorem hasBalancedModSix_of_components [Fintype V]
    (h : ∀ C : G.underlying.ConnectedComponent, (G.componentGraph C).HasBalancedModSix) :
    G.HasBalancedModSix := by
  classical
  choose x hx hnet hpar using h
  let pc (e : E) := G.underlying.connectedComponentMk (G.vertex e false)
  let f : E → ℤ := fun e => x (pc e) ⟨e, rfl⟩
  have hsame (C : G.underlying.ConnectedComponent) (e : G.ComponentEdges C) :
      f e.val = x C e := by
    have hc : pc e.val = C := e.property
    obtain ⟨a, ha⟩ := e
    exact (show ∀ (D : G.underlying.ConnectedComponent) (hd : pc a = D),
      f a = x D ⟨a, hd⟩ by intro D hd; cases hd; rfl) C hc
  have hnet' (v : V) : 6 ∣ G.net f v := by
    let C := G.underlying.connectedComponentMk v
    let u : ↥C := ⟨v, rfl⟩
    have heq : (fun e : G.ComponentEdges C => f e.val) = x C := funext (hsame C)
    change 6 ∣ G.net f u.val
    rw [← G.net_componentGraph C f u, heq]
    exact hnet C u
  refine ⟨f, fun e => hx (pc e) ⟨e, rfl⟩, hnet', ?_⟩
  let A := {e : E // G.negative e ∧ Odd (f e)}
  let U (C : G.underlying.ConnectedComponent) :=
    {e : G.ComponentEdges C // (G.componentGraph C).negative e ∧ Odd (x C e)}
  let Φ : A ≃ (Σ C, U C) :=
    { toFun := fun e => ⟨pc e.val, ⟨⟨e.val, rfl⟩, e.property⟩⟩
      invFun := fun q => ⟨q.2.val.val, q.2.property.1,
        (hsame q.1 q.2.val).symm ▸ q.2.property.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨C, ⟨⟨e, he⟩, hr⟩⟩
        change pc e = C at he
        cases he
        rfl }
  letI : Fintype G.underlying.ConnectedComponent := Fintype.ofFinite _
  change Even (Nat.card A)
  rw [Nat.card_congr Φ, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.even_sum (fun C => Fintype.card (U C)) fun C _ => by
    rw [← Nat.card_eq_fintype_card]
    exact hpar C

end Flow8.SignedGraph

namespace Flow8
universe u

/-- Cubic, connected form of the single external modular-seed input. -/
def DeVosConnectedCubic : Prop :=
  ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E),
    G.underlying.Connected → G.Cubic → G.FlowAdmissible → G.HasBalancedModSix

theorem deVosBalancedSix_of_connectedCubic
    (h : DeVosConnectedCubic.{u}) : DeVosBalancedSix.{u} := by
  intro V E _ _ _ G hg
  classical
  let X := G.cubicExpansion
  have hXA := G.flowAdmissible_cubicExpansion hg
  have hXC := G.cubicExpansion_cubic
  apply G.hasBalancedModSix_of_cubicExpansion
  apply X.hasBalancedModSix_of_components
  intro C
  exact h _ _ (X.componentGraph C) (X.componentGraph_connected C)
    (X.cubic_componentGraph hXC C) (X.flowAdmissible_iff_components.mp hXA C)

theorem deVosBalancedSix_iff_connectedCubic :
    DeVosBalancedSix.{u} ↔ DeVosConnectedCubic.{u} := by
  refine ⟨?_, deVosBalancedSix_of_connectedCubic⟩
  intro h V E _ _ _ G _ _ hg
  exact h V E G hg

end Flow8
