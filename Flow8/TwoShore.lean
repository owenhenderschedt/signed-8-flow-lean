import Flow8.BalanceCuts
import Mathlib.Data.Fintype.BigOperators

namespace Flow8

open SignedGraph

/-- Two vertex shores and the complete list of their two joining edges. The
    Boolean index distinguishes joining edges even if they are parallel. -/
structure TwoShore (L R A B : Type*) where
  left : SignedGraph L A
  right : SignedGraph R B
  lport : Bool → L
  rport : Bool → R
  lout : Bool → Bool
  rout : Bool → Bool

namespace TwoShore

variable {L R A B : Type*} (X : TwoShore L R A B)

def graph : SignedGraph (L ⊕ R) (A ⊕ (B ⊕ Bool)) where
  vertex
    | .inl e, h => .inl (X.left.vertex e h)
    | .inr (.inl e), h => .inr (X.right.vertex e h)
    | .inr (.inr e), false => .inl (X.lport e)
    | .inr (.inr e), true => .inr (X.rport e)
  outward
    | .inl e, h => X.left.outward e h
    | .inr (.inl e), h => X.right.outward e h
    | .inr (.inr e), false => X.lout e
    | .inr (.inr e), true => X.rout e

/-- `flip` means the second joining edge has been reversed to make the two
    joining edge values equal in the switched flow. -/
def flipSign (flip : Bool) (x : ℤ) : ℤ := if flip then -x else x

def adjusted (b flip : Bool) : Bool := if flip then !b else b

def cap (G : SignedGraph L A) (p : Bool → L) (o : Bool → Bool) (flip : Bool) :
    SignedGraph L (Option A) where
  vertex e h := e.elim (p h) (fun a => G.vertex a h)
  outward e h := e.elim (if h then adjusted (o h) flip else o h) (fun a => G.outward a h)

lemma flipSign_inRange {x : ℤ} {k : ℕ} (flip : Bool) :
    InRange k (flipSign flip x) ↔ InRange k x := by
  cases flip <;> simp [flipSign, InRange]

section Finite
variable [DecidableEq L] [DecidableEq R] [Fintype A] [Fintype B]

def joinValues (x : A → ℤ) (y : B → ℤ) (p : Bool → ℤ) : A ⊕ (B ⊕ Bool) → ℤ :=
  Sum.elim x (Sum.elim y p)

def capValues (x : A → ℤ) (t : ℤ) : Option A → ℤ := fun e => e.elim t x

private theorem boolean_sign_mul (b : Bool) (x : ℤ) :
    (if b then 1 else -1) * x = if b then x else -x := by cases b <;> simp

private theorem ite_boolean_sign_mul (q : Prop) [Decidable q] (b : Bool) (x : ℤ) :
    (if q then (if b then 1 else -1) * x else 0) = (if q then (if b then x else -x) else 0) :=
  congrArg (fun t => if q then t else 0) (boolean_sign_mul b x)

lemma net_graph_left (x : A → ℤ) (y : B → ℤ) (p : Bool → ℤ) (v : L) :
    X.graph.net (joinValues x y p) (Sum.inl v) =
      X.left.net x v + ∑ h : Bool, (if X.lport h = v then
        (if X.lout h then 1 else -1) * p h else 0) := by
  simp [SignedGraph.net, SignedGraph.contrib, SignedGraph.sign,
    Fintype.sum_sum_type, graph, joinValues]
  all_goals
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro e _
      exact congrArg₂ (· + ·) (ite_boolean_sign_mul (X.left.vertex e false = v) (X.left.outward e false) (x e))
        (ite_boolean_sign_mul (X.left.vertex e true = v) (X.left.outward e true) (x e))
    · exact congrArg₂ (· + ·) (ite_boolean_sign_mul (X.lport true = v) (X.lout true) (p true))
        (ite_boolean_sign_mul (X.lport false = v) (X.lout false) (p false))

lemma net_graph_right (x : A → ℤ) (y : B → ℤ) (p : Bool → ℤ) (v : R) :
    X.graph.net (joinValues x y p) (Sum.inr v) =
      X.right.net y v + ∑ h : Bool, (if X.rport h = v then
        (if X.rout h then 1 else -1) * p h else 0) := by
  simp [SignedGraph.net, SignedGraph.contrib, SignedGraph.sign,
    Fintype.sum_sum_type, graph, joinValues]
  all_goals
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro e _
      exact congrArg₂ (· + ·) (ite_boolean_sign_mul (X.right.vertex e false = v) (X.right.outward e false) (y e))
        (ite_boolean_sign_mul (X.right.vertex e true = v) (X.right.outward e true) (y e))
    · exact congrArg₂ (· + ·) (ite_boolean_sign_mul (X.rport true = v) (X.rout true) (p true))
        (ite_boolean_sign_mul (X.rport false = v) (X.rout false) (p false))

lemma net_cap (G : SignedGraph L A) (p : Bool → L) (o : Bool → Bool) (flip : Bool)
    (x : A → ℤ) (t : ℤ) (v : L) :
    (cap G p o flip).net (capValues x t) v = G.net x v + ∑ h : Bool,
      (if p h = v then (if o h then 1 else -1) * (if h then flipSign flip t else t) else 0) := by
  simp only [SignedGraph.net, Fintype.sum_option, cap, capValues, SignedGraph.contrib, SignedGraph.sign,
    Option.elim_none, Option.elim_some, Fintype.sum_bool]
  cases flip <;> cases ho : o true <;> simp [adjusted, flipSign]
  all_goals
    first
    | ac_rfl
    | calc
        _ = _ := add_comm _ _
        _ = _ := congrArg₂ (· + ·) (Finset.sum_congr rfl (fun e _ =>
          congrArg₂ (· + ·) (ite_boolean_sign_mul (G.vertex e false = v) (G.outward e false) (x e))
            (ite_boolean_sign_mul (G.vertex e true = v) (G.outward e true) (x e)))) (add_comm _ _)

/-- The parity of the port reversal needed at the second cut edge can be
    chosen independently of the flow being compressed. -/
theorem balanced_left_ports [Fintype L] (s : L → ℤ)
    (hs : X.left.SwitchesPositive Finset.univ s) :
    ∃ flip : Bool, ∀ f, X.graph.IsFlow f → f (.inr (.inr true)) =
        flipSign flip (f (.inr (.inr false))) := by
  classical
  let coeff (h : Bool) : ℤ := s (X.lport h) * (if X.lout h then 1 else -1)
  have hunit (h : Bool) : coeff h = 1 ∨ coeff h = -1 := by
    rcases hs.1 _ (Finset.mem_univ (X.lport h)) with hp | hp <;>
      cases hh : X.lout h <;> simp [coeff, hp, hh]
  let flip := decide (coeff false = coeff true)
  refine ⟨flip, ?_⟩
  intro f hf
  let a : A → ℤ := fun e => f (.inl e)
  let b : B → ℤ := fun e => f (.inr (.inl e))
  let p : Bool → ℤ := fun h => f (.inr (.inr h))
  have hf' : joinValues a b p = f := by
    funext e
    rcases e with e | (e | e) <;> rfl
  have h : (∑ v, s v * X.graph.net f (.inl v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [hf (.inl v), mul_zero]
  rw [← hf'] at h
  simp_rw [X.net_graph_left, mul_add] at h
  rw [Finset.sum_add_distrib] at h
  have hz : ∑ v, s v * X.left.net a v = 0 := by
    rw [X.left.sum_net_eq_sum_shoreCoeff]
    apply Finset.sum_eq_zero
    intro e _
    have he : e ∉ X.left.boundary Finset.univ := by
      simp [X.left.mem_boundary_iff]
    rw [X.left.shoreCoeff_zero_of_not_mem_boundary hs he, zero_mul]
  rw [hz, zero_add] at h
  simp only [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  have hp (k : Bool) : (∑ v, s v * (if X.lport k = v then
      (if X.lout k then (1 : ℤ) else -1) * p k else 0)) = coeff k * p k := by
    simp only [mul_ite, mul_zero, ← mul_assoc, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, coeff]
  simp_rw [hp, Fintype.sum_bool] at h
  change p true = flipSign flip (p false)
  rcases hunit false with h₀ | h₀ <;> rcases hunit true with h₁ | h₁ <;>
    simp [flip, flipSign, h₀, h₁] at h ⊢ <;> omega

/-- Suppress the left shore, provided its two signed port values are related
    in every flow. The compressed graph inherits admissibility. -/
theorem admissible_cap_right (flip : Bool) (hA : X.graph.FlowAdmissible)
    (hrel : ∀ f, X.graph.IsFlow f → f (.inr (.inr true)) =
      flipSign flip (f (.inr (.inr false)))) :
    (cap X.right X.rport X.rout flip).FlowAdmissible := by
  obtain ⟨f, hf, hnz⟩ := hA
  let a : A → ℤ := fun e => f (.inl e)
  let b : B → ℤ := fun e => f (.inr (.inl e))
  let t : ℤ := f (.inr (.inr false))
  let p : Bool → ℤ := fun h => if h then flipSign flip t else t
  have hjoin : joinValues a b p = f := by
    funext e
    rcases e with e | (e | e)
    · rfl
    · rfl
    · cases e
      · rfl
      · exact (hrel f hf).symm
  refine ⟨capValues b t, ?_, ?_⟩
  · intro v
    rw [net_cap, ← X.net_graph_right a b p v, hjoin]
    exact hf (.inr v)
  · intro e
    cases e with
    | none => exact hnz (.inr (.inr false))
    | some e => exact hnz (.inr (.inl e))

/-- Glue the two caps when their distinguished artificial edges have the
    same value. The two actual joining edges inherit the value and its
    appropriate sign, in the initial bidirection. -/
theorem flow_of_caps (flip : Bool) (k : ℕ) (a : Option A → ℤ) (b : Option B → ℤ)
    (ha : (cap X.left X.lport X.lout flip).IsFlow a)
    (hb : (cap X.right X.rport X.rout flip).IsFlow b)
    (hka : ∀ e, InRange k (a e)) (hkb : ∀ e, InRange k (b e))
    (hjoin : a none = b none) : X.graph.HasFlow k := by
  let p : Bool → ℤ := fun h => if h then flipSign flip (b none) else b none
  have hcapA : capValues (a ∘ some) (b none) = a := by
    funext e
    cases e <;> simp [capValues, hjoin]
  have hcapB : capValues (b ∘ some) (b none) = b := by
    funext e
    cases e <;> rfl
  refine ⟨joinValues (a ∘ some) (b ∘ some) p, ?_, ?_⟩
  · rintro (v | v)
    · rw [X.net_graph_left, ← net_cap X.left X.lport X.lout flip, hcapA]
      exact ha v
    · rw [X.net_graph_right, ← net_cap X.right X.rport X.rout flip, hcapB]
      exact hb v
  · rintro (e | (e | e))
    · exact hka (some e)
    · exact hkb (some e)
    · cases e
      · exact hkb none
      · exact (flipSign_inRange flip).2 (hkb none)

end Finite
end TwoShore
end Flow8
