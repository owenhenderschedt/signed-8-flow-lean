import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Parity correction for a double cut-piece

A modular flow with a single nonzero boundary contribution modulo three
forces an odd-negative closed walk in the support of its ternary coordinate.
The mod-two edge-use counts of that walk give the required correction.
Loops are counted by their two incidences.
-/

namespace Flow8.CutPiece

open scoped BigOperators

/-- Switching sign, with the exponent in characteristic two. -/
def switchSign (p : ZMod 2) : ZMod 3 :=
  if p = 0 then 1 else -1

private theorem switchSign_add (p q : ZMod 2) :
    switchSign (p + q) = switchSign p * switchSign q := by
  fin_cases p <;> fin_cases q <;> decide

private theorem switchSign_sq (p : ZMod 2) :
    switchSign p * switchSign p = 1 := by
  fin_cases p <;> decide

private theorem different_add (p q : ZMod 2) (h : p ≠ q) : p + q = 1 := by
  fin_cases p <;> fin_cases q <;> first | exact False.elim (h rfl) | decide

private theorem add_self_two (p : ZMod 2) : p + p = 0 := by
  fin_cases p <;> decide

/-- Contribution of the two incidences at a vertex, with the left incidence
normalized to point out. For a negative edge the right incidence also points out. -/
def edgeNet {V : Type*} [DecidableEq V] (l r v : V) (neg : ZMod 2) (x : ZMod 3) :
    ZMod 3 :=
  (if l = v then x else 0) + (if r = v then -switchSign neg * x else 0)

/-- The unsigned incidence function in characteristic two. -/
def inc₂ {V : Type*} [DecidableEq V] (l r v : V) : ZMod 2 :=
  (if l = v then 1 else 0) + (if r = v then 1 else 0)

/-- Existence of a supported walk, tagged by its negative-edge parity.
The constructor for a single edge retains both endpoint indices, even for loops. -/
inductive Walk {V E : Type*} (left right : E → V) (neg : E → ZMod 2)
    (good : E → Prop) : V → V → ZMod 2 → Prop
  | nil (v : V) : Walk left right neg good v v 0
  | forward (e : E) (he : good e) : Walk left right neg good (left e) (right e) (neg e)
  | backward (e : E) (he : good e) : Walk left right neg good (right e) (left e) (neg e)
  | append {u v w : V} {p q : ZMod 2} :
      Walk left right neg good u v p → Walk left right neg good v w q →
      Walk left right neg good u w (p + q)

namespace Walk

variable {V E : Type*} {l r : E → V} {n : E → ZMod 2} {g : E → Prop}

theorem reverse {u v : V} {p : ZMod 2} (h : Walk l r n g u v p) :
    Walk l r n g v u p := by
  induction h with
  | nil u => exact .nil u
  | forward e he => exact .backward e he
  | backward e he => exact .forward e he
  | append h₁ h₂ h₁r h₂r => simpa only [add_comm] using h₂r.append h₁r

/-- The mod-two incidence boundary of a walk consists of its endpoints.
An edge used twice contributes zero, whether it is positive or negative. -/
theorem parity_vector [Fintype E] [DecidableEq V] {u v : V} {p : ZMod 2}
    (h : Walk l r n g u v p) :
    ∃ a : E → ZMod 2,
      (∀ e, ¬ g e → a e = 0) ∧
      (∀ w, (∑ e, inc₂ (l e) (r e) w * a e) = inc₂ u v w) ∧
      ∑ e, n e * a e = p := by
  classical
  induction h with
  | nil u =>
      exact ⟨fun _ => 0, fun _ _ => rfl,
        fun w => by simp [inc₂, add_self_two], by simp⟩
  | forward a ha =>
      exact ⟨fun e => if e = a then 1 else 0, fun e he => by
        by_cases h : e = a
        · exact False.elim (he (h ▸ ha))
        · simp [h],
        fun w => by simp [mul_ite], by simp [mul_ite]⟩
  | backward a ha =>
      exact ⟨fun e => if e = a then 1 else 0, fun e he => by
        by_cases h : e = a
        · exact False.elim (he (h ▸ ha))
        · simp [h],
        fun w => by simp [mul_ite, inc₂, add_comm], by simp [mul_ite]⟩
  | @append u v w p q h₁ h₂ ih₁ ih₂ =>
      obtain ⟨a, hag, hai, han⟩ := ih₁
      obtain ⟨b, hbg, hbi, hbn⟩ := ih₂
      refine ⟨fun e => a e + b e, fun e he => by simp [hag e he, hbg e he], ?_, ?_⟩
      · intro x
        simp only [mul_add, Finset.sum_add_distrib]
        rw [hai, hbi]
        simp only [inc₂]
        calc
          _ = (if u = x then (1 : ZMod 2) else 0) +
              ((if v = x then 1 else 0) + (if v = x then 1 else 0)) +
              (if w = x then 1 else 0) := by ac_rfl
          _ = _ := by rw [add_self_two, add_zero]
      · simp [mul_add, Finset.sum_add_distrib, han, hbn]

end Walk

/-- A mod-three flow with just one nonzero port forces an even subgraph in its
support whose number of negative edges is odd. Its indicator is written as
a function into characteristic two. The result also covers signed multigraphs. -/
theorem exists_parity_correction {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (left right : E → V) (neg : E → ZMod 2) (psi : E → ZMod 3)
    (port : V) (b : ZMod 3) (hb : b ≠ 0)
    (hnet : ∀ v, (∑ e, edgeNet (left e) (right e) v (neg e) (psi e)) +
      (if port = v then b else 0) = 0) :
    ∃ adjust : E → ZMod 2,
      (∀ e, psi e = 0 → adjust e = 0) ∧
      (∀ v, ∑ e, inc₂ (left e) (right e) v * adjust e = 0) ∧
      ∑ e, neg e * adjust e = 1 := by
  classical
  let W := Walk left right neg (fun e => psi e ≠ 0)
  have hwalk : W port port 1 := by
    by_contra hnone
    let reachable (v : V) : Prop := ∃ p, W port v p
    let potential (v : V) : ZMod 2 := if W port v 0 then 0 else 1
    have uniqueParity {v : V} {p q : ZMod 2} (h₁ : W port v p) (h₂ : W port v q) :
        p = q := by
      by_contra h
      have hw := h₁.append h₂.reverse
      rw [different_add p q h] at hw
      exact hnone hw
    have potential_eq {v : V} {p : ZMod 2} (h : W port v p) : potential v = p := by
      simp only [potential]
      split
      · rename_i hz
        exact uniqueParity hz h
      · rename_i hn
        fin_cases p
        · exact (hn h).elim
        · rfl
    let s (v : V) : ZMod 3 := if reachable v then switchSign (potential v) else 0
    have cancel (e : E) :
        s (left e) * psi e + s (right e) * (-switchSign (neg e) * psi e) = 0 := by
      by_cases he : psi e = 0
      · simp [he]
      have wf : W (left e) (right e) (neg e) := .forward e he
      by_cases hl : reachable (left e)
      · obtain ⟨p, hp⟩ := hl
        have hr : reachable (right e) := ⟨p + neg e, hp.append wf⟩
        have hx := potential_eq hp
        have hy := potential_eq (hp.append wf)
        have hl' : reachable (left e) := ⟨p,hp⟩
        simp only [s, if_pos hl', if_pos hr, hx, hy, switchSign_add]
        have hc :
            switchSign p * switchSign (neg e) * (-switchSign (neg e) * psi e) =
              -(switchSign p * psi e) := by
          rw [neg_mul, mul_neg, ← mul_assoc, mul_assoc (switchSign p),
            switchSign_sq, mul_one]
        rw [hc, add_neg_cancel]
      · have hr : ¬ reachable (right e) := by
          rintro ⟨p, hp⟩
          exact hl ⟨p + neg e, hp.append wf.reverse⟩
        simp [s, hl, hr]
    have edgeSum (e : E) :
        (∑ v, s v * edgeNet (left e) (right e) v (neg e) (psi e)) = 0 := by
      simpa [edgeNet, Finset.sum_add_distrib, mul_add, mul_ite, eq_comm] using cancel e
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl
      (fun v _ => congrArg (fun t => s v * t) (hnet v))
    have hzero : s port * b = 0 := by
      have hex : (∑ v, ∑ e, s v * edgeNet (left e) (right e) v (neg e) (psi e)) = 0 := by
        rw [Finset.sum_comm]
        simp [edgeSum]
      simpa [Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_ite, eq_comm, hex] using hsum
    have hp : W port port 0 := .nil port
    have hr : reachable port := ⟨0, hp⟩
    have hsp : s port = 1 := by simp [s, hr, switchSign, potential_eq hp]
    exact hb (by simpa [hsp] using hzero)
  obtain ⟨a, hag, hai, han⟩ := hwalk.parity_vector
  exact ⟨a, fun e he => hag e (by simp [he]),
    fun v => by simpa [inc₂, add_self_two] using hai v, han⟩

/-- The correction does not affect residues modulo three, preserves modulo-two
conservation, and can change the number of negative edges with odd residue to
either prescribed parity. -/
theorem set_negative_parity {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (left right : E → V) (neg : E → ZMod 2) (p : E → ZMod 2) (psi : E → ZMod 3)
    (port : V) (b : ZMod 3) (hb : b ≠ 0)
    (hnet : ∀ v, (∑ e, edgeNet (left e) (right e) v (neg e) (psi e)) +
      (if port = v then b else 0) = 0)
    (target : ZMod 2) :
    ∃ p' : E → ZMod 2,
      (∀ e, psi e = 0 → p' e = p e) ∧
      (∀ v, ∑ e, inc₂ (left e) (right e) v * p' e =
        ∑ e, inc₂ (left e) (right e) v * p e) ∧
      ∑ e, neg e * p' e = target := by
  by_cases h : ∑ e, neg e * p e = target
  · exact ⟨p, fun _ _ => rfl, fun _ => rfl, h⟩
  obtain ⟨a, ha, hz, ho⟩ := exists_parity_correction left right neg psi port b hb hnet
  refine ⟨fun e => p e + a e, fun e he => by simp [ha e he], ?_, ?_⟩
  · intro v
    simp [mul_add, Finset.sum_add_distrib, hz]
  · simp only [mul_add, Finset.sum_add_distrib, ho]
    have hxor := different_add _ _ h
    rw [← hxor, ← add_assoc, add_self_two, zero_add]

end Flow8.CutPiece
