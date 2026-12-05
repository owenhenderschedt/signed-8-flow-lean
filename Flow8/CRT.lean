import Flow8.Statements
import Mathlib.Data.ZMod.Basic

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

def modularNet {A : Type*} [Ring A] (f : E → A) (v : V) : A :=
  ∑ e, ((if G.vertex e false = v then (G.sign e false : A) * f e else 0) +
    (if G.vertex e true = v then (G.sign e true : A) * f e else 0))

/-- The product-group formulation of the cited balanced modular theorem. -/
def HasBalancedTwoThree : Prop :=
  ∃ f : E → ZMod 2 × ZMod 3, (∀ e, f e ≠ 0) ∧ (∀ v, G.modularNet f v = 0) ∧
    Even (Nat.card {e : E // G.negative e ∧ (f e).1 ≠ 0})

private def crt : ZMod 6 ≃+* (ZMod 2 × ZMod 3) :=
  ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)

private lemma cast_crt (x : ℤ) : crt (x : ZMod 6) = ((x : ZMod 2), (x : ZMod 3)) := by
  rw [map_intCast]
  rfl

private lemma zmod_net (n : ℕ) (f : E → ℤ) (v : V) :
    (G.net f v : ZMod n) = G.modularNet (fun e => (f e : ZMod n)) v := by
  unfold net modularNet contrib
  simp only [Int.cast_sum, Int.cast_add, Int.cast_ite, Int.cast_mul, Int.cast_zero]

private lemma crt_net (f : E → ZMod 6) (v : V) :
    crt (G.modularNet f v) = G.modularNet (fun e => crt (f e)) v := by
  unfold modularNet
  simp only [map_sum, map_add]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hf : G.vertex e false = v <;> by_cases ht : G.vertex e true = v <;>
    simp [hf, ht, map_mul, map_zero, map_intCast]

private lemma parity_as_projection (x : ℤ) :
    Odd x ↔ (crt (x : ZMod 6)).1 ≠ 0 := by
  rw [cast_crt]
  change Odd x ↔ (x : ZMod 2) ≠ 0
  rw [ne_eq, ZMod.intCast_eq_zero_iff_even, Int.even_iff, Int.odd_iff]
  omega

private lemma balance_card (f : E → ℤ) :
    Nat.card {e : E // G.negative e ∧ Odd (f e)} =
      Nat.card {e : E // G.negative e ∧ (crt (f e : ZMod 6)).1 ≠ 0} := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl E) (fun e => and_congr_right fun _ => parity_as_projection (f e))

/-- The explicit seed premise is equivalent to the cited `ℤ₂ × ℤ₃`
    statement, including its specific parity condition on negative edges. -/
theorem balanced_mod_six_iff_two_three : G.HasBalancedModSix ↔ G.HasBalancedTwoThree := by
  constructor
  · rintro ⟨x, hb, hn, he⟩
    refine ⟨fun e => crt (x e : ZMod 6), ?_, ?_, ?_⟩
    · intro e hz
      have h := crt.injective (hz.trans crt.map_zero.symm)
      have hd := (CharP.intCast_eq_zero_iff (ZMod 6) 6 (x e)).mp h
      have := hb e
      omega
    · intro v
      rw [← G.crt_net, ← G.zmod_net]
      rw [(CharP.intCast_eq_zero_iff (ZMod 6) 6 _).mpr (hn v), map_zero]
    · exact G.balance_card x ▸ he
  · rintro ⟨f, hn, hf, he⟩
    let x (e : E) : ℤ := (crt.symm (f e)).val
    have hx (e : E) : ((x e : ℤ) : ZMod 6) = crt.symm (f e) := by
      change (((crt.symm (f e)).val : ℤ) : ZMod 6) = crt.symm (f e)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hcrt (e : E) : crt ((x e : ℤ) : ZMod 6) = f e := by rw [hx, crt.apply_symm_apply]
    refine ⟨x, ?_, ?_, ?_⟩
    · intro e
      have hlt := ZMod.val_lt (crt.symm (f e))
      have hp : 0 < (crt.symm (f e)).val := by
        by_contra hh
        have hz : (crt.symm (f e)).val = 0 := by omega
        have hz' := (ZMod.val_eq_zero _).mp hz
        apply hn e
        rw [← crt.apply_symm_apply (f e), hz', map_zero]
      change 1 ≤ ((crt.symm (f e)).val : ℤ) ∧ ((crt.symm (f e)).val : ℤ) ≤ 5
      omega
    · intro v
      apply (CharP.intCast_eq_zero_iff (ZMod 6) 6 _).mp
      apply crt.injective
      rw [G.zmod_net, G.crt_net, map_zero]
      simpa only [hcrt] using hf v
    · rw [G.balance_card]
      simpa only [hcrt] using he

end Flow8.SignedGraph
