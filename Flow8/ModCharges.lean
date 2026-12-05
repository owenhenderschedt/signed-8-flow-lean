import Flow8.Charges
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Charge realization over the ternary factor. On any unbalanced component
of an allowed subgraph the signed-incidence map is surjective over ZMod 3.
This discharges the linear algebra in the unbalanced circuit case of the
DeVos et al. watering extension. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

def netThree (x : E → ZMod 3) (v : V) : ZMod 3 :=
  ∑ e, ((if G.vertex e false = v then (G.sign e false : ZMod 3) * x e else 0) +
    (if G.vertex e true = v then (G.sign e true : ZMod 3) * x e else 0))

theorem netThree_intCast (x : E → ℤ) (v : V) :
    G.netThree (fun e => (x e : ZMod 3)) v = (G.net x v : ZMod 3) := by
  simp only [netThree, net, Int.cast_sum, Int.cast_add, Int.cast_ite, Int.cast_zero,
    contrib, Int.cast_mul]

lemma netThree_add_mul (x y : E → ZMod 3) (a : ZMod 3) (v : V) :
    G.netThree (fun e => x e + a * y e) v = G.netThree x v + a * G.netThree y v := by
  simp only [netThree, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h0 : G.vertex e false = v <;> by_cases h1 : G.vertex e true = v <;>
    simp [h0, h1] <;> ring

lemma netThree_sum {I : Type*} (T : Finset I) (x : I → E → ZMod 3) (v : V) :
    G.netThree (fun e => ∑ i ∈ T, x i e) v = ∑ i ∈ T, G.netThree (x i) v := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [netThree]
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    have h : (fun e => x i e + ∑ j ∈ T, x j e) =
        fun e => x i e + 1 * ∑ j ∈ T, x j e := by simp
    rw [h, G.netThree_add_mul, ih, one_mul]

def chargeThree (u : V) (a : ZMod 3) : V → ZMod 3 :=
  fun v => if v = u then a else 0

/-- Any ternary charge at a vertex reachable from its opposite lift is
realizable while retaining the given support restriction. -/
theorem realizes_chargeThree (allowed : Set E) (v : V) (a : ZMod 3)
    (hr : (G.signedCover allowed).Reachable (v,true) (v,false)) :
    ∃ x : E → ZMod 3, (∀ e ∉ allowed, x e = 0) ∧ ∀ u, G.netThree x u = chargeThree v a u := by
  obtain ⟨x, hx, hnet⟩ := G.realizes_two_of_cover_reachable allowed v hr
  let c : ZMod 3 := 2 * a
  refine ⟨fun e => c * (x e : ZMod 3), ?_, ?_⟩
  · intro e he
    simp [hx e he]
  · intro u
    have he :
        (fun e => c * (x e : ZMod 3)) = (fun e => 0 + c * (x e : ZMod 3)) := by
      funext e
      simp
    rw [he, G.netThree_add_mul, G.netThree_intCast, hnet]
    have hn : G.netThree (fun _ => 0) u = 0 := by simp [netThree]
    rw [hn, zero_add]
    by_cases hu : u = v
    · simp only [charge, chargeThree, hu, if_true, Int.cast_ofNat, c]
      have hh : (2 : ZMod 3) * 2 = 1 := by decide
      calc
        (2 : ZMod 3) * a * 2 = (2 * 2) * a := by ring
        _ = a := by rw [hh, one_mul]
    · simp [charge, chargeThree, hu]

/-- Arbitrary ternary charges on unbalanced components extend, with no
condition away from those components beyond zero demand. -/
theorem realizes_ternary_demand_of_unbalanced [Fintype V] (allowed : Set E)
    (q : V → ZMod 3)
    (hr : ∀ v, q v ≠ 0 → (G.signedCover allowed).Reachable (v,true) (v,false)) :
    ∃ x : E → ZMod 3, (∀ e ∉ allowed, x e = 0) ∧ ∀ u, G.netThree x u = q u := by
  classical
  have hlocal (v : V) :
      ∃ x : E → ZMod 3, (∀ e ∉ allowed, x e = 0) ∧
        ∀ u, G.netThree x u = chargeThree v (q v) u := by
    by_cases hz : q v = 0
    · exact ⟨fun _ => 0, fun _ _ => rfl, fun u => by simp [netThree, chargeThree, hz]⟩
    · exact G.realizes_chargeThree allowed v (q v) (hr v hz)
  choose x hzero hnet using hlocal
  refine ⟨fun e => ∑ v, x v e, ?_, ?_⟩
  · intro e he
    simp [fun v => hzero v e he]
  · intro u
    rw [G.netThree_sum]
    simp_rw [hnet, chargeThree]
    simp

end Flow8.SignedGraph
