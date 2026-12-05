import Flow8.CutPiece
import Flow8.CutPieceSeed
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace Flow8.SignedGraph

variable {V E : Type*} (G : SignedGraph V E)

/-- An indicator for negative edges, with values in characteristic two. -/
def negative₂ (e : E) : ZMod 2 :=
  if G.outward e false = G.outward e true then 1 else 0

variable [Fintype E] [DecidableEq V]

open Flow8.CutPiece

private theorem net_cast_two (x : E → ℤ) (v : V) :
    ((G.net x v : ℤ) : ZMod 2) =
      ∑ e, inc₂ (G.vertex e false) (G.vertex e true) v * (x e : ZMod 2) := by
  classical
  simp only [net, Int.cast_sum, Int.cast_add]
  apply Finset.sum_congr rfl
  intro e _
  have hs (b : Bool) : ((G.sign e b : ℤ) : ZMod 2) = 1 := by
    rcases G.sign_eq e b with h | h
    · rw [h]; decide
    · rw [h]; decide
  by_cases h0 : G.vertex e false = v <;> by_cases h1 : G.vertex e true = v <;>
    simp [inc₂, contrib, h0,h1, Int.cast_mul, hs, add_mul]

private theorem net_cast_three (x : E → ℤ) (v : V) :
    ((G.net x v : ℤ) : ZMod 3) =
      ∑ e, edgeNet (G.vertex e false) (G.vertex e true) v (G.negative₂ e)
        (G.sign e false * x e : ℤ) := by
  classical
  simp only [net, Int.cast_sum, Int.cast_add]
  apply Finset.sum_congr rfl
  intro e _
  cases hb0 : G.outward e false <;> cases hb1 : G.outward e true <;>
    by_cases h0 : G.vertex e false = v <;> by_cases h1 : G.vertex e true = v <;>
    simp [edgeNet, switchSign, negative₂, contrib, sign, h0,h1,hb0,hb1]

private theorem residue_of_pair (p : ZMod 2) (q : ZMod 3)
    (hnz : p ≠ 0 ∨ q ≠ 0) :
    ∃ r : ℤ, (1 ≤ r ∧ r ≤ 5) ∧ (r : ZMod 2) = p ∧ (r : ZMod 3) = q := by
  fin_cases p <;> fin_cases q
  · exact False.elim (hnz.elim (fun h => h rfl) (fun h => h rfl))
  · exact ⟨4, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨5, by decide⟩

/-- A modular-six seed with just one port nonzero modulo three may be chosen
with either negative-odd-edge parity. Switching the parity only acts on
edges already nonzero modulo three and leaves all their mod-three values
unchanged. -/
theorem seed_with_parity [Fintype V] (x : E → ℤ)
    (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5) (fixed : V → ℤ)
    (hnet : ∀ v, 6 ∣ G.net x v + fixed v)
    (port : V) (β : ZMod 3) (hb : β ≠ 0)
    (hfixed : ∀ v, (fixed v : ZMod 3) = if port = v then β else 0)
    (desired : ZMod 2) :
    ∃ y : E → ℤ, (∀ e, 1 ≤ y e ∧ y e ≤ 5) ∧
      (∀ v, 6 ∣ G.net y v + fixed v) ∧
      (∑ e, G.negative₂ e * (y e : ZMod 2)) = desired := by
  classical
  let psi (e : E) : ZMod 3 := (G.sign e false * x e : ℤ)
  have hternary (v : V) :
      (∑ e, edgeNet (G.vertex e false) (G.vertex e true) v (G.negative₂ e) (psi e)) +
        (if port = v then β else 0) = 0 := by
    have hd : 3 ∣ G.net x v + fixed v := by have h := hnet v; omega
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 hd
    rwa [Int.cast_add, G.net_cast_three, hfixed] at hcast
  obtain ⟨p', hp', hcon, hpar⟩ :=
    set_negative_parity (G.vertex · false) (G.vertex · true) G.negative₂
      (fun e => (x e : ZMod 2)) psi port β hb hternary desired
  have hnz (e : E) : p' e ≠ 0 ∨ (x e : ZMod 3) ≠ 0 := by
    by_cases ht : (x e : ZMod 3) = 0
    · left
      intro hf
      have hpsi : psi e = 0 := by simp [psi, ht]
      have hm : (x e : ZMod 2) = 0 := (hp' e hpsi).symm.trans hf
      have h₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hm
      have h₃ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 ht
      have h := hx e
      omega
    · exact Or.inr ht
  choose y hy hytwo hythree using fun e => residue_of_pair (p' e) (x e) (hnz e)
  refine ⟨y, hy, fun v => ?_, by simpa only [hytwo] using hpar⟩
  have htwo : (G.net y v : ZMod 2) = (G.net x v : ZMod 2) := by
    rw [G.net_cast_two, G.net_cast_two]
    simpa only [hytwo] using hcon v
  have hthree : (G.net y v : ZMod 3) = (G.net x v : ZMod 3) := by
    simp [G.net_cast_three, Int.cast_mul, hythree]
  have hconTwo : ((G.net y v + fixed v : ℤ) : ZMod 2) = 0 := by
    have hxTwo : 2 ∣ G.net x v + fixed v := by have h := hnet v; omega
    rw [Int.cast_add, htwo, ← Int.cast_add]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hxTwo
  have hconThree : ((G.net y v + fixed v : ℤ) : ZMod 3) = 0 := by
    have hxThree : 3 ∣ G.net x v + fixed v := by have h := hnet v; omega
    rw [Int.cast_add, hthree, ← Int.cast_add]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 hxThree
  have hdTwo := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hconTwo
  have hdThree := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hconThree
  omega

end Flow8.SignedGraph

namespace Flow8.SignedGraph

universe u

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

/-- Both fixed ports, expressed by their contributions at the original
vertices. Two ports on the same vertex are added. -/
def fixedPair (lightAt heavyAt : V) (hl hh : ℤ) (v : V) : ℤ :=
  (if lightAt = v then hl else 0) + (if heavyAt = v then hh else 0)

/-- The parity chosen here makes the total required degree in the
subdivision-and-lifting network even. -/
theorem heavy_light_seed_with_parity (hmod : DeVosBalancedSix.{u})
    (lightAt heavyAt : V) (hl hh : ℤ) (hlight : Light hl) (hheavy : Heavy hh)
    (hcap : (G.lightCap lightAt).FlowAdmissible) :
    ∃ x : E → ℤ, (∀ e, 1 ≤ x e ∧ x e ≤ 5) ∧
      (∀ v, 6 ∣ G.net x v + fixedPair lightAt heavyAt hl hh v) ∧
      (∑ e, G.negative₂ e * (x e : ZMod 2)) = -(((hl + hh) / 2 : ℤ) : ZMod 2) := by
  obtain ⟨y, hyrange, hdiv⟩ := G.heavy_light_seed hmod lightAt heavyAt hl hh hlight hheavy hcap
  have hn : (hl : ZMod 3) ≠ 0 := by
    intro h
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd hl 3).1 h
    rcases hlight with hlight | hlight
    · rcases (Int.natAbs_eq_natAbs_iff (b := (2 : ℤ))).mp hlight with h | h <;> omega
    · rcases (Int.natAbs_eq_natAbs_iff (b := (4 : ℤ))).mp hlight with h | h <;> omega
  have hthree : (hh : ZMod 3) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd hh 3).2
    rcases (Int.natAbs_eq_natAbs_iff (b := (6 : ℤ))).mp hheavy with h | h <;> omega
  have hfix (v : V) : (fixedPair lightAt heavyAt hl hh v : ZMod 3) =
      if lightAt = v then (hl : ZMod 3) else 0 := by
    by_cases h : lightAt = v <;> by_cases h' : heavyAt = v <;>
      simp [fixedPair, h, h', hthree]
  apply G.seed_with_parity y hyrange (fixedPair lightAt heavyAt hl hh) _ lightAt _ hn hfix
  intro v
  have h := hdiv v
  unfold fixedPair
  omega

end Flow8.SignedGraph
