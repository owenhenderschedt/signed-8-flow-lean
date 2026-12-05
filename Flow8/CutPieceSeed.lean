import Flow8.Statements
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Flow8.SignedGraph

open scoped BigOperators

universe u

variable {V E : Type u}

/-- Attach a new vertex to the light port and put a negative loop at the
new vertex. The heavy port has been omitted. The contribution at the
light port is represented directly, so its own incidence points out. -/
def lightCap (G : SignedGraph V E) (lightAt : V) : SignedGraph (Option V) (E ⊕ Bool) where
  vertex
    | .inl e, h => some (G.vertex e h)
    | .inr false, h => if h then none else some lightAt
    | .inr true, _ => none
  outward
    | .inl e, h => G.outward e h
    | .inr _, _ => true

variable [Fintype E] [DecidableEq V]
variable (G : SignedGraph V E)

theorem lightCap_net_some (lightAt v : V) (f : E ⊕ Bool → ℤ) :
    (G.lightCap lightAt).net f (some v) =
      G.net (fun e => f (.inl e)) v + (if lightAt = v then f (.inr false) else 0) := by
  simp [net, contrib, sign, lightCap, Fintype.sum_sum_type]
  all_goals
    apply Finset.sum_congr rfl
    intro e _
    by_cases h₀ : G.outward e false = true <;> by_cases h₁ : G.outward e true = true <;>
      simp [h₀,h₁]

theorem lightCap_net_none (lightAt : V) (f : E ⊕ Bool → ℤ) :
    (G.lightCap lightAt).net f none = f (.inr false) + 2 * f (.inr true) := by
  simp [net, contrib, sign, lightCap, Fintype.sum_sum_type, two_mul]
  ac_rfl

private theorem net_sub' (x y : E → ℤ) (v : V) :
    G.net (fun e => x e - y e) v = G.net x v - G.net y v := by
  simp only [net, contrib, mul_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h0 : G.vertex e false = v <;> by_cases h1 : G.vertex e true = v <;>
    simp [h0,h1]
  all_goals omega

private theorem net_six_dvd (v : V) : 6 ∣ G.net (fun _ => 6) v := by
  unfold net contrib
  apply Finset.dvd_sum
  intro e _
  apply dvd_add
  · split
    · exact ⟨G.sign e false, mul_comm _ _⟩
    · exact dvd_zero _
  · split
    · exact ⟨G.sign e true, mul_comm _ _⟩
    · exact dvd_zero _

private theorem light_residue_choice {s q : ℤ} (hs : Light s)
    (hq : q = 2 ∨ q = 4) : (6 ∣ s - q) ∨ (6 ∣ s + q) := by
  have hs' : s = 2 ∨ s = -2 ∨ s = 4 ∨ s = -4 := by
    rcases hs with hs | hs
    · have h := (Int.natAbs_eq_natAbs_iff (b := (2 : ℤ))).mp hs
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((Int.natAbs_eq_natAbs_iff (b := (4 : ℤ))).mp hs))
  rcases hq with hq | hq <;> rcases hs' with hs' | hs' | hs' | hs' <;> omega

/-- Use the balanced modular-six theorem on the capped graph. The negative
loop ensures an even nonzero port residue, and global negation lets us
match either light residue on this port. The heavy port can be restored
with its prescribed contribution because it is zero modulo six. -/
theorem heavy_light_seed [Fintype V] (hmod : DeVosBalancedSix.{u})
    (lightAt heavyAt : V) (hl hh : ℤ) (hlight : Light hl) (hheavy : Heavy hh)
    (hcap : (G.lightCap lightAt).FlowAdmissible) :
    ∃ x : E → ℤ, (∀ e, 1 ≤ x e ∧ x e ≤ 5) ∧
      ∀ v, 6 ∣ (G.net x v + (if lightAt = v then hl else 0) +
        (if heavyAt = v then hh else 0)) := by
  obtain ⟨f, hbounds, hdiv, _⟩ :=
    hmod (Option V) (E ⊕ Bool) (G.lightCap lightAt) hcap
  let x (e : E) : ℤ := f (.inl e)
  let q : ℤ := f (.inr false)
  have hq : q = 2 ∨ q = 4 := by
    have hd := hdiv none
    rw [G.lightCap_net_none] at hd
    have hb := hbounds (.inr false)
    change 1 ≤ q ∧ q ≤ 5 at hb
    change 6 ∣ q + 2 * f (.inr true) at hd
    omega
  have hnet (v : V) : 6 ∣ G.net x v + (if lightAt = v then q else 0) := by
    simpa only [G.lightCap_net_some, x, q] using hdiv (some v)
  have hheavy' : 6 ∣ hh := by
    rcases (Int.natAbs_eq_natAbs_iff (b := (6 : ℤ))).mp hheavy with h | h <;> omega
  rcases light_residue_choice hlight hq with hkeep | hflip
  · refine ⟨x, fun e => hbounds (.inl e), fun v => ?_⟩
    have hn := hnet v
    by_cases hp : lightAt = v <;> by_cases hp' : heavyAt = v <;>
      simp only [hp, hp', if_true, if_false] at hn ⊢ <;> omega
  · let y (e : E) : ℤ := 6 - x e
    refine ⟨y, fun e => ?_, fun v => ?_⟩
    · change 1 ≤ 6 - x e ∧ 6 - x e ≤ 5
      have h : 1 ≤ x e ∧ x e ≤ 5 := hbounds (.inl e)
      omega
    · change 6 ∣ (G.net (fun e => 6 - x e) v + _ + _)
      rw [G.net_sub']
      have h6 := G.net_six_dvd v
      have hn := hnet v
      by_cases hp : lightAt = v <;> by_cases hp' : heavyAt = v <;>
        simp only [hp, hp', if_true, if_false] at hn ⊢ <;> omega

end Flow8.SignedGraph
