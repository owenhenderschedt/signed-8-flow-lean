import Flow8.Basic
import Mathlib.Data.Fintype.BigOperators

namespace Flow8.CutPiece

open scoped BigOperators

private theorem light_sign_arith (s a b : ℤ) (hs : Light s)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∃ x : ℤ, InRange 8 x ∧ (a * x + a * x) + b * s = 0 := by
  have hs' : s = 2 ∨ s = -2 ∨ s = 4 ∨ s = -4 := by
    rcases hs with hs | hs
    · have h := (Int.natAbs_eq_natAbs_iff (b := (2 : ℤ))).mp hs
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((Int.natAbs_eq_natAbs_iff (b := (4 : ℤ))).mp hs))
  refine ⟨(-a * b * s) / 2, ?_⟩
  rcases hs' with hs' | hs' | hs' | hs' <;>
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    subst s <;> subst a <;> subst b <;> simp only [InRange] <;> decide

/-- A one-vertex cut-piece has a negative loop and just one incident
boundary edge. Every light integer on that edge extends, in any bidirection. -/
theorem one_vertex_extension {V E : Type*} [Fintype E] [DecidableEq V]
    (G : SignedGraph V E) (v : V) (loop port : E) (hne : loop ≠ port)
    (bend : Bool) (hl₀ : G.vertex loop false = v) (hl₁ : G.vertex loop true = v)
    (hl : G.negative loop) (hp : G.vertex port bend = v) (hp' : G.vertex port (!bend) ≠ v)
    (honly : ∀ e h, G.vertex e h = v → e = loop ∨ e = port)
    (s : ℤ) (hs : Light s) :
    ∃ x : E → ℤ, G.LocalFlow {v} 8 x ∧ x port = s := by
  classical
  obtain ⟨z, hz, hzero⟩ := light_sign_arith s (G.sign loop false) (G.sign port bend) hs
    (G.sign_eq loop false) (G.sign_eq port bend)
  let x (e : E) : ℤ := if e = loop then z else if e = port then s else 1
  have xl : x loop = z := by simp [x]
  have xp : x port = s := by simp [x, hne.symm]
  have hls : G.sign loop true = G.sign loop false := by
    rw [SignedGraph.negative] at hl
    simp [SignedGraph.sign, hl]
  have hsRange : InRange 8 s := by
    rcases hs with hs | hs <;> simp [InRange, hs]
  refine ⟨x, ⟨fun w hw => ?_, fun e he => ?_⟩, xp⟩
  · have hw' : w = v := hw
    subst w
    have sumSplit (e : E) :
        ((if G.vertex e false = v then G.contrib x e false else 0) +
          (if G.vertex e true = v then G.contrib x e true else 0)) =
        (if e = loop then G.sign loop false * z + G.sign loop false * z else 0) +
          (if e = port then G.sign port bend * s else 0) := by
      by_cases h1 : e = loop
      · subst e
        simp [hl₀, hl₁, hls, hne, SignedGraph.contrib, xl]
      · by_cases h2 : e = port
        · subst e
          cases bend <;> simp_all [SignedGraph.contrib]
        · have gone (h : Bool) : G.vertex e h ≠ v :=
            fun hv => (honly e h hv).elim h1 h2
          simp [h1, h2, gone]
    simpa [SignedGraph.net, sumSplit, Finset.sum_add_distrib] using hzero
  · obtain ⟨h, he⟩ := he
    rcases honly e h he with rfl | rfl
    · rwa [xl]
    · rwa [xp]

end Flow8.CutPiece
