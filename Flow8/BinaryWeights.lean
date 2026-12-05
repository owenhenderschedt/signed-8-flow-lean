import Flow8.Admissibility

namespace Flow8

/-- The three binary weights cannot cancel the most significant nonzero bit. -/
lemma binary_weight_in_range (a b c : ℤ)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : InRange 8 (a + 2 * b + 4 * c) := by
  unfold InRange
  constructor
  · rcases hnz with h | h | h <;> omega
  · omega

namespace SignedGraph
variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- Combine three unit circulations that cover the edges. This is also the
integer part of the pinned 8-flow argument: if the component values on `e`
encode the desired value `t`, the resulting flow has value exactly `t`. -/
theorem binary_flow (a b c : E → ℤ) (ha : G.IsFlow a) (hb : G.IsFlow b) (hc : G.IsFlow c)
    (ha' : ∀ e, -1 ≤ a e ∧ a e ≤ 1) (hb' : ∀ e, -1 ≤ b e ∧ b e ≤ 1)
    (hc' : ∀ e, -1 ≤ c e ∧ c e ≤ 1) (hnz : ∀ e, a e ≠ 0 ∨ b e ≠ 0 ∨ c e ≠ 0) :
    G.IsFlow (fun e => a e + 2 * b e + 4 * c e) ∧
      ∀ e, InRange 8 (a e + 2 * b e + 4 * c e) := by
  constructor
  · intro v
    rw [G.net_add_smul (fun e => a e + 2 * b e) c 4, G.net_add_smul, ha v, hb v, hc v]
    decide
  · intro e
    exact binary_weight_in_range _ _ _ (ha' e) (hb' e) (hc' e) (hnz e)

end SignedGraph
end Flow8
