import Flow8.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Flow8.SignedGraph

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

lemma net_add_smul (x y : E → ℤ) (a : ℤ) (v : V) :
    G.net (fun e => x e + a * y e) v = G.net x v + a * G.net y v := by
  classical
  simp only [net, contrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split <;> split <;> simp_all only [mul_zero, add_zero, zero_add, mul_add] <;>
    simp only [mul_left_comm (G.sign e false), mul_left_comm (G.sign e true)] <;> ac_rfl

/-- Integer circulation on each edge separately suffices for simultaneous
nonzero values. The coefficient is chosen uniformly large over the finite
set of edges already handled. -/
theorem admissible_of_edge_witnesses
    (w : ∀ e, ∃ x, G.IsFlow x ∧ x e ≠ 0) : G.FlowAdmissible := by
  classical
  have combine : ∀ S : Finset E, ∃ x, G.IsFlow x ∧ ∀ e ∈ S, x e ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp [IsFlow, net, contrib], by simp⟩
    | @insert e S he ih =>
      obtain ⟨x, hx, hxS⟩ := ih
      obtain ⟨y, hy, hyE⟩ := w e
      let m : ℤ := (((∑ j ∈ insert e S, (x j).natAbs) + 1 : ℕ) : ℤ)
      refine ⟨fun j => x j + m * y j, ?_, ?_⟩
      · intro v
        simp [G.net_add_smul, hx v, hy v]
      · intro j hj hzero
        have hbound := Finset.single_le_sum (f := fun j => (x j).natAbs)
          (fun (j : E) (_ : j ∈ insert e S) => Nat.zero_le (x j).natAbs) hj
        have hm : (x j).natAbs < m.natAbs := by
          simp only [m, Int.natAbs_natCast]
          exact Nat.lt_succ_of_le hbound
        by_cases hyj : y j = 0
        · have hje : j ≠ e := by rintro rfl; exact hyE hyj
          exact hxS j ((Finset.mem_insert.mp hj).resolve_left hje) (by simpa [hyj] using hzero)
        · have h := congrArg Int.natAbs (eq_neg_of_add_eq_zero_left hzero)
          rw [Int.natAbs_neg, Int.natAbs_mul] at h
          have hpos : 1 ≤ (y j).natAbs := by omega
          have := Nat.le_mul_of_pos_right m.natAbs (by omega : 0 < (y j).natAbs)
          omega
  obtain ⟨x, hx, hnz⟩ := combine Finset.univ
  exact ⟨x, hx, fun e => hnz e (Finset.mem_univ e)⟩

end Flow8.SignedGraph
