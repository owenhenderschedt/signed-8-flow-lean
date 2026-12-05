import Flow8.ModCharges

/-! Charge realization on an ordinary component, the balanced counterpart
of ternary charge realization on an unbalanced component. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

private def positiveCoverLift (A : Set E) (hpos : ∀ e ∈ A, ¬ G.negative e) :
    G.underlyingOn A →g G.signedCover A where
  toFun v := (v, true)
  map_rel' := by
    rintro v w ⟨hn,e,he,b,hu,hv⟩
    refine ⟨fun h => hn (congrArg Prod.fst h), e, he, b, hu, hv, ?_⟩
    have h := hpos e he
    cases b <;> cases h₀ : G.outward e false <;> cases h₁ : G.outward e true <;>
      simp_all [negative, sign]

/-- A unit charge can be sent between two connected vertices on a positive
edge set, preserving the chosen support. -/
private theorem realizes_difference_positive (A : Set E) (hpos : ∀ e ∈ A, ¬ G.negative e)
    {u r : V} (hreach : (G.underlyingOn A).Reachable u r) :
    G.Realizes A (fun v => charge u 1 v - charge r 1 v) := by
  obtain ⟨w⟩ := hreach.map (G.positiveCoverLift A hpos)
  simpa [polarity, positiveCoverLift] using G.realizes_cover_walk A w

private theorem netThree_mul (x : E → ZMod 3) (a : ZMod 3) (v : V) :
    G.netThree (fun e => a * x e) v = a * G.netThree x v := by
  have hz : G.netThree (fun _ => 0) v = 0 := by simp [netThree]
  simpa [hz] using G.netThree_add_mul (fun _ => 0) x a v

/-- An arbitrary zero-total ternary demand can be realized by a circulation
with sources and sinks in a connected positive component. Vertices of zero
demand need not be connected to the base vertex. -/
theorem realizes_ternary_demand_of_positive [Fintype V] (A : Set E)
    (hpos : ∀ e ∈ A, ¬ G.negative e) (q : V → ZMod 3) (r : V)
    (hr : ∀ u, q u ≠ 0 → (G.underlyingOn A).Reachable u r)
    (hq : ∑ u, q u = 0) :
    ∃ x : E → ZMod 3, (∀ e ∉ A, x e = 0) ∧ ∀ v, G.netThree x v = q v := by
  classical
  have hlocal (u : V) :
      ∃ x : E → ZMod 3, (∀ e ∉ A, x e = 0) ∧
        ∀ v, G.netThree x v = chargeThree u (q u) v - chargeThree r (q u) v := by
    by_cases hz : q u = 0
    · exact ⟨fun _ => 0, fun _ _ => rfl, fun v => by simp [netThree, chargeThree, hz]⟩
    · obtain ⟨x, hzero, hx⟩ := G.realizes_difference_positive A hpos (hr u hz)
      refine ⟨fun e => q u * (x e : ZMod 3), fun e he => by simp [hzero e he], ?_⟩
      intro v
      rw [G.netThree_mul, G.netThree_intCast, hx]
      simp only [Int.cast_sub, mul_sub, chargeThree, charge, Int.cast_ite,
        Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero]
  choose x hzero hx using hlocal
  refine ⟨fun e => ∑ u, x u e, fun e he => by simp [fun u => hzero u e he], ?_⟩
  intro v
  rw [G.netThree_sum]
  simp_rw [hx, Finset.sum_sub_distrib, chargeThree]
  by_cases hv : v = r
  · simp only [hv, if_true, hq, sub_zero]
    simp
  · simp [hv]

end Flow8.SignedGraph
