import Flow8.CutPieceSubdivision
import Flow8.FactorCriterion
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

variable {V E : Type*} (G : SignedGraph V E)

private theorem splitValues_mod_nz (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (e : G.SubdivisionEdge) : G.splitValues x e % 6 ≠ 0 := by
  rcases e with a | a
  · have h := hx a
    rcases G.sign_eq a false with h₁ | h₁ <;> simp [splitValues, h₁] <;> omega
  · have h := hx a.val
    rcases G.sign_eq a true with h₁ | h₁ <;> simp [splitValues, h₁] <;> omega

/-- Index the unique nonzero residue in 1 through 5 for each edge after
subdivision. -/
def clippedResidues (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (e : G.SubdivisionEdge) : Fin 5 :=
  ⟨((G.splitValues x e % 6) - 1).toNat, by
    have hn := G.splitValues_mod_nz x hx e
    omega⟩

theorem clipped_value_mod (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (e : G.SubdivisionEdge) :
    ((G.clippedResidues x hx e).val : ℤ) + 1 = (G.splitValues x e) % 6 := by
  have hn := G.splitValues_mod_nz x hx e
  unfold clippedResidues
  simp only
  omega

theorem clipped_start_mod (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (e : G.SubdivisionEdge) :
    lowerRepresentative (G.clippedResidues x hx e) % 6 = (G.splitValues x e) % 6 := by
  have h := (representative_bounds (G.clippedResidues x hx e) 0 (Nat.zero_le _)).2.2.2
  have h' := G.clipped_value_mod x hx e
  simp at h
  omega

theorem clipped_midpoint_rev (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (a : G.PositiveEdge) : G.clippedResidues x hx (.inr a) =
      (G.clippedResidues x hx (.inl a)).rev := by
  have h := a.property
  have hopp : G.splitValues x (.inr a) = -G.splitValues x (.inl a) := by
    cases h₀ : G.outward a false <;> cases h₁ : G.outward a true <;>
      simp_all [splitValues,sign]
  have h₁ := G.clipped_value_mod x hx (.inl a)
  have h₂ := G.clipped_value_mod x hx (.inr a)
  have hn := G.splitValues_mod_nz x hx (.inl a)
  apply Fin.ext
  rw [Fin.val_rev]
  omega

variable [Fintype E] [DecidableEq E] [DecidableEq V]

/-- As the chosen starting values are congruent to the split seed, the
starting net flow is a multiple of six at each required vertex. -/
theorem clipped_net_six (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (fixed : V → ℤ) (hnet : ∀ v, 6 ∣ G.net x v + fixed v) :
    let N := G.subdivisionNetwork fixed (G.clippedResidues x hx)
    ∀ v, 6 ∣ N.net v N.start := by
  intro N v
  have hd : 6 ∣ N.net v (G.splitValues x) := by
    rcases v with v | v
    · change 6 ∣ (G.subdivisionNetwork fixed (G.clippedResidues x hx)).net
        (.inl v) (G.splitValues x)
      rw [G.split_subdivision_net]
      simpa [add_comm] using hnet v
    · change 6 ∣ (G.subdivisionNetwork fixed (G.clippedResidues x hx)).net
        (.inr v) (G.splitValues x)
      rw [G.split_subdivision_net_middle]
      exact dvd_zero 6
  have he (e : G.SubdivisionEdge) : (N.start e : ZMod 6) = (G.splitValues x e : ZMod 6) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 6).2 (G.clipped_start_mod x hx e)
  have hcast : (N.net v N.start : ZMod 6) = (N.net v (G.splitValues x) : ZMod 6) := by
    unfold FactorNetwork.net FactorNetwork.incidenceSum
    simp only [Int.cast_add, Int.cast_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : N.ends e b = v <;> simp [h,he]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).1
    (hcast.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).2 hd))

/-- The starting integer offsets have the same parity as the number
of negative edges with odd original residue. The two halves of each
positive edge cancel in characteristic two. -/
theorem clipped_start_parity (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (fixed : V → ℤ) :
    let N := G.subdivisionNetwork fixed (G.clippedResidues x hx)
    ((∑ e, N.start e : ℤ) : ZMod 2) = ∑ e, G.negative₂ e * (x e : ZMod 2) := by
  classical
  intro N
  rw [Int.cast_sum]
  have he (e : G.SubdivisionEdge) : (N.start e : ZMod 2) = (G.splitValues x e : ZMod 2) := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ 2).2
    have h := G.clipped_start_mod x hx e
    change lowerRepresentative (G.clippedResidues x hx e) % 2 = _
    omega
  have hs (e : E) (b : Bool) : (G.sign e b : ZMod 2) = 1 := by
    rcases G.sign_eq e b with h | h <;> rw [h] <;> decide
  simp only [he, Fintype.sum_sum_type, splitValues, Int.cast_mul, hs, one_mul]
  let q (e : E) : ZMod 2 := if G.outward e false ≠ G.outward e true then (x e : ZMod 2) else 0
  have hp : (∑ pe : G.PositiveEdge, (x pe : ZMod 2)) = ∑ e : E, q e := by
    have h' : (∑ e ∈ Finset.univ.filter (fun e => G.outward e false ≠ G.outward e true),
        q e) = ∑ pe : G.PositiveEdge, (x pe : ZMod 2) := by
      calc
        _ = ∑ pe : G.PositiveEdge, q pe := Finset.sum_subtype _ (by simp) _
        _ = _ := Finset.sum_congr rfl (fun pe _ => by simp [q, pe.property])
    rw [← h', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : G.outward e false ≠ G.outward e true <;> simp [he,q]
  rw [hp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : G.outward e false = G.outward e true
  · simp [he,q,negative₂]
  · simp [he,q,negative₂, ← two_mul, (show (2 : ZMod 2) = 0 by decide)]

/-- From the starting offsets, choose the integer demands. -/
def clippedDemand (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (fixed : V → ℤ) (v : G.SubdivisionVertex) : ℤ :=
  let N := G.subdivisionNetwork fixed (G.clippedResidues x hx)
  Neg.neg (N.net v N.start / 6)

theorem clipped_demand_balance (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (fixed : V → ℤ) (hnet : ∀ v, 6 ∣ G.net x v + fixed v)
    (v : G.SubdivisionVertex) :
    let N := G.subdivisionNetwork fixed (G.clippedResidues x hx)
    N.net v N.start + 6 * G.clippedDemand x hx fixed v = 0 := by
  intro N
  have hd := G.clipped_net_six x hx fixed hnet v
  change 6 ∣ N.net v N.start at hd
  change N.net v N.start + 6 * (-(N.net v N.start / 6)) = 0
  omega

theorem clipped_demand_even [Fintype V] (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (fixed : V → ℤ) (hnet : ∀ v, 6 ∣ G.net x v + fixed v)
    (b : ℤ) (hb : (∑ v, fixed v) = 2 * b)
    (hpar : (∑ e, G.negative₂ e * (x e : ZMod 2)) = -(b : ZMod 2)) :
    Even (∑ v, G.clippedDemand x hx fixed v) := by
  let N := G.subdivisionNetwork fixed (G.clippedResidues x hx)
  have hb' : (∑ v, N.fixed v) = 2 * b := by
    simpa [N,subdivisionNetwork,Fintype.sum_sum_type] using hb
  apply N.even_demand_of_even_start _ b (G.clipped_demand_balance x hx fixed hnet) hb'
  rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_add, G.clipped_start_parity, hpar, neg_add_cancel]

private theorem opposite_stats (r : Fin 5) :
    representativeCapacity r.rev = representativeCapacity r ∧
    lowerRepresentative r + lowerRepresentative r.rev = -6 * (representativeCapacity r : ℤ) ∧
    (lowerRepresentative r + 6 * (representativeCapacity r : ℤ)) +
      (lowerRepresentative r.rev + 6 * (representativeCapacity r.rev : ℤ)) =
        6 * (representativeCapacity r : ℤ) := by
  fin_cases r <;> decide

theorem clipped_midpoint_stats (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (fixed : V → ℤ) (p : G.PositiveEdge) :
    let N := G.subdivisionNetwork fixed (G.clippedResidues x hx)
    let m := N.mult (.inl p)
    N.mult (.inr p) = m ∧
    N.start (.inl p) + N.start (.inr p) = -6 * (m : ℤ) ∧
    N.upper (.inl p) + N.upper (.inr p) = 6 * (m : ℤ) := by
  simp only [subdivisionNetwork, FactorNetwork.upper, G.clipped_midpoint_rev x hx p]
  exact opposite_stats (G.clippedResidues x hx (.inl p))

theorem clipped_midpoint_demand (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5)
    (fixed : V → ℤ) (p : G.PositiveEdge) :
    G.clippedDemand x hx fixed (.inr p) =
      ((G.subdivisionNetwork fixed (G.clippedResidues x hx)).mult (.inl p) : ℤ) := by
  dsimp only [clippedDemand]
  rw [G.split_net_middle]
  have h := (G.clipped_midpoint_stats x hx fixed p).2.1
  rw [h]
  omega

end Flow8.SignedGraph
