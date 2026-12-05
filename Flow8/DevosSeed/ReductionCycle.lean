import Flow8.DevosSeed.ReductionSwitch
import Flow8.DevosSeed.ReductionContract
import Flow8.Charges
import Mathlib.Algebra.BigOperators.ModEq

/-! A modular-six seed lifts over a positive short cycle. The proof works
for any connected fibres with a nowhere-zero unit circulation on at most
five removed edges. A positive 4-cycle is the application of interest. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V W E : Type*} (G : SignedGraph V E)
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq W] [DecidableEq E]

/-- Extend a function on retained edges by zero. -/
def extendRetained (A : Finset E) (x : RetainedEdges A → ℤ) (e : E) : ℤ :=
  if h : e ∉ A then x ⟨e,h⟩ else 0

omit [Fintype V] [DecidableEq E] in
lemma net_modEq_of_values (k : ℤ) (x y : E → ℤ)
    (h : ∀ e, x e ≡ y e [ZMOD k]) (v : V) :
    G.net x v ≡ G.net y v [ZMOD k] := by
  unfold net
  apply Int.ModEq.sum
  intro e _
  apply Int.ModEq.add
  · split
    · simpa [contrib] using (h e).mul_left (G.sign e false)
    · rfl
  · split
    · simpa [contrib] using (h e).mul_left (G.sign e true)
    · rfl

private def positiveLift (A : Finset E) (hpos : ∀ e ∈ A, ¬ G.negative e) :
    G.underlyingOn ↑A →g G.signedCover ↑A where
  toFun v := (v,true)
  map_rel' := by
    rintro u v ⟨hn, e, he, b, hu, hv⟩
    refine ⟨fun h => hn (congrArg Prod.fst h), e, he, b, hu, hv, ?_⟩
    have hh := hpos e he
    cases b <;> cases hf : G.outward e false <;> cases ht : G.outward e true <;>
      simp_all [negative, sign]

omit [Fintype V] [DecidableEq E] in
private theorem charge_pair_of_positive_reachable (A : Finset E) (hpos : ∀ e ∈ A, ¬ G.negative e)
    {u v : V} (hr : (G.underlyingOn ↑A).Reachable u v) (t : ℤ) :
    G.Realizes ↑A (fun w => charge u t w - charge v t w) := by
  obtain ⟨p⟩ := hr.map (G.positiveLift A hpos)
  have hu := G.realizes_cover_walk ↑A p
  have hh := G.realizes_addmul ↑A t (G.realizes_zero _) hu
  convert hh using 1
  funext w
  change charge u t w - charge v t w = 0 + t * (charge u 1 w - charge v 1 w)
  simp only [charge, zero_add]
  split <;> split <;> simp_all

omit [Fintype V] [DecidableEq E] in
private theorem net_sum_assignments {I : Type*} (T : Finset I) (f : I → E → ℤ) (v : V) :
    G.net (fun e => ∑ i ∈ T, f i e) v = ∑ i ∈ T, G.net (f i) v := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [net, contrib]
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    have hfun : (fun e => f i e + ∑ j ∈ T, f j e) =
        (fun e => f i e + 1 * ∑ j ∈ T, f j e) := by simp
    rw [hfun, G.net_add_smul, ih, one_mul]

/-- Correct a seed on contracted positive fibres, allowing zero residues on
the reinserted edges. Every original retained value stays fixed. -/
theorem correction_for_positive_contraction (q : V → W) (A : Finset E)
    (hA : G.CollapsedEdges q A) (hpos : ∀ e ∈ A, ¬ G.negative e)
    (hq : Function.Surjective q)
    (hreach : ∀ u v, q u = q v → (G.underlyingOn ↑A).Reachable u v)
    (x : RetainedEdges A → ℤ) (hnet : ∀ w, 6 ∣ (G.contractPositive q A).net x w) :
    ∃ f : E → ℤ, (∀ e ∉ A, f e = 0) ∧
      ∀ v, 6 ∣ G.net (fun e => extendRetained A x e + f e) v := by
  classical
  let r : W → V := fun w => Classical.choose (hq w)
  have hr (w : W) : q (r w) = w := Classical.choose_spec (hq w)
  let y := extendRetained A x
  have hxy : (fun e : RetainedEdges A => y e.val) = x := by
    funext e
    simp [y, extendRetained, e.property]
  let d : V → ℤ := fun v => -G.net y v
  have hlocal (v : V) : G.Realizes ↑A (fun u => charge v (d v) u - charge (r (q v)) (d v) u) :=
    G.charge_pair_of_positive_reachable A hpos (hreach v (r (q v)) (hr (q v)).symm) (d v)
  choose f hf hnf using hlocal
  let F : E → ℤ := fun e => ∑ v, f v e
  refine ⟨F, fun e he => by simp [F, fun w => hf w e he], ?_⟩
  intro v
  change 6 ∣ G.net (fun e => y e + F e) v
  have hsum : 6 ∣ (∑ u, charge (r (q u)) (d u) v) := by
    by_cases hv : v = r (q v)
    · have heq (u : V) : (v = r (q u)) ↔ q u = q v := by
        constructor
        · intro h
          have h' := congrArg q h
          rw [hr] at h'
          exact h'.symm
        · intro h
          rw [h]
          exact hv
      simp_rw [charge, heq, ← Finset.sum_filter]
      unfold d
      rw [Finset.sum_neg_distrib]
      have h := hnet (q v)
      rw [← hxy, G.net_contractPositive q A hA hpos] at h
      exact dvd_neg.mpr h
    · have hne (u : V) : ¬ v = r (q u) := by
        intro hh
        apply hv
        have hh' := congrArg q hh
        rw [hr] at hh'
        rw [hh']
        exact hh
      simp [charge, hne]
  have hEq : (fun e => y e + F e) = (fun e => y e + 1 * F e) := by simp
  rw [hEq, G.net_add_smul, one_mul, show G.net F v = _ from G.net_sum_assignments Finset.univ f v]
  simp_rw [hnf, Finset.sum_sub_distrib]
  have hd : (∑ u, charge u (d u) v) = d v := by simp [charge]
  rw [hd]
  have hzero : G.net y v + (d v - ∑ u, charge (r (q u)) (d u) v) =
      -(∑ u, charge (r (q u)) (d u) v) := by unfold d; omega
  rw [hzero]
  exact dvd_neg.mpr hsum

/-- A modular-six seed lifts from a contraction of at most five positive
edges carrying a unit circulation. For a 4-cycle the circulation is
provided by its even incidence support. -/
theorem lift_balancedModSix_positiveShortCycle (q : V → W) (A : Finset E)
    (hA : G.CollapsedEdges q A) (hpos : ∀ e ∈ A, ¬ G.negative e)
    (hq : Function.Surjective q)
    (hreach : ∀ u v, q u = q v → (G.underlyingOn ↑A).Reachable u v)
    (hcard : A.card < 6) (heven : G.EvenSupport A)
    (h : (G.contractPositive q A).HasBalancedModSix) :
    G.HasBalancedModSix := by
  classical
  obtain ⟨x,hx,hn,hp⟩ := h
  obtain ⟨f,hf,hnet⟩ := G.correction_for_positive_contraction q A hA hpos hq hreach x hn
  obtain ⟨c,hc,hu,hcz⟩ := G.euler_circulation A heven hpos
  let y := extendRetained A x
  let bad := A.image (fun e => ((-c e * f e) % 6).toNat)
  have hbad : bad.card < 6 := lt_of_le_of_lt Finset.card_image_le hcard
  have he : ¬ Finset.range 6 ⊆ bad := by
    intro hs
    have hc := Finset.card_le_card hs
    rw [Finset.card_range] at hc
    omega
  obtain ⟨j,hj,hjbad⟩ := Finset.not_subset.mp he
  let k : ℤ := j
  have h0 : 0 ≤ k := Int.natCast_nonneg j
  have h6 : k < 6 := by
    change (j : ℤ) < 6
    exact_mod_cast Finset.mem_range.mp hj
  let raw : E → ℤ := fun e => y e + f e + k * c e
  let z (e : E) := raw e % 6
  have hret (a : RetainedEdges A) : z a.val = x a := by
    unfold z raw y extendRetained
    simp [a.property, hf _ a.property, hcz _ a.property]
    have ha := hx a
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hraw (v : V) : 6 ∣ G.net raw v := by
    unfold raw
    rw [G.net_add_smul, hc v, mul_zero, add_zero]
    exact hnet v
  have hfinal (v : V) : 6 ∣ G.net z v := by
    exact Int.modEq_zero_iff_dvd.mp <|
      (G.net_modEq_of_values 6 z raw (fun e => Int.mod_modEq (raw e) 6) v).trans
        (Int.modEq_zero_iff_dvd.mpr (hraw v))
  have hrange (e : E) : 1 ≤ z e ∧ z e ≤ 5 := by
    by_cases he : e ∈ A
    · have hnz : z e ≠ 0 := by
        intro hz
        apply hjbad
        apply Finset.mem_image.mpr
        refine ⟨e, he, ?_⟩
        have hy : y e = 0 := by simp [y, extendRetained, he]
        change (y e + f e + k * c e) % 6 = 0 at hz
        rw [hy, zero_add] at hz
        have hm : (-c e * f e) % 6 = k := by
          rcases hu e he with hcu | hcu <;> rw [hcu] at hz ⊢ <;> omega
        change ((-c e * f e) % 6).toNat = j
        rw [hm]
        simp [k]
      have hz0 : 0 ≤ z e := Int.emod_nonneg _ (by decide)
      have hz6 : z e < 6 := Int.emod_lt_of_pos _ (by decide)
      omega
    · simpa [hret ⟨e,he⟩] using hx ⟨e,he⟩
  refine ⟨z, hrange, hfinal, ?_⟩
  let U := {e : E // G.negative e ∧ Odd (z e)}
  let K := G.contractPositive q A
  let J := {e : RetainedEdges A // K.negative e ∧ Odd (x e)}
  have huse (a : U) : a.val ∉ A := fun ha => hpos a.val ha a.property.1
  let Φ : U ≃ J :=
    { toFun := fun a =>
        let e : RetainedEdges A := ⟨a.val, huse a⟩
        ⟨e, a.property.1, hret e ▸ a.property.2⟩
      invFun := fun e => ⟨e.val.val, e.property.1, (hret e.val).symm ▸ e.property.2⟩
      left_inv := by intro e; apply Subtype.ext; rfl
      right_inv := by intro e; apply Subtype.ext; apply Subtype.ext; rfl }
  exact (Nat.card_congr Φ).symm ▸ hp

end Flow8.SignedGraph
