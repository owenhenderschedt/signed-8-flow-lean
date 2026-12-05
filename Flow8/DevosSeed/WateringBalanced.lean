import Flow8.DevosSeed.WateringExtend

/-! The balanced removable circuit case. The at least two free ternary
summands are exactly the negative chords and the degree-two vertices. -/

namespace Flow8.SignedGraph

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 450000

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] (G : SignedGraph V E)

noncomputable def negativeChords (A C : Finset E) (X : Finset V) : Finset E := by
  classical
  exact (G.chordSupport A C X).filter G.negative

def degreeTwoShore (A : Finset E) (X : Finset V) : Finset V :=
  X.filter fun v => G.supportDegree A v = 2

def shoreCoeffThree (X : Finset V) (e : E) : ZMod 3 :=
  (if G.vertex e false ∈ X then (G.sign e false : ZMod 3) else 0) +
  (if G.vertex e true ∈ X then (G.sign e true : ZMod 3) else 0)

theorem sum_netThree_shore [Fintype V] (X : Finset V) (f : E → ZMod 3) :
    (∑ v ∈ X, G.netThree f v) = ∑ e, G.shoreCoeffThree X e * f e := by
  classical
  unfold netThree shoreCoeffThree
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_add_distrib, add_mul, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq]

noncomputable def chordAssignment (A C : Finset E) (X : Finset V) (q : E → ZMod 3)
    (e : E) : ZMod 3 := by
  classical
  exact if e ∈ G.chordSupport A C X then
    if G.negative e then (G.sign e false : ZMod 3) * q e else 1
    else 0

theorem chordAssignment_ne_zero {A C : Finset E} {X : Finset V} (q : E → ZMod 3)
    (hq : ∀ e ∈ G.negativeChords A C X, q e ≠ 0) {e : E} (he : e ∈ G.chordSupport A C X) :
    G.chordAssignment A C X q e ≠ 0 := by
  classical
  unfold chordAssignment
  rw [if_pos he]
  by_cases hn : G.negative e
  · rw [if_pos hn]
    exact G.signThree_mul_ne_zero e false (hq e (Finset.mem_filter.mpr ⟨he,hn⟩))
  · simp [hn]

theorem chordAssignment_zero {A C : Finset E} {X : Finset V} (q : E → ZMod 3)
    {e : E} (he : e ∉ G.chordSupport A C X) : G.chordAssignment A C X q e = 0 := by
  simp [chordAssignment,he]

theorem sum_netThree_chordAssignment [Fintype V] (A C : Finset E) (X : Finset V)
    (q : E → ZMod 3) :
    (∑ v ∈ X, G.netThree (G.chordAssignment A C X q) v) =
      -(∑ e ∈ G.negativeChords A C X, q e) := by
  classical
  rw [G.sum_netThree_shore, ← Finset.sum_neg_distrib]
  let N := G.negativeChords A C X
  have hn : (∑ e ∈ N, -q e) = ∑ e, if e ∈ N then -q e else 0 := by
    rw [← Finset.sum_filter]
    simp
  change _ = ∑ e ∈ N, -q e
  rw [hn]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ G.chordSupport A C X
  · have hint := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    simp only [shoreCoeffThree, hint.1, hint.2, if_true, chordAssignment, he]
    by_cases hneg : G.negative e
    · have hsame : G.sign e true = G.sign e false := by
        unfold sign
        rw [hneg]
      have him : e ∈ N := Finset.mem_filter.mpr ⟨he,hneg⟩
      rw [if_pos hneg, if_pos him, hsame]
      calc
        _ = 2 * (((G.sign e false : ZMod 3) * (G.sign e false : ZMod 3)) * q e) := by ring
        _ = -(q e) := by
          rw [G.signThree_mul_self, one_mul]
          have ht : (2 : ZMod 3) = -1 := by decide
          rw [ht, neg_one_mul]
    · have hpos : (G.sign e false : ZMod 3) + (G.sign e true : ZMod 3) = 0 := by
        unfold negative at hneg
        cases h0 : G.outward e false <;> cases h1 : G.outward e true <;>
          simp [h0,h1,sign] at hneg ⊢
      have him : e ∉ N := fun hn => hneg (Finset.mem_filter.mp hn).2
      simp [hneg, hpos, him]
  · have him : e ∉ N := fun hn => he (Finset.mem_filter.mp hn).1
    simp [G.chordAssignment_zero q he, him]

/-- Removable balanced-circuit extension in a bidirection in which the
circuit is positive. The negative chords are counted in this bidirection. -/
theorem watering_extend_positive [Fintype V]
    {A C : Finset E} {X : Finset V} (J : G.CircuitShore A C X)
    (w : G.WateringOn (G.outsideSupport A X))
    (hmax : ∀ v, G.supportDegree A v ≤ 3)
    (hpos : ∀ e ∈ C, ¬ G.negative e)
    (r : V) (hReach : ∀ v ∈ X, (G.underlyingOn (↑C : Set E)).Reachable v r)
    (hfree : 2 ≤ (G.negativeChords A C X).card + (G.degreeTwoShore A X).card) :
    ∃ f : G.WateringOn A, (∀ e ∈ G.outsideSupport A X, f.two e = w.two e ∧ f.three e = w.three e) ∧
      f.binarySupport = w.binarySupport ∪ C := by
  classical
  obtain ⟨b,hb1,hb0,hout⟩ := G.exists_border_padding A X w hmax
  let F := G.negativeChords A C X
  let T := G.degreeTwoShore A X
  let R := F.disjSum T
  let B := ∑ v ∈ X, G.netThree b v
  have hR : 2 ≤ R.card := by simpa [R,F,T] using hfree
  obtain ⟨a,ha,hasum⟩ := Flow8.exists_nonzero_ternary_sum R hR B
  have hpar : (∑ e ∈ F, a (.inl e)) + (∑ v ∈ T, a (.inr v)) = B := by
    simpa [R, Finset.sum_disjSum] using hasum
  let q (e : E) := a (.inl e)
  have hq : ∀ e ∈ F, q e ≠ 0 := fun e he => ha (.inl e) (Finset.inl_mem_disjSum.mpr he)
  let c := G.chordAssignment A C X q
  let target (v : V) := if v ∈ T then a (.inr v) else 0
  let base (e : E) := w.three e + b e + c e
  let demand (v : V) := if v ∈ X then target v - G.netThree base v else 0
  have htarget : (∑ v ∈ X, target v) = ∑ v ∈ T, a (.inr v) := by
    have hin : T ⊆ X := Finset.filter_subset _ _
    calc
      _ = ∑ v ∈ T, target v := (Finset.sum_subset hin (fun v _ h => by simp [target,h])).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun v hv => ?_
        simp [target,hv]
  have hOut : (∑ v ∈ X, G.netThree w.three v) = 0 :=
    Finset.sum_eq_zero fun v hv => G.netThree_outside_zero_inside w hv
  have hCh : (∑ v ∈ X, G.netThree c v) = -(∑ e ∈ F, q e) :=
    G.sum_netThree_chordAssignment A C X q
  have hBase : (∑ v ∈ X, G.netThree base v) = B - ∑ e ∈ F, q e := by
    unfold base
    simp only [G.netThree_add, Finset.sum_add_distrib, hOut, hCh, zero_add, sub_eq_add_neg]
    rfl
  have hDemand : (∑ v, demand v) = 0 := by
    have hm : (∑ v, demand v) = ∑ v ∈ X, (target v - G.netThree base v) := by
      unfold demand
      rw [← Finset.sum_filter]
      simp
    rw [hm, Finset.sum_sub_distrib, htarget, hBase]
    change (∑ v ∈ T, a (.inr v)) - (B - ∑ e ∈ F, a (.inl e)) = 0
    rw [← hpar]
    ring
  obtain ⟨x,hx0,hx⟩ := G.realizes_ternary_demand_of_positive (↑C : Set E) hpos demand r
    (fun v hv => hReach v (by by_contra hz; exact hv (by simp [demand,hz]))) hDemand
  refine G.watering_extend_if_corrected J w b c x hb1 hb0
    (fun _ he => G.chordAssignment_ne_zero q hq he)
    (fun _ he => G.chordAssignment_zero q he) hx0 hout ?_
  intro v hv
  have hd := J.degree_lower hv
  have h3 := hmax v
  have hn : G.netThree (fun e => w.three e + b e + c e + x e) v = target v := by
    change G.netThree (fun e => base e + x e) v = _
    rw [G.netThree_add, hx]
    simp [demand,hv]
  rw [hn]
  by_cases hv2 : G.supportDegree A v = 2
  · have hvT : v ∈ T := Finset.mem_filter.mpr ⟨hv,hv2⟩
    have hnz := ha (.inr v) (Finset.inr_mem_disjSum.mpr hvT)
    simpa [wateringTernary,hv2,target,hvT] using hnz
  · have hv3 : G.supportDegree A v = 3 := by omega
    have hvT : v ∉ T := fun h => hv2 (Finset.mem_filter.mp h).2
    simp [wateringTernary,hv3,target,hvT]

end Flow8.SignedGraph
