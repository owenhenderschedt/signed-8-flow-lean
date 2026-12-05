import Flow8.CutPieceProfile

open scoped BigOperators

namespace Flow8.SignedGraph

set_option linter.unusedSectionVars false

section Mixed

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
variable (G : SignedGraph V E)

variable (x : E → ℤ) (hx : ∀ e, 1 ≤ x e ∧ x e ≤ 5) (fixed : V → ℤ)

local notation "r_" => G.clippedResidues x hx
local notation "N_" => G.subdivisionNetwork fixed (G.clippedResidues x hx)
local notation "d_" => G.clippedDemand x hx fixed

private theorem clipped_start_le (e : G.SubdivisionEdge) : (N_).start e ≤ -2 :=
  lowerRepresentative_le (r_ e)

private theorem clipped_upper_ge (e : G.SubdivisionEdge) : 2 ≤ (N_).upper e :=
  upperRepresentative_ge (r_ e)

/-- At an isolated subdivision vertex, one exiting edge in each shore
makes the component's parity uncounted. Otherwise both exiting weights sum
to at least six. -/
theorem clipped_weight_midpoint (S T : Finset G.SubdivisionVertex)
    (c : ((N_).rest S T).ConnectedComponent)
    (h : G.originalCell fixed r_ S T c = ∅)
    (hc : c ∈ (N_).counted ((N_).profile S T) d_) :
    6 ≤ (N_).weight ((N_).profile S T) c := by
  classical
  let N := N_
  let d := d_
  let p := N.profile S T
  obtain ⟨a, ha, hs⟩ := G.only_midpoint_component fixed r_ S T c h
  have hd : d (.inr a) = (N.mult (.inl a) : ℤ) :=
    G.clipped_midpoint_demand x hx fixed a
  let m : ℤ := N.mult (.inl a)
  have hm : 1 ≤ m := by
    have hm' := representativeCapacity_pos (r_ (.inl a))
    change 1 ≤ (representativeCapacity (r_ (.inl a)) : ℤ)
    omega
  have hstats := G.clipped_midpoint_stats x hx fixed a
  change N.mult (.inr a) = N.mult (.inl a) ∧
    N.start (.inl a) + N.start (.inr a) = -6 * m ∧
    N.upper (.inl a) + N.upper (.inr a) = 6 * m at hstats
  have hdpart : FactorNetwork.partSum p (.inr c) d = d (.inr a) := by
    simp [FactorNetwork.partSum, p, N, ha]
  obtain ⟨s, hs₀⟩ := hs false
  obtain ⟨t, hs₁⟩ := hs true
  change p (.inl (G.vertex a false)) = .inl s at hs₀
  change p (.inl (G.vertex a true)) = .inl t at hs₁
  have hto : N.toSecond p c = (if s then m else 0) + (if t then m else 0) := by
    change (∑ e, ∑ b : Bool, if (N_).profile S T ((N_).ends e b) = .inr c ∧
      p (G.subdivisionEnds e (!b)) = .inl true then (N.mult e : ℤ) else 0) = _
    simp only [ha, ite_and]
    change (∑ e, ∑ b : Bool, if G.subdivisionEnds e b = .inr a then
      if p (G.subdivisionEnds e (!b)) = .inl true then (N.mult e : ℤ) else 0 else 0) = _
    rw [G.sum_midpoint_incidence a (fun e v => if p v = .inl true then (N.mult e : ℤ) else 0)]
    simp [hs₀, hs₁, hstats.1, m]
  have hweight :
      N.weight p c =
        (if s then N.upper (.inl a) else -N.start (.inl a)) +
        (if t then N.upper (.inr a) else -N.start (.inr a)) := by
    change (∑ e, ∑ b : Bool, if (N_).profile S T ((N_).ends e b) = .inr c then
      if p (G.subdivisionEnds e (!b)) = .inl false then -N.start e else
      if p (G.subdivisionEnds e (!b)) = .inl true then N.upper e else 0 else 0) = _
    simp only [ha]
    change (∑ e, ∑ b : Bool, if G.subdivisionEnds e b = .inr a then
      if p (G.subdivisionEnds e (!b)) = .inl false then -N.start e else
      if p (G.subdivisionEnds e (!b)) = .inl true then N.upper e else 0 else 0) = _
    rw [G.sum_midpoint_incidence a (fun e v => if p v = .inl false then -N.start e else
      if p v = .inl true then N.upper e else 0)]
    cases s <;> cases t <;> simp [hs₀,hs₁]
  have hodd := (Finset.mem_filter.mp hc).2
  change (FactorNetwork.partSum p (.inr c) d + N.toSecond p c) % 2 = 1 at hodd
  rw [hdpart, hd, hto] at hodd
  change 6 ≤ N.weight p c
  rw [hweight]
  have hstart := hstats.2.1
  have hupper := hstats.2.2
  change d (.inr a) = m at hd
  change (m + ((if s then m else 0) + (if t then m else 0))) % 2 = 1 at hodd
  cases s <;> cases t <;> simp at hodd ⊢ <;> omega

/-- Every counted component contributes six either in cut weight or in
combination with the fixed contribution of a port lying in that component. -/
theorem clipped_counted_support
    (heven : Even (∑ v, d_ v))
    (hfixed : ∀ v, fixed v = 0 ∨ 2 ≤ |fixed v|)
    (hport : ∃ v, fixed v ≠ 0)
    (hcut2 : ∀ Y : Finset V, Y.Nonempty → Y ≠ Finset.univ → 2 ≤ (G.boundary Y).card)
    (hcut3 : ∀ Y : Finset V, Y.Nonempty → Y ≠ Finset.univ →
      (∀ v ∈ Y, fixed v = 0) → 3 ≤ (G.boundary Y).card)
    (S T : Finset G.SubdivisionVertex)
    (c : ((N_).rest S T).ConnectedComponent)
    (hc : c ∈ (N_).counted ((N_).profile S T) d_) :
    6 ≤ (N_).weight ((N_).profile S T) c +
      FactorNetwork.partSum ((N_).profile S T) (.inr c) (N_).budget := by
  classical
  let N := N_
  let d := d_
  let p := N.profile S T
  let Y := G.originalCell fixed r_ S T c
  have budget_ge (v : V) (hv : v ∈ Y) (hn : fixed v ≠ 0) :
      2 ≤ FactorNetwork.partSum p (.inr c) N.budget := by
    have h := (hfixed v).resolve_left hn
    have hp : p (.inl v) = .inr c := (G.mem_originalCell fixed r_ S T c v).mp hv
    have hs := Finset.single_le_sum
      (s := (Finset.univ : Finset G.SubdivisionVertex))
      (f := fun w => if p w = .inr c then |N.fixed w| else 0)
      (fun w _ => by split <;> simp [abs_nonneg]) (Finset.mem_univ (.inl v))
    have hf : N.fixed (.inl v) = fixed v := rfl
    exact h.trans (by simpa [hp,hf,FactorNetwork.partSum,FactorNetwork.budget] using hs)
  by_cases hY : Y.Nonempty
  · apply N.ordinary_component_charge p c (G.clipped_start_le x hx fixed)
      (G.clipped_upper_ge x hx fixed)
    by_cases hu : Y = Finset.univ
    · have hall (v : V) : p (.inl v) = .inr c  :=
        (G.mem_originalCell fixed r_ S T c v).mp (by
          change v ∈ Y
          rw [hu]
          exact Finset.mem_univ _)
      have hother : ∃ a : G.PositiveEdge, p (.inr a) ≠ .inr c := by
        by_contra hn
        have hc_all (v : G.SubdivisionVertex) : p v = .inr c := by
          rcases v with v | a
          · exact hall v
          · exact not_ne_iff.mp (fun h => hn ⟨a,h⟩)
        have ht : N.toSecond p c = 0 := by simp [FactorNetwork.toSecond, hc_all]
        have hd : FactorNetwork.partSum p (.inr c) d = ∑ v, d v := by
          simp [FactorNetwork.partSum,hc_all]
        have ho := (Finset.mem_filter.mp hc).2
        change (FactorNetwork.partSum p (.inr c) d + N.toSecond p c) % 2 = 1 at ho
        rw [ht, add_zero, hd] at ho
        obtain ⟨k,hk⟩ := heven
        change (∑ v, d v) = k + k at hk
        omega
      obtain ⟨a,ha⟩ := hother
      obtain ⟨v,hv⟩ := hport
      exact Or.inr ⟨G.two_exits_of_midpoint_outside fixed r_ S T c a (hall _) (hall _) ha,
        budget_ge v (by simp [hu]) hv⟩
    · have hle : (G.boundary Y).card ≤ (N.exits p c).card :=
        G.boundary_originalCell_le_exits fixed r_ S T c
      by_cases hzero : ∀ v ∈ Y, fixed v = 0
      · exact Or.inl ((hcut3 Y hY hu hzero).trans hle)
      · have hn : ∃ v ∈ Y, fixed v ≠ 0 := by
          by_contra! hx0
          exact hzero hx0
        obtain ⟨v,hv,hn⟩ := hn
        exact Or.inr ⟨(hcut2 Y hY hu).trans hle, budget_ge v hv hn⟩
  · have hw := G.clipped_weight_midpoint x hx fixed S T c
      (Finset.not_nonempty_iff_eq_empty.mp hY) hc
    have hb : 0 ≤ FactorNetwork.partSum p (.inr c) N.budget := by
      unfold FactorNetwork.partSum FactorNetwork.budget
      exact Finset.sum_nonneg fun v _ => by split <;> simp [abs_nonneg]
    change 6 ≤ N.weight p c at hw
    change 6 ≤ N.weight p c + FactorNetwork.partSum p (.inr c) N.budget
    omega

private theorem original_has_incidence [Nontrivial V] (hconn : G.underlying.Connected) (v : V) :
    ∃ e : E, ∃ b : Bool, G.vertex e b = v := by
  obtain ⟨w,hw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons h _ =>
    obtain ⟨_,e,b,hb,_⟩ := h
    exact ⟨e,b,hb⟩

private theorem subdivision_has_original_incidence (e : E) (b : Bool) :
    ∃ j : G.SubdivisionEdge, ∃ h : Bool,
      G.subdivisionEnds j h = .inl (G.vertex e b) := by
  cases b
  · exact ⟨.inl e, false,rfl⟩
  · by_cases hp : G.outward e false ≠ G.outward e true
    · exact ⟨.inr ⟨e,hp⟩, true,rfl⟩
    · refine ⟨.inl e, true,?_⟩
      simp [subdivisionEnds,hp]

/-- Nonnegative demands follow from the modular conservation and the
six-unit cap at each fixed port. -/
theorem clipped_demand_nonneg [Nontrivial V] (hconn : G.underlying.Connected)
    (hmod : ∀ v, 6 ∣ G.net x v + fixed v)
    (hfixed : ∀ v, fixed v ≤ 6) (v : G.SubdivisionVertex) :
    0 ≤ d_ v := by
  classical
  cases v with
  | inr a =>
    rw [G.clipped_midpoint_demand]
    omega
  | inl v =>
    let N := N_
    let f (i : G.SubdivisionEdge × Bool) : ℤ :=
      if N.ends i.1 i.2 = .inl v then N.start i.1 else 0
    have sumEq : N.incidenceSum (.inl v) N.start = ∑ i, f i := by
      simp only [FactorNetwork.incidenceSum, Fintype.sum_prod_type, f]
    have hnonneg (i : G.SubdivisionEdge × Bool) : 0 ≤ -f i := by
      have hs := G.clipped_start_le x hx fixed i.1
      change N.start i.1 ≤ -2 at hs
      unfold f
      split <;> omega
    have hsum : (∑ i, f i) < 0 := by
      obtain ⟨e,b,hb⟩ := G.original_has_incidence hconn v
      obtain ⟨a,h,ha⟩ := G.subdivision_has_original_incidence e b
      have hp : N.ends a h = .inl v := by
        change G.subdivisionEnds a h = .inl v
        rw [ha,hb]
      have hneg : f (a,h) ≤ -2 := by
        dsimp [f]
        rw [if_pos hp]
        exact G.clipped_start_le x hx fixed a
      have hle := Finset.single_le_sum (f := fun i => -f i)
        (fun i _ => hnonneg i) (Finset.mem_univ (a,h))
      rw [Finset.sum_neg_distrib] at hle
      omega
    have hfix : fixed v ≤ 6 := hfixed v
    have hbal := G.clipped_demand_balance x hx fixed hmod (.inl v)
    change N.net (.inl v) N.start + 6 * d_ (.inl v) = 0 at hbal
    unfold FactorNetwork.net at hbal
    rw [sumEq] at hbal
    change fixed v + (∑ i, f i) + 6 * d_ (.inl v) = 0 at hbal
    omega

include hx

/-- Obtain the integral flow from the modular seed and the two cut
lower bounds. The factor used by this construction is supplied by
Tutte's criterion, proved in Lean for edge-indexed multigraphs. -/
theorem clipped_integer_lift [Nontrivial V]
    (hconn : G.underlying.Connected)
    (hmod : ∀ v, 6 ∣ G.net x v + fixed v)
    (evenHalf : ℤ) (hhalf : (∑ v, fixed v) = 2 * evenHalf)
    (hpar : (∑ e, G.negative₂ e * (x e : ZMod 2)) = -(evenHalf : ZMod 2))
    (hfixedMin : ∀ v, fixed v = 0 ∨ 2 ≤ |fixed v|)
    (hfixedMax : ∀ v, fixed v ≤ 6)
    (hport : ∃ v, fixed v ≠ 0)
    (hbudget : (∑ v, |fixed v|) ≤ 10)
    (hcut2 : ∀ Y : Finset V, Y.Nonempty → Y ≠ Finset.univ → 2 ≤ (G.boundary Y).card)
    (hcut3 : ∀ Y : Finset V, Y.Nonempty → Y ≠ Finset.univ →
      (∀ v ∈ Y, fixed v = 0) → 3 ≤ (G.boundary Y).card) :
    ∃ z : E → ℤ, (∀ v, G.net z v + fixed v = 0) ∧ (∀ e, InRange 8 (z e)) := by
  classical
  let N := N_
  let d := d_
  have hbal : ∀ v, N.net v N.start + 6 * d v = 0 :=
    G.clipped_demand_balance x hx fixed hmod
  have hnonneg : ∀ v, 0 ≤ d v :=
    G.clipped_demand_nonneg x hx fixed hconn hmod hfixedMax
  have heven : Even (∑ v, d v) :=
    G.clipped_demand_even x hx fixed hmod evenHalf hhalf hpar
  have hbudget' : ∑ v, N.budget v ≤ 10 := by
    simpa [N, FactorNetwork.budget, subdivisionNetwork, Fintype.sum_sum_type] using hbudget
  obtain ⟨j,hj⟩ := N.exists_factor d hnonneg (fun S T hST => by
    apply N.delta_nonneg_of_counted_weights (N.profile S T) d hbal
    · exact fun e => (G.clipped_start_le x hx fixed e).trans (by decide)
    · exact fun e => (by decide : (0 : ℤ) ≤ 2).trans (G.clipped_upper_ge x hx fixed e)
    · exact heven
    · exact hbudget'
    · exact G.clipped_counted_support x hx fixed heven hfixedMin hport hcut2 hcut3 S T)
  obtain ⟨y, hy, hyRange⟩ := N.lift_representatives d j hj hbal r_ rfl rfl
  refine ⟨G.unsplitValues y, fun v => ?_, fun e => ?_⟩
  · have hh := G.restore_subdivision_net fixed r_ y (fun p => hy (.inr p)) v
    change fixed v + G.net (G.unsplitValues y) v = N.net (.inl v) y at hh
    rw [hy] at hh
    omega
  · have h := hyRange (.inl e)
    have hAbs : 0 < (y (.inl e)).natAbs ∧ (y (.inl e)).natAbs < 8 := by
      rcases Int.natAbs_eq (y (.inl e)) with he | he <;> omega
    have hs : (G.sign e false).natAbs = 1 := by
      rcases G.sign_eq e false with hg | hg <;> simp [hg]
    simpa [InRange, unsplitValues, Int.natAbs_mul, hs] using hAbs

end Mixed

end Flow8.SignedGraph
