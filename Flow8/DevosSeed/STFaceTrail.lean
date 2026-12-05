import GraphMinor.GM11.RegionCount
import Flow8.DevosSeed.STFaceWalkTimes

/-! A face is a closed trail when none of its edges appears on two sides.
The precise geometric order is the increasing order of its collar times. -/

namespace Flow8.DevosSeed.ST

open Set GraphMinor.Surface GraphMinor.GM11 unitInterval

lemma circle_exp_unit_interval (z : Circle) :
    ∃ t : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ Circle.exp (2 * Real.pi * t) = z := by
  let a := Complex.arg (z : ℂ)
  have h₀ : -Real.pi < a := Complex.neg_pi_lt_arg _
  have h₁ : a ≤ Real.pi := Complex.arg_le_pi _
  have hπ : 0 < 2 * Real.pi := by positivity
  have h : Circle.exp a = z := Circle.exp_arg z
  by_cases ha : 0 ≤ a
  · refine ⟨a / (2 * Real.pi),⟨div_nonneg ha hπ.le,(div_le_iff₀ hπ).mpr (by linarith)⟩,?_⟩
    rw [show 2 * Real.pi * (a / (2 * Real.pi)) = a by field_simp [ne_of_gt hπ]]
    exact h
  · let b := a + 2 * Real.pi
    refine ⟨b / (2 * Real.pi),⟨div_nonneg (by dsimp [b]; linarith [Real.pi_pos]) hπ.le,
      (div_le_iff₀ hπ).mpr (by dsimp [b]; linarith [lt_of_not_ge ha])⟩,?_⟩
    rw [show 2 * Real.pi * (b / (2 * Real.pi)) = b by field_simp [ne_of_gt hπ]]
    simpa only [b,Circle.exp_add_two_pi] using h

variable {X : Type*} [TopologicalSpace X]

lemma graphWalk_edges_subset {D : Drawing X} {u v : X} (W : GraphWalk D.toGraph u v) :
    ∀ e ∈ W.edges, e ∈ D.E := by
  induction W with
  | nil => simp [GraphWalk.edges]
  | cons h _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | ht
    · exact h.1
    · exact ih e ht

/-- Exact geometric certificate for a (closed) single traversal of the
frontier of a face. -/
structure FaceTrail (D : Drawing X) (r : Set X) where
  start : X
  walk : GraphWalk D.toGraph start start
  collar : C(Circle × unitInterval, X)
  nonempty : 0 < walk.length
  simpleEdges : walk.edges.Nodup
  coverage : ∀ x ∈ D.V ∩ frontier r, x ∈ walk.support
  bottom : range (fun z : Circle => collar (z,0)) = frontier r
  runs : RunsAlongOn D (collarCurve collar) 0 1 walk

theorem exists_faceTrail [ConnectedSpace X] (D : Drawing X) (r : Set X)
    (hS : IsClosedSurface X) (hsph : IsSphere X)
    (hT : (PaintingOrDrawing.drawing D).IsTwoCell) (hE : D.E.Nonempty) (hr : r ∈ D.R)
    (hSide : ∀ e ∈ D.E, ¬ IsTwoSided r e) :
    Nonempty (FaceTrail D r) := by
  classical
  let _ : T2Space X := hS.2.1
  obtain ⟨u,W,h,hLen,_,_,hBottom,_,hRuns,hCount⟩ := exists_region_walk (D := D) hS hsph hT hE hr
  have hN : W.edges.Nodup := by
    apply List.nodup_iff_count_le_one.mpr
    intro e
    by_cases he : e ∈ W.edges
    · have hE := graphWalk_edges_subset W e he
      have hEq := hCount e hE
      change W.edges.count e = _ at hEq
      rw [if_neg (hSide e hE)] at hEq
      split at hEq <;> omega
    · simp [List.count_eq_zero.mpr he]
  have hC (x : X) (hx : x ∈ D.V ∩ frontier r) : x ∈ W.support := by
    have hx' : x ∈ range (fun z : Circle => h (z,0)) := hBottom.symm ▸ hx.2
    obtain ⟨z,rfl⟩ := hx'
    obtain ⟨t,ht,hEq⟩ := circle_exp_unit_interval z
    have he : collarCurve h t = h (z,0) := by simp only [collarCurve,hEq]
    change h (z,0) ∈ D.V ∩ frontier r at hx
    change h (z,0) ∈ W.support
    rw [← he] at hx ⊢
    exact of_runsAlong_support_time W hRuns t ht hx.1
  exact ⟨⟨u,W,h,hLen,hN,hC,hBottom,hRuns⟩⟩

end Flow8.DevosSeed.ST
