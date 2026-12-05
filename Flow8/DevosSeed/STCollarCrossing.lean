import Flow8.DevosSeed.STCollarOrder
import GraphMinor.Surface.Crossing

/-! Four ordered times of a simple collar give alternating boundary points. -/

namespace Flow8.DevosSeed.ST

open Set GraphMinor.Surface GraphMinor.GM11 unitInterval

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [TopologicalSpace X] [T2Space X] in
private lemma eq_of_Icc_period {f : ℝ → X} {a s t : ℝ}
    (h : Function.Periodic f 1) (hi : InjOn f (Ico a (a+1)))
    (hs : s ∈ Icc a (a+1)) (ht : t ∈ Icc a (a+1)) (he : f s = f t) :
    s = t ∨ (s = a ∧ t = a+1) ∨ (s = a+1 ∧ t = a) := by
  rcases lt_or_eq_of_le hs.2 with hs' | rfl <;> rcases lt_or_eq_of_le ht.2 with ht' | rfl
  · exact Or.inl (hi ⟨hs.1,hs'⟩ ⟨ht.1,ht'⟩ he)
  · exact Or.inr (Or.inl ⟨hi ⟨hs.1,hs'⟩ ⟨le_rfl,by linarith⟩ (he.trans (h a)),rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl,hi ⟨ht.1,ht'⟩ ⟨le_rfl,by linarith⟩ (he.symm.trans (h a))⟩)
  · exact Or.inl rfl

/-- A continuous simple traversal of a boundary separates interleaved points
in its complement of the first and third points. -/
theorem pairsCrossOn_of_periodic_order {φ : ℝ → X} {C : Set X}
    (hc : Continuous φ) (hp : Function.Periodic φ 1) (hr : range φ = C)
    {a b c d : ℝ} (hinj : InjOn φ (Ico a (a+1))) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hda : d < a+1) :
    PairsCrossOn C (φ a) (φ c) (φ b) (φ d) := by
  have hm (t : ℝ) : φ t ∈ C := hr ▸ mem_range_self t
  have ha₀ : a ∈ Ico a (a+1) := ⟨le_rfl,by linarith⟩
  have hb₀ : b ∈ Ico a (a+1) := ⟨hab.le,hbc.trans (hcd.trans hda)⟩
  have hc₀ : c ∈ Ico a (a+1) := ⟨(hab.trans hbc).le,hcd.trans hda⟩
  have hd₀ : d ∈ Ico a (a+1) := ⟨(hab.trans (hbc.trans hcd)).le,hda⟩
  have hab' : φ a ≠ φ b := fun h => hab.ne (hinj ha₀ hb₀ h)
  have hac' : φ a ≠ φ c := fun h => (hab.trans hbc).ne (hinj ha₀ hc₀ h)
  have had' : φ a ≠ φ d := fun h => (hab.trans (hbc.trans hcd)).ne (hinj ha₀ hd₀ h)
  have hbc' : φ b ≠ φ c := fun h => hbc.ne (hinj hb₀ hc₀ h)
  have hbd' : φ b ≠ φ d := fun h => (hbc.trans hcd).ne (hinj hb₀ hd₀ h)
  have hcd' : φ c ≠ φ d := fun h => hcd.ne (hinj hc₀ hd₀ h)
  refine ⟨hm a,hm b,hm c,hm d,hac',hbd',hab',had',hbc'.symm,hcd',?_⟩
  let U := φ '' Icc a c
  let V := φ '' Icc c (a+1)
  have hU : IsClosed U := (isCompact_Icc.image hc).isClosed
  have hV : IsClosed V := (isCompact_Icc.image hc).isClosed
  have hcover : C ⊆ U ∪ V := by
    intro x hx
    have hC : φ '' Icc a (a+1) = C := (hp.image_Icc (by norm_num : (0:ℝ) < 1) a).trans hr
    obtain ⟨s,hs,rfl⟩ := hC.symm ▸ hx
    by_cases hsc : s ≤ c
    · exact Or.inl ⟨s,⟨hs.1,hsc⟩,rfl⟩
    · exact Or.inr ⟨s,⟨le_of_not_ge hsc,hs.2⟩,rfl⟩
  have hUV : U ∩ V ⊆ ({φ a, φ c} : Set X) := by
    rintro x ⟨⟨s,hs,rfl⟩,⟨t,ht,he⟩⟩
    have hs' : s ∈ Icc a (a+1) := ⟨hs.1,hs.2.trans hc₀.2.le⟩
    have ht' : t ∈ Icc a (a+1) := ⟨hc₀.1.trans ht.1,ht.2⟩
    rcases eq_of_Icc_period hp hinj hs' ht' he.symm with rfl | ⟨rfl,_⟩ | ⟨hsEq,_⟩
    · have htc : s = c := le_antisymm hs.2 ht.1
      subst s
      exact Set.mem_insert_of_mem _ rfl
    · exact Set.mem_insert _ _
    · exact (not_le_of_gt hc₀.2 (hsEq ▸ hs.2)).elim
  have hbU : φ b ∈ U := ⟨b,⟨hab.le,hbc.le⟩,rfl⟩
  have hdV : φ d ∈ V := ⟨d,⟨hcd.le,hda.le⟩,rfl⟩
  have hbF : φ b ∈ C \ ({φ a,φ c} : Set X) := by
    refine ⟨hm b,?_⟩
    simp [hab'.symm,hbc']
  have hdF : φ d ∈ C \ ({φ a,φ c} : Set X) := by
    refine ⟨hm d,?_⟩
    simp [had'.symm,hcd'.symm]
  intro heq
  let K := connectedComponentIn (C \ ({φ a,φ c} : Set X)) (φ b)
  have hbK : φ b ∈ K := mem_connectedComponentIn hbF
  have hdK : φ d ∈ K := by
    change φ d ∈ connectedComponentIn (C \ ({φ a,φ c} : Set X)) (φ b)
    rw [heq]
    exact mem_connectedComponentIn hdF
  have hK : K ⊆ C \ ({φ a,φ c} : Set X) := connectedComponentIn_subset _ _
  have hKU : K ⊆ U ∪ V := hK.trans (sdiff_subset.trans hcover)
  have hinter : K ∩ (U ∩ V) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxK,hxUV⟩
    exact (hK hxK).2 (hUV hxUV)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (F := C \ ({φ a,φ c} : Set X)) (x := φ b))
      U V hU hV hKU hinter with hL | hR
  · exact hdF.2 (hUV ⟨hL hdK,hdV⟩)
  · exact hbF.2 (hUV ⟨hbU,hR hbK⟩)

private noncomputable def circleTime (t : ℝ) : Circle :=
  Circle.exp (2 * Real.pi * t)

private lemma circleTime_period : Function.Periodic circleTime 1 := by
  intro t
  simp only [circleTime,mul_add,mul_one,Circle.exp_add_two_pi]

private lemma circleTime_surj : Function.Surjective circleTime := by
  intro z
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  refine ⟨t / (2 * Real.pi),?_⟩
  unfold circleTime
  rw [show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp]

private lemma circleTime_surjOn_Ico (a : ℝ) : SurjOn circleTime (Ico a (a+1)) univ := by
  intro z _
  have hR : z ∈ range circleTime := circleTime_surj z
  rw [← circleTime_period.image_Icc (by norm_num : (0:ℝ) < 1) a] at hR
  obtain ⟨t,ht,rfl⟩ := hR
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · exact ⟨t,⟨ht.1,h⟩,rfl⟩
  · exact ⟨a,⟨le_rfl,by linarith⟩,(circleTime_period a).symm⟩

private lemma circleTime_injOn_Ico (a : ℝ) : InjOn circleTime (Ico a (a+1)) := by
  intro s hs t ht he
  have hπ : 0 < 2 * Real.pi := by positivity
  have hmem {u : ℝ} (hu : u ∈ Ico a (a+1)) :
      2 * Real.pi * u ∈ Ico (2 * Real.pi * a) (2 * Real.pi * (a+1)) :=
    ⟨mul_le_mul_of_nonneg_left hu.1 hπ.le,mul_lt_mul_of_pos_left hu.2 hπ⟩
  have hwidth : 2 * Real.pi * (a+1) - 2 * Real.pi * a ≤ 2 * Real.pi := by ring_nf; rfl
  exact mul_left_cancel₀ hπ.ne' (Circle.exp_injOn_Ico hwidth (hmem hs) (hmem ht) he)

omit [T2Space X] in
private lemma collar_bottom_injective (h : C(Circle × unitInterval,X))
    (hi : InjOn (collarCurve h) (Ico 0 1)) :
    Function.Injective (fun z : Circle => h (z,0)) := by
  intro x y he
  obtain ⟨s,hs,rfl⟩ := circleTime_surjOn_Ico 0 (show x ∈ univ from trivial)
  obtain ⟨t,ht,rfl⟩ := circleTime_surjOn_Ico 0 (show y ∈ univ from trivial)
  exact congrArg circleTime (hi (by simpa using hs) (by simpa using ht) he)

/-- The bottom of the collar is genuinely a circle if its geometric walk has
no repeated edge or non-final vertex. -/
noncomputable def collarBoundaryHomeomorph (h : C(Circle × unitInterval,X)) (C : Set X)
    (hC : range (fun z : Circle => h (z,0)) = C)
    (hi : InjOn (collarCurve h) (Ico 0 1)) : Circle ≃ₜ C := by
  let f : Circle → C := fun z => ⟨h (z,0),hC ▸ mem_range_self z⟩
  have hb : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact collar_bottom_injective h hi (congrArg Subtype.val hxy)
    · rintro ⟨x,hx⟩
      obtain ⟨z,hz⟩ := hC.symm ▸ hx
      exact ⟨z,Subtype.ext hz⟩
  apply Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
  exact (h.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- Increasing times in a simple collar give the boundary-crossing predicate
with precisely the same order of markers. -/
theorem collar_pairsCrossOn (h : C(Circle × unitInterval,X)) {C : Set X}
    (hC : range (fun z : Circle => h (z,0)) = C) (hi : InjOn (collarCurve h) (Ico 0 1))
    {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < 1) :
    PairsCrossOn C (collarCurve h a) (collarCurve h c) (collarCurve h b) (collarCurve h d) := by
  apply pairsCrossOn_of_periodic_order ?_ ?_ ?_ ?_ hab hbc hcd (hd.trans_le (by linarith))
  · exact h.continuous.comp ((Circle.exp.continuous.comp
      (continuous_const.mul continuous_id)).prodMk continuous_const)
  · intro t
    simp only [collarCurve,mul_add,mul_one,Circle.exp_add_two_pi]
  · calc
      range (collarCurve h) = range (fun z : Circle => h (z,0)) := by
        ext x
        constructor
        · rintro ⟨t,rfl⟩
          exact ⟨circleTime t,rfl⟩
        · rintro ⟨z,rfl⟩
          obtain ⟨t,rfl⟩ := circleTime_surj z
          exact ⟨t,rfl⟩
      _ = C := hC
  · intro s hs t ht he
    exact circleTime_injOn_Ico a hs ht (collar_bottom_injective h hi he)

end Flow8.DevosSeed.ST
