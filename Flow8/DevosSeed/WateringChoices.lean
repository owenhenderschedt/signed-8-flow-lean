import Flow8.DevosSeed.Watering

namespace Flow8

open scoped BigOperators

/-- At least two independent nonzero ternary summands can realize any prescribed sum. -/
theorem exists_nonzero_ternary_sum {I : Type*} [DecidableEq I] (S : Finset I)
    (hn : 2 ≤ S.card) (b : ZMod 3) :
    ∃ x : I → ZMod 3, (∀ i ∈ S, x i ≠ 0) ∧ (∑ i ∈ S, x i) = b := by
  obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let T := S.erase i
  have hS : insert i T = S := Finset.insert_erase hi
  have hni : i ∉ T := Finset.notMem_erase _ _
  have hc : T.card + 1 = S.card := by rw [← hS, Finset.card_insert_of_notMem hni]
  obtain ⟨j,hj⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  let U := T.erase j
  have hT : insert j U = T := Finset.insert_erase hj
  have hnj : j ∉ U := Finset.notMem_erase _ _
  have hiU : i ∉ U := fun h => hni (Finset.mem_of_mem_erase h)
  have hji : j ≠ i := fun he => hni (he ▸ hj)
  have hpair : ∃ p q : ZMod 3, p ≠ 0 ∧ q ≠ 0 ∧ p + q = b - (U.card : ZMod 3) := by
    generalize b - (U.card : ZMod 3) = c
    fin_cases c
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨2, 2, by decide, by decide, by decide⟩
    · exact ⟨1, 1, by decide, by decide, by decide⟩
  obtain ⟨p,q,hp,hq,hs⟩ := hpair
  refine ⟨fun k => if k = i then p else if k = j then q else 1, ?_, ?_⟩
  · intro k _
    change (if k = i then p else if k = j then q else 1) ≠ 0
    split
    · exact hp
    · split
      · exact hq
      · decide
  · have hsum : (∑ k ∈ U, if k = i then p else if k = j then q else 1) = (U.card : ZMod 3) := by
      calc
        _ = ∑ k ∈ U, (1 : ZMod 3) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := fun he => hiU (he ▸ hk)
          have hkj : k ≠ j := fun he => hnj (he ▸ hk)
          simp [hki,hkj]
        _ = _ := by simp
    rw [← hS, Finset.sum_insert hni, ← hT, Finset.sum_insert hnj, hsum]
    simp only [if_true, hji, if_false, ← add_assoc, hs]
    ring

/-- Choose outward contributions on all deleted incidences at one outside vertex.
This is the elementary ternary step in removable-circuit extension. -/
theorem exists_watering_padding {I : Type*} [DecidableEq I] (T : Finset I)
    (d : ℕ) (b : ZMod 3) (hsize : d + T.card ≤ 3)
    (hb : SignedGraph.wateringTernary d b) :
    ∃ x : I → ZMod 3, (∀ i ∈ T, x i ≠ 0) ∧
      SignedGraph.wateringTernary (d + T.card) (b + ∑ i ∈ T, x i) := by
  classical
  by_cases h0 : T.card = 0
  · have ht := Finset.card_eq_zero.mp h0
    exact ⟨fun _ => 1, fun _ h => by simp [ht] at h, by simpa [ht] using hb⟩
  by_cases h1 : T.card = 1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
    have hd : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd with rfl | rfl | rfl
    · have h : b = 0 := by simpa [SignedGraph.wateringTernary] using hb
      exact ⟨fun _ => 1, by simp, by simp [hi, h, SignedGraph.wateringTernary]⟩
    · have hn : b ≠ 0 := by simpa [SignedGraph.wateringTernary] using hb
      refine ⟨fun _ => b, fun _ _ => hn, ?_⟩
      simp only [hi, Finset.card_singleton, Finset.sum_singleton]
      change b + b ≠ 0
      intro hz
      exact hn ((ZMod.add_self_eq_zero_iff_eq_zero (by decide : Odd 3)).mp hz)
    · have hn : b ≠ 0 := by simpa [SignedGraph.wateringTernary] using hb
      exact ⟨fun _ => -b, fun _ _ => neg_ne_zero.mpr hn,
        by simp [hi, SignedGraph.wateringTernary]⟩
  · have htwo : 2 ≤ T.card := by omega
    let target : ZMod 3 := if d + T.card = 3 then 0 else 1
    obtain ⟨x,hx,hxsum⟩ := exists_nonzero_ternary_sum T htwo (target - b)
    refine ⟨x,hx,?_⟩
    rw [hxsum, add_sub_cancel]
    have hn : d + T.card ≠ 0 := by omega
    by_cases he : d + T.card = 3
    · simp [target, SignedGraph.wateringTernary, he]
    · unfold SignedGraph.wateringTernary
      rw [if_neg (fun h => h.elim hn he)]
      simp [target, he]

end Flow8
