import Flow8.Pinned

/-! An ordinary integer 8-flow canonically yields a triple of mod-two
circulations after peeling unit circulations from the odd supports. -/

namespace Flow8.SignedGraph

open scoped BigOperators

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : SignedGraph V E)

/-- Reduction of an integer flow modulo two forgets the signs of both incidences. -/
theorem intFlow_modTwo (x : E → ℤ) (hx : G.IsFlow x) :
    G.IsModTwoFlow (fun e => (x e : ZMod 2)) := by
  intro v
  have hsign (e : E) (b : Bool) : (G.sign e b : ZMod 2) = 1 := by
    rcases G.sign_eq e b with h | h <;> rw [h] <;> decide
  have hv : (G.net x v : ZMod 2) = 0 := by rw [hx v, Int.cast_zero]
  simpa only [net, contrib, Int.cast_sum, Int.cast_add, Int.cast_ite, Int.cast_mul,
    Int.cast_zero, hsign, one_mul] using hv

/-- Peel an Eulerian unit circulation from the odd support of an ordinary
integer flow. The remaining circulation is divisible by two on each edge. -/
theorem peelOdd (hpos : ∀ e, ¬ G.negative e) (x : E → ℤ) (hx : G.IsFlow x) :
    ∃ u y : E → ℤ, G.IsFlow u ∧ G.IsFlow y ∧
      (∀ e, -1 ≤ u e ∧ u e ≤ 1) ∧
      (∀ e, (u e : ZMod 2) = (x e : ZMod 2)) ∧
      ∀ e, x e = u e + 2 * y e := by
  classical
  let S := Finset.univ.filter (fun e => (x e : ZMod 2) ≠ 0)
  obtain ⟨u,hu,hu1,hu0⟩ := G.euler_circulation S
    (G.modTwo_evenSupport _ (G.intFlow_modTwo x hx)) (fun e _ => hpos e)
  have heq (e : E) : (u e : ZMod 2) = (x e : ZMod 2) := by
    by_cases he : (x e : ZMod 2) = 0
    · have hu := hu0 e (by simp [S, he])
      rw [hu, he, Int.cast_zero]
    · rcases hu1 e (by simp [S, he]) with h | h
      · rw [h, two_eq_one_of_ne_zero _ he]
        decide
      · rw [h, two_eq_one_of_ne_zero _ he]
        decide
  let y (e : E) := (x e - u e) / 2
  have hy (e : E) : x e = u e + 2 * y e := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (u e) (x e) 2).mp (heq e)
    change (2 : ℤ) ∣ x e - u e at hd
    unfold y
    omega
  refine ⟨u,y,hu,?_,?_,heq,hy⟩
  · intro v
    have h := hx v
    rw [show x = (fun e => u e + 2 * y e) from funext hy, G.net_add_smul, hu v] at h
    omega
  · intro e
    by_cases h : e ∈ S
    · rcases hu1 e h with h | h <;> omega
    · have := hu0 e h
      omega

/-- No extra theorem is needed to prescribe an edge value in an existing
ordinary 8-flow. Its three binary circulations can be rebased before lifting. -/
theorem tripleCover_of_integerEight (hpos : ∀ e, ¬ G.negative e)
    (h : G.HasFlow 8) : ∃ f : E → Fin 3 → ZMod 2, G.IsTripleCover f := by
  obtain ⟨x,hx,hxbound⟩ := h
  obtain ⟨u,y,_,hy,hu,hu2,hxy⟩ := G.peelOdd hpos x hx
  obtain ⟨w,z,_,hz,hw,hw2,hyz⟩ := G.peelOdd hpos y hy
  let f (e : E) (i : Fin 3) : ZMod 2 := if i = 0 then (x e : ZMod 2) else
    if i = 1 then (y e : ZMod 2) else (z e : ZMod 2)
  refine ⟨f, ⟨?_, ?_⟩⟩
  · intro i
    fin_cases i
    · simpa [f] using G.intFlow_modTwo x hx
    · simpa [f] using G.intFlow_modTwo y hy
    · simpa [f] using G.intFlow_modTwo z hz
  · intro e hzero
    have hm (i : Fin 3) : f e i = 0 := congrFun hzero i
    have h0 : (x e : ZMod 2) = 0 := by simpa [f] using hm 0
    have h1 : (y e : ZMod 2) = 0 := by simpa [f] using hm 1
    have h2 : (z e : ZMod 2) = 0 := by simpa [f] using hm 2
    obtain ⟨a,ha⟩ := ZMod.intCast_eq_zero_iff_even.mp ((hu2 e).trans h0)
    obtain ⟨b,hb⟩ := ZMod.intCast_eq_zero_iff_even.mp ((hw2 e).trans h1)
    obtain ⟨c,hc⟩ := ZMod.intCast_eq_zero_iff_even.mp h2
    have hxe := hxbound e
    unfold InRange at hxe
    have hueb := hu e
    have hweb := hw e
    have := hxy e
    have := hyz e
    omega

theorem pinned_eight_of_eight (hpos : ∀ e, ¬ G.negative e) (h : G.HasFlow 8)
    (e : E) (t : ℤ) (ht : InRange 8 t) :
    ∃ f, G.IsFlow f ∧ (∀ g, InRange 8 (f g)) ∧ f e = t := by
  obtain ⟨g,hg⟩ := G.tripleCover_of_integerEight hpos h
  exact G.pinned_eight_of_triple hpos hg e t ht

end Flow8.SignedGraph
