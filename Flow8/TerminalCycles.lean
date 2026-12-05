import Flow8.Pairing
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find

namespace Flow8.TerminalCycles

private def iter {α : Type*} (p : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => p (iter p n x)

private lemma iter_add {α : Type*} (p : α → α) (m n : Nat) (x : α) :
    iter p (m + n) x = iter p m (iter p n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add]; simp only [iter, ih]

private lemma iter_conj {α : Type*} (p q f : α → α)
    (h : ∀ x, f (p x) = q (f x)) (n : Nat) (x : α) :
    f (iter p n x) = iter q n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter, h, ih]

private lemma iter_cancel {α : Type*} (p q : α → α)
    (h : ∀ x, q (p x) = x) (n : Nat) (x : α) :
    iter q n (iter p n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iter]
    rw [iter_conj q q q (fun _ => rfl), h]
    exact ih

/-- A nonempty cyclic trace that visits distinct ports and alternates the
crossing edge with a local mate. The indexing begins with a crossing edge
and a mate step closes the circuit. -/
structure TerminalCycle {α : Type*} (edge mate : α → α) (a : α) where
  halfLength : Nat
  positive : 0 < halfLength
  port : Nat → α
  starts : port 0 = a
  closes : mate (port (2 * halfLength - 1)) = port 0
  distinct : ∀ i j, i < 2 * halfLength → j < 2 * halfLength →
    port i = port j → i = j
  follows : ∀ i, i + 1 < 2 * halfLength →
    port (i + 1) = if i % 2 = 0 then edge (port i) else mate (port i)

theorem exists_terminalCycle {α : Type*} [Finite α] (edge mate : α → α)
    (he : ∀ a, edge (edge a) = a) (hm : ∀ a, mate (mate a) = a)
    (hneEdge : ∀ a, edge a ≠ a) (hneMate : ∀ a, mate a ≠ a)
    (a : α) : Nonempty (TerminalCycle edge mate a) := by
  classical
  let p (x : α) := mate (edge x)
  let q (x : α) := edge (mate x)
  have hQP (x : α) : q (p x) = x := by simp [p, q, he, hm]
  have cancelLess (i j : Nat) (h : i < j)
      (hEq : iter p i a = iter p j a) : iter p (j - i) a = a := by
    have hAdd : j = i + (j - i) := by omega
    have h' := congrArg (iter q i) hEq.symm
    conv at h' => lhs; rw [hAdd, iter_add, iter_cancel p q hQP]
    rw [iter_cancel p q hQP] at h'
    exact h'
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : Nat => iter p i a)
  have hex : ∃ m, 0 < m ∧ iter p m a = a := by
    rcases lt_or_gt_of_ne hij with hl | hr
    · exact ⟨j - i, by omega, cancelLess i j hl heq⟩
    · exact ⟨i - j, by omega, cancelLess j i hr heq.symm⟩
  let m := Nat.find hex
  have hmp : 0 < m := (Nat.find_spec hex).1
  have hmret : iter p m a = a := (Nat.find_spec hex).2
  have hmin (k : Nat) (hk : 0 < k) (hkm : k < m) : iter p k a ≠ a := by
    intro hr
    exact (Nat.not_le_of_gt hkm) (Nat.find_min' hex ⟨hk, hr⟩)
  have hinj (i j : Nat) (hi : i < m) (hj : j < m)
      (heq : iter p i a = iter p j a) : i = j := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hmin (j - i) (by omega) (by omega) (cancelLess i j h heq)
    · exact hmin (i - j) (by omega) (by omega) (cancelLess j i h heq.symm)
  obtain ⟨b, hbe, hbm⟩ := exists_flip_pairings edge mate he hm hneEdge hneMate
  have hbp (x : α) : b (p x) = b x := by simp [p, hbe, hbm]
  have hbi (j : Nat) : b (iter p j a) = b a := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iter, hbp, ih]
  let trace (i : Nat) : α :=
    if i % 2 = 0 then iter p (i / 2) a else edge (iter p (i / 2) a)
  have traceColor (i : Nat) : b (trace i) = if i % 2 = 0 then b a else !(b a) := by
    by_cases hi : i % 2 = 0 <;> simp [trace, hi, hbe, hbi]
  refine ⟨⟨m, hmp, trace, rfl, ?_, ?_, ?_⟩⟩
  · have hm1 : ¬ (2 * m - 1) % 2 = 0 := by omega
    have hmd : (2 * m - 1) / 2 + 1 = m := by omega
    have hr : mate (edge (iter p ((2 * m - 1) / 2) a)) = a := by
      change iter p ((2 * m - 1) / 2 + 1) a = a
      simpa [hmd] using hmret
    simpa [trace, hm1, iter] using hr
  · intro i j hi hj hij
    have hcolors := congrArg b hij
    rw [traceColor, traceColor] at hcolors
    have hpar : (i % 2 = 0) = (j % 2 = 0) := by
      by_cases h₀ : i % 2 = 0 <;> by_cases h₁ : j % 2 = 0 <;>
        cases hv : b a <;> simp_all
    have hquot : i / 2 = j / 2 := by
      apply hinj _ _ (by omega) (by omega)
      by_cases hp : i % 2 = 0
      · have hp' : j % 2 = 0 := hpar ▸ hp
        simpa [trace, hp, hp'] using hij
      · have hp' : ¬ j % 2 = 0 := fun h => hp (hpar.symm ▸ h)
        have hj' : edge (iter p (i / 2) a) = edge (iter p (j / 2) a) := by
          simpa [trace, hp, hp'] using hij
        simpa only [he] using congrArg edge hj'
    by_cases hp : i % 2 = 0
    · have hp' : j % 2 = 0 := hpar ▸ hp
      omega
    · have hp' : ¬ j % 2 = 0 := fun h => hp (hpar.symm ▸ h)
      omega
  · intro i hi
    by_cases hp : i % 2 = 0
    · have hp' : ¬ (i + 1) % 2 = 0 := by omega
      have hquo : (i + 1) / 2 = i / 2 := by omega
      simp [trace, hp, hp', hquo]
    · have hp' : (i + 1) % 2 = 0 := by omega
      have hquo : (i + 1) / 2 = i / 2 + 1 := by omega
      simp [trace, hp, hp', hquo, iter, p]

namespace TerminalCycle

variable {α : Type*} {edge mate : α → α} {a : α}

def Visits (P : TerminalCycle edge mate a) (x : α) : Prop :=
  ∃ i, i < 2 * P.halfLength ∧ P.port i = x

theorem visits_start (P : TerminalCycle edge mate a) : P.Visits a :=
  ⟨0, by have := P.positive; omega, P.starts⟩

theorem visits_edge (P : TerminalCycle edge mate a) (he : ∀ x, edge (edge x) = x)
    {x : α} (hx : P.Visits x) : P.Visits (edge x) := by
  obtain ⟨i, hi, rfl⟩ := hx
  by_cases hp : i % 2 = 0
  · have his : i + 1 < 2 * P.halfLength := by omega
    exact ⟨i + 1, his, by simpa [hp] using P.follows i his⟩
  · let j := i - 1
    have hji : j + 1 = i := by dsimp [j]; omega
    have hjp : j % 2 = 0 := by dsimp [j]; omega
    have h := P.follows j (by omega)
    rw [hji, if_pos hjp] at h
    exact ⟨j, by omega, by rw [h, he]⟩

theorem visits_mate (P : TerminalCycle edge mate a) (hm : ∀ x, mate (mate x) = x)
    {x : α} (hx : P.Visits x) : P.Visits (mate x) := by
  obtain ⟨i, hi, rfl⟩ := hx
  have hn := P.positive
  by_cases hp : i % 2 = 0
  · by_cases h0 : i = 0
    · subst i
      refine ⟨2 * P.halfLength - 1, by omega, ?_⟩
      rw [← P.closes, hm]
    · let j := i - 1
      have hji : j + 1 = i := by dsimp [j]; omega
      have hjp : ¬ j % 2 = 0 := by dsimp [j]; omega
      have h := P.follows j (by omega)
      rw [hji, if_neg hjp] at h
      exact ⟨j, by omega, by rw [h, hm]⟩
  · by_cases his : i + 1 < 2 * P.halfLength
    · exact ⟨i + 1, his, by simpa [hp] using P.follows i his⟩
    · have hlast : i = 2 * P.halfLength - 1 := by omega
      exact ⟨0, by omega, by rw [hlast, P.closes]⟩

/-- Every set preserved by both operations contains a cycle entirely or not
at all. -/
theorem invariant_visits_iff (P : TerminalCycle edge mate a) (S : α → Prop)
    (he : ∀ x, S (edge x) ↔ S x) (hm : ∀ x, S (mate x) ↔ S x) :
    ∀ i, i < 2 * P.halfLength → (S (P.port i) ↔ S a) := by
  intro i
  induction i with
  | zero => simp [P.starts]
  | succ i ih =>
    intro h
    rw [P.follows i h]
    split
    · exact (he _).trans (ih (by omega))
    · exact (hm _).trans (ih (by omega))

theorem same_visits_of_intersects {b x : α}
    (P : TerminalCycle edge mate a) (Q : TerminalCycle edge mate b)
    (he : ∀ x, edge (edge x) = x) (hm : ∀ x, mate (mate x) = x)
    (hp : P.Visits x) (hq : Q.Visits x) :
    ∀ y, P.Visits y ↔ Q.Visits y := by
  have subset {u v x : α} (R : TerminalCycle edge mate u) (S : TerminalCycle edge mate v)
      (hr : R.Visits x) (hs : S.Visits x) {y : α} (hy : R.Visits y) : S.Visits y := by
    have hE (z : α) : S.Visits (edge z) ↔ S.Visits z :=
      ⟨fun h => he z ▸ S.visits_edge he h, S.visits_edge he⟩
    have hM (z : α) : S.Visits (mate z) ↔ S.Visits z :=
      ⟨fun h => hm z ▸ S.visits_mate hm h, S.visits_mate hm⟩
    obtain ⟨i, hi, rfl⟩ := hr
    have hu := (R.invariant_visits_iff S.Visits hE hM i hi).mp hs
    obtain ⟨j, hj, rfl⟩ := hy
    exact (R.invariant_visits_iff S.Visits hE hM j hj).mpr hu
  intro y
  exact ⟨subset P Q hp hq, subset Q P hq hp⟩

end TerminalCycle

end Flow8.TerminalCycles
