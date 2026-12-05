import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find

/-! A finite alternating walk from an unpaired port exits at a different
unpaired port. The 'mate' involution fixes unpaired ports. This formulation
does not collapse loops or parallel edges. -/

namespace Flow8.TerminalChains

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

/-- The sequence `port 0, …, port (2 * halfLength - 1)` starts at
an unpaired port, has no repetitions, and alternates edge and mate
steps until the next unpaired port. -/
structure TerminalPath {α : Type*} (edge mate : α → α) (a : α) where
  halfLength : Nat
  positive : 0 < halfLength
  port : Nat → α
  starts : port 0 = a
  ends : mate (port (2 * halfLength - 1)) = port (2 * halfLength - 1)
  interior : ∀ i, 0 < i → i + 1 < 2 * halfLength → mate (port i) ≠ port i
  distinct : ∀ i j, i < 2 * halfLength → j < 2 * halfLength →
    port i = port j → i = j
  follows : ∀ i, i + 1 < 2 * halfLength →
    port (i + 1) = if i % 2 = 0 then edge (port i) else mate (port i)

theorem exists_terminalPath {α : Type*} [Finite α]
    (edge mate : α → α) (he : ∀ a, edge (edge a) = a)
    (hm : ∀ a, mate (mate a) = a) (hne : ∀ a, edge a ≠ a)
    (a : α) (ha : mate a = a) : Nonempty (TerminalPath edge mate a) := by
  classical
  let p (b : α) := edge (mate b)
  let q (b : α) := mate (edge b)
  have hPQ (b : α) : p (q b) = b := by simp [p, q, he, hm]
  have hQP (b : α) : q (p b) = b := by simp [p, q, he, hm]
  have hc (b : α) : mate (p b) = q (mate b) := rfl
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
  have reflect (k : Nat) (hk : k ≤ m) : mate (iter p k a) = iter p (m - k) a := by
    rw [iter_conj p q mate hc, ha]
    have hEq : iter p k (iter p (m - k) a) = a := by
      rw [← iter_add, show k + (m - k) = m by omega, hmret]
    have h' := congrArg (iter q k) hEq
    rwa [iter_cancel p q hQP, eq_comm] at h'
  have hEven : m % 2 = 0 := by
    by_contra hOdd
    let k := m / 2 + 1
    have hk : k ≤ m := by dsimp [k]; omega
    have hEq : m - k + 1 = k := by dsimp [k]; omega
    apply hne (iter p k a)
    calc
      edge (iter p k a) = p (mate (iter p k a)) := by rw [show ∀ b, p (mate b) = edge b from
        fun b => congrArg edge (hm b)]
      _ = p (iter p (m - k) a) := by rw [reflect k hk]
      _ = iter p (m - k + 1) a := rfl
      _ = iter p k a := by rw [hEq]
  let n := m / 2
  have h2 : m = 2 * n := by dsimp [n]; omega
  have hn : 0 < n := by omega
  have hmid : mate (iter p n a) = iter p n a := by
    rw [reflect n (by omega), show m - n = n by omega]
  have hnon (k : Nat) (hk : 0 < k) (hkn : k < n) :
      mate (iter p k a) ≠ iter p k a := by
    intro h
    have heq := (reflect k (by omega)).symm.trans h
    have hk' := hinj (m - k) k (by omega) (by omega) heq
    omega
  let idx (i : Nat) := if i = 0 then 0
    else if i % 2 = 1 then (i + 1) / 2 else m - (i / 2)
  let trace (i : Nat) := iter p (idx i) a
  have rangeIndex (i : Nat) (hi : i < 2 * n) : idx i < m := by
    dsimp [idx]
    split
    · omega
    · split <;> omega
  have distinctIndex (i j : Nat) (hi : i < 2 * n) (hj : j < 2 * n)
      (h : idx i = idx j) : i = j := by
    have splitIndex (i : Nat) :
        (i = 0 ∧ idx i = 0) ∨
        (i % 2 = 1 ∧ idx i = (i + 1) / 2) ∨
        (i ≠ 0 ∧ i % 2 = 0 ∧ idx i = m - i / 2) := by
      by_cases h0 : i = 0
      · exact Or.inl ⟨h0, by simp [idx, h0]⟩
      · by_cases h1 : i % 2 = 1
        · exact Or.inr (Or.inl ⟨h1, by simp [idx, h0, h1]⟩)
        · exact Or.inr (Or.inr ⟨h0, by omega, by simp [idx, h0, h1]⟩)
    rcases splitIndex i with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
      rcases splitIndex j with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  refine ⟨⟨n, hn, trace, rfl, ?_, ?_, ?_, ?_⟩⟩
  · have hi0 : 2 * n - 1 ≠ 0 := by omega
    have hi1 : (2 * n - 1) % 2 = 1 := by omega
    have hEq : (2 * n - 1 + 1) / 2 = n := by omega
    simpa [trace, idx, hi0, hi1, hEq] using hmid
  · intro i hi0 hi
    by_cases hi1 : i % 2 = 1
    · simp [trace, idx, Nat.ne_of_gt hi0, hi1, hnon ((i + 1) / 2) (by omega) (by omega)]
    · simp only [trace, idx, Nat.ne_of_gt hi0, hi1, if_false]
      rw [← reflect (i / 2) (by omega), hm]
      exact Ne.symm (hnon (i / 2) (by omega) (by omega))
  · intro i j hi hj h
    exact distinctIndex i j hi hj (hinj _ _ (rangeIndex i hi) (rangeIndex j hj) h)
  · intro i hi
    by_cases hi0 : i = 0
    · subst i
      simp [idx, trace, iter, p, ha]
    · by_cases hie : i % 2 = 0
      · have hi1 : (i + 1) % 2 = 1 := by omega
        have hd : (i + 1 + 1) / 2 = i / 2 + 1 := by omega
        simp only [trace, idx, hie, hi1, hi0, Nat.succ_ne_zero, Nat.zero_ne_one, if_false, if_true]
        rw [hd, ← reflect (i / 2) (by omega)]
        rfl
      · have hio : i % 2 = 1 := by omega
        have hi1 : (i + 1) % 2 ≠ 1 := by omega
        simp only [trace, idx, hio, hi1, hi0, Nat.succ_ne_zero, if_false, if_true]
        exact (reflect ((i + 1) / 2) (by omega)).symm

namespace TerminalPath

variable {α : Type*} {edge mate : α → α} {a : α}

def finish (P : TerminalPath edge mate a) : α :=
  P.port (2 * P.halfLength - 1)

theorem finish_ne (P : TerminalPath edge mate a) : P.finish ≠ a := by
  intro he
  have hn := P.positive
  have hj := P.distinct (2 * P.halfLength - 1) 0 (by omega) (by omega)
    (by rw [P.starts]; exact he)
  omega

theorem same_prefix (P Q : TerminalPath edge mate a) :
    ∀ i, i < 2 * P.halfLength → i < 2 * Q.halfLength → P.port i = Q.port i := by
  intro i
  induction i with
  | zero => simp [P.starts, Q.starts]
  | succ j ih =>
    intro hp hq
    rw [P.follows j hp, Q.follows j hq, ih (by omega) (by omega)]

theorem length_eq (P Q : TerminalPath edge mate a) :
    P.halfLength = Q.halfLength := by
  have unavailable_shorter (X Y : TerminalPath edge mate a)
      (hlt : X.halfLength < Y.halfLength) : False := by
    let j := 2 * X.halfLength - 1
    have hn := X.positive
    have hEq := X.same_prefix Y j (by dsimp [j]; omega) (by dsimp [j]; omega)
    apply Y.interior j (by dsimp [j]; omega) (by dsimp [j]; omega)
    rw [← hEq]
    exact X.ends
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact unavailable_shorter P Q h
  · exact unavailable_shorter Q P h

theorem finish_eq (P Q : TerminalPath edge mate a) : P.finish = Q.finish := by
  have hlen := P.length_eq Q
  have hn := P.positive
  unfold finish
  rw [← hlen]
  exact P.same_prefix Q (2 * P.halfLength - 1) (by omega) (by omega)

/-- A path can be followed in reverse. Reversing retains the edge-first
alternation because there are an odd number of transitions. -/
def reverse (P : TerminalPath edge mate a) (ha : mate a = a)
    (he : ∀ x, edge (edge x) = x) (hm : ∀ x, mate (mate x) = x) :
    TerminalPath edge mate P.finish := by
  let n := P.halfLength
  have hn : 0 < n := P.positive
  let last := 2 * n - 1
  let back (i : Nat) := P.port (last - i)
  refine ⟨n, hn, back, rfl, ?_, ?_, ?_, ?_⟩
  · change mate (P.port (last - last)) = P.port (last - last)
    simpa [P.starts] using ha
  · intro i hp hi
    apply P.interior (last - i) <;> dsimp [last] <;> omega
  · intro i j hi hj h
    have h := P.distinct (last - i) (last - j)
      (by dsimp [last]; omega) (by dsimp [last]; omega) h
    dsimp [last] at h
    omega
  · intro i hi
    let j := last - (i + 1)
    have hsucc : j + 1 = last - i := by dsimp [j, last]; omega
    have hpar : j % 2 = i % 2 := by dsimp [j, last]; omega
    have h := P.follows j (by dsimp [j, last]; omega)
    rw [hsucc, hpar] at h
    change P.port j =
      (if i % 2 = 0 then edge (P.port (last - i)) else mate (P.port (last - i)))
    by_cases hp : i % 2 = 0
    · rw [if_pos hp] at h ⊢
      rw [h, he]
    · rw [if_neg hp] at h ⊢
      rw [h, hm]

theorem reverse_finish (P : TerminalPath edge mate a) (ha : mate a = a)
    (he : ∀ x, edge (edge x) = x) (hm : ∀ x, mate (mate x) = x) :
    (P.reverse ha he hm).finish = a := by
  change P.port ((2 * P.halfLength - 1) - (2 * P.halfLength - 1)) = a
  simp [P.starts]

def Visits (P : TerminalPath edge mate a) (x : α) : Prop :=
  ∃ i, i < 2 * P.halfLength ∧ P.port i = x

theorem visits_start (P : TerminalPath edge mate a) : P.Visits a :=
  ⟨0, by have := P.positive; omega, P.starts⟩

theorem visits_edge (P : TerminalPath edge mate a) (h : ∀ x, edge (edge x) = x)
    {x : α} (hx : P.Visits x) : P.Visits (edge x) := by
  obtain ⟨i, hi, rfl⟩ := hx
  by_cases hp : i % 2 = 0
  · have hn : i + 1 < 2 * P.halfLength := by omega
    exact ⟨i + 1, hn, (P.follows i hn).trans (if_pos hp)⟩
  · let j := i - 1
    have hsucc : j + 1 = i := by dsimp [j]; omega
    have hj : j % 2 = 0 := by dsimp [j]; omega
    have he := P.follows j (by rwa [hsucc])
    rw [hsucc, if_pos hj] at he
    exact ⟨j, by dsimp [j]; omega, by rw [he, h]⟩

theorem visits_mate (P : TerminalPath edge mate a) (ha : mate a = a)
    (h : ∀ x, mate (mate x) = x) {x : α} (hx : P.Visits x) :
    P.Visits (mate x) := by
  obtain ⟨i, hi, rfl⟩ := hx
  by_cases hs : i = 0
  · subst i
    simpa [P.starts, ha] using P.visits_start
  by_cases hf : i = 2 * P.halfLength - 1
  · have he := P.ends
    rw [← hf] at he
    exact ⟨i, hi, he.symm⟩
  by_cases hp : i % 2 = 0
  · let j := i - 1
    have hsucc : j + 1 = i := by dsimp [j]; omega
    have hj : j % 2 ≠ 0 := by dsimp [j]; omega
    have he := P.follows j (by rwa [hsucc])
    rw [hsucc, if_neg hj] at he
    exact ⟨j, by dsimp [j]; omega, by rw [he, h]⟩
  · have hn : i + 1 < 2 * P.halfLength := by omega
    exact ⟨i + 1, hn, (P.follows i hn).trans (if_neg hp)⟩

theorem same_visits (P Q : TerminalPath edge mate a) (x : α) :
    P.Visits x ↔ Q.Visits x := by
  have hlen := P.length_eq Q
  constructor
  · rintro ⟨i, hi, hxi⟩
    have hi' : i < 2 * Q.halfLength := by omega
    exact ⟨i, hi', (P.same_prefix Q i hi hi').symm.trans hxi⟩
  · rintro ⟨i, hi, hxi⟩
    have hi' : i < 2 * P.halfLength := by omega
    exact ⟨i, hi', (P.same_prefix Q i hi' hi).trans hxi⟩

/-- If traces meet with the same parity, they started at the same terminal.
Any common port of paths with different starts therefore comes from
traversing the same path in reverse. -/
theorem same_start_of_aligned {b : α} (P : TerminalPath edge mate a)
    (Q : TerminalPath edge mate b) (ha : mate a = a) (hb : mate b = b)
    (he : ∀ x, edge (edge x) = x) (hm : ∀ x, mate (mate x) = x)
    {i j : Nat} (hi : i < 2 * P.halfLength) (hj : j < 2 * Q.halfLength)
    (hpar : i % 2 = j % 2) (hij : P.port i = Q.port j) : a = b := by
  have terminal_at_even_start {c : α} (X : TerminalPath edge mate c) (k : Nat)
      (hk : k < 2 * X.halfLength) (hke : k % 2 = 0) (ht : mate (X.port k) = X.port k) :
      k = 0 := by
    by_contra hne
    exact X.interior k (by omega) (by omega) ht
  induction i generalizing j with
  | zero =>
    have heq : a = Q.port j := P.starts.symm.trans hij
    have hfix : mate (Q.port j) = Q.port j := heq ▸ ha
    have hj0 := terminal_at_even_start Q j hj (by omega) hfix
    subst j
    exact heq.trans Q.starts
  | succ i ih =>
    cases j with
    | zero =>
      have heq : P.port (i + 1) = b := hij.trans Q.starts
      have hfix : mate (P.port (i + 1)) = P.port (i + 1) := heq.symm ▸ hb
      have hz := terminal_at_even_start P (i + 1) hi (by omega) hfix
      omega
    | succ j =>
      have hpar' : i % 2 = j % 2 := by omega
      have hp := P.follows i hi
      have hq := Q.follows j hj
      have hEq : P.port i = Q.port j := by
        rw [hp, hq, ← hpar'] at hij
        by_cases h0 : i % 2 = 0
        · rw [if_pos h0, if_pos h0] at hij
          have h := congrArg edge hij
          simpa only [he] using h
        · rw [if_neg h0, if_neg h0] at hij
          have h := congrArg mate hij
          simpa only [hm] using h
      exact ih (by omega) (by omega) hpar' hEq

theorem same_start_or_reverse_of_overlap {b x : α} (P : TerminalPath edge mate a)
    (Q : TerminalPath edge mate b) (ha : mate a = a) (hb : mate b = b)
    (he : ∀ x, edge (edge x) = x) (hm : ∀ x, mate (mate x) = x)
    (hx : P.Visits x) (hy : Q.Visits x) : a = b ∨ a = Q.finish := by
  obtain ⟨i, hi, hx⟩ := hx
  obtain ⟨j, hj, hy⟩ := hy
  by_cases hpar : i % 2 = j % 2
  · exact Or.inl (P.same_start_of_aligned Q ha hb he hm hi hj hpar (hx.trans hy.symm))
  · let rev := Q.reverse hb he hm
    let last := 2 * Q.halfLength - 1
    let k := last - j
    have hh := Q.positive
    have hk : k < 2 * rev.halfLength := by
      change k < 2 * Q.halfLength
      dsimp [k, last]
      omega
    have hp : i % 2 = k % 2 := by dsimp [k, last]; omega
    have hport : rev.port k = Q.port j := by
      change Q.port (last - k) = Q.port j
      rw [show last - k = j by dsimp [k, last]; omega]
    exact Or.inr (P.same_start_of_aligned rev ha Q.ends he hm hi hk hp
      (hx.trans (hy.symm.trans hport.symm)))

theorem reverse_visits (P : TerminalPath edge mate a) (ha : mate a = a)
    (he : ∀ x, edge (edge x) = x) (hm : ∀ x, mate (mate x) = x) (x : α) :
    (P.reverse ha he hm).Visits x ↔ P.Visits x := by
  let last := 2 * P.halfLength - 1
  have hp := P.positive
  constructor
  · rintro ⟨i, hi, hxi⟩
    change i < 2 * P.halfLength at hi
    exact ⟨last - i, by dsimp [last]; omega, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    refine ⟨last - i, ?_, ?_⟩
    · change last - i < 2 * P.halfLength
      dsimp [last]
      omega
    · change P.port (last - (last - i)) = x
      rwa [show last - (last - i) = i by dsimp [last]; omega]

theorem visits_of_end_path {b x : α} (P : TerminalPath edge mate a)
    (Q : TerminalPath edge mate b) (hEq : P.finish = b) (ha : mate a = a)
    (he : ∀ x, edge (edge x) = x) (hm : ∀ x, mate (mate x) = x) :
    P.Visits x ↔ Q.Visits x := by
  subst b
  exact (P.reverse_visits ha he hm x).symm.trans ((P.reverse ha he hm).same_visits Q x)

theorem edge_same_block (P : TerminalPath edge mate a) (he : ∀ x, edge (edge x) = x)
    (i : Nat) (hi : i < 2 * P.halfLength) :
    ∃ j, j < 2 * P.halfLength ∧ P.port j = edge (P.port i) ∧ j / 2 = i / 2 := by
  by_cases hp : i % 2 = 0
  · have hn : i + 1 < 2 * P.halfLength := by omega
    exact ⟨i + 1, hn, (P.follows i hn).trans (if_pos hp), by omega⟩
  · let j := i - 1
    have hsucc : j + 1 = i := by dsimp [j]; omega
    have hj : j % 2 = 0 := by dsimp [j]; omega
    have heq := P.follows j (by rwa [hsucc])
    rw [hsucc, if_pos hj] at heq
    exact ⟨j, by dsimp [j]; omega, by rw [heq, he], by dsimp [j]; omega⟩

end TerminalPath

/-- Taking the other end of the unique alternating path pairs all terminals.
The statement includes the path witnessing each claimed pair. -/
theorem exists_terminal_matching {α : Type*} [Finite α]
    (edge mate : α → α) (he : ∀ a, edge (edge a) = a)
    (hm : ∀ a, mate (mate a) = a) (hne : ∀ a, edge a ≠ a) :
    ∃ other : {a // mate a = a} → {a // mate a = a},
      (∀ a, other (other a) = a) ∧
      (∀ a, other a ≠ a) ∧
      (∀ a, ∃ P : TerminalPath edge mate a.val, P.finish = (other a).val) := by
  classical
  let path (a : {a // mate a = a}) : TerminalPath edge mate a.val :=
    (exists_terminalPath edge mate he hm hne a.val a.property).some
  let other (a : {a // mate a = a}) : {a // mate a = a} := ⟨(path a).finish, (path a).ends⟩
  refine ⟨other, ?_, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    change (path (other a)).finish = a.val
    let reversed : TerminalPath edge mate (other a).val :=
      (path a).reverse a.property he hm
    exact ((path (other a)).finish_eq reversed).trans ((path a).reverse_finish a.property he hm)
  · intro a h
    exact (path a).finish_ne (congrArg Subtype.val h)
  · intro a
    exact ⟨path a, rfl⟩

theorem exists_pair_anchor {α : Type*} (other : α → α) (h : ∀ a, other (other a) = a) :
    ∃ anchor : α → α, (∀ a, anchor a = a ∨ anchor a = other a) ∧
      (∀ a, anchor (other a) = anchor a) := by
  classical
  let choose (q : {p : α → Prop // ∃ a, p a}) : α := q.property.choose
  let pair (a : α) : {p : α → Prop // ∃ a, p a} :=
    ⟨fun b => b = a ∨ b = other a, ⟨a, Or.inl rfl⟩⟩
  refine ⟨fun a => choose (pair a), ?_, ?_⟩
  · intro a
    exact (pair a).property.choose_spec
  · intro a
    have he : pair (other a) = pair a := by
      apply Subtype.ext
      funext b
      change (b = other a ∨ b = other (other a)) = (b = a ∨ b = other a)
      rw [h, or_comm]
    exact congrArg choose he

end Flow8.TerminalChains
