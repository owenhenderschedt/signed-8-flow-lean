import Flow8.DevosSeed.LLZRotate

/-! The order calculations for replacing a perimeter vertex by a local
two-pair perimeter arc. Merging the classes touching its complementary
arc, then gluing at the old attachment class, preserves noninterlacing. -/

namespace Flow8.DevosSeed.CircleInterval

variable {n m : ℕ} {K L : Type*}

/-- The prefix of the cyclic order ending at `b`. -/
def prefixIndex (b : Fin n) (i : Fin (b.val + 1)) : Fin n :=
  i.castLE (Nat.succ_le_of_lt b.isLt)

theorem prefixIndex_le (b : Fin n) (i : Fin (b.val + 1)) : prefixIndex b i ≤ b := by
  exact Nat.le_of_lt_succ i.isLt

/-- A class coalesces with the complementary perimeter arc if it has
any index in that arc, including either of the two endpoints. -/
def meetsComplement (c : Fin n → K) (b : Fin n) (x : K) : Prop :=
  ∃ j, (j.val = 0 ∨ b ≤ j) ∧ c j = x

noncomputable def mergedPrefix (c : Fin n → K) (b : Fin n) (i : Fin (b.val + 1)) : Option K := by
  classical
  exact if meetsComplement c b (c (prefixIndex b i)) then none else some (c (prefixIndex b i))

theorem mergedPrefix_last (c : Fin n → K) (b : Fin n) :
    mergedPrefix c b (Fin.last b.val) = none := by
  classical
  have hEq : prefixIndex b (Fin.last b.val) = b := Fin.ext rfl
  have h : meetsComplement c b (c (prefixIndex b (Fin.last b.val))) :=
    ⟨b,Or.inr le_rfl,congrArg c hEq.symm⟩
  simp [mergedPrefix,h]

/-- Joining all off-arc classes that reach the complementary perimeter
does not create interlacing inside the preserved arc. -/
theorem NonInterlacing.merge_complement {c : Fin n → K} (h : NonInterlacing c) (b : Fin n) :
    NonInterlacing (mergedPrefix c b) := by
  classical
  intro i j k l hij hjk hkl hik hjl
  let q := prefixIndex b
  let p := fun i => meetsComplement c b (c (q i))
  have hLt {i j : Fin (b.val + 1)} (hi : i < j) : q i < q j := hi
  have hOrd {i : Fin (b.val + 1)} (hi : ¬ p i) : 0 < (q i).val ∧ q i < b := by
    constructor
    · exact Nat.pos_of_ne_zero (fun h0 => hi ⟨q i,Or.inl h0,rfl⟩)
    · exact lt_of_not_ge (fun hb => hi ⟨q i,Or.inr hb,rfl⟩)
  have hTest {u v : Fin (b.val + 1)} (he : mergedPrefix c b u = mergedPrefix c b v) :
      p u ↔ p v := by
    by_cases hu : p u <;> by_cases hv : p v <;> simp_all [mergedPrefix,p,q]
  have hK := hTest hik
  have hL := hTest hjl
  change (if p i then none else some (c (q i))) =
    (if p j then none else some (c (q j)))
  by_cases hi : p i <;> by_cases hj : p j
  · simp [hi,hj]
  · exfalso
    have hk := hK.mp hi
    have hl : ¬ p l := fun he => hj (hL.mpr he)
    have he : c (q j) = c (q l) := by simpa [mergedPrefix,p,q,hj,hl] using hjl
    obtain ⟨r,hr,heq⟩ := hk
    have hTouch : meetsComplement c b (c (q j)) := by
      refine ⟨r,hr,?_⟩
      rcases hr with hr | hr
      · have hrj : r < q j := by
          change r.val < (q j).val
          have hh := (hOrd hj).1
          omega
        exact (h r (q j) (q k) (q l) hrj (hLt hjk) (hLt hkl) heq he)
      · have hlr : q l < r := ((hOrd hl).2).trans_le hr
        have ht := h (q j) (q k) (q l) r (hLt hjk) (hLt hkl) hlr he heq.symm
        exact heq.trans ht.symm
    exact hj hTouch
  · exfalso
    have hk : ¬ p k := fun he => hi (hK.mpr he)
    have he : c (q i) = c (q k) := by simpa [mergedPrefix,p,q,hi,hk] using hik
    obtain ⟨r,hr,heq⟩ := hj
    have hTouch : meetsComplement c b (c (q i)) := by
      refine ⟨r,hr,?_⟩
      rcases hr with hr | hr
      · have hri : r < q i := by
          change r.val < (q i).val
          have hh := (hOrd hi).1
          omega
        exact h r (q i) (q j) (q k) hri (hLt hij) (hLt hjk) heq he
      · have hkr : q k < r := ((hOrd hk).2).trans_le hr
        have ht := h (q i) (q j) (q k) r (hLt hij) (hLt hjk) hkr he heq.symm
        exact heq.trans ht.symm
    exact hi hTouch
  · have hk : ¬ p k := fun he => hi (hK.mpr he)
    have hl : ¬ p l := fun he => hj (hL.mpr he)
    have h₁ : c (q i) = c (q k) := by simpa [mergedPrefix,p,q,hi,hk] using hik
    have h₂ : c (q j) = c (q l) := by simpa [mergedPrefix,p,q,hj,hl] using hjl
    simp [hi,hj,h (q i) (q j) (q k) (q l) (hLt hij) (hLt hjk) (hLt hkl) h₁ h₂]

/-- Replace index zero of the old sequence by a new prefix. The option
`none` is the local class attached to the old zero class. -/
def spliceLabel (old : Fin n → K) (inner : Fin m → Option L) (hn : 0 < n)
    (i : Fin (m + (n - 1))) : K ⊕ L :=
  if hi : i.val < m then
    (inner ⟨i.val,hi⟩).elim (Sum.inl (old ⟨0,hn⟩)) Sum.inr
  else Sum.inl (old ⟨i.val - m + 1,by have := i.isLt; omega⟩)

/-- Substituting a prefix with its own noninterlacing label partition,
glued at one class to the old order, cannot create interlacing.
The last local index belongs to the glued class. -/
theorem NonInterlacing.splice_prefix
    {old : Fin n → K} {inner : Fin m → Option L}
    (hOld : NonInterlacing old) (hNew : NonInterlacing inner)
    (hn : 0 < n) (hm : 0 < m) (hLast : inner ⟨m - 1,by omega⟩ = none) :
    NonInterlacing (spliceLabel old inner hn) := by
  classical
  intro i j k l hij hjk hkl hik hjl
  let z : Fin n := ⟨0,hn⟩
  let toOld (s : Fin (m + (n - 1))) (hs : ¬ s.val < m) : Fin n :=
    ⟨s.val - m + 1,by have := s.isLt; omega⟩
  let toNew (s : Fin (m + (n - 1))) (hs : s.val < m) : Fin m := ⟨s.val,hs⟩
  let enter : Option L → K ⊕ L := fun t => t.elim (Sum.inl (old z)) Sum.inr
  have enterInj : Function.Injective enter := by
    intro a b h
    cases a <;> cases b <;> simp_all [enter]
  have enter_old {a : Option L} {b : K} (h : enter a = Sum.inl b) :
      a = none ∧ old z = b := by
    cases a <;> simp_all [enter]
  have hInto (s : Fin (m + (n - 1))) (hs : s.val < m) :
      spliceLabel old inner hn s = enter (inner (toNew s hs)) := dif_pos hs
  have hOut (s : Fin (m + (n - 1))) (hs : ¬ s.val < m) :
      spliceLabel old inner hn s = Sum.inl (old (toOld s hs)) := dif_neg hs
  have hMonO {a b : Fin (m + (n - 1))} (ha : ¬ a.val < m) (hb : ¬ b.val < m)
      (h : a < b) : toOld a ha < toOld b hb := by
    change a.val - m + 1 < b.val - m + 1
    omega
  have hMonI {a b : Fin (m + (n - 1))} (ha : a.val < m) (hb : b.val < m)
      (h : a < b) : toNew a ha < toNew b hb := h
  by_cases hl : l.val < m
  · have hk : k.val < m := by omega
    have hj : j.val < m := by omega
    have hi : i.val < m := by omega
    rw [hInto i hi,hInto j hj] at ⊢
    rw [hInto i hi,hInto k hk] at hik
    rw [hInto j hj,hInto l hl] at hjl
    apply congrArg enter
    exact hNew _ _ _ _ (hMonI hi hj hij) (hMonI hj hk hjk) (hMonI hk hl hkl)
      (enterInj hik) (enterInj hjl)
  · by_cases hk : k.val < m
    · have hj : j.val < m := by omega
      have hi : i.val < m := by omega
      rw [hInto i hi,hInto j hj]
      rw [hInto i hi,hInto k hk] at hik
      rw [hInto j hj,hOut l hl] at hjl
      have hjN := (enter_old hjl).1
      have hikN := enterInj hik
      let last : Fin m := ⟨m - 1,by omega⟩
      have lastN : inner last = none := hLast
      apply congrArg enter
      by_cases he : toNew k hk = last
      · exact hikN.trans ((congrArg inner he).trans (lastN.trans hjN.symm))
      · have hK : toNew k hk < last := by
          have he' : k.val ≠ m - 1 := fun he' => he (Fin.ext he')
          change k.val < m - 1
          omega
        exact hNew _ _ _ _ (hMonI hi hj hij) (hMonI hj hk hjk) hK hikN (hjN.trans lastN.symm)
    · by_cases hj : j.val < m
      · have hi : i.val < m := by omega
        rw [hInto i hi,hInto j hj]
        rw [hInto i hi,hOut k hk] at hik
        rw [hInto j hj,hOut l hl] at hjl
        exact congrArg enter ((enter_old hik).1.trans (enter_old hjl).1.symm)
      · by_cases hi : i.val < m
        · rw [hInto i hi,hOut j hj]
          rw [hInto i hi,hOut k hk] at hik
          rw [hOut j hj,hOut l hl] at hjl
          obtain ⟨hiN,hz⟩ := enter_old hik
          have hZj : z < toOld j hj := by change 0 < j.val - m + 1; omega
          have h := hOld _ _ _ _ hZj (hMonO hj hk hjk) (hMonO hk hl hkl) hz (Sum.inl.inj hjl)
          simpa [enter,hiN] using congrArg (Sum.inl : K → K ⊕ L) h
        · rw [hOut i hi,hOut j hj]
          rw [hOut i hi,hOut k hk] at hik
          rw [hOut j hj,hOut l hl] at hjl
          exact congrArg Sum.inl (hOld _ _ _ _ (hMonO hi hj hij) (hMonO hj hk hjk)
            (hMonO hk hl hkl) (Sum.inl.inj hik) (Sum.inl.inj hjl))

end Flow8.DevosSeed.CircleInterval
