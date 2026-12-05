import Flow8.DevosSeed.StructureInterval

/-! Noninterlacing of attachments is a property of the cyclic order, so
rotating the first index does not change it. -/
namespace Flow8.DevosSeed.CircleInterval

def rotate {n : ℕ} (start i : Fin n) : Fin n :=
  ⟨if i.val + start.val < n then i.val + start.val else i.val + start.val - n, by
    have hs := start.isLt
    have hi := i.isLt
    split <;> omega⟩

theorem rotate_injective {n : ℕ} (start : Fin n) : Function.Injective (rotate start) := by
  intro i j h
  have h := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  have hs := start.isLt
  apply Fin.ext
  simp only [rotate,Fin.val_mk] at h
  split_ifs at h <;> omega

theorem rotate_surjective {n : ℕ} (start : Fin n) : Function.Surjective (rotate start) :=
  Finite.surjective_of_injective (rotate_injective start)

theorem rotate_zero {n : ℕ} (start : Fin n) :
    rotate start ⟨0, Nat.zero_lt_of_lt start.isLt⟩ = start := by
  apply Fin.ext
  simp [rotate,start.isLt]

theorem rotate_next {n : ℕ} (start i : Fin n) :
    rotate start (next i) = next (rotate start i) := by
  apply Fin.ext
  have hs := start.isLt
  have hi := i.isLt
  simp only [rotate,next,Fin.val_mk]
  split_ifs <;> omega

theorem rotation_order {n : ℕ} (start : Fin n) {i j k l : Fin n}
    (hij : i < j) (hjk : j < k) (hkl : k < l) :
    let a := rotate start i
    let b := rotate start j
    let c := rotate start k
    let d := rotate start l
    (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
      (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
  have hs := start.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  simp only [rotate,Fin.lt_def,Fin.val_mk]
  split_ifs <;> omega

theorem NonInterlacing.rotate {n : ℕ} {K : Type*} {label : Fin n → K}
    (h : NonInterlacing label) (start : Fin n) :
    NonInterlacing (label ∘ CircleInterval.rotate start) := by
  intro i j k l hij hjk hkl hik hjl
  let a := CircleInterval.rotate start i
  let b := CircleInterval.rotate start j
  let c := CircleInterval.rotate start k
  let d := CircleInterval.rotate start l
  change label a = label c at hik
  change label b = label d at hjl
  change label a = label b
  rcases rotation_order start hij hjk hkl with h₁|h₂|h₃|h₄
  · exact h a b c d h₁.1 h₁.2.1 h₁.2.2 hik hjl
  · exact hik.trans (h b c d a h₂.1 h₂.2.1 h₂.2.2 hjl hik.symm).symm
  · exact hik.trans ((h c d a b h₃.1 h₃.2.1 h₃.2.2 hik.symm hjl.symm).trans hjl.symm)
  · exact (h d a b c h₄.1 h₄.2.1 h₄.2.2 hjl.symm hik).symm.trans hjl.symm

end Flow8.DevosSeed.CircleInterval
