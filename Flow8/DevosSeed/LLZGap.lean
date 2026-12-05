import Flow8.DevosSeed.LLZInput

/-! An ordered finite fact in LLZ Claim 6.5. If two possible
attachments each separate every already marked pair from the other
new terminal's attachment, the two attachments lie in one old gap. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval

/-- The directed arc strictly between its displayed endpoints contains
exactly one end of every marked pair. -/
def SplitsAllPairs {k n : ℕ} (pos : Fin k × Bool → Fin n) (a b : Fin n) : Prop :=
  ∀ i : Fin k,
    InOpenCyclicArc a b (pos (i,false)) ≠ InOpenCyclicArc a b (pos (i,true))

private theorem equiv_of_nested_separates {P Q R S : Prop} (hPQ : P → Q) (hRS : R → S)
    (hPR : P ≠ R) (hQS : Q ≠ S) : (P ↔ Q) ∧ (R ↔ S) := by
  classical
  by_cases p : P <;> by_cases q : Q <;> by_cases r : R <;> by_cases s : S <;>
    simp [p,q,r,s] at *

private theorem agrees_at_marks_of_nested {n k : ℕ}
    {pos : Fin k × Bool → Fin n} {a b m : Fin n}
    (h₁ : SplitsAllPairs pos a m) (h₂ : SplitsAllPairs pos b m)
    (hIncl : ∀ r, InOpenCyclicArc a m r → InOpenCyclicArc b m r) :
    ∀ t, InOpenCyclicArc a m (pos t) ↔ InOpenCyclicArc b m (pos t) := by
  rintro ⟨i,d⟩
  have h := equiv_of_nested_separates (hIncl (pos (i,false))) (hIncl (pos (i,true))) (h₁ i) (h₂ i)
  cases d
  · exact h.1
  · exact h.2

private theorem no_splits_self {n k : ℕ} (pos : Fin k × Bool → Fin n) {a : Fin n}
    (hNe : ∀ t, pos t ≠ a) (i : Fin k) : ¬ SplitsAllPairs pos a a := by
  intro hs
  have h (t : Fin k × Bool) : InOpenCyclicArc a a (pos t) := by
    have hn : (pos t).val ≠ a.val := fun eq => hNe t (Fin.ext eq)
    simp only [InOpenCyclicArc,lt_irrefl,if_false]
    omega
  exact hs i (propext ⟨fun _ => h _,fun _ => h _⟩)

/-- Cut the cyclic order at an old terminal. With that origin, the
nonwrapping interval between two such attachments has no old terminal.
The conclusion holds without a chosen orientation of individual pairs. -/
theorem old_terminal_free_interval_of_two_splits {n k : ℕ}
    (pos : Fin k × Bool → Fin n) {a b m : Fin n} (hab : a < b)
    (ha : ∀ t, pos t ≠ a) (hb : ∀ t, pos t ≠ b)
    (hOrigin : ∃ t, (pos t).val = 0)
    (h₁ : SplitsAllPairs pos a m) (h₂ : SplitsAllPairs pos b m) :
    ∀ t, ¬ InArc a b (pos t) := by
  obtain ⟨zero,hZero⟩ := hOrigin
  have hmA : m ≠ a := fun he => no_splits_self pos ha zero.1 (he ▸ h₁)
  have hmB : m ≠ b := fun he => no_splits_self pos hb zero.1 (he ▸ h₂)
  rcases lt_or_gt_of_ne hmA with hm | hm
  · have hmB' : ¬ b < m := by omega
    have hmA' : ¬ a < m := by omega
    have hIncl (r : Fin n) : InOpenCyclicArc b m r → InOpenCyclicArc a m r := by
      simp only [InOpenCyclicArc,if_neg hmA',if_neg hmB']
      omega
    have hAgree := agrees_at_marks_of_nested h₂ h₁ hIncl
    intro t ht
    have hN₁ : (pos t).val ≠ a.val := fun e => ha t (Fin.ext e)
    have hN₂ : (pos t).val ≠ b.val := fun e => hb t (Fin.ext e)
    simp only [InArc] at ht
    have h := hAgree t
    simp only [InOpenCyclicArc,if_neg hmA',if_neg hmB'] at h
    omega
  · rcases lt_or_gt_of_ne hmB with hmB' | hmB'
    · have hmN : ¬ b < m := by omega
      have hIncl (r : Fin n) : InOpenCyclicArc a m r → InOpenCyclicArc b m r := by
        simp only [InOpenCyclicArc,if_pos hm,if_neg hmN]
        omega
      have h := agrees_at_marks_of_nested h₁ h₂ hIncl zero
      simp only [InOpenCyclicArc,if_pos hm,if_neg hmN] at h
      exfalso
      omega
    · have hIncl (r : Fin n) : InOpenCyclicArc b m r → InOpenCyclicArc a m r := by
        simp only [InOpenCyclicArc,if_pos hm,if_pos hmB']
        omega
      have hAgree := agrees_at_marks_of_nested h₂ h₁ hIncl
      intro t ht
      have hN₁ : (pos t).val ≠ a.val := fun e => ha t (Fin.ext e)
      have hN₂ : (pos t).val ≠ b.val := fun e => hb t (Fin.ext e)
      simp only [InArc] at ht
      have h := hAgree t
      simp only [InOpenCyclicArc,if_pos hm,if_pos hmB'] at h
      omega

end Flow8.DevosSeed.LinkageObstruction
