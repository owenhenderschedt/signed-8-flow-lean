import Lean

namespace Flow8

private theorem exists_flip_involution {α : Type u} (f : α → α)
    (hf : ∀ x, f (f x) = x) (hnf : ∀ x, f x ≠ x) :
    ∃ b : α → Bool, ∀ x, b (f x) = !(b x) := by
  classical
  let choose (s : {p : α → Prop // ∃ a, p a}) : α := Classical.choose s.property
  let pair (x : α) : {p : α → Prop // ∃ a, p a} :=
    ⟨fun y => y = x ∨ y = f x, ⟨x, Or.inl rfl⟩⟩
  have cp (x : α) : choose (pair x) = x ∨ choose (pair x) = f x :=
    Classical.choose_spec (pair x).property
  have hp (x : α) : pair (f x) = pair x := by
    apply Subtype.ext
    funext y
    change (y = f x ∨ y = f (f x)) = (y = x ∨ y = f x)
    rw [hf, or_comm]
  refine ⟨fun x => decide (choose (pair x) = x), ?_⟩
  intro x
  simp only [hp]
  rcases cp x with h | h
  · simp [h, Ne.symm (hnf x)]
  · simp [h, hnf x]

private def it {α : Type u} (p : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => p (it p n x)

private theorem it_add {α : Type u} (p : α → α) (m n : Nat) (x : α) :
    it p (m + n) x = it p m (it p n x) := by
  induction m with
  | zero => simp [it]
  | succ m ih => rw [Nat.succ_add]; simp only [it, ih]

private theorem it_conj {α : Type u} (p q f : α → α)
    (h : ∀ x, f (p x) = q (f x)) (n : Nat) (x : α) :
    f (it p n x) = it q n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [it, h, ih]

private theorem it_cancel {α : Type u} (p q : α → α)
    (h : ∀ x, q (p x) = x) (n : Nat) (x : α) :
    it q n (it p n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [it]
    rw [it_conj q q q (fun _ => rfl), h]
    exact ih

private def orbitRel {α : Type u} (p q : α → α) (x y : α) : Prop :=
  (∃ n, it p n x = y) ∨ (∃ n, it q n x = y)

private theorem orbitRel_mixed {α : Type u} (p q : α → α)
    (h : ∀ x, q (p x) = x) (m n : Nat) (x : α) :
    orbitRel p q x (it q n (it p m x)) := by
  by_cases hmn : n ≤ m
  · refine Or.inl ⟨m - n, ?_⟩
    conv => rhs; rw [show m = n + (m - n) by omega, it_add, it_cancel p q h]
  · refine Or.inr ⟨n - m, ?_⟩
    conv => rhs; rw [show n = (n - m) + m by omega, it_add, it_cancel p q h]

/-- Two fixed-point-free involutions of the same type admit a common
two-coloring. In the graph argument, one involution exchanges the two
ends of an edge and the other exchanges paired ends at a vertex. -/
theorem exists_flip_pairings {α : Type u} (f g : α → α)
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x)
    (hnf : ∀ x, f x ≠ x) (hng : ∀ x, g x ≠ x) :
    ∃ b : α → Bool, (∀ x, b (f x) = !(b x)) ∧ (∀ x, b (g x) = !(b x)) := by
  let p (x : α) := f (g x)
  let q (x : α) := g (f x)
  have hPQ (x : α) : p (q x) = x := by simp [p, q, hf, hg]
  have hQP (x : α) : q (p x) = x := by simp [p, q, hf, hg]
  have conjP (x : α) : f (p x) = q (f x) := by simp [p, q, hf]
  have conjQ (x : α) : f (q x) = p (f x) := rfl
  have noPos (n : Nat) (x : α) : it p n x ≠ f x := by
    intro hn
    let m := n / 2
    by_cases h : n % 2 = 0
    · apply hnf (it p m x)
      rw [it_conj p q f conjP, ← hn]
      conv => lhs; rw [show n = m + m by dsimp [m]; omega, it_add p m m, it_cancel p q hQP]
    · apply hng (it p m x)
      have he (y : α) : g y = f (p y) := (hf _).symm
      rw [he]
      change f (it p (m + 1) x) = it p m x
      rw [it_conj p q f conjP, ← hn]
      conv => lhs; rw [show n = (m + 1) + m by dsimp [m]; omega, it_add p (m + 1) m, it_cancel p q hQP]
  have noNeg (n : Nat) (x : α) : it q n x ≠ f x := by
    intro hn
    have he := congrArg f hn
    rw [it_conj q p f conjQ] at he
    exact noPos n (f x) he
  let s : Setoid α := {
    r := orbitRel p q
    iseqv := by
      constructor
      · intro x
        exact Or.inl ⟨0, rfl⟩
      · intro x y h
        rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · exact Or.inr ⟨n, it_cancel p q hQP n x⟩
        · exact Or.inl ⟨n, it_cancel q p hPQ n x⟩
      · intro x y z h₁ h₂
        rcases h₁ with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
          rcases h₂ with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · exact Or.inl ⟨n + m, it_add p n m x⟩
        · exact orbitRel_mixed p q hQP m n x
        · exact (orbitRel_mixed q p hPQ m n x).symm
        · exact Or.inr ⟨n + m, it_add q n m x⟩
  }
  let Fq : Quotient s → Quotient s := Quotient.lift (fun x => Quotient.mk s (f x)) (by
    intro x y hxy
    apply Quotient.sound
    rcases hxy with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact Or.inr ⟨n, (it_conj p q f conjP n x).symm⟩
    · exact Or.inl ⟨n, (it_conj q p f conjQ n x).symm⟩)
  have hFq : ∀ x, Fq (Fq x) = x := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x =>
        change Quotient.mk s (f (f x)) = Quotient.mk s x
        rw [hf]
  have hNFq (x : Quotient s) : Fq x ≠ x := by
    induction x using Quotient.inductionOn with
    | _ x =>
        intro h
        have he : Quotient.mk s x = Quotient.mk s (f x) := h.symm
        rcases Quotient.exact he with ⟨n, hn⟩ | ⟨n, hn⟩
        · exact noPos n x hn
        · exact noNeg n x hn
  obtain ⟨b, hb⟩ := exists_flip_involution Fq hFq hNFq
  refine ⟨fun x => b (Quotient.mk s x), ?_, ?_⟩
  · intro x
    exact hb (Quotient.mk s x)
  · intro x
    have hq : Quotient.mk s (g x) = Quotient.mk s (f x) := by
      apply Quotient.sound
      exact Or.inl ⟨1, congrArg f (hg x)⟩
    change b (Quotient.mk s (g x)) = !(b (Quotient.mk s x))
    rw [hq]
    exact hb (Quotient.mk s x)

/-- Choose local fixed-point-free port pairings, then label ports so that
each edge and each locally paired pair has one member of each label. The
predicate retains any desired certificate for the chosen local pairing, such
as a family of edge-disjoint paths. -/
theorem exists_port_labels_of_local_pairings {P : Type u} {R : Type v}
    (owner : P → R) (edgeSwap : P → P)
    (hEdge : ∀ a, edgeSwap (edgeSwap a) = a)
    (hEdgeNe : ∀ a, edgeSwap a ≠ a)
    (certificate : (r : R) → ({a : P // owner a = r} → {a : P // owner a = r}) → Prop)
    (hlocal : ∀ r, ∃ swap : {a : P // owner a = r} → {a : P // owner a = r},
      (∀ a, swap (swap a) = a) ∧ (∀ a, swap a ≠ a) ∧ certificate r swap) :
    ∃ (b : P → Bool) (swap : (r : R) →
        {a : P // owner a = r} → {a : P // owner a = r}),
      (∀ a, b (edgeSwap a) = !(b a)) ∧
        ∀ r, certificate r (swap r) ∧ (∀ a, b ((swap r a).val) = !(b a.val)) := by
  classical
  let swap (r : R) := (hlocal r).choose
  have hswap (r : R) : (∀ a, swap r (swap r a) = a) ∧
      (∀ a, swap r a ≠ a) ∧ certificate r (swap r) := (hlocal r).choose_spec
  let g (a : P) : P := (swap (owner a) ⟨a, rfl⟩).val
  have hg_eq {r : R} (a : {a : P // owner a = r}) : g a.val = (swap r a).val := by
    obtain ⟨a, ha⟩ := a
    change owner a = r at ha
    subst r
    rfl
  have hg (a : P) : g (g a) = a := by
    let a₀ : {x : P // owner x = owner a} := ⟨a, rfl⟩
    change g (swap (owner a) a₀).val = a
    rw [hg_eq, (hswap (owner a)).1 a₀]
  have hgn (a : P) : g a ≠ a := by
    intro he
    exact (hswap (owner a)).2.1 ⟨a, rfl⟩ (Subtype.ext he)
  obtain ⟨b, hb, hb'⟩ := exists_flip_pairings edgeSwap g hEdge hg hEdgeNe hgn
  refine ⟨b, swap, hb, fun r => ⟨(hswap r).2.2, ?_⟩⟩
  intro a
  rw [← hg_eq]
  exact hb' a.val

end Flow8
