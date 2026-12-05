import Flow8.DevosSeed.AlternationRows

/-! Consecutive pairs in an alternating terminal order give precisely
the two empty open arcs needed to remove complementary perimeter gaps. -/

namespace Flow8.DevosSeed.LinkageObstruction

open Flow8.DevosSeed.CircleInterval

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 850000

/-- The two oriented pairs are `(a,c)` and `(b,d)` in that cyclic
order, and the open gaps from `a` to `b` and `c` to `d` contain no
terminal. Endpoints are allowed on the boundary of either gap. -/
def AdjacentLinks {k n : ℕ} (p : Fin k × Bool → Fin n) (i j : Fin k) : Prop :=
  ∃ s t : Bool,
    InOpenCyclicArc (p (i,s)) (p (i,!s)) (p (j,t)) ∧
    ¬ InOpenCyclicArc (p (i,s)) (p (i,!s)) (p (j,!t)) ∧
    (∀ q, ¬ InOpenCyclicArc (p (i,s)) (p (j,t)) (p q)) ∧
    ∀ q, ¬ InOpenCyclicArc (p (i,!s)) (p (j,!t)) (p q)

namespace TerminalRows

variable {k n : ℕ} {p : Fin k × Bool → Fin n} (T : TerminalRows p)

private abbrev low (r : Fin k) : Fin n := p (T.perm r,T.bit (T.perm r))
private abbrev high (r : Fin k) : Fin n := p (T.perm r,!T.bit (T.perm r))

private theorem classified (q : Fin k × Bool) :
    ∃ r : Fin k, p q = T.low r ∨ p q = T.high r := by
  let r := T.perm.symm q.1
  have hR : T.perm r = q.1 := T.perm.apply_symm_apply _
  refine ⟨r,?_⟩
  rcases q with ⟨i,b⟩
  change T.perm r = i at hR
  by_cases hb : b = T.bit i
  · exact Or.inl (by simp only [low,hR,hb])
  · have hb' : b = !T.bit i := by
      cases hi : T.bit i <;> cases b <;> simp_all
    exact Or.inr (by simp only [high,hR,hb'])

theorem adjacent (hk : 2 ≤ k) (r : Fin k) :
    AdjacentLinks p (T.perm r) (T.perm (next r)) := by
  let q := next r
  have hL : StrictMono T.low := T.firstMono
  have hU : StrictMono T.high := T.secondMono
  have hSep (i j : Fin k) : T.low i < T.high j := T.separated i j
  have hSepR := hSep r r
  have hR := r.isLt
  by_cases hWrap : r.val + 1 = k
  · have hq : q.val = 0 := by simp [q,next,hWrap]
    have hqr : q < r := by change q.val < r.val; omega
    have hMin (z : Fin k) : q ≤ z := by change q.val ≤ z.val; omega
    have hMax (z : Fin k) : z ≤ r := by
      have hz := z.isLt
      change z.val ≤ r.val
      omega
    refine ⟨T.bit (T.perm r),!T.bit (T.perm q),?_⟩
    simp only [Bool.not_not]
    change InOpenCyclicArc (T.low r) (T.high r) (T.high q) ∧
      ¬ InOpenCyclicArc (T.low r) (T.high r) (T.low q) ∧
      (∀ x, ¬ InOpenCyclicArc (T.low r) (T.high q) (p x)) ∧
      ∀ x, ¬ InOpenCyclicArc (T.high r) (T.low q) (p x)
    refine ⟨by simpa only [InOpenCyclicArc,if_pos hSepR] using
      (show T.low r < T.high q ∧ T.high q < T.high r from ⟨hSep r q,hU hqr⟩), ?_, ?_, ?_⟩
    · simp only [InOpenCyclicArc,if_pos hSepR]
      exact fun h => (not_lt_of_ge (hL hqr).le) h.1
    · intro x hx
      simp only [InOpenCyclicArc,if_pos (hSep r q)] at hx
      obtain ⟨z,hz|hz⟩ := T.classified x
      · rw [hz] at hx
        exact (not_lt_of_ge (hL.monotone (hMax z))) hx.1
      · rw [hz] at hx
        exact (not_lt_of_ge (hU.monotone (hMin z))) hx.2
    · intro x hx
      simp only [InOpenCyclicArc,if_neg (not_lt_of_ge (hSep q r).le)] at hx
      obtain ⟨z,hz|hz⟩ := T.classified x
      · rw [hz] at hx
        exact hx.elim (not_lt_of_ge (hSep z r).le) (not_lt_of_ge (hL.monotone (hMin z)))
      · rw [hz] at hx
        exact hx.elim (not_lt_of_ge (hU.monotone (hMax z))) (not_lt_of_ge (hSep q z).le)
  · have hq : q.val = r.val + 1 := by simp [q,next,hWrap]
    have hrq : r < q := by change r.val < q.val; omega
    have hNo (z : Fin k) : ¬ (r < z ∧ z < q) := by
      rintro ⟨h₀,h₁⟩
      change r.val < z.val at h₀
      change z.val < q.val at h₁
      omega
    refine ⟨T.bit (T.perm r),T.bit (T.perm q),?_⟩
    change InOpenCyclicArc (T.low r) (T.high r) (T.low q) ∧
      ¬ InOpenCyclicArc (T.low r) (T.high r) (T.high q) ∧
      (∀ x, ¬ InOpenCyclicArc (T.low r) (T.low q) (p x)) ∧
      ∀ x, ¬ InOpenCyclicArc (T.high r) (T.high q) (p x)
    refine ⟨by simpa only [InOpenCyclicArc,if_pos hSepR] using
      (show T.low r < T.low q ∧ T.low q < T.high r from ⟨hL hrq,hSep q r⟩), ?_, ?_, ?_⟩
    · simp only [InOpenCyclicArc,if_pos hSepR]
      exact fun h => (not_lt_of_ge (hU hrq).le) h.2
    · intro x hx
      simp only [InOpenCyclicArc,if_pos (hL hrq)] at hx
      obtain ⟨z,hz|hz⟩ := T.classified x
      · rw [hz] at hx
        exact hNo z ⟨hL.lt_iff_lt.mp hx.1,hL.lt_iff_lt.mp hx.2⟩
      · rw [hz] at hx
        exact (not_lt_of_ge (hSep q z).le) hx.2
    · intro x hx
      simp only [InOpenCyclicArc,if_pos (hU hrq)] at hx
      obtain ⟨z,hz|hz⟩ := T.classified x
      · rw [hz] at hx
        exact (not_lt_of_ge (hSep z r).le) hx.1
      · rw [hz] at hx
        exact hNo z ⟨hU.lt_iff_lt.mp hx.1,hU.lt_iff_lt.mp hx.2⟩

end TerminalRows

section BarePositions

variable {k n : ℕ} (p : Fin k × Bool → Fin n)

private theorem openArc_rotate_position_iff (start : Fin n) (x y z : Fin k × Bool) :
    InOpenCyclicArc ((rotateEquiv start).symm (p x)) ((rotateEquiv start).symm (p y))
        ((rotateEquiv start).symm (p z)) ↔
      InOpenCyclicArc (p x) (p y) (p z) := by
  have he (q : Fin k × Bool) :
      CircleInterval.rotate start ((rotateEquiv start).symm (p q)) = p q :=
    (rotateEquiv start).apply_symm_apply _
  have h := inOpenCyclicArc_rotate start ((rotateEquiv start).symm (p x))
    ((rotateEquiv start).symm (p y)) ((rotateEquiv start).symm (p z))
  rw [he,he,he] at h
  exact h.symm

theorem adjacentLinks_iff_rotate_position (start : Fin n) (i j : Fin k) :
    AdjacentLinks ((rotateEquiv start).symm ∘ p) i j ↔ AdjacentLinks p i j := by
  unfold AdjacentLinks
  simp only [Function.comp_apply,openArc_rotate_position_iff]

/-- Order the pair labels around the original boundary. Consecutive
labels in this order have the two no-terminal gaps, including the wrap. -/
theorem exists_adjacent_order_of_alternating (hp : Function.Injective p) (hAlt : Alternating p)
    (hk : 2 ≤ k) :
    ∃ π : Fin k ≃ Fin k, ∀ i, AdjacentLinks p (π i) (π (next i)) := by
  let r : Fin k := ⟨0,by omega⟩
  let start := p (r,false)
  let q := (rotateEquiv start).symm ∘ p
  have hQ : Function.Injective q := (rotateEquiv start).symm.injective.comp hp
  have hA : Alternating q := by
    intro i j hij e
    apply hAlt i j hij
    have h₁ := openArc_rotate_position_iff p start (i,false) (i,true) (j,false)
    have h₂ := openArc_rotate_position_iff p start (i,false) (i,true) (j,true)
    exact propext (h₁.symm.trans ((Iff.of_eq e).trans h₂))
  have hR : (q (r,false)).val = 0 := congrArg Fin.val (rotateEquiv_symm_start start)
  let rows := terminalRows_of_anchor_zero hQ hA r hR
  exact ⟨rows.perm,fun i => (adjacentLinks_iff_rotate_position p start _ _).mp (rows.adjacent hk i)⟩

/-- The purely finite choice in Claim 9. If there are not two
unsubdivided links, find consecutive links with at least two subdivision
vertices in total, unless there are precisely two links with counts
zero and one. -/
theorem adjacent_or_small_counts_of_alternating (hp : Function.Injective p) (hAlt : Alternating p)
    (hk : 2 ≤ k) (m : Fin k → ℕ) :
    (∃ i j, i ≠ j ∧ m i = 0 ∧ m j = 0) ∨
      (∃ i j, i ≠ j ∧ 2 ≤ m i + m j ∧ AdjacentLinks p i j) ∨
      (k = 2 ∧ ∃ i, m i = 1 ∧ ∀ j, j ≠ i → m j = 0) := by
  classical
  by_cases hZ : ∃ i j, i ≠ j ∧ m i = 0 ∧ m j = 0
  · exact Or.inl hZ
  right
  obtain ⟨π,hπ⟩ := exists_adjacent_order_of_alternating p hp hAlt hk
  let M := m ∘ π
  by_cases hP : ∃ i, 2 ≤ M i + M (next i)
  · obtain ⟨i,hi⟩ := hP
    exact Or.inl ⟨π i,π (next i),fun h => next_ne_self_of_two hk i (π.injective h).symm,hi,hπ i⟩
  · apply Or.inr
    obtain ⟨hK,i,hi,hAll⟩ := only_two_links_with_one_subdivision hk M
      (fun i j hi hj => by
        by_contra hne
        exact hZ ⟨π i,π j,fun h => hne (π.injective h),hi,hj⟩)
      (fun i => Nat.lt_succ_iff.mp (Nat.lt_of_not_ge (fun h => hP ⟨i,h⟩)))
    refine ⟨hK,π i,hi,?_⟩
    intro j hj
    have hj' : π.symm j ≠ i := fun h => hj ((π.apply_symm_apply j).symm.trans (congrArg π h))
    simpa [M] using hAll (π.symm j) hj'

/-- Start the circle at the first encountered end of the first
link. A cyclic alternating order becomes a strict linear order of the
four rotated indices. -/
theorem rotated_linear_order {i j : Fin k} (hp : Function.Injective p)
    (hij : i ≠ j) (s t : Bool)
    (hMid : InOpenCyclicArc (p (i,s)) (p (i,!s)) (p (j,t)))
    (hOut : ¬ InOpenCyclicArc (p (i,s)) (p (i,!s)) (p (j,!t))) :
    let P := (rotateEquiv (p (i,s))).symm ∘ p
    P (i,s) < P (j,t) ∧ P (j,t) < P (i,!s) ∧ P (i,!s) < P (j,!t) := by
  let C := (rotateEquiv (p (i,s))).symm ∘ p
  change C (i,s) < C (j,t) ∧ C (j,t) < C (i,!s) ∧ C (i,!s) < C (j,!t)
  have hI : Function.Injective C := (rotateEquiv (p (i,s))).symm.injective.comp hp
  have h0 : (C (i,s)).val = 0 := congrArg Fin.val (rotateEquiv_symm_start (p (i,s)))
  have hPositive (x : Fin k × Bool) (hx : x ≠ (i,s)) : C (i,s) < C x := by
    change (C (i,s)).val < (C x).val
    rw [h0]
    exact Nat.pos_of_ne_zero (fun h => hx (hI (Fin.ext (h.trans h0.symm))))
  have hi : (i,!s) ≠ (i,s) := by
    intro h
    have hb := congrArg Prod.snd h
    cases s <;> contradiction
  have hj : (j,!t) ≠ (i,s) := fun h => hij (congrArg Prod.fst h).symm
  have hOne := hPositive (i,!s) hi
  have hTwo := hPositive (j,!t) hj
  have hM' : InOpenCyclicArc (C (i,s)) (C (i,!s)) (C (j,t)) :=
    (openArc_rotate_position_iff p (p (i,s)) (i,s) (i,!s) (j,t)).mpr hMid
  have hO' : ¬ InOpenCyclicArc (C (i,s)) (C (i,!s)) (C (j,!t)) := fun h =>
    hOut ((openArc_rotate_position_iff p (p (i,s)) (i,s) (i,!s) (j,!t)).mp h)
  simp only [InOpenCyclicArc,if_pos hOne] at hM' hO'
  have hLe := le_of_not_gt (fun ht => hO' ⟨hTwo,ht⟩)
  have hne : C (i,!s) ≠ C (j,!t) := fun h => hij (congrArg Prod.fst (hI h))
  exact ⟨hM'.1,hM'.2,lt_of_le_of_ne hLe hne⟩

end BarePositions

/-- The two retained closed arcs include all positions outside the
two discarded open arcs, including their four boundary vertices. -/
theorem in_kept_closed_arcs {n : ℕ} {a b c d x : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h₀ : ¬ InOpenCyclicArc a b x) (h₁ : ¬ InOpenCyclicArc c d x) :
    ArcVertexIndex b c x ∨ ArcVertexIndex d a x := by
  have ha : a.val < b.val := hab
  have hb : b.val ≤ c.val := hbc.le
  have hc : c.val < d.val := hcd
  have hd : ¬ d.val ≤ a.val := by omega
  rw [InOpenCyclicArc,if_pos hab] at h₀
  rw [InOpenCyclicArc,if_pos hcd] at h₁
  change ¬ (a.val < x.val ∧ x.val < b.val) at h₀
  change ¬ (c.val < x.val ∧ x.val < d.val) at h₁
  simp only [ArcVertexIndex,ArcEdgeIndex,if_pos hb,if_neg hd,Fin.ext_iff]
  omega

namespace OrderedBoundary

variable {W J : Type*} {H : Flow8.SignedGraph W J} {k : ℕ} {T : PairTerminals W k}
    (B : OrderedBoundary H T)

theorem adjacent_iff_rotate (start : Fin B.length) (i j : Fin k) :
    AdjacentLinks (B.rotate start).position i j ↔ AdjacentLinks B.position i j :=
  adjacentLinks_iff_rotate_position B.position start i j

theorem exists_adjacent_order (hk : 2 ≤ k) :
    ∃ π : Fin k ≃ Fin k, ∀ i, AdjacentLinks B.position (π i) (π (next i)) :=
  exists_adjacent_order_of_alternating B.position B.positionDistinct B.alternate hk

theorem adjacent_or_small_counts (hk : 2 ≤ k) (m : Fin k → ℕ) :
    (∃ i j, i ≠ j ∧ m i = 0 ∧ m j = 0) ∨
      (∃ i j, i ≠ j ∧ 2 ≤ m i + m j ∧ AdjacentLinks B.position i j) ∨
      (k = 2 ∧ ∃ i, m i = 1 ∧ ∀ j, j ≠ i → m j = 0) :=
  adjacent_or_small_counts_of_alternating B.position B.positionDistinct B.alternate hk m

end OrderedBoundary

end Flow8.DevosSeed.LinkageObstruction
