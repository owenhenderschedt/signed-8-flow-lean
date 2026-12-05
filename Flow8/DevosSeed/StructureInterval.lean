import Flow8.DevosSeed.Structure
import Flow8.DevosSeed.Shrubbery
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! The final cut argument in the shrubbery proof uses exactly a
noninterlacing property of attachments to the distinguished cyclic boundary.
This file proves the finite ordered part of that argument without invoking
an embedding or the Jordan curve theorem. -/

namespace Flow8.DevosSeed.CircleInterval

def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val + 1 = n then 0 else i.val + 1, by
    have hi := i.isLt
    split <;> omega⟩

def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n - 1 else i.val - 1, by
    have hi := i.isLt
    split <;> omega⟩

def InArc {n : ℕ} (a b i : Fin n) : Prop := a ≤ i ∧ i ≤ b

def Hit {n : ℕ} {K : Type*} (label : Fin n → K) (a b : Fin n) (k : K) : Prop :=
  ∃ i : Fin n, InArc a b i ∧ label i = k

/-- Distinct labels cannot have interlacing pairs of attachments in the
boundary order. The two cases below use rotations of the same inequality. -/
def NonInterlacing {n : ℕ} {K : Type*} (label : Fin n → K) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l →
    label i = label k → label j = label l → label i = label j

/-- Saturating a closed arc by whole components does not enlarge its
intersection with the cyclic boundary, provided the endpoints are the
extreme attachments of one component. -/
theorem hit_iff_inArc {n : ℕ} {K : Type*} (label : Fin n → K) {a b i : Fin n}
    (hAB : label a = label b)
    (hExt : ∀ j, label j = label a → InArc a b j)
    (hNo : NonInterlacing label) :
    Hit label a b (label i) ↔ InArc a b i := by
  constructor
  · rintro ⟨j, ⟨hj₁, hj₂⟩, hji⟩
    by_cases hsame : label i = label a
    · exact hExt i hsame
    have hne₁ : a ≠ j := fun h => hsame ((hji.symm.trans (congrArg label h.symm)))
    have hne₂ : j ≠ b :=
      fun h => hsame (hji.symm.trans ((congrArg label h).trans hAB.symm))
    have hj₁' : a < j := lt_of_le_of_ne hj₁ hne₁
    have hj₂' : j < b := lt_of_le_of_ne hj₂ hne₂
    constructor
    · by_contra h
      have hi := lt_of_not_ge h
      exact hsame (hNo i a j b hi hj₁' hj₂' hji.symm hAB)
    · by_contra h
      have hi := lt_of_not_ge h
      exact hsame ((hNo a j b i hj₁' hj₂' hi hAB hji).trans hji).symm
  · intro hi
    exact ⟨i, hi, rfl⟩

/-- A single clock step can cross a nonwrapping arc only immediately
before its first vertex or after its last vertex. -/
theorem crossing_step {n : ℕ} {a b i : Fin n} (hAB : a ≤ b)
    (hx : InArc a b i ≠ InArc a b (next i)) : i = prev a ∨ i = b := by
  classical
  by_cases hP : i = prev a
  · exact Or.inl hP
  by_cases hB : i = b
  · exact Or.inr hB
  exfalso
  apply hx
  apply propext
  have ha := a.isLt
  have hb := b.isLt
  have hi := i.isLt
  have hneP : i.val ≠ (prev a).val := fun h => hP (Fin.ext h)
  have hneB : i.val ≠ b.val := fun h => hB (Fin.ext h)
  change a.val ≤ b.val at hAB
  change (a.val ≤ i.val ∧ i.val ≤ b.val) ↔
    (a.val ≤ (next i).val ∧ (next i).val ≤ b.val)
  by_cases hWrap : i.val + 1 = n <;> by_cases hZero : a.val = 0 <;>
    simp [next, prev, hWrap, hZero] at hneP ⊢ <;> omega

theorem next_prev {n : ℕ} (i : Fin n) : next (prev i) = i := by
  apply Fin.ext
  have hi := i.isLt
  by_cases h : i.val = 0
  · have h₀ : n - 1 + 1 = n := by omega
    simp [next, prev, h, h₀]
  · have h₀ : i.val - 1 + 1 = i.val := by omega
    simp [next, prev, h, h₀, Nat.ne_of_lt hi]

theorem next_ne_prev_of_three {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    next i ≠ prev i := by
  intro h
  have he := congrArg Fin.val h
  have hi := i.isLt
  change (if i.val + 1 = n then 0 else i.val + 1) =
    (if i.val = 0 then n - 1 else i.val - 1) at he
  split at he <;> split at he <;> omega

theorem next_ne_self_of_two {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  have hi := i.isLt
  change (if i.val + 1 = n then 0 else i.val + 1) = i.val at he
  split at he <;> omega

/-- Claim 9's numerical conclusion. At most one of the negative
subdivided links is unsubdivided, and each consecutive pair has total
subdivision count at most one. There must be exactly two links, one
unsubdivided and the other subdivided exactly once. The graph argument
establishing the two premises is separate. -/
theorem only_two_links_with_one_subdivision {k : ℕ} (hk : 2 ≤ k) (m : Fin k → ℕ)
    (hzero : ∀ i j, m i = 0 → m j = 0 → i = j)
    (hpair : ∀ i, m i + m (next i) ≤ 1) :
    k = 2 ∧ ∃ i, m i = 1 ∧ ∀ j, j ≠ i → m j = 0 := by
  have hp : ∃ i, 0 < m i := by
    by_contra h
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have hi : m i = 0 := by by_contra he; exact h ⟨i, by omega⟩
    have hj : m j = 0 := by by_contra he; exact h ⟨j, by omega⟩
    have he := congrArg Fin.val (hzero i j hi hj)
    contradiction
  obtain ⟨i, hi⟩ := hp
  have hs := hpair i
  have ht := hpair (prev i)
  rw [next_prev] at ht
  have hOne : m i = 1 := by omega
  have hZ₁ : m (next i) = 0 := by omega
  have hZ₂ : m (prev i) = 0 := by omega
  have hTwo : k = 2 := by
    by_contra h
    exact next_ne_prev_of_three (by omega) i (hzero _ _ hZ₁ hZ₂)
  refine ⟨hTwo, i, hOne, ?_⟩
  intro j hne
  have hj := j.isLt
  have hi' := i.isLt
  have hn' := (next i).isLt
  have he : j.val ≠ i.val := fun h => hne (Fin.ext h)
  have he' : (next i).val ≠ i.val := fun h => next_ne_self_of_two hk i (Fin.ext h)
  have hh : j = next i := Fin.ext (by omega)
  rwa [hh]

end Flow8.DevosSeed.CircleInterval

namespace Flow8.SignedGraph

open Flow8.DevosSeed.CircleInterval

variable {V E K : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : SignedGraph V E)
variable {n : ℕ} (c : Fin n → V) (label : V → K)

/-- The shore is the union of all component classes touching the specified
boundary arc. Component labels need not be connected for the cut bound. -/
noncomputable def intervalShore (a b : Fin n) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => Hit (label ∘ c) a b (label v))

omit [DecidableEq V] in
@[simp] theorem mem_intervalShore (a b : Fin n) (v : V) :
    v ∈ intervalShore c label a b ↔ Hit (label ∘ c) a b (label v) := by
  classical
  simp [intervalShore]

/-- In a facial-cycle model, the saturated arc has at most two boundary
edges on the circle. Additional exceptional edges are counted explicitly. -/
theorem intervalShore_boundary_subset [DecidableEq E]
    (edgeAt : Fin n → E) {a b : Fin n} (hAB : a ≤ b)
    (hLabel : label (c a) = label (c b))
    (hExt : ∀ i, label (c i) = label (c a) → InArc a b i)
    (hNo : NonInterlacing (label ∘ c))
    (hEdge : ∀ i, ∃ j : Bool, G.vertex (edgeAt i) j = c i ∧
      G.vertex (edgeAt i) (!j) = c (next i))
    (T : Finset E)
    (hOff : ∀ e ∉ T, (∀ i, edgeAt i ≠ e) →
      label (G.vertex e false) = label (G.vertex e true) ∨
        (¬ Hit (label ∘ c) a b (label (G.vertex e false)) ∧
         ¬ Hit (label ∘ c) a b (label (G.vertex e true)))) :
    G.boundary (intervalShore c label a b) ⊆
      {edgeAt (prev a), edgeAt b} ∪ T := by
  classical
  intro e he
  let S := intervalShore c label a b
  have he' : (G.vertex e false ∈ S) ≠ (G.vertex e true ∈ S) := by
    simpa only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] using he
  by_cases hT : e ∈ T
  · exact Finset.mem_union_right _ hT
  by_cases hOn : ∃ i, edgeAt i = e
  · obtain ⟨i, rfl⟩ := hOn
    obtain ⟨j, h₁, h₂⟩ := hEdge i
    have hEq : (c i ∈ S) ≠ (c (next i) ∈ S) := by
      cases j
      · change G.vertex (edgeAt i) true = c (next i) at h₂
        simpa only [h₁, h₂] using he'
      · change G.vertex (edgeAt i) false = c (next i) at h₂
        simpa only [h₁, h₂] using he'.symm
    have hMembership (k : Fin n) : c k ∈ S ↔ InArc a b k := by
      exact (mem_intervalShore c label a b (c k)).trans
        (hit_iff_inArc (label ∘ c) hLabel hExt hNo)
    have hCross : InArc a b i ≠ InArc a b (next i) := by
      intro h
      exact hEq (propext ((hMembership i).trans ((Iff.of_eq h).trans (hMembership (next i)).symm)))
    rcases crossing_step hAB hCross with rfl | rfl
    · simp
    · simp
  · have hne : ∀ i, edgeAt i ≠ e := fun i hi => hOn ⟨i, hi⟩
    exfalso
    apply he'
    apply propext
    rw [mem_intervalShore c label a b, mem_intervalShore c label a b]
    rcases hOff e hT hne with hE | ⟨h₁, h₂⟩
    · rw [hE]
    · exact ⟨fun h => (h₁ h).elim, fun h => (h₂ h).elim⟩

theorem intervalShore_boundary_card_le [DecidableEq E]
    (edgeAt : Fin n → E) (a b : Fin n) (T : Finset E)
    (h : G.boundary (intervalShore c label a b) ⊆ {edgeAt (prev a), edgeAt b} ∪ T) :
    (G.boundary (intervalShore c label a b)).card ≤ 2 + T.card := by
  apply (Finset.card_le_card h).trans
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add_right (Finset.card_le_two) _

omit [Fintype E] [DecidableEq V] in
theorem intervalShore_connected (edgeAt : Fin n → E) (hc : Function.Injective c) {a b : Fin n}
    (hAB : a ≤ b)
    (hEdge : ∀ i, ∃ j : Bool, G.vertex (edgeAt i) j = c i ∧
      G.vertex (edgeAt i) (!j) = c (next i))
    (hClass : ∀ u v, label u = label v → ∃ p : G.underlying.Walk u v,
      ∀ w ∈ p.support, label w = label u) :
    (G.induced (intervalShore c label a b)).Connected := by
  classical
  let S := intervalShore c label a b
  let mk (i : Fin n) (hi : InArc a b i) : ↥(↑S : Set V) :=
    ⟨c i, (mem_intervalShore c label a b (c i)).mpr ⟨i, hi, rfl⟩⟩
  let r := mk a ⟨le_rfl, hAB⟩
  have hReach (k : Nat) : ∀ (hk : k < n) (ha : a.val ≤ k) (hb : k ≤ b.val),
      (G.induced S).Reachable r (mk ⟨k, hk⟩ ⟨ha, hb⟩) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk ha hb
      by_cases he : k = a.val
      · have hEq : (⟨k, hk⟩ : Fin n) = a := Fin.ext he
        exact (by
          have hR : mk ⟨k, hk⟩ ⟨ha, hb⟩ = r := Subtype.ext (congrArg c hEq)
          rw [hR])
      · let j : Fin n := ⟨k - 1, by omega⟩
        let i : Fin n := ⟨k, hk⟩
        have hstep : next j = i := by
          apply Fin.ext
          change (if k - 1 + 1 = n then 0 else k - 1 + 1) = k
          rw [show k - 1 + 1 = k by omega, if_neg (Nat.ne_of_lt hk)]
        have hne : c j ≠ c i := by
          intro he
          have hv := congrArg Fin.val (hc he)
          change k - 1 = k at hv
          omega
        have hj : InArc a b j := by
          change a.val ≤ k - 1 ∧ k - 1 ≤ b.val
          omega
        have hpre : (G.induced S).Reachable r (mk j hj) :=
          ih (k - 1) (by omega) j.isLt hj.1 hj.2
        obtain ⟨b, h₁, h₂⟩ := hEdge j
        rw [hstep] at h₂
        refine hpre.trans (SimpleGraph.Adj.reachable ?_)
        exact ⟨hne, edgeAt j, b, h₁, h₂⟩
  have hAll (v : ↥(↑S : Set V)) : (G.induced S).Reachable r v := by
    obtain ⟨i, hi, hq⟩ := (mem_intervalShore c label a b v.val).mp v.property
    have hri : (G.induced S).Reachable r (mk i hi) := hReach i.val i.isLt hi.1 hi.2
    obtain ⟨w, hw⟩ := hClass (c i) v.val hq
    have hws (z : V) (hz : z ∈ w.support) : z ∈ (↑S : Set V) :=
      (mem_intervalShore c label a b z).mpr ⟨i, hi, (hw z hz).symm⟩
    exact hri.trans ⟨w.induce (↑S : Set V) hws⟩
  exact { preconnected := fun u v => (hAll u).symm.trans (hAll v), nonempty := ⟨r⟩ }

omit [DecidableEq V] in
theorem intervalShore_card_ge_two {a b : Fin n} (hAB : a < b) (hc : Function.Injective c) :
    2 ≤ (intervalShore c label a b).card := by
  classical
  have ha : c a ∈ intervalShore c label a b :=
    (mem_intervalShore c label a b _).mpr ⟨a, ⟨le_rfl, hAB.le⟩, rfl⟩
  have hb : c b ∈ intervalShore c label a b :=
    (mem_intervalShore c label a b _).mpr ⟨b, ⟨hAB.le, le_rfl⟩, rfl⟩
  have hd : c a ≠ c b := fun h => (Nat.ne_of_lt hAB) (congrArg Fin.val (hc h))
  exact Finset.one_lt_card.mpr ⟨_, ha, _, hb, hd⟩

omit [Fintype V] in
/-- A connected all-positive shore populated only by cubic vertices cannot
have at most three exits in a shrubbery. This is the final use of (S3). -/
theorem no_small_positive_cubic_shore (hG : G.ShrubberyOn (Finset.univ : Finset E))
    (S : Finset V) (hcard : 2 ≤ S.card) (hConn : (G.induced S).Connected)
    (hpos : ∀ e ∈ G.edgesInside Finset.univ S, ¬ G.negative e)
    (hDeg : ∀ v ∈ S, G.degree v = 3)
    (hBound : (G.boundary S).card ≤ 3) : False := by
  classical
  let B := G.edgesInside Finset.univ S
  let s : V → Int := fun _ => 1
  let ψ : G.induced S →g (G.underlyingOn (↑B : Set E)).induce (↑S : Set V) :=
    { toFun := id
      map_rel' := by
        intro u v h
        obtain ⟨hne, e, b, he₁, he₂⟩ := h
        refine ⟨hne, e, ?_, b, he₁, he₂⟩
        rcases b with _ | _
        · exact G.mem_edgesInside.mpr ⟨Finset.mem_univ _, he₁.symm ▸ u.property, he₂.symm ▸ v.property⟩
        · exact G.mem_edgesInside.mpr ⟨Finset.mem_univ _, he₂.symm ▸ v.property, he₁.symm ▸ u.property⟩ }
  have hBConn : G.ConnectedOn B S := hConn.map ψ Function.surjective_id
  have hs (v : V) : s v = 1 ∨ s v = -1 := Or.inl rfl
  have hCompat (e : E) (he : e ∈ B) : G.compatible s e := by
    apply (G.compatible_iff_switchBy_positive s hs e).mpr
    have hf : G.switchBy s = G := by
      have he := G.switchBool_eq_switchBy (fun _ => false)
      exact he.symm.trans G.switchBool_false
    rw [hf]
    exact hpos e he
  have hdensity := hG.density B S s (Finset.Subset.refl B) hBConn hcard hs hCompat
  have hlow := (G.shrubbery_density_iff (Finset.univ : Finset E) S s
    (fun v _ => hG.subcubic v)).mp hdensity
  have hsum : (∑ v ∈ S, (3 - G.subgraphDegree (Finset.univ : Finset E) v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [G.subgraphDegree_univ, hDeg v hv, Nat.sub_self]
  have hIncomp : G.incompatibleInside (Finset.univ : Finset E) S s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have h := Finset.mem_filter.mp he
    exact h.2 (hCompat e h.1)
  have hB : G.boundaryOn (Finset.univ : Finset E) S = G.boundary S := by
    ext e
    simp [boundary]
  rw [hIncomp, Finset.card_empty, hsum, hB, Nat.mul_zero, add_zero, add_zero] at hlow
  omega

/-- The final facial-arc contradiction, expressed using only finite cyclic
order and connected attachment classes. The exceptional edges are the
possible extra crossing edges off the distinguished circle. -/
theorem shrubbery_interval_obstruction [DecidableEq E]
    (hG : G.ShrubberyOn (Finset.univ : Finset E))
    (edgeAt : Fin n → E) (hc : Function.Injective c) {a b : Fin n} (hAB : a < b)
    (hLabel : label (c a) = label (c b))
    (hExt : ∀ i, label (c i) = label (c a) → InArc a b i)
    (hNo : NonInterlacing (label ∘ c))
    (hEdge : ∀ i, ∃ j : Bool, G.vertex (edgeAt i) j = c i ∧
      G.vertex (edgeAt i) (!j) = c (next i))
    (hClass : ∀ u v, label u = label v → ∃ p : G.underlying.Walk u v,
      ∀ w ∈ p.support, label w = label u)
    (T : Finset E) (hT : T.card ≤ 1)
    (hOff : ∀ e ∉ T, (∀ i, edgeAt i ≠ e) →
      label (G.vertex e false) = label (G.vertex e true) ∨
        (¬ Hit (label ∘ c) a b (label (G.vertex e false)) ∧
         ¬ Hit (label ∘ c) a b (label (G.vertex e true))))
    (hPos : ∀ e ∈ G.edgesInside Finset.univ (intervalShore c label a b), ¬ G.negative e)
    (hDeg : ∀ v ∈ intervalShore c label a b, G.degree v = 3) : False := by
  have hs := G.intervalShore_boundary_subset c label edgeAt hAB.le hLabel hExt hNo hEdge T hOff
  have hb := G.intervalShore_boundary_card_le c label edgeAt a b T hs
  exact G.no_small_positive_cubic_shore hG (intervalShore c label a b)
    (intervalShore_card_ge_two c label hAB hc)
    (G.intervalShore_connected c label edgeAt hc hAB.le hEdge hClass)
    hPos hDeg (by omega)

end Flow8.SignedGraph
